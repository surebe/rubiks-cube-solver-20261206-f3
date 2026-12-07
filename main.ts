// SPDX-License-Identifier: MIT
// rubiks-cube-solver-01: a two-phase (Kociemba) solver that searches for the SHORTEST
// two-phase solution of each cube instead of stopping at the first one, under a fixed
// node budget (never the clock), so the two grader executions agree byte for byte.
//
// F3 (engine-speed revision of the A14 search, same algorithm and enumeration
// order): allocation-free table building, Int8 pruning tables from one generic
// pair-coordinate BFS, the corner permutation carried through phase 1 as a
// coordinate instead of a copied cubie array, and later axis views seeded with
// the best length found so far (they can only return strictly shorter
// solutions, and an axis whose phase-1 lower bound already reaches that length
// is skipped outright). At an equal node budget F3 returns exactly the
// solutions A14 returns; the speed is reinvested as a larger node budget.
//
// The cubie model and the 18 moves are the standard ones the kit's checker uses
// (generator/subject/cube.mjs, itself ported from cubejs 1.3.2, MIT — see NOTICE).
// Coordinates: twist (3^7), flip (2^11), slice (12 choose 4), and for phase 2 the
// corner / UD-edge / slice permutations (8!, 8!, 4!). Pruning tables are the exact
// BFS distances of the (flip,slice), (twist,slice), (cornerPerm,slicePerm) and
// (edgePerm,slicePerm) projections, generated at startup inside the run's budget.
//
// Search outline per cube and axis view: a first two-phase solution, then
// improvement sweeps — phase 1 is re-enumerated at every depth against the
// current best total length, each G1 leaf completed by an IDA* in the phase-2
// subgroup — until a whole sweep finds nothing shorter (the result is then the
// shortest two-phase solution on that axis) or the node budget runs out. The
// same search runs on the two other axis views of the cube (whole-cube
// rotations); the shortest solution over the three views wins, and a generous
// fallback pass on the primary axis guarantees every cube is answered.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cubie model
// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edges UR, UF, UL, UB, DR, DF, DL,
// DB, FR, FL, BL, BR (the kit's numbering). BASIC[f] is the clockwise quarter turn
// of face f (faces U, R, F, D, L, B), as cp/co/ep/eo of the turned cube.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const FACES = 'URFDLB';
const MOVE_NAME = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAME.push(FACES[f] + ['', '2', "'"][p]);

// MOVES[m]: the cubie of move m (face m/3, power m%3: 0 quarter, 1 half, 2 counter).
const MOVES = [];
function cubieMultiply(a, b) {
  // The kit's multiply: result[to] takes a's cubie at b's index, orientations add.
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const fr = b.cp[to]; cp[to] = a.cp[fr]; co[to] = (a.co[fr] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const fr = b.ep[to]; ep[to] = a.ep[fr]; eo[to] = (a.eo[fr] + b.eo[to]) % 2; }
  return { cp, co, ep, eo };
}
// Allocation-free multiply into a reused scratch cubie (table building only;
// the arithmetic is cubieMultiply's, so the tables come out identical).
const __sc = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
function cubieMultiplyInto(a, b, out) {
  for (let to = 0; to < 8; to++) { const fr = b.cp[to]; out.cp[to] = a.cp[fr]; out.co[to] = (a.co[fr] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const fr = b.ep[to]; out.ep[to] = a.ep[fr]; out.eo[to] = (a.eo[fr] + b.eo[to]) % 2; }
}
{
  const ID = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  for (let f = 0; f < 6; f++) {
    let cur = ID;
    for (let p = 0; p < 3; p++) { cur = cubieMultiply(cur, BASIC[f]); MOVES.push(cur); }
  }
}

// ------------------------------------------------------- facelets <-> cubie
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    const c0 = s[CORNER_FACELET[i][ori]];
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) if (CORNER_COLOR[k][0] === c0 && CORNER_COLOR[k][1] === c1 && CORNER_COLOR[k][2] === c2) { j = k; break; }
    if (j < 0 || ori === 3) return null;
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = -1, o = 0;
    for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === a && EDGE_COLOR[k][1] === b) { j = k; break; }
    if (j < 0) { for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === b && EDGE_COLOR[k][1] === a) { j = k; break; } o = 1; }
    if (j < 0) return null;
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 12; k++) BINOM[n].push(k === 0 ? 1 : n === 0 ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]); }
function binom(n, k) { return k < 0 || k > n || n < 0 ? 0 : BINOM[n][k]; }

function getTwist(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function setTwist(co, t) { let sum = 0; for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; } co[7] = (3 - (sum % 3)) % 3; }
function getFlip(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function setFlip(eo, f) { let sum = 0; for (let i = 10; i >= 0; i--) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; } eo[11] = (2 - (sum % 2)) % 2; }
// slice: combinatorial rank of the position set of the four slice edges (ep >= 8).
function getSlice(ep) {
  let a = 0, x = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { x++; a += binom(i, x); }
  return a;
}
function setSlice(ep, s) {
  // positions p0<p1<p2<p3 with rank s; slice edges go there, UD edges fill the rest.
  const pos = [];
  let rem = s;
  for (let k = 4; k >= 1; k--) { let p = k - 1; while (binom(p + 1, k) <= rem) p++; rem -= binom(p, k); pos.push(p); }
  pos.reverse();
  const inSlice = new Array(12).fill(false);
  for (const p of pos) inSlice[p] = true;
  let u = 0, v = 8;
  for (let i = 0; i < 12; i++) ep[i] = inSlice[i] ? v++ : u++;
  return pos;
}
const SLICE_SOLVED = 494; // getSlice of the identity ep: C(8,1)+C(9,2)+C(10,3)+C(11,4)
function permRank(p) {
  let r = 0;
  for (let i = 0; i < p.length; i++) { let c = 0; for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++; r += c * FACT[p.length - 1 - i]; }
  return r;
}
// Allocation-free ranks for the search's hot leaf path: first 8 entries as a
// permutation of 0..7, and the slice permutation held in ep[8..11] (values 8..11).
function permRank8(a) {
  let r = 0;
  for (let i = 0; i < 8; i++) { let c = 0; const v = a[i]; for (let j = i + 1; j < 8; j++) if (a[j] < v) c++; r += c * FACT[7 - i]; }
  return r;
}
function slicePermRank(ep) {
  let r = 0;
  for (let i = 0; i < 4; i++) { let c = 0; const v = ep[8 + i]; for (let j = i + 1; j < 4; j++) if (ep[8 + j] < v) c++; r += c * FACT[3 - i]; }
  return r;
}
function permUnrank(r, n, base) {
  const p = new Array(n), used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    let c = (r / FACT[n - 1 - i]) | 0; r %= FACT[n - 1 - i];
    let k = -1;
    for (let j = 0; j < n; j++) { if (used[j]) continue; k++; if (k === c) { p[i] = base + j; used[j] = true; break; } }
  }
  return p;
}

// -------------------------------------------------------------- move tables
function buildMoveTables() {
  const T = {};
  const id = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  const rep = { cp: id.cp.slice(), co: id.co.slice(), ep: id.ep.slice(), eo: id.eo.slice() };
  T.twist = new Int32Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    rep.co = id.co.slice(); setTwist(rep.co, t);
    for (let m = 0; m < 18; m++) { cubieMultiplyInto(rep, MOVES[m], __sc); const c = __sc; T.twist[t * 18 + m] = getTwist(c.co); }
  }
  T.flip = new Int32Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    rep.eo = id.eo.slice(); setFlip(rep.eo, f);
    for (let m = 0; m < 18; m++) { cubieMultiplyInto(rep, MOVES[m], __sc); const c = __sc; T.flip[f * 18 + m] = getFlip(c.eo); }
  }
  T.slice = new Int32Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    rep.ep = id.ep.slice(); setSlice(rep.ep, s);
    for (let m = 0; m < 18; m++) { cubieMultiplyInto(rep, MOVES[m], __sc); const c = __sc; T.slice[s * 18 + m] = getSlice(c.ep); }
  }
  T.cornerPerm = new Int32Array(40320 * 18);
  for (let c0 = 0; c0 < 40320; c0++) {
    rep.cp = permUnrank(c0, 8, 0);
    for (let m = 0; m < 18; m++) { cubieMultiplyInto(rep, MOVES[m], __sc); const c = __sc; T.cornerPerm[c0 * 18 + m] = permRank(c.cp); }
  }
  T.edgePerm = new Int32Array(40320 * 18); // UD edges only; used with phase-2 moves
  for (let e0 = 0; e0 < 40320; e0++) {
    rep.ep = permUnrank(e0, 8, 0).concat([8, 9, 10, 11]);
    for (let m = 0; m < 18; m++) { cubieMultiplyInto(rep, MOVES[m], __sc); const c = __sc; T.edgePerm[e0 * 18 + m] = permRank(c.ep.slice(0, 8)); }
  }
  T.slicePerm = new Int32Array(24 * 18); // slice edges only; used with phase-2 moves
  for (let s0 = 0; s0 < 24; s0++) {
    rep.ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(permUnrank(s0, 4, 8));
    for (let m = 0; m < 18; m++) { cubieMultiplyInto(rep, MOVES[m], __sc); const c = __sc; T.slicePerm[s0 * 18 + m] = permRank(c.ep.slice(8, 12).map((v) => v - 8)); }
  }
  return T;
}

// ------------------------------------------------------------ pruning tables
function bfsPrune(size, start, expand) {
  const dist = new Int16Array(size).fill(-1);
  const queue = new Int32Array(size);
  let qh = 0, qt = 0;
  dist[start] = 0; queue[qt++] = start;
  while (qh < qt) {
    const cur = queue[qh++];
    const d = dist[cur] + 1;
    expand(cur, (nxt) => { if (dist[nxt] < 0) { dist[nxt] = d; queue[qt++] = nxt; } });
  }
  return dist;
}
// Exact BFS distances over a product of two move-table coordinates, stored
// as Int8 (every distance in these five tables is below 25, far inside the
// Int8 range; the values are the same distances bfsPrune computes, only the
// storage and the loop shape differ). index = a * sizeB + b; a move m steps
// both coordinates through their own move tables.
function bfsPair(sizeA, sizeB, tabA, tabB, startA, startB, moves) {
  const size = sizeA * sizeB;
  const dist = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let qh = 0, qt = 0;
  const start = startA * sizeB + startB;
  dist[start] = 0; queue[qt++] = start;
  while (qh < qt) {
    const cur = queue[qh++];
    const d = dist[cur] + 1;
    const a = (cur / sizeB) | 0, b = cur - a * sizeB;
    const aRow = a * 18, bRow = b * 18;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      const nxt = tabA[aRow + m] * sizeB + tabB[bRow + m];
      if (dist[nxt] < 0) { dist[nxt] = d; queue[qt++] = nxt; }
    }
  }
  return dist;
}
let MT = null, pruneFS = null, pruneTS = null, pruneCS = null, pruneES = null, pruneTF = null, CPM = null, EPM = null;
function initTables() {
  MT = buildMoveTables();
  // Flat cubie-permutation move tables for the search's inner loops.
  CPM = new Int32Array(18 * 8); EPM = new Int32Array(18 * 12);
  for (let m = 0; m < 18; m++) {
    for (let to = 0; to < 8; to++) CPM[m * 8 + to] = MOVES[m].cp[to];
    for (let to = 0; to < 12; to++) EPM[m * 12 + to] = MOVES[m].ep[to];
  }
  // (twist, flip) orientation distances: a third admissible phase-1 bound.
  const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
  pruneTF = bfsPair(2187, 2048, MT.twist, MT.flip, 0, 0, ALL18);
  pruneFS = bfsPair(2048, 495, MT.flip, MT.slice, 0, SLICE_SOLVED, ALL18);
  pruneTS = bfsPair(2187, 495, MT.twist, MT.slice, 0, SLICE_SOLVED, ALL18);
  const P2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
  pruneCS = bfsPair(40320, 24, MT.cornerPerm, MT.slicePerm, 0, 0, P2);
  pruneES = bfsPair(40320, 24, MT.edgePerm, MT.slicePerm, 0, 0, P2);
}

// ------------------------------------------------------------------ search
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
class BudgetOut extends Error {}
let nodes = 0;
let nodeCap = 0;

// Phase-2 exact-depth DFS on (cornerPerm, edgePerm, slicePerm): solves in
// exactly q moves or fails; on success p2path[0..q-1] holds the moves.
const p2path = new Int32Array(32);
function dfs2(cperm, eperm, sperm, depth, q, lastFace) {
  if (++nodes > nodeCap) throw new BudgetOut();
  const h = Math.max(pruneCS[cperm * 24 + sperm], pruneES[eperm * 24 + sperm]);
  if (h > q - depth) return false;
  if (depth === q) return h === 0;
  for (const m of P2_MOVES) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === (lastFace + 3) % 6 && f < lastFace) continue;
    p2path[depth] = m;
    if (dfs2(MT.cornerPerm[cperm * 18 + m], MT.edgePerm[eperm * 18 + m], MT.slicePerm[sperm * 18 + m], depth + 1, q, f)) return true;
  }
  return false;
}

// Shortest phase-2 completion of length <= maxQ, or -1 (IDA* over exact depths).
function phase2UpTo(cperm, eperm, sperm, maxQ) {
  const h2 = Math.max(pruneCS[cperm * 24 + sperm], pruneES[eperm * 24 + sperm]);
  for (let q = h2; q <= maxQ; q++) if (dfs2(cperm, eperm, sperm, 0, q, -1)) return q;
  return -1;
}

// Phase-1 DFS to exact depth p. The corner permutation travels as a
// coordinate (one cornerPerm move-table step per surviving child); the edge
// permutation is maintained as a cubie array along the path, since the leaf
// needs both of its phase-2 ranks. ctx = { limit, found }: at each G1 leaf,
// look for a phase-2 completion whose total length is < ctx.limit; on
// success ctx.found holds the full move list and ctx.limit tightens to its
// length, and the enumeration CONTINUES under the tighter limit (a
// looser-limit enumeration is a superset of a tighter one, so a single pass
// over phase-1 depths stays complete). Children are pruned by their exact
// projection distances before any state is written for them.
const p1path = new Int32Array(32);
const epStack = [];
for (let i = 0; i < 34; i++) { epStack.push(new Array(12)); }
function dfs1(tw, fl, sl, cperm, depth, p, ctx, lastFace) {
  if (++nodes > nodeCap) throw new BudgetOut();
  const rem = p - depth;
  if (rem === 0) {
    const ep = epStack[depth];
    const eperm = permRank8(ep);
    const sperm = slicePermRank(ep);
    const maxQ = ctx.limit - 1 - p;
    if (maxQ < 0) return false;
    const d = phase2UpTo(cperm, eperm, sperm, maxQ);
    if (d < 0) return false;
    const sol = [];
    for (let i = 0; i < p; i++) sol.push(p1path[i]);
    for (let i = 0; i < d; i++) sol.push(p2path[i]);
    ctx.found = sol;
    ctx.limit = sol.length;
    return false;
  }
  const ep = epStack[depth];
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === (lastFace + 3) % 6 && f < lastFace) continue;
    const ntw = MT.twist[tw * 18 + m], nfl = MT.flip[fl * 18 + m], nsl = MT.slice[sl * 18 + m];
    if (pruneFS[nfl * 495 + nsl] > rem - 1 || pruneTS[ntw * 495 + nsl] > rem - 1 || pruneTF[ntw * 2048 + nfl] > rem - 1) continue;
    const eb = m * 12;
    const nep = epStack[depth + 1];
    for (let to = 0; to < 12; to++) nep[to] = ep[EPM[eb + to]];
    p1path[depth] = m;
    dfs1(ntw, nfl, nsl, MT.cornerPerm[cperm * 18 + m], depth + 1, p, ctx, f);
  }
  return false;
}

// Solve one axis view of a cube: one pass over phase-1 depths with a live
// tightening bound, seeded at seedLimit (25 for the first view tried, else
// the best length found so far — a view then only returns strictly shorter
// solutions). The first leaf that completes sets the bound; every later
// leaf must beat it, so the pass ends with the shortest two-phase solution
// on this axis — unless the node budget runs out first, in which case the
// best solution found so far is kept. Phase-1 depth is capped at 14:
// completions needing a longer phase 1 (with a <= 5-move phase 2) are
// vanishingly rare at these lengths. Returns null when no solution under
// the bound fit the budget (or the axis was skipped by the h1 guard).
function solveAxis(cubie, cap, seedLimit) {
  nodes = 0; nodeCap = cap;
  const tw = getTwist(cubie.co), fl = getFlip(cubie.eo), sl = getSlice(cubie.ep);
  for (let i = 0; i < 12; i++) epStack[0][i] = cubie.ep[i];
  const cperm0 = permRank8(cubie.cp);
  const h1 = Math.max(pruneFS[fl * 495 + sl], pruneTS[tw * 495 + sl], pruneTF[tw * 2048 + fl]);
  // Every solution total on this axis is >= h1 (a phase-1 length plus a
  // non-negative phase-2 length), so an axis whose bound already reaches
  // the seeded limit can never return a shorter solution: skip it and let
  // its base budget roll over to the remaining axes.
  if (h1 >= seedLimit) { lastAxisNodes = 0; return null; }
  const ctx = { limit: seedLimit, found: null };
  try {
    for (let p = h1; p <= 14; p++) {
      if (ctx.found !== null && p >= ctx.limit) break;
      dfs1(tw, fl, sl, cperm0, 0, p, ctx, -1);
    }
  } catch (e) { if (!(e instanceof BudgetOut)) throw e; }
  lastAxisNodes = nodes;
  return ctx.found === null ? null : mergeMoves(ctx.found);
}
let lastAxisNodes = 0;

// ------------------------------------------------------- whole-cube rotations
// A rotation is a facelet permutation: out[i] = s[perm[i]]. Derived from 3D
// coordinates of each facelet (position + normal) under the kit's net layout,
// then a rigid rotation of the whole cube. ROT1 pitches the cube (U axis -> F
// axis), ROT2 rolls it (U axis -> R axis); with the identity they give the three
// two-phase axis views. MOVE_MAP[r][m] is the move the rotated cube's solution
// uses for original move m — equivalently, solutions found in the rotated view
// are mapped back with the inverse rotation's move map (built the same way).
function faceletCoords() {
  // returns for each facelet index: [x,y,z, nx,ny,nz]
  const out = [];
  const N = { U: [0, 1, 0], D: [0, -1, 0], F: [0, 0, 1], B: [0, 0, -1], R: [1, 0, 0], L: [-1, 0, 0] };
  for (let fi = 0; fi < 6; fi++) {
    const face = FACES[fi], n = N[face];
    for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
      let x, y, z;
      if (face === 'U') { x = c - 1; z = r - 1; y = 1; }
      else if (face === 'D') { x = c - 1; z = 1 - r; y = -1; }
      else if (face === 'F') { x = c - 1; y = 1 - r; z = 1; }
      else if (face === 'B') { x = 1 - c; y = 1 - r; z = -1; }
      else if (face === 'R') { z = 1 - c; y = 1 - r; x = 1; }
      else { z = c - 1; y = 1 - r; x = -1; }
      out.push([x, y, z, n[0], n[1], n[2]]);
    }
  }
  return out;
}
function buildRotation(rotFn) {
  const coords = faceletCoords();
  const key = (v) => v.join(',');
  const byKey = new Map();
  coords.forEach((v, i) => byKey.set(key(v), i));
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) {
    const [x, y, z, nx, ny, nz] = coords[i];
    const rp = rotFn(x, y, z), rn = rotFn(nx, ny, nz);
    perm[i] = byKey.get(key([...rp, ...rn]));
  }
  // moveMap (forward): original move -> the move of the rotated cube. Face f's
  // centre lands at perm[centreIdx[f]]; the face of that position is R(f), and a
  // turn of f before the rotation is a turn of R(f) after it (same power, since
  // a rigid rotation preserves the clockwise sense seen from outside the face).
  const centreIdx = [4, 13, 22, 31, 40, 49]; // U R F D L B centres in the string
  const moveMap = new Array(18);
  let letterMap = '';
  for (let f = 0; f < 6; f++) {
    const gf = (perm[centreIdx[f]] / 9) | 0;
    letterMap += FACES[gf];
    for (let p = 0; p < 3; p++) moveMap[f * 3 + p] = gf * 3 + p;
  }
  return { perm, moveMap, letterMap };
}
function invertPerm(perm) { const inv = new Array(54); for (let i = 0; i < 54; i++) inv[perm[i]] = i; return inv; }
function invertMoveMap(mm) { const inv = new Array(18); for (let m = 0; m < 18; m++) inv[mm[m]] = m; return inv; }
const ROTATIONS = [
  { perm: Array.from({ length: 54 }, (_, i) => i), moveMap: Array.from({ length: 18 }, (_, i) => i), letterMap: 'URFDLB' },
  buildRotation((x, y, z) => [x, -z, y]),  // pitch: U->F, F->D, D->B, B->U
  buildRotation((x, y, z) => [y, -x, z]),  // roll:  U->R, R->D, D->L, L->U
];
// The rotated view of a facelet string: permute the stickers by the rotation,
// then rename the colours by letterMap (original face f's colour is called
// FACES[moveMap face of f] in the view) so the centres sit on their own faces
// again and the string names a legal cube in the kit's convention.
function rotatedView(facelets, rot) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[rot.perm[i]] = rot.letterMap[FACES.indexOf(facelets[i])];
  return out.join('');
}

// Merge adjacent turns of one face (powers add mod 4 quarter turns); the result
// solves the same cube and never scores worse. Applied to every found solution.
function mergeMoves(moves) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0, q = (m % 3) + 1; // quarter turns: 1, 2, 3
    const last = out[out.length - 1];
    if (last !== undefined && ((last / 3) | 0) === f) {
      const sum = ((last % 3) + 1 + q) % 4;
      out.pop();
      if (sum !== 0) out.push(f * 3 + sum - 1);
    } else out.push(m);
  }
  return out;
}

// -------------------------------------------------------------------- main
// Per-cube node budget shared by the three axis views: each axis has a base
// cap, and whatever an axis leaves unspent rolls over to the next one. Node
// counts are a pure function of the input, so this stays deterministic on any
// machine while the total work per cube is hard-bounded.
const BASE_CAPS = [4200000, 3150000, 3150000];
const CUBE_NODE_BUDGET = 10500000;
const NODE_CAP_FALLBACK = 10000000;
function solveCube(facelets) {
  const cubie = fromFacelets(facelets);
  if (cubie === null) return [];
  let best = null;
  let spent = 0, baseSpent = 0;
  for (let r = 0; r < 3; r++) {
    if (best !== null && best.length <= 14) break; // <= 14 scores 1,000 on any cube (par >= 14)
    const rot = ROTATIONS[r];
    const view = r === 0 ? facelets : rotatedView(facelets, rot);
    const vc = fromFacelets(view);
    if (vc === null) continue;
    const cap = Math.min(BASE_CAPS[r] + (baseSpent - spent), CUBE_NODE_BUDGET - spent);
    if (cap <= 0) break;
    const sol = solveAxis(vc, cap, best === null ? 25 : best.length);
    spent += lastAxisNodes; baseSpent += BASE_CAPS[r];
    if (sol !== null) {
      const back = r === 0 ? sol : mergeMoves(sol.map((m) => invertMoveMap(rot.moveMap)[m]));
      if (best === null || back.length < best.length) best = back;
    }
  }
  if (best === null) {
    const sol = solveAxis(cubie, NODE_CAP_FALLBACK, 25);
    if (sol !== null) best = sol;
  }
  return best ?? [];
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const moves = solveCube(facelets);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => MOVE_NAME[m]).join(' ') + '\n');
}
