// Rubik's Cube solver -- Kociemba two-phase (1992) -- make.fun entry.
//
// "Build the best Rubik's Cube solver, 29 November 2026"
// (rubiks-cube-solver-01-run-20261129, $175).
//
// One program answers a set of 10 scrambled 3x3x3 cubes. Input: the
// directory MAKEFUN_INPUT_DIR (default /input) holds one subdirectory
// per instance (i001..i010), each with cube.txt, a 54-letter facelet
// string in Kociemba order (faces U, R, F, D, L, B). Output: for each
// instance, MAKEFUN_OUTPUT_DIR/<id>/solution.txt holds the solving
// moves, space-separated, half-turn metric (U, U2, U' each count one).
// One run, at most 60 seconds for the whole set; two executions write
// the same bytes (the search is bounded by a node budget, never by
// wall-clock time, so it is fully deterministic).
//
// Method: Herbert Kociemba's two-phase algorithm. Phase 1 drives
// (twist, flip, slice) to (0,0,0) -- the G1 subgroup -- with all 18
// moves; phase 2 drives (corner perm, edge perm, slice perm) to solved
// with the 10 G1-preserving moves. Both phases are IDA* over pruning
// tables built by BFS. All tables are generated at run time from the
// cubie model (the repository stays far under the 1 MiB limit); the
// generation takes a few seconds and the solve of ten cubes the rest
// of the 60-second budget.
//
// The cubie move tables and the facelet layout are Kociemba's standard
// definitions, verified against the kit's generator/subject/cube.mjs
// (cubejs 1.3.2). One correction worth noting: the D face's front row
// (D1 D2 D3) borders F and its back row (D7 D8 D9) borders B, so the
// DF edge's D facelet is D2 (index 28) and the DB edge's is D8 (index
// 34). An earlier draft had those two swapped, which made facelet
// parsing misread real cubes; the practice set caught it.
//
// Standard library only (node:fs, node:path). No network access.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ moves
const FACES = 'URFDLB';
const MOVE_NAMES = [
  'U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'",
  'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'",
];
// Opposite face of each face index (U=0 R=1 F=2 D=3 L=4 B=5).
const OPP = [3, 4, 5, 0, 1, 2];

// Base (clockwise) move tables, Kociemba's standard definitions,
// identical to the kit's cube.mjs BASIC (cubejs 1.3.2).
// cpX[i] = the corner piece that moves INTO position i; coX[i] = the
// twist added to that corner. Same pattern for edges (epX / eoX).
const CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const CO = [
  [0, 0, 0, 0, 0, 0, 0, 0], // U
  [2, 0, 0, 1, 1, 0, 0, 2], // R
  [1, 2, 0, 0, 2, 1, 0, 0], // F
  [0, 0, 0, 0, 0, 0, 0, 0], // D
  [0, 1, 2, 0, 0, 2, 1, 0], // L
  [0, 0, 1, 2, 0, 0, 2, 1], // B
];
const EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], // U
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], // R
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], // F
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], // D
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], // L
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1], // B
];
// How many clockwise quarter-turns each move kind applies.
const KIND_TURNS = [1, 2, 3];

// A cubie state is { cp, co, ep, eo } (plain arrays).
function solvedState() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

function isSolved(s) {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}

/** One clockwise quarter-turn of `face` (0..5) on a cubie state. */
function applyBase(s, face) {
  const cpm = CP[face], com = CO[face], epm = EP[face], eom = EO[face];
  const ncp = new Array(8), nco = new Array(8);
  const nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) {
    ncp[i] = s.cp[cpm[i]];
    nco[i] = (s.co[cpm[i]] + com[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    nep[i] = s.ep[epm[i]];
    neo[i] = (s.eo[epm[i]] + eom[i]) % 2;
  }
  return { cp: ncp, co: nco, ep: nep, eo: neo };
}

/** One of the 18 moves (face*3 + kind, kind 0=cw, 1=double, 2=ccw). */
function applyMove(s, move) {
  const face = (move / 3) | 0;
  for (let k = 0; k < KIND_TURNS[move % 3]; k++) s = applyBase(s, face);
  return s;
}

function applyMoves(s, moves) {
  for (const m of moves) s = applyMove(s, m);
  return s;
}

// ------------------------------------------------------- facelet layout
// Facelet triples per corner/edge position, in Kociemba order
// (U1..U9 R1..R9 F1..F9 D1..D9 L1..L9 B1..B9, 0-based indices).
const CORNER_FACELETS = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELETS = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
// Colors of each corner piece in the order of its home triple, and of
// each edge piece in the order of its home pair.
const CORNER_COLORS = [
  ['U', 'R', 'F'], ['U', 'F', 'L'], ['U', 'L', 'B'], ['U', 'B', 'R'],
  ['D', 'F', 'R'], ['D', 'L', 'F'], ['D', 'B', 'L'], ['D', 'R', 'B'],
];
const EDGE_COLORS = [
  ['U', 'R'], ['U', 'F'], ['U', 'L'], ['U', 'B'],
  ['D', 'R'], ['D', 'F'], ['D', 'L'], ['D', 'B'],
  ['F', 'R'], ['F', 'L'], ['B', 'L'], ['B', 'R'],
];

/** A 54-char facelet string (Kociemba order) to a cubie state. */
function faceletsToCubie(facelets) {
  if (facelets.length !== 54) throw new Error('facelet string must have 54 characters');
  // The centre of each face shows the colour that "is" that face.
  const centers = {};
  for (const [idx, f] of [[4, 'U'], [13, 'R'], [22, 'F'], [31, 'D'], [40, 'L'], [49, 'B']]) {
    centers[facelets[idx]] = f;
  }
  if (Object.keys(centers).length !== 6) throw new Error('facelet centers must show six different colors');
  const colorFace = centers;
  const cp = new Array(8), co = new Array(8);
  for (let pos = 0; pos < 8; pos++) {
    const triple = CORNER_FACELETS[pos];
    const cols = [colorFace[facelets[triple[0]]], colorFace[facelets[triple[1]]], colorFace[facelets[triple[2]]]];
    let piece = -1;
    for (let cand = 0; cand < 8; cand++) {
      const cc = CORNER_COLORS[cand];
      if (cc[0] === cols[0] || cc[0] === cols[1] || cc[0] === cols[2]) {
        // Match by colour set.
        const set = new Set(cols);
        if (set.has(cc[0]) && set.has(cc[1]) && set.has(cc[2]) && set.size === 3) { piece = cand; break; }
      }
    }
    if (piece < 0) throw new Error(`no corner piece matches ${cols}`);
    cp[pos] = piece;
    // Orientation: where is the piece's U/D colour in the triple?
    const ud = CORNER_COLORS[piece][0];
    co[pos] = cols.indexOf(ud);
  }
  const ep = new Array(12), eo = new Array(12);
  for (let pos = 0; pos < 12; pos++) {
    const pair = EDGE_FACELETS[pos];
    const cols = [colorFace[facelets[pair[0]]], colorFace[facelets[pair[1]]]];
    let piece = -1;
    for (let cand = 0; cand < 12; cand++) {
      const ec = EDGE_COLORS[cand];
      if ((ec[0] === cols[0] && ec[1] === cols[1]) || (ec[0] === cols[1] && ec[1] === cols[0])) { piece = cand; break; }
    }
    if (piece < 0) throw new Error(`no edge piece matches ${cols}`);
    ep[pos] = piece;
    eo[pos] = cols[0] === EDGE_COLORS[piece][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

/** A cubie state to its 54-char facelet string (Kociemba order). */
function cubieToFacelets(s) {
  const out = new Array(54);
  for (let pos = 0; pos < 8; pos++) {
    const colors = CORNER_COLORS[s.cp[pos]];
    const o = s.co[pos];
    const placed = [colors[(0 - o + 3) % 3], colors[(1 - o + 3) % 3], colors[(2 - o + 3) % 3]];
    for (let k = 0; k < 3; k++) out[CORNER_FACELETS[pos][k]] = placed[k];
  }
  for (let pos = 0; pos < 12; pos++) {
    const colors = EDGE_COLORS[s.ep[pos]];
    const c = s.eo[pos] ? [colors[1], colors[0]] : colors;
    for (let k = 0; k < 2; k++) out[EDGE_FACELETS[pos][k]] = c[k];
  }
  for (const [idx, f] of [[4, 'U'], [13, 'R'], [22, 'F'], [31, 'D'], [40, 'L'], [49, 'B']]) out[idx] = f;
  return out.join('');
}

// ------------------------------------------------------------ coordinates
const N_TWIST = 2187; // 3^7
const N_FLIP = 2048; // 2^11
const N_SLICE = 495; // C(12,4)
const N_CPERM = 40320; // 8!
const N_EPERM = 40320; // 8!
const N_SPERM = 24; // 4!

// Phase-2 moves (the only moves that preserve the G1 subgroup):
// U, U2, U', D, D2, D', R2, L2, F2, B2 -- as 18-move indices.
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

const FACT = [1];
for (let i = 1; i <= 12; i++) FACT.push(FACT[i - 1] * i);

function comb(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}

/** Lehmer code of a permutation of 0..n-1 (0 for the identity). */
function permToIndex(perm) {
  const n = perm.length;
  const used = new Array(n).fill(false);
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let u = 0; u < perm[i]; u++) if (!used[u]) smaller++;
    idx = idx * (n - i) + smaller;
    used[perm[i]] = true;
  }
  return idx;
}

/** Inverse of permToIndex. */
function indexToPerm(idx, n) {
  const elems = [];
  for (let i = 0; i < n; i++) elems.push(i);
  const perm = [];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = Math.floor(idx / f);
    idx = idx % f;
    perm.push(elems.splice(q, 1)[0]);
  }
  return perm;
}

// --- encoders (coordinates of a cubie state; all 0 when solved) ---
function twistOf(s) {
  let tw = 0;
  for (let i = 0; i < 7; i++) tw += s.co[i] * Math.pow(3, i);
  return tw;
}
function flipOf(s) {
  let fl = 0;
  for (let i = 0; i < 11; i++) fl |= s.eo[i] << i;
  return fl;
}
function sliceOf(s) {
  const positions = [];
  for (let i = 0; i < 12; i++) if (s.ep[i] >= 8) positions.push(i);
  let rank = 0;
  for (let k = 0; k < positions.length; k++) rank += comb(positions[k], k + 1);
  return (N_SLICE - 1) - rank;
}
function cpermOf(s) { return permToIndex(s.cp); }
function epermOf(s) { return permToIndex(s.ep.slice(0, 8)); }
function spermOf(s) {
  const p = [];
  for (let i = 8; i < 12; i++) p.push(s.ep[i] - 8);
  return permToIndex(p);
}
function coordsPhase1(s) { return [twistOf(s), flipOf(s), sliceOf(s)]; }
function coordsPhase2(s) { return [cpermOf(s), epermOf(s), spermOf(s)]; }

// --- decoders (representative cubie states for a coordinate) ---
function twistToCo(tw) {
  const co = new Array(8).fill(0);
  let s = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = tw % 3;
    tw = Math.floor(tw / 3);
    s += co[i];
  }
  co[7] = ((-s) % 3 + 3) % 3;
  return co;
}
function flipToEo(fl) {
  const eo = new Array(12).fill(0);
  let s = 0;
  for (let i = 0; i < 11; i++) {
    eo[i] = fl & 1;
    fl >>= 1;
    s += eo[i];
  }
  eo[11] = s % 2;
  return eo;
}
function sliceToPositions(sl) {
  let rank = (N_SLICE - 1) - sl;
  const positions = [];
  for (const k of [4, 3, 2, 1]) {
    let p = k - 1;
    while (comb(p + 1, k) <= rank) p++;
    positions.push(p);
    rank -= comb(p, k);
  }
  return positions.sort((a, b) => a - b);
}
function stateWith(o) {
  return {
    cp: o.cp || [0, 1, 2, 3, 4, 5, 6, 7],
    co: o.co || [0, 0, 0, 0, 0, 0, 0, 0],
    ep: o.ep || [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: o.eo || [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function twistState(tw) { return stateWith({ co: twistToCo(tw) }); }
function flipState(fl) { return stateWith({ eo: flipToEo(fl) }); }
function sliceState(sl) {
  const positions = sliceToPositions(sl);
  const ep = new Array(12);
  const slicePieces = [8, 9, 10, 11];
  const otherPieces = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 12; i++) {
    ep[i] = positions.includes(i) ? slicePieces.shift() : otherPieces.shift();
  }
  return stateWith({ ep });
}
function cpermState(n) { return stateWith({ cp: indexToPerm(n, 8) }); }
function epermState(n) { return stateWith({ ep: indexToPerm(n, 8).concat([8, 9, 10, 11]) }); }
function spermState(n) {
  const order = indexToPerm(n, 4);
  return stateWith({ ep: [0, 1, 2, 3, 4, 5, 6, 7].concat(order.map((v) => 8 + v)) });
}

// --------------------------------------------------------- move-table build
/** table[v][m] = coord of (representative(v) with move m applied). */
function buildMoveTable(n, stateFn, coordFn, moves) {
  const table = new Uint16Array(n * moves.length);
  for (let v = 0; v < n; v++) {
    const st = stateFn(v);
    for (let k = 0; k < moves.length; k++) {
      table[v * moves.length + k] = coordFn(applyMove(st, moves[k]));
    }
  }
  return table;
}

const ALL18 = [];
for (let i = 0; i < 18; i++) ALL18.push(i);

// ------------------------------------------------------------------- BFS
/** BFS distances on the product space (a, b), index a*nB + b. */
function bfsPrun(nA, nB, moveA, moveB, nMoves) {
  const total = nA * nB;
  const dist = new Uint8Array(total).fill(0xff);
  dist[0] = 0;
  let frontier = [0];
  let depth = 0;
  while (frontier.length > 0) {
    const nxt = [];
    const d1 = depth + 1;
    for (const idx of frontier) {
      const a = (idx / nB) | 0;
      const b = idx % nB;
      const baseA = a * nMoves, baseB = b * nMoves;
      for (let m = 0; m < nMoves; m++) {
        const nidx = moveA[baseA + m] * nB + moveB[baseB + m];
        if (dist[nidx] === 0xff) {
          dist[nidx] = d1;
          nxt.push(nidx);
        }
      }
    }
    frontier = nxt;
    depth = d1;
  }
  return dist;
}

/** Build every move + pruning table (a few seconds). */
function buildTables() {
  const t0 = Date.now();
  const twistMove = buildMoveTable(N_TWIST, twistState, twistOf, ALL18);
  const flipMove = buildMoveTable(N_FLIP, flipState, flipOf, ALL18);
  const sliceMove = buildMoveTable(N_SLICE, sliceState, sliceOf, ALL18);
  const cornersMove = buildMoveTable(N_CPERM, cpermState, cpermOf, PHASE2_MOVES);
  const edgesMove = buildMoveTable(N_EPERM, epermState, epermOf, PHASE2_MOVES);
  const middleMove = buildMoveTable(N_SPERM, spermState, spermOf, PHASE2_MOVES);
  const sliceFlipPrun = bfsPrun(N_SLICE, N_FLIP, sliceMove, flipMove, 18);
  const sliceTwistPrun = bfsPrun(N_SLICE, N_TWIST, sliceMove, twistMove, 18);
  const sliceCornerPrun = bfsPrun(N_SPERM, N_CPERM, middleMove, cornersMove, PHASE2_MOVES.length);
  const sliceEdgePrun = bfsPrun(N_SPERM, N_EPERM, middleMove, edgesMove, PHASE2_MOVES.length);
  return {
    twistMove, flipMove, sliceMove, cornersMove, edgesMove, middleMove,
    sliceFlipPrun, sliceTwistPrun, sliceCornerPrun, sliceEdgePrun,
    buildMs: Date.now() - t0,
  };
}

// ------------------------------------------------------- two-phase solver
// A phase-1 solution never needs more than 12 moves, a phase-2
// solution never more than 18 (diameters of the two sub-problems).
const MAX_PHASE1 = 12;
const MAX_PHASE2 = 18;

// Search budget per cube (nodes). The search is bounded by this
// count, never by wall-clock time, so two runs are byte-identical.
// Tuned on the practice set: 2M nodes and 100 G1 states per depth,
// over all 24 orientations, score 645,325 (house baseline 564,967)
// in ~20 seconds on one CPU -- well inside the 60-second wall budget
// with margin for a slower grader CPU.
const NODE_BUDGET = 2000000;
// Phase-1 states tried per depth (in DFS order) when hunting the
// best total solution.
const MAX_G1_PER_DEPTH = 100;
// Longest solution accepted (half-turn metric).
const MAX_LENGTH = 30;

class NodeBudgetExceeded extends Error {}

class TwoPhaseSolver {
  constructor(t) {
    this.t = t;
    this.nodes = 0;
    this.nodeBudget = 0;
  }

  h1(tw, fl, sl) {
    const a = this.t.sliceFlipPrun[sl * N_FLIP + fl];
    const b = this.t.sliceTwistPrun[sl * N_TWIST + tw];
    return a >= b ? a : b;
  }

  h2(cp, ep, sp) {
    const a = this.t.sliceCornerPrun[sp * N_CPERM + cp];
    const b = this.t.sliceEdgePrun[sp * N_EPERM + ep];
    return a >= b ? a : b;
  }

  _tick() {
    this.nodes++;
    if (this.nodes > this.nodeBudget) throw new NodeBudgetExceeded();
  }

  /** Phase-1 IDA*: reach (0,0,0) in exactly depthLeft moves. */
  _dfs1(tw, fl, sl, depthLeft, lastFace, path) {
    if (depthLeft === 0) return tw === 0 && fl === 0 && sl === 0;
    if (this.h1(tw, fl, sl) > depthLeft) return false;
    const twT = this.t.twistMove, flT = this.t.flipMove, slT = this.t.sliceMove;
    for (let k = 0; k < 18; k++) {
      const face = (k / 3) | 0;
      if (face === lastFace) continue;
      if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
      this._tick();
      path.push(k);
      if (this._dfs1(twT[tw * 18 + k], flT[fl * 18 + k], slT[sl * 18 + k], depthLeft - 1, face, path)) return true;
      path.pop();
    }
    return false;
  }

  /** Enumerate phase-1 paths of exactly depthLeft moves that reach
   *  (0,0,0); calls onGoal(path) for each, stops when it returns true. */
  _enum1(tw, fl, sl, depthLeft, lastFace, path, onGoal) {
    if (depthLeft === 0) {
      if (tw === 0 && fl === 0 && sl === 0) return onGoal(path);
      return false;
    }
    if (this.h1(tw, fl, sl) > depthLeft) return false;
    const twT = this.t.twistMove, flT = this.t.flipMove, slT = this.t.sliceMove;
    for (let k = 0; k < 18; k++) {
      const face = (k / 3) | 0;
      if (face === lastFace) continue;
      if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
      this._tick();
      path.push(k);
      if (this._enum1(twT[tw * 18 + k], flT[fl * 18 + k], slT[sl * 18 + k], depthLeft - 1, face, path, onGoal)) return true;
      path.pop();
    }
    return false;
  }

  /** Phase-2 IDA*: reach (0,0,0) in exactly depthLeft moves with the
   *  10 G1-preserving moves. */
  _dfs2(cp, ep, sp, depthLeft, lastFace, path) {
    if (depthLeft === 0) return cp === 0 && ep === 0 && sp === 0;
    if (this.h2(cp, ep, sp) > depthLeft) return false;
    const cpT = this.t.cornersMove, epT = this.t.edgesMove, spT = this.t.middleMove;
    const nP2 = PHASE2_MOVES.length;
    for (let k = 0; k < nP2; k++) {
      const m = PHASE2_MOVES[k];
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
      this._tick();
      path.push(m);
      if (this._dfs2(cpT[cp * nP2 + k], epT[ep * nP2 + k], spT[sp * nP2 + k], depthLeft - 1, face, path)) return true;
      path.pop();
    }
    return false;
  }

  /** Shortest phase-2 path (first found), up to maxDepth. */
  _phase2First(cp, ep, sp, maxDepth) {
    maxDepth = Math.min(maxDepth, MAX_PHASE2);
    for (let d = this.h2(cp, ep, sp); d <= maxDepth; d++) {
      const path = [];
      if (this._dfs2(cp, ep, sp, d, -1, path)) return path;
    }
    return null;
  }

  /** Solve a cubie state. Returns a list of move indices, or null
   *  if no solution was found within the budget. */
  solve(state, maxLength = MAX_LENGTH, nodeBudget = NODE_BUDGET, maxG1PerDepth = MAX_G1_PER_DEPTH) {
    this.nodes = 0;
    this.nodeBudget = nodeBudget;
    let best = null;
    try {
      const [tw, fl, sl] = coordsPhase1(state);
      if (tw === 0 && fl === 0 && sl === 0) {
        const [cp, ep, sp] = coordsPhase2(state);
        best = this._phase2First(cp, ep, sp, maxLength);
      } else {
        // Shortest phase-1 depth.
        const d1Min = this.h1(tw, fl, sl);
        let found = null;
        for (let d = d1Min; d <= MAX_PHASE1; d++) {
          const path1 = [];
          if (this._dfs1(tw, fl, sl, d, -1, path1)) { found = d; break; }
        }
        if (found === null) throw new NodeBudgetExceeded();
        // Enumerate phase-1 solutions at depths found and above,
        // running a shortest phase-2 search for each G1 state,
        // keeping the best total.
        let d1 = found;
        while (d1 <= MAX_PHASE1) {
          if (best !== null && d1 >= best.length) break;
          const cap = best !== null ? (best.length - d1 - 1) : (maxLength - d1);
          if (cap < 0) break;
          let tried = 0;
          const onGoal = (path) => {
            if (tried >= maxG1PerDepth) return true;
            tried++;
            const mid = applyMoves(state, path);
            const [cp, ep, sp] = coordsPhase2(mid);
            const sol2 = this._phase2First(cp, ep, sp, cap);
            if (sol2 !== null) {
              const cand = path.concat(sol2);
              if (best === null || cand.length < best.length) best = cand;
            }
            return false;
          };
          this._enum1(tw, fl, sl, d1, -1, [], onGoal);
          d1++;
        }
      }
    } catch (e) {
      if (!(e instanceof NodeBudgetExceeded)) throw e;
      // Budget spent: keep the best solution found so far (maybe none).
    }
    return best;
  }
}

// ------------------------------------------------- whole-cube rotations
// Symmetry: solving the cube in a rotated orientation and conjugating
// the moves back often finds a shorter two-phase solution, because the
// G1 subgroup (and hence the phase-1/phase-2 split) depends on which
// faces are U/D. The 24 rotations of the cube are generated as
// facelet permutations from 3D geometry (the same derivation as the
// Python model's _layer_permutation). For a rotation R, if moves M
// solve the rotated cube R(S), then the conjugated moves
// [R^-1 m R for m in M] solve S; each conjugate is again a single
// face turn, so the length is unchanged. We try all 24 orientations
// (and keep the shortest verified solution).
const CORNER_POS = [
  [1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1],
  [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1],
];
const EDGE_POS = [
  [1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1],
  [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1],
  [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1],
];
const FACE_NORMAL = {
  U: [0, 1, 0], D: [0, -1, 0], F: [0, 0, 1],
  B: [0, 0, -1], R: [1, 0, 0], L: [-1, 0, 0],
};
function faceOfFacelet(idx) {
  if (idx < 9) return 'U';
  if (idx < 18) return 'R';
  if (idx < 27) return 'F';
  if (idx < 36) return 'D';
  if (idx < 45) return 'L';
  return 'B';
}
/** STICKERS[i] = [position, normal] of facelet i (Kociemba order). */
function buildStickers() {
  const stickers = new Array(54);
  for (let pos = 0; pos < 8; pos++) {
    for (const f of CORNER_FACELETS[pos]) {
      stickers[f] = [CORNER_POS[pos], FACE_NORMAL[faceOfFacelet(f)]];
    }
  }
  for (let pos = 0; pos < 12; pos++) {
    for (const f of EDGE_FACELETS[pos]) {
      stickers[f] = [EDGE_POS[pos], FACE_NORMAL[faceOfFacelet(f)]];
    }
  }
  for (const [idx, face] of [[4, 'U'], [13, 'R'], [22, 'F'], [31, 'D'], [40, 'L'], [49, 'B']]) {
    stickers[idx] = [FACE_NORMAL[face], FACE_NORMAL[face]];
  }
  return stickers;
}
/** Rotate a vector by -90 degrees about `axis` (clockwise seen from
 *  the tip of the axis). */
function rot90cw(vec, axis) {
  const [x, y, z] = vec;
  if (axis[1] === 1) return [-z, y, x];
  if (axis[1] === -1) return [z, y, -x];
  if (axis[0] === 1) return [x, z, -y];
  if (axis[0] === -1) return [x, -z, y];
  if (axis[2] === 1) return [y, -x, z];
  return [-y, x, z];
}
/** Permutation for rotating stickers by -90 degrees about `axis`,
 *  `turns` times, restricted to stickers whose position along
 *  `layerAxis` is in `layerValues`. new_state[j] = old_state[perm[j]]. */
function layerPermutation(stickers, axis, layerAxis, layerValues, turns = 1) {
  const key = (p, n) => p.join(',') + '|' + n.join(',');
  const slotOf = new Map();
  stickers.forEach((s, i) => slotOf.set(key(s[0], s[1]), i));
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) perm[i] = i;
  for (let i = 0; i < 54; i++) {
    const [pos, nrm] = stickers[i];
    if (!layerValues.includes(pos[layerAxis])) continue;
    let np = pos, nn = nrm;
    for (let t = 0; t < turns; t++) {
      np = rot90cw(np, axis);
      nn = rot90cw(nn, axis);
    }
    perm[slotOf.get(key(np, nn))] = i;
  }
  return perm;
}
/** Compose permutations: apply P first, then Q. R[j] = P[Q[j]]. */
function composePerm(P, Q) {
  const R = new Array(54);
  for (let j = 0; j < 54; j++) R[j] = P[Q[j]];
  return R;
}
function invertPerm(P) {
  const inv = new Array(54);
  for (let j = 0; j < 54; j++) inv[P[j]] = j;
  return inv;
}
/** Apply a facelet permutation to a facelet string. */
function applyPerm(state, perm) {
  let out = '';
  for (let i = 0; i < 54; i++) out += state[perm[i]];
  return out;
}
function permEqual(a, b) {
  for (let i = 0; i < 54; i++) if (a[i] !== b[i]) return false;
  return true;
}
/** The 18 moves as facelet permutations (move-index order). */
function buildMoveFaceletPerms(stickers) {
  const perms = [];
  for (const face of FACES) {
    const normal = FACE_NORMAL[face];
    const axisIndex = { U: 1, D: 1, F: 2, B: 2, R: 0, L: 0 }[face];
    const layerValue = 'URF'.includes(face) ? 1 : -1;
    const p1 = layerPermutation(stickers, normal, axisIndex, [layerValue], 1);
    const p2 = composePerm(p1, p1);
    const p3 = composePerm(p2, p1);
    perms.push(p1, p2, p3);
  }
  return perms;
}
/** The 24 whole-cube rotations as facelet permutations (identity
 *  first), generated by composing the x, y and z quarter-turns. */
function buildRotations(stickers) {
  const identity = new Array(54);
  for (let i = 0; i < 54; i++) identity[i] = i;
  const basics = [
    layerPermutation(stickers, [1, 0, 0], 0, [-1, 0, 1], 1),
    layerPermutation(stickers, [0, 1, 0], 0, [-1, 0, 1], 1),
    layerPermutation(stickers, [0, 0, 1], 0, [-1, 0, 1], 1),
  ];
  const rots = [identity];
  const seen = new Set([identity.join(',')]);
  for (let i = 0; i < rots.length; i++) {
    for (const b of basics) {
      const r = composePerm(rots[i], b);
      const k = r.join(',');
      if (!seen.has(k)) {
        seen.add(k);
        rots.push(r);
      }
    }
  }
  return rots;
}
/** For a rotation R, the map taking each move m to the face turn
 *  equal to R^-1 m R (same length, same kind). */
function conjMapFor(R, movePerms) {
  const rInv = invertPerm(R);
  const map = new Array(18);
  for (let m = 0; m < 18; m++) {
    // U[j] = R[m[R_inv[j]]] : apply R, then m, then R^-1.
    const U = new Array(54);
    for (let j = 0; j < 54; j++) U[j] = R[movePerms[m][rInv[j]]];
    let found = -1;
    for (let k = 0; k < 18; k++) {
      if (permEqual(U, movePerms[k])) { found = k; break; }
    }
    if (found < 0) throw new Error('conjugate of a move is no face turn');
    map[m] = found;
  }
  return map;
}

// Try all 24 orientations (see the symmetry section above).
const USE_SYMMETRY = true;

/** Solve a cube trying every orientation; return the shortest
 *  verified solution (moves for the original cube), or null. */
function solveWithSymmetry(state, facelets, solver, rotations, movePerms,
                           nodeBudget = NODE_BUDGET, maxG1 = MAX_G1_PER_DEPTH) {
  let best = null;
  for (const R of rotations) {
    const conj = conjMapFor(R, movePerms);
    const rotated = faceletsToCubie(applyPerm(facelets, R));
    const moves = solver.solve(rotated, MAX_LENGTH, nodeBudget, maxG1);
    if (moves === null) continue;
    const mapped = moves.map((m) => conj[m]);
    if (!isSolved(applyMoves(state, mapped))) continue;
    if (best === null || mapped.length < best.length) best = mapped;
  }
  return best;
}

// ------------------------------------------------------------------- main
function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const tables = buildTables();
  const solver = new TwoPhaseSolver(tables);
  let rotations = null, movePerms = null;
  if (USE_SYMMETRY) {
    const stickers = buildStickers();
    movePerms = buildMoveFaceletPerms(stickers);
    rotations = buildRotations(stickers);
    if (rotations.length !== 24) throw new Error(`expected 24 rotations, got ${rotations.length}`);
  }
  for (const id of readdirSync(I).sort()) {
    const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const state = faceletsToCubie(facelets);
    let moves = USE_SYMMETRY
      ? solveWithSymmetry(state, facelets, solver, rotations, movePerms)
      : solver.solve(state);
    if (moves === null) {
      // One retry with a doubled budget before giving up.
      moves = USE_SYMMETRY
        ? solveWithSymmetry(state, facelets, solver, rotations, movePerms, NODE_BUDGET * 2, MAX_G1_PER_DEPTH)
        : solver.solve(state, MAX_LENGTH, NODE_BUDGET * 2, MAX_G1_PER_DEPTH);
    }
    if (moves === null) throw new Error(`${id}/cube.txt: no solution found within budget`);
    if (!isSolved(applyMoves(state, moves))) throw new Error(`${id}/cube.txt: solution does not solve the cube`);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
  }
}

main();
