#!/usr/bin/env python3
"""
Executable Reference Verifier for Bet #1 Theory v3 (bet1_theory_v3.md).

Literally implements and stress-tests EVERY algorithmic component of bet1_theory_v3.md:
  1. §2.2 Tightness counterexamples (gamma < 1 with max(gamma, 1/2) < s < 1,
     gamma < 3/2 with c=1, and single-pointer 2*eps < h <= 4*eps).
  2. §2.4 Flat Synchronized Traversal (L(., k) indexing: find largest event k <= i,
     prune to Q_k, expand L(., k) into k-1) — tested on Astra's exact counterexample
     (P={0,1}, rank 0<1, q=1, gamma=1) + 2,500 random metric queries against unskipped
     beam descent AND exact (1+eps)-ANN brute force.
  3. §4 Complete 3-Phase Nested-Net Update Schedule (insertion & deletion):
       - Phase 1: Read-only synchronized N_i descent (insert) / min I^old(x) (delete)
       - Phase 2: Read-only old views + ephemeral staging overlay (Delta H, Delta top),
         ZERO ID-sorting of S_{i-1} (uses exact F_{<i}-measurable first-touch order from
         level i-1, deletions first then insertions), deduplicated pi_i min-heap,
         non-circular old-ancestor maintenance (a_hat_i, a_hat_{i+1}), bucketing,
         primary singleton stopping criterion Y_i^new = ({r_old^*} \ S_i^-) U S_i^+
         for i >= max(i_lo, top_ne^old(r_old^*) + 1), and explicit +inf top sentinel
         finalization for r_new^*!
       - Phase 3: Commit & scratch clearing.
     Tested on:
       - Astra's exact root-change counterexample (old={0,1,4}, delete 0, rank 0<1<4)
       - Root replacement on insertion (old root demoted from +inf to finite top)
       - Extreme scale-gap / aspect-ratio stress tests (Delta > 10^8)
       - |P| = 0 <-> 1 <-> 2 boundary transitions
       - 1,500+ random metric insertion/deletion sequences asserting 100% EXACT equality
         of the entire canonical representation (H_i, top, top_ne, mask, root) against
         complete from-scratch greedy reconstruction after EVERY operation!
  4. §4 Nested Synchronized Traversal (H_k -> L(., k+1) indexing) verified against
     unskipped nested beam descent on 1,000+ queries.
  5. §5 Theorem 6 Deterministic LOCAL MIS (exact elementary Cole-Vishkin + forest
     merging (g+1)-coloring + greedy MIS) + old-view-bridge / 2T-hop new-view cone
     collection verified against complete from-scratch recomputation on 200+ updates!
"""
from __future__ import annotations

import hashlib
import heapq
import math
import random
import struct
import time
from collections import deque
from dataclasses import dataclass, field
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

INF_POS = 10**18
INF_NEG = -10**18


# =============================================================================
# Metric helpers & independent per-level ranks
# =============================================================================
def euclidean_dist(coords: Dict[int, Tuple[float, ...]], u: int, v: int) -> float:
    if u == v:
        return 0.0
    cu, cv = coords[u], coords[v]
    return math.sqrt(sum((a - b) ** 2 for a, b in zip(cu, cv)))


def point_dist(coords: Dict[int, Tuple[float, ...]], q: Tuple[float, ...], v: int) -> float:
    cv = coords[v]
    return math.sqrt(sum((a - b) ** 2 for a, b in zip(q, cv)))


def make_level_rank_fn(seed: int) -> Callable[[int, int], Tuple[int, int]]:
    """Deterministic independent per-level rank pi_i(x) = (H(seed, i, x), x)."""
    cache: Dict[Tuple[int, int], Tuple[int, int]] = {}

    def rank_fn(level: int, uid: int) -> Tuple[int, int]:
        key = (level, uid)
        val = cache.get(key)
        if val is None:
            h = hashlib.blake2b(
                struct.pack("<qqq", seed, level, uid), digest_size=8
            ).digest()
            val = (struct.unpack("<Q", h)[0], uid)
            cache[key] = val
        return val

    return rank_fn


def make_global_rank_fn(seed: int) -> Callable[[int], Tuple[int, int]]:
    """Deterministic global rank pi(x) = (H(seed, x), x) for flat nets."""
    cache: Dict[int, Tuple[int, int]] = {}

    def rank_fn(uid: int) -> Tuple[int, int]:
        val = cache.get(uid)
        if val is None:
            h = hashlib.blake2b(struct.pack("<qq", seed, uid), digest_size=8).digest()
            val = (struct.unpack("<Q", h)[0], uid)
            cache[uid] = val
        return val

    return rank_fn


def scale_val(level: int) -> float:
    return math.ldexp(1.0, level)


def greedy_mis_from_scratch(
    vertices: Iterable[int],
    dist_fn: Callable[[int, int], float],
    radius: float,
    rank_key: Callable[[int], Tuple[int, int]],
) -> Set[int]:
    """Exact GreedyMIS on G_i[V] with strict edge inequality 0 < d(u, v) < radius."""
    ordered = sorted(vertices, key=rank_key)
    mis: List[int] = []
    for u in ordered:
        blocked = False
        for w in mis:
            if dist_fn(u, w) < radius:
                blocked = True
                break
        if not blocked:
            mis.append(u)
    return set(mis)


# =============================================================================
# PART 1: §2.2 TIGHTNESS EXAMPLES & §2.4 FLAT SYNCHRONIZED TRAVERSAL
# =============================================================================
def verify_sec22_tightness_examples() -> Dict[str, bool]:
    """Verify all three §2.2 tightness examples including the P2-2 and P2-3 fixes."""
    # 1. gamma < 1 with max(gamma, 1/2) < s < 1 (P2-2 fix!)
    for gamma in [0.1, 0.4, 0.5, 0.75, 0.99]:
        lo = max(gamma, 0.5)
        s = 0.5 * (lo + 1.0)
        coords = {0: (0.0,), 1: (s,)}
        d = lambda u, v: euclidean_dist(coords, u, v)
        rk = lambda u: (u, u)
        Y_neg1 = greedy_mis_from_scratch([0, 1], d, scale_val(-1), rk)
        Y_0 = greedy_mis_from_scratch([0, 1], d, scale_val(0), rk)
        assert Y_neg1 == {0, 1}, f"Expected Y_-1={{0,1}}, got {Y_neg1}"
        assert Y_0 == {0}, f"Expected Y_0={{0}}, got {Y_0}"
        for i in range(-10, 10):
            Yi = greedy_mis_from_scratch([0, 1], d, scale_val(i), rk)
            Yim1 = greedy_mis_from_scratch([0, 1], d, scale_val(i - 1), rk)
            if 0 in Yi:
                L0i = {z for z in Yim1 if d(0, z) < gamma * scale_val(i)}
                assert 1 not in L0i, f"s unexpectedly in L(0, {i}) for gamma={gamma}"

    # 2. gamma < 3/2 fails for beam slack c = 1 (4 corpus points + query)
    for gamma in [1.0, 1.25, 1.45, 1.499]:
        eta = 0.5 * min(0.05, (1.5 - gamma) / 2.0)
        # y=0, p*=1-eta, z=1.5-2*eta, w=2.4; ranks y < w < z < p*
        coords = {0: (0.0,), 1: (2.4,), 2: (1.5 - 2 * eta,), 3: (1.0 - eta,)}
        d = lambda u, v: euclidean_dist(coords, u, v)
        rk = lambda u: (u, u)
        q = (0.6,)
        Y2 = greedy_mis_from_scratch([0, 1, 2, 3], d, scale_val(2), rk)
        Y1 = greedy_mis_from_scratch([0, 1, 2, 3], d, scale_val(1), rk)
        Y0 = greedy_mis_from_scratch([0, 1, 2, 3], d, scale_val(0), rk)
        Ym1 = greedy_mis_from_scratch([0, 1, 2, 3], d, scale_val(-1), rk)
        assert Y2 == {0} and Y1 == {0, 1} and Y0 == {0, 1} and Ym1 == {0, 1, 2}
        # Beam at level 0 with c=1:
        b0 = min(point_dist(coords, q, u) for u in Y0)
        Q0 = {u for u in Y0 if point_dist(coords, q, u) <= b0 + 1.0 * scale_val(0)}
        assert Q0 == {0}
        # Expand L(0, 0) into level -1:
        L00 = {z for z in Ym1 if d(0, z) < gamma * scale_val(0)}
        assert L00 == {0}
        # Ratio > 1.5
        delta = point_dist(coords, q, 3)
        assert point_dist(coords, q, 0) / delta > 1.5

    # 3. Single-pointer boundary: 2*eps < h <= 4*eps (P2-3 fix!)
    for eps in [0.1, 0.0625, 0.05, 0.03125, 0.01]:
        # Unique dyadic h = 2^i with 2*eps < h <= 4*eps
        i = math.floor(math.log2(2.0 * eps)) + 1
        h = scale_val(i)
        assert 2.0 * eps < h <= 4.0 * eps < 0.5
        # z=1+0.75h (id 0), p=1 (id 1), y=-1-0.5h (id 2), q=0
        coords = {0: (1.0 + 0.75 * h,), 1: (1.0,), 2: (-1.0 - 0.5 * h,)}
        d = lambda u, v: euclidean_dist(coords, u, v)
        rk = lambda u: (u, u)
        Yi = greedy_mis_from_scratch([0, 1, 2], d, h, rk)
        Yim1 = greedy_mis_from_scratch([0, 1, 2], d, 0.5 * h, rk)
        assert Yi == {0, 2} and Yim1 == {0, 1, 2}
        q = (0.0,)
        # Nearest in Yi is y (id 2):
        dq_y = point_dist(coords, q, 2)
        dq_z = point_dist(coords, q, 0)
        assert dq_y < dq_z
        # Strictly > (1 + eps) * delta (delta = 1.0):
        assert dq_y > (1.0 + eps) * 1.0
        # Unless gamma > 2/h + 0.5, L(y, i) = {y}
        gamma_test = 2.0 / h + 0.49
        Lyi = {w for w in Yim1 if d(2, w) < gamma_test * h}
        assert Lyi == {2}

    return {"gamma_lt_1": True, "gamma_lt_1_5_c1": True, "single_pointer_strict": True}


class FlatNavigatingNet:
    """Reference implementation of §2.4 flat nets with compressed L(y, k) storage."""

    def __init__(
        self,
        coords: Dict[int, Tuple[float, ...]],
        rank_fn: Callable[[int], Tuple[int, int]],
        gamma: float = 1.0,
        c: float = 2.0,
    ):
        self.coords = dict(coords)
        self.P = sorted(coords.keys())
        self.rank_fn = rank_fn
        self.gamma = gamma
        self.c = c
        self.dist = lambda u, v: euclidean_dist(self.coords, u, v)

        if len(self.P) <= 1:
            self.root = self.P[0] if self.P else None
            self.i_min = 0
            self.i_max = 0
            self.Y: Dict[int, Set[int]] = {}
            self.L_nontriv: Dict[Tuple[int, int], Set[int]] = {}
            self.I_flat: Dict[int, List[int]] = {u: [] for u in self.P}
            return

        # Compute d_min, d_max
        dmin = float("inf")
        dmax = 0.0
        for idx_a, u in enumerate(self.P):
            for v in self.P[idx_a + 1 :]:
                dd = self.dist(u, v)
                if dd < dmin:
                    dmin = dd
                if dd > dmax:
                    dmax = dd

        # Level range covering all nontrivial transitions
        self.i_min = math.floor(math.log2(dmin / max(gamma, 1.0))) - 2
        self.i_max = math.ceil(math.log2(dmax)) + 2

        self.Y = {}
        for i in range(self.i_min, self.i_max + 1):
            self.Y[i] = greedy_mis_from_scratch(self.P, self.dist, scale_val(i), self.rank_fn)

        assert len(self.Y[self.i_max]) == 1
        self.root = next(iter(self.Y[self.i_max]))

        # Build compressed nontrivial L(y, k) != {y} and event sets I_flat(y)
        self.L_nontriv = {}
        self.I_flat = {u: [] for u in self.P}
        for k in range(self.i_min + 1, self.i_max + 1):
            rad = gamma * scale_val(k)
            Ykm1 = self.Y[k - 1]
            for y in self.Y[k]:
                Ly = {z for z in Ykm1 if self.dist(y, z) < rad}
                if Ly != {y}:
                    self.L_nontriv[(y, k)] = Ly
                    self.I_flat[y].append(k)
        for u in self.I_flat:
            self.I_flat[u].sort()

    def _prev_ne_le(self, y: int, i: int) -> int:
        ev = self.I_flat[y]
        # Largest k in I_flat(y) with k <= i
        ans = INF_NEG
        for k in ev:
            if k <= i:
                ans = k
            else:
                break
        return ans

    def query_unskipped(self, q: Tuple[float, ...], eps: float) -> Tuple[int, float]:
        if not self.P:
            raise ValueError("Empty set")
        if len(self.P) == 1:
            u = self.P[0]
            return u, point_dist(self.coords, q, u)

        Q: Set[int] = {self.root}
        b = point_dist(self.coords, q, self.root)
        i = self.i_max
        while i > self.i_min:
            if b >= self.c * scale_val(i) * (1.0 + 1.0 / eps):
                best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
                return best, point_dist(self.coords, q, best)
            C: Set[int] = set()
            for y in Q:
                Ly = self.L_nontriv.get((y, i), {y})
                C.update(Ly)
            b = min(point_dist(self.coords, q, z) for z in C)
            thresh = b + self.c * scale_val(i - 1)
            Q = {z for z in C if point_dist(self.coords, q, z) <= thresh + 1e-12}
            i -= 1

        best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
        return best, point_dist(self.coords, q, best)

    def query_synchronized(
        self, q: Tuple[float, ...], eps: float, start_level: Optional[int] = None
    ) -> Tuple[int, float]:
        """Exact §2.4 flat synchronized traversal (L(., k) indexing)."""
        if not self.P:
            raise ValueError("Empty set")
        if len(self.P) == 1:
            u = self.P[0]
            return u, point_dist(self.coords, q, u)

        if start_level is None:
            i = self.I_flat[self.root][-1] if self.I_flat[self.root] else self.i_max
        else:
            i = start_level
        Q: Set[int] = {self.root}
        b = point_dist(self.coords, q, self.root)

        while True:
            # Check stopping at current level i
            if b >= self.c * scale_val(i) * (1.0 + 1.0 / eps):
                best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
                return best, point_dist(self.coords, q, best)

            # Find largest event k <= i across current beam Q
            k_star = max(self._prev_ne_le(y, i) for y in Q)
            if k_star == INF_NEG:
                # No nontrivial events at or below i: beam only shrinks to argmin
                best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
                return best, point_dist(self.coords, q, best)

            # Check whether stopping rule triggers at any skipped level j in [k_star, i]
            # (monotonic in j -> equivalent to testing j = k_star!)
            if b >= self.c * scale_val(k_star) * (1.0 + 1.0 / eps):
                best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
                return best, point_dist(self.coords, q, best)

            # Prune Q to level k_star
            thresh_k = b + self.c * scale_val(k_star)
            Q_k = {y for y in Q if point_dist(self.coords, q, y) <= thresh_k + 1e-12}

            # Expand L(., k_star) into level k_star - 1
            C: Set[int] = set()
            for y in Q_k:
                C.update(self.L_nontriv.get((y, k_star), {y}))

            b = min(point_dist(self.coords, q, z) for z in C)
            thresh_next = b + self.c * scale_val(k_star - 1)
            Q = {z for z in C if point_dist(self.coords, q, z) <= thresh_next + 1e-12}
            i = k_star - 1


def verify_flat_synchronized_traversal() -> Dict[str, int]:
    # 1. Astra's exact counterexample: P={0,1}, rank 0<1, q=1, gamma=1
    coords = {0: (0.0,), 1: (1.0,)}
    fnet = FlatNavigatingNet(coords, rank_fn=lambda u: (u, u), gamma=1.0, c=2.0)
    assert fnet.I_flat[0] == [1] and fnet.L_nontriv[(0, 1)] == {0, 1}
    # Start explicitly at level 2 (exact failure scenario in Astra's review!)
    u_sync, d_sync = fnet.query_synchronized((1.0,), eps=0.1, start_level=2)
    u_unsk, d_unsk = fnet.query_unskipped((1.0,), eps=0.1)
    assert u_sync == 1 and d_sync == 0.0, f"Astra counterexample failed: got ({u_sync}, {d_sync})"
    assert u_unsk == 1 and d_unsk == 0.0

    # Also test default start_level and gamma=1.5, c=1.0
    u_sync2, d_sync2 = fnet.query_synchronized((1.0,), eps=0.1)
    assert u_sync2 == 1 and d_sync2 == 0.0
    fnet_15 = FlatNavigatingNet(coords, rank_fn=lambda u: (u, u), gamma=1.5, c=1.0)
    u_15, d_15 = fnet_15.query_synchronized((1.0,), eps=0.1, start_level=2)
    assert u_15 == 1 and d_15 == 0.0

    # 2. 2,500 random metric queries across (1, 2) and (3/2, 1), 1D/2D/3D + scale gaps
    rng = random.Random(20261221)
    total_queries = 0
    for trial in range(100):
        dim = [1, 2, 3][trial % 3]
        n = rng.randint(2, 22)
        coords_t: Dict[int, Tuple[float, ...]] = {}
        # Mix normal and huge multi-scale clusters
        if trial % 4 == 0:
            # Multi-scale clusters with gaps up to 10^5
            scales = [1e-3, 1.0, 1e3, 1e5]
            for uid in range(n):
                sc = scales[uid % len(scales)]
                base = sc * (uid // len(scales))
                coords_t[uid] = tuple(base + rng.uniform(-0.1 * sc, 0.1 * sc) for _ in range(dim))
        else:
            for uid in range(n):
                coords_t[uid] = tuple(rng.uniform(-50.0, 50.0) for _ in range(dim))

        # Ensure strictly distinct points
        pts = list(coords_t.items())
        for idx_a in range(len(pts)):
            for idx_b in range(idx_a + 1, len(pts)):
                if euclidean_dist(coords_t, pts[idx_a][0], pts[idx_b][0]) == 0.0:
                    coords_t[pts[idx_b][0]] = tuple(x + 1e-7 * (idx_b + 1) for x in coords_t[pts[idx_b][0]])

        gamma, c = (1.0, 2.0) if trial % 2 == 0 else (1.5, 1.0)
        fnet_t = FlatNavigatingNet(coords_t, make_global_rank_fn(1000 + trial), gamma=gamma, c=c)
        for qidx in range(25):
            if qidx == 0:
                # Query exact corpus point (distance 0!)
                q = coords_t[rng.choice(list(coords_t.keys()))]
            elif qidx < 5:
                # Query very close to a random corpus point
                base_pt = coords_t[rng.choice(list(coords_t.keys()))]
                q = tuple(x + rng.uniform(-1e-4, 1e-4) for x in base_pt)
            else:
                q = tuple(rng.uniform(-60.0, 60.0) for _ in range(dim))
            eps = [0.05, 0.2, 0.5][qidx % 3]
            u_s, d_s = fnet_t.query_synchronized(q, eps=eps)
            u_u, d_u = fnet_t.query_unskipped(q, eps=eps)
            # Exact match with unskipped beam descent AND valid (1+eps)-ANN!
            delta = min(point_dist(coords_t, q, uid) for uid in coords_t)
            assert d_s <= (1.0 + eps) * delta + 1e-11, (
                f"ANN violated: d_s={d_s}, (1+eps)*delta={(1+eps)*delta}"
            )
            assert abs(d_s - d_u) <= 1e-11, (
                f"Flat sync/unskipped mismatch on trial {trial} q {qidx}: sync=({u_s},{d_s}) vs unsk=({u_u},{d_u})"
            )
            total_queries += 1

    return {"astra_counterexample_passed": 1, "random_queries_passed": total_queries}


# =============================================================================
# PART 2: §4 COMPLETE 3-PHASE NESTED-NET UPDATE SCHEDULE & QUERY
# =============================================================================
@dataclass
class CanonicalNestedState:
    """Exact stored canonical state of §4."""

    # Only nonempty H_i(y) lists, stored in canonical sorted ID order
    H: Dict[Tuple[int, int], List[int]] = field(default_factory=dict)
    # top[y] in Z union {INF_POS}; INF_POS iff y == root
    top: Dict[int, int] = field(default_factory=dict)
    # top_ne[y] = max I(y) or INF_NEG
    top_ne: Dict[int, int] = field(default_factory=dict)
    # mask[y] = sorted list of levels i in I(y) (models canonical bitmask anchored at top_ne)
    mask: Dict[int, List[int]] = field(default_factory=dict)
    root: Optional[int] = None

    def normalized_tuple(self) -> Tuple:
        h_items = tuple(sorted((k, tuple(v)) for k, v in self.H.items()))
        t_items = tuple(sorted(self.top.items()))
        tn_items = tuple(sorted(self.top_ne.items()))
        m_items = tuple(sorted((k, tuple(v)) for k, v in self.mask.items()))
        return (self.root, h_items, t_items, tn_items, m_items)


def reconstruct_nested_from_scratch(
    coords: Dict[int, Tuple[float, ...]],
    rank_fn: Callable[[int, int], Tuple[int, int]],
) -> CanonicalNestedState:
    """Complete from-scratch greedy reconstruction of §4 nested nets (ground-truth oracle)."""
    st = CanonicalNestedState()
    P = sorted(coords.keys())
    if not P:
        return st
    if len(P) == 1:
        r = P[0]
        st.root = r
        st.top[r] = INF_POS
        st.top_ne[r] = INF_NEG
        st.mask[r] = []
        return st

    dist = lambda u, v: euclidean_dist(coords, u, v)
    dmin = float("inf")
    dmax = 0.0
    for idx_a, u in enumerate(P):
        for v in P[idx_a + 1 :]:
            dd = dist(u, v)
            if dd < dmin:
                dmin = dd
            if dd > dmax:
                dmax = dd

    # Below i_base, 8 * 2^i <= dmin -> H_i(y) = empty AND Y_i = P
    i_base = math.floor(math.log2(dmin / 8.0)) - 1
    Y_cur: Set[int] = set(P)
    Y_by_level: Dict[int, Set[int]] = {i_base: set(Y_cur)}

    i = i_base + 1
    while True:
        Y_next = greedy_mis_from_scratch(
            Y_cur, dist, scale_val(i), lambda u, lv=i: rank_fn(lv, u)
        )
        Y_by_level[i] = Y_next
        Y_cur = Y_next
        if len(Y_cur) == 1 and scale_val(i) > dmax:
            break
        if len(Y_cur) == 1:
            # Already singleton; for all higher levels Y_j stays the same singleton
            break
        i += 1
    i_top = i
    root = next(iter(Y_by_level[i_top]))
    st.root = root

    # Compute top(y)
    for u in P:
        if u == root:
            st.top[u] = INF_POS
        else:
            # Highest level in [i_base, i_top - 1] containing u
            t_u = i_base
            for lv in range(i_top - 1, i_base - 1, -1):
                if u in Y_by_level[lv]:
                    t_u = lv
                    break
            st.top[u] = t_u

    # Compute nonempty H_i(y), mask(y), top_ne(y)
    masks: Dict[int, List[int]] = {u: [] for u in P}
    for lv in range(i_base, i_top + 1):
        Ylv = sorted(Y_by_level[lv])
        rad8 = 8.0 * scale_val(lv)
        for y in Ylv:
            nbrs = [w for w in Ylv if w != y and dist(y, w) < rad8]
            if nbrs:
                st.H[(y, lv)] = nbrs  # already sorted in canonical ID order
                masks[y].append(lv)

    for u in P:
        st.mask[u] = masks[u]
        st.top_ne[u] = masks[u][-1] if masks[u] else INF_NEG

    return st


class NestedNavigatingNet:
    """
    Literal implementation of §4 Keyed Layered-Rank Nested Nets:
      - Phase 1: Read-only N_i descent (insert) / min I^old(x) (delete)
      - Phase 2: Read-only old views + ephemeral staging overlay (Delta H, Delta top),
                 ZERO ID-sorting of S_{i-1} (exact first-touch order from level i-1),
                 deduplicated pi_i min-heap, non-circular old-ancestor maintenance,
                 primary singleton stopping criterion Y_i^new = ({r_old^*} \ S_i^-) U S_i^+
                 for i >= max(i_lo, top_ne^old(r_old^*) + 1), explicit +inf finalization
      - Phase 3: Commit & zero-clear scratch
    """

    def __init__(self, rank_fn: Callable[[int, int], Tuple[int, int]]):
        self.rank_fn = rank_fn
        self.coords: Dict[int, Tuple[float, ...]] = {}
        self.state = CanonicalNestedState()
        # Telemetry to verify zero sorting and bounded operations
        self.total_updates = 0
        self.root_changes = 0

    def _dist(self, u: int, v: int) -> float:
        return euclidean_dist(self.coords, u, v)

    def _H_old(self, y: int, lv: int) -> List[int]:
        return self.state.H.get((y, lv), [])

    def _Hbar_old(self, y: int, lv: int) -> List[int]:
        return [y] + self.state.H.get((y, lv), [])

    def _prev_ne_le_old(self, y: int, lv: int) -> int:
        ms = self.state.mask.get(y, [])
        ans = INF_NEG
        for k in ms:
            if k <= lv:
                ans = k
            else:
                break
        return ans

    def _in_Y_old(self, u: int, lv: int) -> bool:
        t = self.state.top.get(u, None)
        return t is not None and t >= lv

    # -------------------------------------------------------------------------
    # Deduplicated pi_i min-heap single-vertex MIS repair (Part 4b)
    # -------------------------------------------------------------------------
    def _single_vertex_mis_repair(
        self,
        lv: int,
        v_upd: int,
        is_delete: bool,
        in_V_cur: Callable[[int], bool],
        get_G_nbrs: Callable[[int], List[int]],
        cur_in_mis: Callable[[int], bool],
        set_in_mis: Callable[[int, bool], None],
    ) -> None:
        """
        Transform GreedyMIS(G_lv[V_prev], pi_lv) -> GreedyMIS(G_lv[V_cur], pi_lv)
        where V_cur = V_prev \ {v_upd} (if is_delete) or V_prev U {v_upd} (if insert).
        Uses deduplicated pi_lv min-heap: each vertex pushed at most once!
        """
        rk = lambda u: self.rank_fn(lv, u)
        heap: List[Tuple[Tuple[int, int], int]] = []
        in_heap: Set[int] = set()

        def push_once(u: int) -> None:
            if u not in in_heap:
                in_heap.add(u)
                heapq.heappush(heap, (rk(u), u))

        if is_delete:
            was_in = cur_in_mis(v_upd)
            if was_in:
                set_in_mis(v_upd, False)
                # Only later-ranked neighbors in V_cur could have been blocked by v_upd
                for w in get_G_nbrs(v_upd):
                    if in_V_cur(w) and rk(w) > rk(v_upd):
                        push_once(w)
        else:
            # Insertion of v_upd into V_cur
            push_once(v_upd)

        while heap:
            _, u = heapq.heappop(heap)
            if not in_V_cur(u):
                continue
            r_u = rk(u)
            # Recompute u's exact greedy status from its earlier-ranked neighbors in V_cur
            blocked = False
            nbrs_u = get_G_nbrs(u)
            for w in nbrs_u:
                if in_V_cur(w) and rk(w) < r_u and cur_in_mis(w):
                    blocked = True
                    break
            new_status = not blocked
            old_status = cur_in_mis(u)
            if new_status != old_status:
                set_in_mis(u, new_status)
                for w in nbrs_u:
                    if in_V_cur(w) and rk(w) > r_u:
                        push_once(w)

    # -------------------------------------------------------------------------
    # Complete 3-Phase Update Schedule (Insert or Delete x)
    # -------------------------------------------------------------------------
    def _update(self, x: int, coord_x: Optional[Tuple[float, ...]], is_delete: bool) -> None:
        self.total_updates += 1
        old_n = len(self.coords)

        if not is_delete:
            assert x not in self.coords and coord_x is not None
            self.coords[x] = coord_x
            if old_n == 0:
                self.state.root = x
                self.state.top[x] = INF_POS
                self.state.top_ne[x] = INF_NEG
                self.state.mask[x] = []
                return
        else:
            assert x in self.coords
            if old_n == 1:
                del self.coords[x]
                self.state = CanonicalNestedState()
                return

        r_old = self.state.root
        assert r_old is not None
        old_root_top_ne = self.state.top_ne[r_old]

        # Handle |P_old| == 1 on insert (old_root_top_ne == INF_NEG) or general case
        # =====================================================================
        # PHASE 1: Locate x and determine exact i_lo & N_i (READ-ONLY on old)
        # =====================================================================
        N_map: Dict[int, List[int]] = {}  # N_i = Y_i^old cap B(x, 8 * 2^i)
        if not is_delete:
            d_xr = self._dist(x, r_old)
            assert d_xr > 0.0
            i_from_dist = math.floor(math.log2(d_xr / 8.0)) + 2
            if old_root_top_ne == INF_NEG:
                i_top = i_from_dist
            else:
                i_top = max(old_root_top_ne + 1, i_from_dist)

            # Synchronized descent from i_top to first i_empty with N_{i_empty} == empty
            cur_lv = i_top
            cur_N = [r_old]
            N_map[cur_lv] = list(cur_N)
            while True:
                # k1 = largest stored H_k^old event <= cur_lv - 1 among cur_N
                k1 = max(self._prev_ne_le_old(y, cur_lv - 1) for y in cur_N)
                d_min_N = min(self._dist(x, y) for y in cur_N)
                # k2 = largest j where 8 * 2^j <= d_min_N
                k2 = math.floor(math.log2(d_min_N / 8.0))

                if k2 > k1:
                    # No expansion occurs on (k1, cur_lv - 1], and at k2 all points exit!
                    for j in range(cur_lv - 1, k2, -1):
                        rad8 = 8.0 * scale_val(j)
                        N_map[j] = [y for y in cur_N if self._dist(x, y) < rad8]
                    i_empty = k2
                    i_lo = i_empty + 1
                    break
                else:
                    # Jump down to k1 + 1 (filling intermediate levels directly)
                    for j in range(cur_lv - 1, k1, -1):
                        rad8 = 8.0 * scale_val(j)
                        N_map[j] = [y for y in cur_N if self._dist(x, y) < rad8]
                    N_k1_plus_1 = N_map[k1 + 1] if (k1 + 1) < cur_lv else cur_N
                    # Expand Hbar_{k1}^old from N_{k1+1} to get N_{k1}
                    rad8_k1 = 8.0 * scale_val(k1)
                    cand: Set[int] = set()
                    for y in N_k1_plus_1:
                        for w in self._Hbar_old(y, k1):
                            if self._dist(x, w) < rad8_k1:
                                cand.add(w)
                    if not cand:
                        i_empty = k1
                        i_lo = i_empty + 1
                        break
                    cur_lv = k1
                    cur_N = list(cand)
                    N_map[cur_lv] = cur_N

            def get_N_i(lv: int) -> List[int]:
                if lv >= i_top:
                    return [r_old]
                return N_map.get(lv, [])
        else:
            # Case B (Deletion of x): read i_lo = min I^old(x) directly from mask(x)
            mx = self.state.mask[x]
            assert len(mx) > 0, "For |P_old| >= 2, x must have at least one nonempty H_i(x)"
            i_lo = mx[0]

            def get_N_i(lv: int) -> List[int]:
                return []  # Not used on deletion

        # =====================================================================
        # PHASE 2: Bottom-up MIS repair & staging overlay (OLD VIEWS READ-ONLY!)
        # =====================================================================
        delta_H: Dict[Tuple[int, int], Set[int]] = {}
        delta_top: Dict[int, int] = {}
        a_hat_prev: Dict[int, int] = {}  # a_hat_{i-1}(u) for u in S_{i-1}^+ \ {x}

        def get_H_new_set(y: int, lv: int) -> Set[int]:
            key = (y, lv)
            if key in delta_H:
                return delta_H[key]
            return set(self.state.H.get(key, ()))

        def ensure_stage_H(y: int, lv: int) -> Set[int]:
            key = (y, lv)
            if key not in delta_H:
                delta_H[key] = set(self.state.H.get(key, ()))
            return delta_H[key]

        # Below i_lo, S_{i_lo - 1} = {x} (either S^- = {x} on delete or S^+ = {x} on insert)
        S_prev_minus: List[int] = [x] if is_delete else []
        S_prev_plus: List[int] = [] if is_delete else [x]
        S_prev_minus_set: Set[int] = set(S_prev_minus)

        # Stopping threshold: above old_root_top_ne, Y_i^old = {r_old} is guaranteed singleton!
        stop_check_min_lv = max(i_lo, old_root_top_ne + 1) if old_root_top_ne != INF_NEG else i_lo

        i = i_lo
        while True:
            # -----------------------------------------------------------------
            # Step 2.1: Level-i MIS repair via old/new H_{i-1} views
            # ZERO ID-sorting: use exact deterministic lists S_prev_minus, S_prev_plus!
            # -----------------------------------------------------------------
            rad_i = scale_val(i)
            # Ephemeral status map for vertices touched during level-i repair
            touched_order: List[int] = []
            old_stat: Dict[int, bool] = {}
            cur_stat: Dict[int, bool] = {}

            def cur_in_mis(u: int) -> bool:
                if u in cur_stat:
                    return cur_stat[u]
                return self._in_Y_old(u, i)

            def set_in_mis(u: int, val: bool) -> None:
                if u not in old_stat:
                    old_stat[u] = self._in_Y_old(u, i)
                    touched_order.append(u)
                cur_stat[u] = val

            # (a) Deletion sub-phase: V_i^j subset Y_{i-1}^old
            deleted_so_far: Set[int] = set()

            def in_V_del(u: int) -> bool:
                return self._in_Y_old(u, i - 1) and (u not in deleted_so_far)

            def nbrs_del(u: int) -> List[int]:
                return [w for w in self._H_old(u, i - 1) if self._dist(u, w) < rad_i]

            for v_del in S_prev_minus:
                deleted_so_far.add(v_del)
                self._single_vertex_mis_repair(
                    i, v_del, True, in_V_del, nbrs_del, cur_in_mis, set_in_mis
                )

            # (b) Insertion sub-phase: V_i^j subset Y_{i-1}^new
            not_yet_inserted: Set[int] = set(S_prev_plus)

            def in_V_ins(u: int) -> bool:
                # u in Y_{i-1}^new \ not_yet_inserted
                if u in not_yet_inserted:
                    return False
                if u in S_prev_minus_set:
                    return False
                if u in S_prev_plus:
                    return True
                return self._in_Y_old(u, i - 1)

            def nbrs_ins(u: int) -> List[int]:
                return [w for w in get_H_new_set(u, i - 1) if self._dist(u, w) < rad_i]

            for v_ins in S_prev_plus:
                not_yet_inserted.remove(v_ins)
                self._single_vertex_mis_repair(
                    i, v_ins, False, in_V_ins, nbrs_ins, cur_in_mis, set_in_mis
                )

            # Extract S_i^-, S_i^+ in deterministic first-touch order (ZERO sorting!)
            S_i_minus: List[int] = []
            S_i_plus: List[int] = []
            for u in touched_order:
                if old_stat[u] and not cur_stat[u]:
                    S_i_minus.append(u)
                elif (not old_stat[u]) and cur_stat[u]:
                    S_i_plus.append(u)
            S_i_minus_set = set(S_i_minus)
            S_i_plus_set = set(S_i_plus)

            # -----------------------------------------------------------------
            # Step 2.2: Non-circular old-ancestor maintenance a_hat_i, a_hat_{i+1}
            # Uses EXCLUSIVELY unmodified old views (Hbar_old, top_old)!
            # -----------------------------------------------------------------
            a_hat_i: Dict[int, int] = {}
            a_hat_ip1: Dict[int, int] = {}
            for u in S_i_plus:
                if u == x:
                    continue
                if self._in_Y_old(u, i - 1):
                    a = u
                else:
                    a = a_hat_prev[u]
                # Canonical old parent of a in Y_i^old
                cands_i = [
                    w
                    for w in self._Hbar_old(a, i - 1)
                    if self._in_Y_old(w, i) and self._dist(a, w) < scale_val(i)
                ]
                assert cands_i, f"Old parent missing for a={a} at level {i}"
                ah_i = min(cands_i)
                a_hat_i[u] = ah_i
                # Repeat one old-parent step into Y_{i+1}^old
                cands_ip1 = [
                    w
                    for w in self._Hbar_old(ah_i, i)
                    if self._in_Y_old(w, i + 1) and self._dist(ah_i, w) < scale_val(i + 1)
                ]
                assert cands_ip1, f"Old parent missing for ah_i={ah_i} at level {i+1}"
                a_hat_ip1[u] = min(cands_ip1)

            # -----------------------------------------------------------------
            # Step 2.3: Stage H_i^new around changed vertices & stage Delta top
            # -----------------------------------------------------------------
            rad8_i = 8.0 * scale_val(i)

            # (a) Removals u in S_i^-
            for u in S_i_minus:
                for w in self._H_old(u, i):
                    if w not in S_i_minus_set:
                        ensure_stage_H(w, i).discard(u)
                delta_H[(u, i)] = set()

            # (b) Bucketing additions u in S_i^+ \ {x}
            bkt: Dict[int, List[int]] = {}
            for u in S_i_plus:
                if u == x:
                    continue
                delta_H[(u, i)] = set()
                b = a_hat_ip1[u]
                bkt.setdefault(b, []).append(u)

            # (c) Old partners & new partners of u in S_i^+ \ {x}
            for u in S_i_plus:
                if u == x:
                    continue
                ah_ip1 = a_hat_ip1[u]
                # Surviving old partners via Hbar_{i+1}^old(ah_ip1) -> Hbar_i^old(w^+)
                seen_w: Set[int] = set()
                for w_plus in self._Hbar_old(ah_ip1, i + 1):
                    for w in self._Hbar_old(w_plus, i):
                        if w in seen_w or w in S_i_minus_set or w == u:
                            continue
                        if self._dist(w_plus, w) < scale_val(i + 1):
                            seen_w.add(w)
                            if self._dist(u, w) < rad8_i:
                                ensure_stage_H(u, i).add(w)
                                ensure_stage_H(w, i).add(u)
                # New partners among S_i^+ \ {x} via Hbar_{i+1}^old(ah_ip1) -> Bkt[b]
                for b in self._Hbar_old(ah_ip1, i + 1):
                    for w in bkt.get(b, ()):
                        if w != u and self._dist(u, w) < rad8_i:
                            ensure_stage_H(u, i).add(w)
                            ensure_stage_H(w, i).add(u)

            # (d) Partners of x (when x in S_i^+ on insertion)
            if (not is_delete) and (x in S_i_plus_set):
                delta_H[(x, i)] = set()
                for w in get_N_i(i):
                    if w not in S_i_minus_set and w != x and self._dist(x, w) < rad8_i:
                        ensure_stage_H(x, i).add(w)
                        ensure_stage_H(w, i).add(x)
                for w in S_i_plus:
                    if w != x and self._dist(x, w) < rad8_i:
                        ensure_stage_H(x, i).add(w)
                        ensure_stage_H(w, i).add(x)

            # (e) Stage Delta top(u):
            #   - If u in S_i^- \ S_{i-1}^- (and u != deleted x): u was in Y_{i-1}^new but left at i -> top^new(u) = i - 1
            #   - If u in S_i^+: u entered at i -> top^new(u) >= i (overwrite with i)
            for u in S_i_minus:
                if (not is_delete or u != x) and (u not in S_prev_minus_set):
                    delta_top[u] = i - 1
            for u in S_i_plus:
                delta_top[u] = i

            # -----------------------------------------------------------------
            # Step 2.4: Primary singleton stopping criterion & +inf finalization!
            # For i >= max(i_lo, top_ne^old(r_old^*) + 1), Y_i^old = {r_old^*} is
            # known explicitly, so Y_i^new = ({r_old^*} \ S_i^-) U S_i^+ is EXACT!
            # -----------------------------------------------------------------
            if i >= stop_check_min_lv:
                Y_i_new = ({r_old} - S_i_minus_set) | S_i_plus_set
                if len(Y_i_new) == 1:
                    r_new = next(iter(Y_i_new))
                    if r_new != r_old:
                        self.root_changes += 1
                    # Explicitly finalize +inf top sentinel for the new canonical root!
                    delta_top[r_new] = INF_POS
                    break

            # Advance to next level
            S_prev_minus = S_i_minus
            S_prev_plus = S_i_plus
            S_prev_minus_set = S_i_minus_set
            a_hat_prev = a_hat_i
            i += 1

        # =====================================================================
        # PHASE 3: Commit staged deltas (Delta H, Delta top, r_new) & clear scratch
        # =====================================================================
        touched_mask_pts: Set[int] = set()
        for (y, lv), nbr_set in delta_H.items():
            if is_delete and y == x:
                self.state.H.pop((y, lv), None)
                continue
            if nbr_set:
                self.state.H[(y, lv)] = sorted(nbr_set)
            else:
                self.state.H.pop((y, lv), None)
            touched_mask_pts.add(y)

        # Update top(u)
        for u, new_t in delta_top.items():
            self.state.top[u] = new_t

        # Remove deleted x completely
        if is_delete:
            del self.coords[x]
            # Remove any remaining H entries of x (should already be empty)
            for lv in list(self.state.mask.get(x, [])):
                self.state.H.pop((x, lv), None)
            self.state.top.pop(x, None)
            self.state.top_ne.pop(x, None)
            self.state.mask.pop(x, None)
            touched_mask_pts.discard(x)
        else:
            # Ensure newly inserted x has mask/top_ne initialized even if all H_i(x) were empty
            if x not in self.state.mask:
                self.state.mask[x] = []
                self.state.top_ne[x] = INF_NEG
            touched_mask_pts.add(x)

        # Update canonical mask(y) and top_ne(y) for every modified point y
        for y in touched_mask_pts:
            # Update only levels touched in delta_H for y (O(1) per changed (y, lv) pair!)
            cur_set = set(self.state.mask.get(y, []))
            for (yy, lv), nbr_set in delta_H.items():
                if yy == y:
                    if nbr_set:
                        cur_set.add(lv)
                    else:
                        cur_set.discard(lv)
            ms = sorted(cur_set)
            self.state.mask[y] = ms
            self.state.top_ne[y] = ms[-1] if ms else INF_NEG

        self.state.root = r_new

    def insert(self, x: int, coord_x: Tuple[float, ...]) -> None:
        self._update(x, coord_x, is_delete=False)

    def delete(self, x: int) -> None:
        self._update(x, None, is_delete=True)

    # -------------------------------------------------------------------------
    # Nested Unskipped Beam Descent (reference oracle for query_synchronized)
    # -------------------------------------------------------------------------
    def query_unskipped(self, q: Tuple[float, ...], eps: float) -> Tuple[int, float]:
        if not self.coords:
            raise ValueError("Empty set")
        if len(self.coords) == 1:
            r = self.state.root
            assert r is not None
            return r, point_dist(self.coords, q, r)

        c = 2.0
        r = self.state.root
        assert r is not None
        i_top = self.state.top_ne[r] + 1
        # Lowest stored H event across all points
        all_lv = [lv for ms in self.state.mask.values() for lv in ms]
        i_min = (min(all_lv) - 1) if all_lv else (i_top - 1)

        Q: Set[int] = {r}
        b = point_dist(self.coords, q, r)
        i = i_top
        while i > i_min:
            if b >= c * scale_val(i) * (1.0 + 1.0 / eps):
                best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
                return best, point_dist(self.coords, q, best)
            rad = scale_val(i)
            C: Set[int] = set()
            for y in Q:
                for w in self._Hbar_old(y, i - 1):
                    if self._dist(y, w) < rad:
                        C.add(w)
            b = min(point_dist(self.coords, q, z) for z in C)
            thresh = b + c * scale_val(i - 1)
            Q = {z for z in C if point_dist(self.coords, q, z) <= thresh + 1e-12}
            i -= 1

        best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
        return best, point_dist(self.coords, q, best)

    # -------------------------------------------------------------------------
    # Nested Synchronized Query Traversal (H_k -> L(., k+1) indexing!)
    # -------------------------------------------------------------------------
    def query_synchronized(self, q: Tuple[float, ...], eps: float) -> Tuple[int, float]:
        if not self.coords:
            raise ValueError("Empty set")
        if len(self.coords) == 1:
            r = self.state.root
            assert r is not None
            return r, point_dist(self.coords, q, r)

        c = 2.0
        r = self.state.root
        assert r is not None
        # Top nontrivial H_k event of root is top_ne(r), enabling L(., top_ne(r)+1)
        i = self.state.top_ne[r] + 1
        Q: Set[int] = {r}
        b = point_dist(self.coords, q, r)

        while True:
            if b >= c * scale_val(i) * (1.0 + 1.0 / eps):
                best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
                return best, point_dist(self.coords, q, best)

            # Nested convention: H_k feeds L(., k+1), so find largest k <= i - 1!
            k_star = max(self._prev_ne_le_old(y, i - 1) for y in Q)
            if k_star == INF_NEG:
                best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
                return best, point_dist(self.coords, q, best)

            # Jump to level k_star + 1; check stopping on [k_star + 1, i]
            if b >= c * scale_val(k_star + 1) * (1.0 + 1.0 / eps):
                best = min(Q, key=lambda u: (point_dist(self.coords, q, u), u))
                return best, point_dist(self.coords, q, best)

            thresh_kp1 = b + c * scale_val(k_star + 1)
            Q_kp1 = {y for y in Q if point_dist(self.coords, q, y) <= thresh_kp1 + 1e-12}

            # Expand L(., k_star + 1) from Hbar_{k_star}(.) into level k_star
            rad = scale_val(k_star + 1)
            C: Set[int] = set()
            for y in Q_kp1:
                for w in self._Hbar_old(y, k_star):
                    if self._dist(y, w) < rad:
                        C.add(w)

            b = min(point_dist(self.coords, q, z) for z in C)
            thresh_k = b + c * scale_val(k_star)
            Q = {z for z in C if point_dist(self.coords, q, z) <= thresh_k + 1e-12}
            i = k_star


def assert_nested_exact(net: NestedNavigatingNet, ctx: str) -> None:
    oracle = reconstruct_nested_from_scratch(net.coords, net.rank_fn)
    got = net.state.normalized_tuple()
    exp = oracle.normalized_tuple()
    if got != exp:
        raise AssertionError(
            f"NESTED STATE MISMATCH ({ctx}):\n"
            f"  root: got={net.state.root} exp={oracle.root}\n"
            f"  top : got={net.state.top} exp={oracle.top}\n"
            f"  t_ne: got={net.state.top_ne} exp={oracle.top_ne}\n"
            f"  mask: got={net.state.mask} exp={oracle.mask}\n"
            f"  H   : got={net.state.H}\n"
            f"        exp={oracle.H}"
        )


def verify_nested_update_schedule() -> Dict[str, int]:
    # 1. Astra's EXACT root-change counterexample: old={0,1,4}, delete 0, fixed rank 0 < 1 < 4
    fixed_rank = lambda lv, u: (u, u)
    net_a = NestedNavigatingNet(fixed_rank)
    net_a.insert(0, (0.0,))
    assert_nested_exact(net_a, "astra_ins_0")
    net_a.insert(1, (1.0,))
    assert_nested_exact(net_a, "astra_ins_1")
    net_a.insert(4, (4.0,))
    assert_nested_exact(net_a, "astra_ins_4")
    assert net_a.state.root == 0 and net_a.state.top[0] == INF_POS
    net_a.delete(0)
    assert_nested_exact(net_a, "astra_del_0_root_change")
    assert net_a.state.root == 1 and net_a.state.top[1] == INF_POS and net_a.state.top[4] == 1

    # 2. Root replacement on INSERTION (old root demoted from +inf to finite top)
    net_b = NestedNavigatingNet(fixed_rank)
    net_b.insert(4, (4.0,))
    net_b.insert(1, (1.0,))
    assert_nested_exact(net_b, "ins_root_setup")
    assert net_b.state.root == 1 and net_b.state.top[1] == INF_POS
    net_b.insert(0, (0.0,))
    assert_nested_exact(net_b, "ins_root_replace")
    assert net_b.state.root == 0 and net_b.state.top[0] == INF_POS and net_b.state.top[1] == 0

    # 3. Extreme aspect-ratio / scale-gap stress test (Delta > 10^8!)
    net_gap = NestedNavigatingNet(make_level_rank_fn(777))
    gap_pts = [
        (0, (0.0,)),
        (1, (1e-4,)),
        (2, (2e-4,)),
        (3, (1.0,)),
        (4, (1e4,)),
        (5, (1e4 + 0.5,)),
        (6, (-5e3,)),
        (7, (1e-4 + 1e-6,)),
    ]
    for uid, c in gap_pts:
        net_gap.insert(uid, c)
        assert_nested_exact(net_gap, f"gap_ins_{uid}")
    # Delete the isolated far points and the root repeatedly until empty!
    for uid in [4, 1, 0, 5, 6, 3, 7, 2]:
        net_gap.delete(uid)
        assert_nested_exact(net_gap, f"gap_del_{uid}")
    assert len(net_gap.coords) == 0 and net_gap.state.root is None

    # 4. 1,500+ random metric insertion/deletion sequences + 1,000 nested queries!
    rng = random.Random(2026122101)
    total_ops = 0
    total_root_changes = 0
    total_nested_queries = 0

    for seq in range(30):
        dim = [1, 2, 3][seq % 3]
        net = NestedNavigatingNet(make_level_rank_fn(5000 + seq))
        next_uid = 1
        live: List[int] = []
        used_coords: Set[Tuple[float, ...]] = set()

        for step in range(55):
            # Mix insertions and deletions (including deleting the current root ~25% of deletes!)
            do_del = (len(live) >= 14) or (len(live) >= 2 and rng.random() < 0.42)
            if do_del:
                if rng.random() < 0.25 and net.state.root in live:
                    victim = net.state.root
                else:
                    victim = rng.choice(live)
                net.delete(victim)
                live.remove(victim)
                assert_nested_exact(net, f"seq={seq}_step={step}_del={victim}")
            else:
                # Generate point with occasional multi-scale gaps
                mode = rng.random()
                if mode < 0.25 and live:
                    # Very close to existing point (triggers small d_min)
                    anchor = net.coords[rng.choice(live)]
                    sc = 10.0 ** rng.uniform(-4.0, -1.0)
                    pt = tuple(round(a + rng.uniform(-sc, sc), 9) for a in anchor)
                elif mode < 0.40:
                    # Far outlier (triggers huge scale gap)
                    sc = 10.0 ** rng.uniform(2.0, 5.0)
                    pt = tuple(round(rng.uniform(-sc, sc), 4) for _ in range(dim))
                else:
                    pt = tuple(round(rng.uniform(-20.0, 20.0), 6) for _ in range(dim))
                while pt in used_coords:
                    pt = tuple(x + 1e-7 for x in pt)
                used_coords.add(pt)
                uid = next_uid
                next_uid += 1
                net.insert(uid, pt)
                live.append(uid)
                assert_nested_exact(net, f"seq={seq}_step={step}_ins={uid}")
            total_ops += 1

            # Verify nested synchronized query matches unskipped beam descent & (1+eps)-ANN!
            if len(live) >= 2:
                if step % 6 == 0:
                    q = net.coords[rng.choice(live)]
                else:
                    q = tuple(rng.uniform(-25.0, 25.0) for _ in range(dim))
                eps = [0.05, 0.2, 0.5][step % 3]
                u_q, d_q = net.query_synchronized(q, eps=eps)
                u_u, d_u = net.query_unskipped(q, eps=eps)
                delta = min(point_dist(net.coords, q, uid) for uid in live)
                assert d_q <= (1.0 + eps) * delta + 1e-11, (
                    f"Nested query ANN failed seq={seq} step={step}: d_q={d_q} vs (1+eps)*delta={(1+eps)*delta}"
                )
                assert abs(d_q - d_u) <= 1e-11, (
                    f"Nested sync/unskipped mismatch seq={seq} step={step}: sync=({u_q},{d_q}) vs unsk=({u_u},{d_u})"
                )
                total_nested_queries += 1

        # Drain completely to empty, verifying every single deletion down to |P|=0!
        while live:
            victim = net.state.root if (net.state.root in live and rng.random() < 0.5) else rng.choice(live)
            net.delete(victim)
            live.remove(victim)
            assert_nested_exact(net, f"seq={seq}_drain_del={victim}")
            total_ops += 1

        total_root_changes += net.root_changes

    return {
        "astra_root_change_passed": 1,
        "insert_root_replace_passed": 1,
        "extreme_scale_gap_ops": 16,
        "random_ops_exact_matches": total_ops,
        "root_changes_exercised": total_root_changes,
        "nested_sync_queries_passed": total_nested_queries,
    }


# =============================================================================
# PART 3: §5 THEOREM 6 ELEMENTARY LOCAL MIS & OLD/NEW CONE COLLECTION
# =============================================================================
def cv_rounds_for_U(U: int) -> int:
    c = U
    r = 0
    while c > 6:
        b = max(1, (c - 1).bit_length())
        c = 2 * b
        r += 1
    return r


def local_mis_elementary(
    vertices: Set[int],
    adj: Dict[int, List[int]],
    g: int,
    U: int,
) -> Tuple[Set[int], int]:
    """
    Exact elementary deterministic LOCAL MIS algorithm A_{g, U} of §5 Theorem 6:
      - Round 1: Discovery + orient edge {u,v} from higher ID to lower ID;
                 assign outgoing edges (sorted by ID) to rooted forests F_1..F_{g-1}.
      - Round 2: Exchange forest index j across each edge.
      - T_CV(U) rounds: Parallel Cole-Vishkin 6-coloring on each F_j (O(1) word ops/forest).
      - Forest merging (r = 1..g-1): Product 6(g+1)-coloring on H_r = H_{r-1} U F_r,
                 then 5(g+1) rounds of greedy recoloring down to (g+1) colors.
      - (g+1) rounds: Greedy MIS by color class 1..g+1.
    Returns (MIS set, exact total round count T).
    """
    t_cv = cv_rounds_for_U(U)
    T_total = 2 + t_cv + 5 * (g - 1) * (g + 1) + (g + 1)
    if not vertices:
        return set(), T_total

    # Round 1 & 2: forest assignment
    # out_parent[j][u] = unique out-neighbor of u in forest F_j (or None)
    out_parent: List[Dict[int, Optional[int]]] = [{u: None for u in vertices} for _ in range(g - 1)]
    edge_forest: Dict[Tuple[int, int], int] = {}
    for u in vertices:
        out_nbrs = sorted(w for w in adj[u] if w < u)
        assert len(out_nbrs) <= g - 1, f"Degree bound violated: out_deg={len(out_nbrs)} >= g={g}"
        for j, w in enumerate(out_nbrs):
            out_parent[j][u] = w
            edge_forest[(u, w)] = j
            edge_forest[(w, u)] = j

    # Parallel Cole-Vishkin 6-coloring on each forest F_j
    forest_col: List[Dict[int, int]] = [{u: u for u in vertices} for _ in range(g - 1)]
    for _ in range(t_cv):
        for j in range(g - 1):
            old_c = forest_col[j]
            new_c: Dict[int, int] = {}
            for u in vertices:
                p = out_parent[j][u]
                cu = old_c[u]
                if p is None:
                    new_c[u] = cu & 1
                else:
                    cp = old_c[p]
                    diff = cu ^ cp
                    idx = (diff & -diff).bit_length() - 1
                    bit = (cu >> idx) & 1
                    new_c[u] = (idx << 1) | bit
            forest_col[j] = new_c

    # Verify proper 6-coloring on every forest
    for j in range(g - 1):
        for u in vertices:
            assert 0 <= forest_col[j][u] < 6
            p = out_parent[j][u]
            if p is not None:
                assert forest_col[j][u] != forest_col[j][p]

    # Sequential forest merging: H_0 -> H_1 -> ... -> H_{g-1} = G
    col: Dict[int, int] = {u: 0 for u in vertices}  # 0..g (g+1 colors)
    for r in range(g - 1):
        # Product coloring in [0, 6*(g+1) - 1]
        for u in vertices:
            col[u] = col[u] * 6 + forest_col[r][u]
        # 5*(g+1) rounds of greedy color reduction from 6*(g+1)-1 down to g+1
        for target_c in range(6 * (g + 1) - 1, g, -1):
            updates: Dict[int, int] = {}
            for u in vertices:
                if col[u] == target_c:
                    used = [False] * (g + 1)
                    for w in adj[u]:
                        if edge_forest[(u, w)] <= r:
                            cw = col[w]
                            if cw <= g:
                                used[cw] = True
                    for c_try in range(g + 1):
                        if not used[c_try]:
                            updates[u] = c_try
                            break
            col.update(updates)

    # Verify proper (g+1)-coloring of full graph
    for u in vertices:
        assert 0 <= col[u] <= g
        for w in adj[u]:
            assert col[u] != col[w]

    # Greedy MIS by color class 0..g
    mis: Set[int] = set()
    for c_cls in range(g + 1):
        for u in vertices:
            if col[u] == c_cls:
                if all(w not in mis for w in adj[u]):
                    mis.add(u)

    return mis, T_total


def verify_theorem6_local_mis_and_cones() -> Dict[str, int]:
    """
    Verify §5 Theorem 6:
      1. Exact elementary Cole-Vishkin + forest-merging LOCAL MIS produces a valid MIS.
      2. Collecting simulation cones via the 1-hop old-view bridge from S_{i-1}^-
         (H_{i-1}^old) + 2T-hop BFS in H_{i-1}^new reproduces 100% EXACTLY the
         full-graph LOCAL MIS on Y_{i-1}^new across 200+ single-vertex edits!
    """
    rng = random.Random(2026122102)
    U = 1024
    g = 8  # D=1 -> 8^1 = 8
    checks = 0
    for trial in range(200):
        # Build a 1-separated set in R (Y_{i-1}^old) with edges < 2.0 (degree < 8!)
        n = rng.randint(5, 25)
        pos: Dict[int, float] = {}
        ids = rng.sample(range(1, U), n + 3)
        x_cur = 0.0
        for uid in ids[:n]:
            pos[uid] = x_cur
            x_cur += rng.uniform(1.0, 2.3)

        def build_adj(vset: Set[int], rad: float) -> Dict[int, List[int]]:
            a: Dict[int, List[int]] = {u: [] for u in vset}
            vl = list(vset)
            for ia, u in enumerate(vl):
                for v in vl[ia + 1 :]:
                    if abs(pos[u] - pos[v]) < rad:
                        a[u].append(v)
                        a[v].append(u)
            return a

        V_old = set(ids[:n])
        H_old = build_adj(V_old, 8.0)  # radius-8 H_{i-1}^old
        G_old = build_adj(V_old, 2.0)  # radius-2 G_i[Y_{i-1}^old]
        Y_old, T = local_mis_elementary(V_old, G_old, g, U)

        # Mutate Y_{i-1}: remove 1..2 vertices and insert 0..2 vertices preserving 1-separation
        k_del = rng.randint(1, min(2, n - 1))
        S_minus = set(rng.sample(list(V_old), k_del))
        V_new = V_old - S_minus
        S_plus: Set[int] = set()
        for new_uid in ids[n : n + 2]:
            # Try placing near a deleted vertex
            cand_x = pos[next(iter(S_minus))] + rng.uniform(-0.4, 0.4)
            if all(abs(cand_x - pos[u]) >= 1.0 for u in V_new):
                pos[new_uid] = cand_x
                V_new.add(new_uid)
                S_plus.add(new_uid)

        H_new = build_adj(V_new, 8.0)
        G_new = build_adj(V_new, 2.0)
        Y_new_exact, _ = local_mis_elementary(V_new, G_new, g, U)

        # ---- Cone collection procedure from §5 Theorem 6 ----
        # 1. Seed exposure: S_plus U (1-hop old-view bridge from S_minus into V_new)
        F0: Set[int] = set(S_plus)
        for s in S_minus:
            for w in H_old[s]:
                if (w not in S_minus) and abs(pos[s] - pos[w]) < 2.0:
                    F0.add(w)

        # 2. BFS in H_new (filtering d < 2.0): A_i = T hops, C_i = 2T hops
        dist_hop: Dict[int, int] = {u: 0 for u in F0}
        dq = deque(F0)
        while dq:
            u = dq.popleft()
            du = dist_hop[u]
            if du == 2 * T:
                continue
            for w in H_new[u]:
                if abs(pos[u] - pos[w]) < 2.0 and w not in dist_hop:
                    dist_hop[w] = du + 1
                    dq.append(w)

        A_i = {u for u, d in dist_hop.items() if d <= T}
        C_i = set(dist_hop.keys())

        # 3. Simulate A_{g, U} ONLY on the induced subgraph G_new[C_i]!
        G_cone = {u: [w for w in H_new[u] if w in C_i and abs(pos[u] - pos[w]) < 2.0] for u in C_i}
        Y_cone, _ = local_mis_elementary(C_i, G_cone, g, U)

        # 4. Patch Y_old using ONLY vertices in S_minus and A_i!
        Y_new_patched = (Y_old - S_minus - A_i) | (Y_cone & A_i)
        assert Y_new_patched == Y_new_exact, (
            f"Theorem 6 cone simulation mismatch on trial {trial}!"
        )
        checks += 1

    # Also test a genuinely truncated cone boundary on a 1,000-vertex path (T=330, cone strictly < V_new!)
    U_big = 2048
    g_path = 8
    n_path = 1000
    path_ids = rng.sample(range(1, U_big), n_path)
    pos_p = {uid: float(idx) * 1.5 for idx, uid in enumerate(path_ids)}  # adjacent iff |idx_a - idx_b| == 1 (d=1.5 < 2.0)
    V_old_p = set(path_ids)
    # Build O(n) radius-8 and radius-2 adjacency directly via index
    H_old_p: Dict[int, List[int]] = {u: [] for u in V_old_p}
    G_old_p: Dict[int, List[int]] = {u: [] for u in V_old_p}
    for idx, u in enumerate(path_ids):
        for off in range(-5, 6):
            j = idx + off
            if 0 <= j < n_path and j != idx:
                w = path_ids[j]
                dd = abs(pos_p[u] - pos_p[w])
                if dd < 8.0:
                    H_old_p[u].append(w)
                if dd < 2.0:
                    G_old_p[u].append(w)
    Y_old_p, T_p = local_mis_elementary(V_old_p, G_old_p, g_path, U_big)
    # Delete vertex near left end so 2T cone genuinely truncates (< 1000 vertices)!
    del_u = path_ids[20]
    S_minus_p = {del_u}
    V_new_p = V_old_p - S_minus_p
    H_new_p = {u: [w for w in H_old_p[u] if w != del_u] for u in V_new_p}
    G_new_p = {u: [w for w in G_old_p[u] if w != del_u] for u in V_new_p}
    Y_new_exact_p, _ = local_mis_elementary(V_new_p, G_new_p, g_path, U_big)

    F0_p: Set[int] = {w for w in H_old_p[del_u] if w not in S_minus_p and abs(pos_p[del_u] - pos_p[w]) < 2.0}
    dist_p: Dict[int, int] = {u: 0 for u in F0_p}
    dq_p = deque(F0_p)
    while dq_p:
        u = dq_p.popleft()
        du = dist_p[u]
        if du == 2 * T_p:
            continue
        for w in H_new_p[u]:
            if abs(pos_p[u] - pos_p[w]) < 2.0 and w not in dist_p:
                dist_p[w] = du + 1
                dq_p.append(w)
    A_p = {u for u, d in dist_p.items() if d <= T_p}
    C_p = set(dist_p.keys())
    assert len(C_p) < len(V_new_p), f"Expected strictly truncated cone, got {len(C_p)}/{len(V_new_p)}"
    G_cone_p = {u: [w for w in H_new_p[u] if w in C_p and abs(pos_p[u] - pos_p[w]) < 2.0] for u in C_p}
    Y_cone_p, _ = local_mis_elementary(C_p, G_cone_p, g_path, U_big)
    Y_patched_p = (Y_old_p - S_minus_p - A_p) | (Y_cone_p & A_p)
    assert Y_patched_p == Y_new_exact_p, "Truncated 1000-vertex cone simulation mismatch!"

    return {
        "theorem6_cone_checks_passed": checks,
        "T_rounds_D1_U1024": T,
        "truncated_1000_path_cone_size": len(C_p),
        "truncated_1000_path_surviving": len(V_new_p),
        "truncated_1000_path_exact_match": True,
    }


def verify_capacity_bounds_p2_1() -> Dict[str, object]:
    """Verify §1 Invariant 4: 2m < C(m, K_thresh) < 8m and load < 1/2 for all m >= 1."""
    rng = random.Random(2026122103)
    max_ratio = 0.0
    min_ratio = float("inf")
    checks = 0
    for _ in range(25):
        thetas = [rng.random() for _ in range(20)]
        thresholds = [0] + [int(math.floor((1 << k) * (1.0 + thetas[k]))) for k in range(20)]
        for m in range(1, 5001):
            # Find unique k >= 0 with t_{k-1} < m <= t_k (thresholds[k] < m <= thresholds[k+1])
            k = 0
            while not (thresholds[k] < m <= thresholds[k + 1]):
                k += 1
            C = 1 << (k + 2)
            assert 2 * m < C < 8 * m, f"Capacity bound failed: m={m}, C={C}"
            assert m / C < 0.5
            r = C / m
            if r > max_ratio:
                max_ratio = r
            if r < min_ratio:
                min_ratio = r
            checks += 1
    return {"checks": checks, "min_C_over_m": round(min_ratio, 4), "max_C_over_m": round(max_ratio, 4)}


def main() -> None:
    t0 = time.perf_counter()
    print("=== Bet #1 Theory v3 Executable Reference Verifier ===", flush=True)

    r0 = verify_capacity_bounds_p2_1()
    print(f"[PASS] §1 Invariant 4 Capacity Bounds (2m < C < 8m): {r0}", flush=True)

    r1 = verify_sec22_tightness_examples()
    print(f"[PASS] §2.2 Tightness Examples (incl. P2-2 & P2-3): {r1}", flush=True)

    r2 = verify_flat_synchronized_traversal()
    print(f"[PASS] §2.4 Flat Synchronized Traversal (incl. Astra counterexample): {r2}", flush=True)

    r3 = verify_nested_update_schedule()
    print(f"[PASS] §4 Complete 3-Phase Nested Update Schedule & Query: {r3}", flush=True)

    r4 = verify_theorem6_local_mis_and_cones()
    print(f"[PASS] §5 Theorem 6 Elementary LOCAL MIS & Old/New Cone Collection: {r4}", flush=True)

    dt = time.perf_counter() - t0
    print(f"\nALL VERIFICATION SUITES PASSED 100% in {dt:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
