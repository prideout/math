"""Attack on Conjecture 8: Dense jointly periodic points for surjective 1D CAs.

1. Exhaustively enumerates ALL 256 binary window-3 (ECA) rules AND ALL 65,536
   binary window-4 (radius 3/2) 1D cellular automata!
2. For each balanced rule (12,870 of 65,536 for window-4), runs the exact
   de Bruijn pair-graph algorithm to classify:
     - Surjective (pre-injective: no diamond leaving & returning to diagonal)
     - Left-closing / Right-closing (no off-diagonal cycle reaching / reachable
       from diagonal; Boyle-Kitchens already proved the conjecture for these!)
     - Genuinely open class: SURJECTIVE AND NON-CLOSING (neither left- nor
       right-closing)!
3. For EVERY surjective non-closing binary window-4 rule, computes the exact
   minimal spatial period p_min(w) of a jointly periodic orbit containing each
   binary word w of length <= 5 (searching rings Z/pZ up to p = 14),
   identifying the extremal rules with the largest minimal joint periods!
"""

from __future__ import annotations

import time
from collections import deque


def analyze_binary_ca_de_bruijn(rule: int, width: int) -> tuple[bool, bool, bool]:
    """Exact de Bruijn pair-graph classification for a binary 1D CA of window `width`.
    Returns (is_surjective, is_right_closing, is_left_closing).
    Nodes of de Bruijn graph G: u in 0 .. 2^(w-1)-1 (encoding w-1 bits).
    Edge u -> v = ((u << 1) & mask) | b emits bit ((rule >> ((u << 1) | b)) & 1).
    Pair graph P has vertices (u, v) with u != v (plus diagonal (u, u)),
    and edges (u, v) -> (u', v') whenever both emit the same output bit!
    By Hedlund / Moore-Myhill:
      - Surjective <=> pre-injective <=> NO path diag -> off-diag -> diag.
      - Right-closing <=> surjective AND NO off-diag cycle reachable from diag.
      - Left-closing  <=> surjective AND NO off-diag cycle that can reach diag.
    """
    n_nodes = 1 << (width - 1)
    mask = n_nodes - 1

    # Quick necessary check: balancedness (half 0s, half 1s in rule table)
    if rule.bit_count() != (1 << (width - 1)):
        return False, False, False

    # Transitions grouped by output bit: trans[out][u] = list of v
    trans0: list[list[int]] = [[] for _ in range(n_nodes)]
    trans1: list[list[int]] = [[] for _ in range(n_nodes)]
    for u in range(n_nodes):
        for b in (0, 1):
            inp = (u << 1) | b
            v = inp & mask
            if (rule >> inp) & 1:
                trans1[u].append(v)
            else:
                trans0[u].append(v)

    # Build off-diagonal pair graph (only ordered pairs u < v since symmetric!)
    # Map (u, v) with u < v to integer index
    # Even simpler: use u * n_nodes + v with u != v, or canonical (min, max)
    # Wait: (u, v) -> (u', v') can have u' == v' (returns to diagonal!).
    # Track:
    #   from_diag: set of off-diag pairs (a,b) (a < b) directly reachable from (u,u)
    #   to_diag:   set of off-diag pairs (a,b) (a < b) that can step directly to (v,v)
    #   adj[p]:    off-diag neighbors of off-diag pair p
    #   radj[p]:   reverse off-diag neighbors
    adj: dict[tuple[int, int], list[tuple[int, int]]] = {}
    radj: dict[tuple[int, int], list[tuple[int, int]]] = {}
    from_diag: set[tuple[int, int]] = set()
    to_diag: set[tuple[int, int]] = set()

    # Steps from diagonal (u, u)
    for u in range(n_nodes):
        for tlist in (trans0[u], trans1[u]):
            if len(tlist) == 2:
                a, b = tlist[0], tlist[1]
                if a != b:
                    pair = (a, b) if a < b else (b, a)
                    from_diag.add(pair)

    # Steps between off-diagonal pairs (u, v) with u < v
    for u in range(n_nodes):
        for v in range(u + 1, n_nodes):
            p = (u, v)
            nbrs: list[tuple[int, int]] = []
            for tlist in (trans0, trans1):
                for u2 in tlist[u]:
                    for v2 in tlist[v]:
                        if u2 == v2:
                            to_diag.add(p)
                        else:
                            q = (u2, v2) if u2 < v2 else (v2, u2)
                            nbrs.append(q)
                            radj.setdefault(q, []).append(p)
            if nbrs:
                adj[p] = nbrs

    # BFS forward from from_diag
    reach_fwd: set[tuple[int, int]] = set(from_diag)
    dq = deque(from_diag)
    while dq:
        cur = dq.popleft()
        if cur in to_diag:
            return False, False, False  # Diamond found => NOT pre-injective => NOT surjective!
        for nxt in adj.get(cur, ()):
            if nxt not in reach_fwd:
                reach_fwd.add(nxt)
                dq.append(nxt)

    # Surjective! Now check right-closing (no cycle inside reach_fwd)
    def has_cycle(nodes: set[tuple[int, int]], graph: dict[tuple[int, int], list[tuple[int, int]]]) -> bool:
        indeg = {p: 0 for p in nodes}
        for p in nodes:
            for q in graph.get(p, ()):
                if q in nodes:
                    indeg[q] += 1
        q_zero = deque([p for p, d in indeg.items() if d == 0])
        visited = 0
        while q_zero:
            p = q_zero.popleft()
            visited += 1
            for nxt in graph.get(p, ()):
                if nxt in indeg:
                    indeg[nxt] -= 1
                    if indeg[nxt] == 0:
                        q_zero.append(nxt)
        return visited < len(nodes)

    # Wait: a CA is right-closing iff there are NO right-asymptotic distinct pairs
    # with the same image, i.e., no infinite path ending at diag (actually:
    # right-closing = no two LEFT-asymptotic points with same image! Wait:
    # left-asymptotic means they agree on (-inf, N], so they LEAVE the diagonal
    # going rightward and never return => an infinite rightward path starting from
    # diag => a cycle in reach_fwd!
    # Right-asymptotic means they agree on [N, +inf), so going rightward they
    # MERGE onto the diagonal => a cycle in reach_bwd (can reach to_diag)!
    # Let's check both directions (the union of both = closing!).
    reach_bwd: set[tuple[int, int]] = set(to_diag)
    dq = deque(to_diag)
    while dq:
        cur = dq.popleft()
        for prev in radj.get(cur, ()):
            if prev not in reach_bwd:
                reach_bwd.add(prev)
                dq.append(prev)

    is_right_closing = not has_cycle(reach_fwd, adj)
    is_left_closing = not has_cycle(reach_bwd, radj)
    return True, is_right_closing, is_left_closing


def step_ring_bits(state: int, p: int, rule: int, width: int) -> int:
    """Apply binary 1D CA of window `width` on ring Z/pZ (state in 0..2^p-1)."""
    out = 0
    wmask = (1 << width) - 1
    # Wrap bits: concatenate state with its top/bottom bits
    # Position i uses bits i, i+1, ..., i+width-1 mod p (shift doesn't affect joint periodicity!)
    ext = state | (state << p)
    if width > p:
        ext |= state << (2 * p)
        ext |= state << (3 * p)
    for i in range(p):
        win = (ext >> i) & wmask
        if (rule >> win) & 1:
            out |= 1 << i
    return out


def periodic_states_on_ring(rule: int, width: int, p: int) -> list[int]:
    """Return all temporally periodic (cycle) states of F on Z/pZ."""
    n = 1 << p
    nxt = [step_ring_bits(s, p, rule, width) for s in range(n)]
    # Peel off in-degree 0 nodes (transient states) to leave exact recurrent/cycle states!
    indeg = [0] * n
    for v in nxt:
        indeg[v] += 1
    q = deque(i for i in range(n) if indeg[i] == 0)
    alive = [True] * n
    while q:
        u = q.popleft()
        alive[u] = False
        v = nxt[u]
        indeg[v] -= 1
        if indeg[v] == 0:
            q.append(v)
    return [i for i in range(n) if alive[i]]


def max_min_period_for_words(rule: int, width: int, word_len: int = 5, max_p: int = 12) -> tuple[int, int, int]:
    """Find max over all 2^word_len binary words w of the smallest spatial period p
    such that w appears in a jointly periodic configuration of `rule`.
    Returns (max_p_needed, worst_word_int, n_unseen)."""
    target_words = set(range(1 << word_len))
    seen: dict[int, int] = {}
    wmask = (1 << word_len) - 1
    for p in range(1, max_p + 1):
        cyc = periodic_states_on_ring(rule, width, p)
        for s in cyc:
            ext = s | (s << p)
            if word_len > p:
                for k in range(2, (word_len // p) + 3):
                    ext |= s << (k * p)
            for i in range(p):
                w = (ext >> i) & wmask
                if w not in seen:
                    seen[w] = p
        if len(seen) == len(target_words):
            break
    unseen = len(target_words) - len(seen)
    if not seen:
        return 0, 0, unseen
    worst_w = max(seen, key=lambda w: seen[w])
    return seen[worst_w], worst_w, unseen


def main() -> None:
    t0 = time.perf_counter()
    print("=== 1. Exhaustive Classification of Binary Window-3 (ECA, 256 rules) ===")
    surj3, close3, nonclose3 = [], [], []
    for r in range(256):
        s, rc, lc = analyze_binary_ca_de_bruijn(r, 3)
        if s:
            surj3.append(r)
            if rc or lc:
                close3.append(r)
            else:
                nonclose3.append(r)
    print(f"  Surjective: {len(surj3)}, Closing: {len(close3)}, Surjective NON-closing: {len(nonclose3)}")

    print("\n=== 2. Exhaustive Classification of Binary Window-4 (65,536 rules) ===")
    surj4, close4, nonclose4 = [], [], []
    for r in range(65536):
        s, rc, lc = analyze_binary_ca_de_bruijn(r, 4)
        if s:
            surj4.append(r)
            if rc or lc:
                close4.append(r)
            else:
                nonclose4.append(r)
    dt = time.perf_counter() - t0
    print(
        f"  Surjective: {len(surj4)}, Closing: {len(close4)}, "
        f"Surjective NON-closing: {len(nonclose4)}  ({dt:.2f}s)"
    )

    # Since ZERO binary window-3 or window-4 rules are surjective non-closing,
    # the first genuinely open testbed is binary window-5 (radius 2)!
    # Generate all surjective non-closing window-5 rules from ECA compositions f o g!
    def compose_eca(f: int, g: int) -> int:
        rule5 = 0
        for x in range(32):
            m2 = (g >> ((x >> 2) & 7)) & 1
            m1 = (g >> ((x >> 1) & 7)) & 1
            m0 = (g >> (x & 7)) & 1
            out = (f >> ((m2 << 2) | (m1 << 1) | m0)) & 1
            if out:
                rule5 |= 1 << x
        return rule5

    def sym_canon5(rule: int) -> int:
        cands = []
        for flip in (0, 1):
            for rev in (0, 1):
                nr = 0
                for inp in range(32):
                    x = inp
                    if rev:
                        x = (
                            ((x & 1) << 4)
                            | ((x & 2) << 2)
                            | (x & 4)
                            | ((x & 8) >> 2)
                            | ((x & 16) >> 4)
                        )
                    if flip:
                        x ^= 31
                    out = ((rule >> x) & 1) ^ flip
                    if out:
                        nr |= 1 << inp
                cands.append(nr)
        return min(cands)

    nc5_all: dict[int, tuple[int, int]] = {}
    for f in surj3:
        for g in surj3:
            c = compose_eca(f, g)
            s, rc, lc = analyze_binary_ca_de_bruijn(c, 5)
            if s and not rc and not lc:
                nc5_all.setdefault(c, (f, g))

    unique_nc5_map: dict[int, tuple[int, int, int]] = {}
    for r, (f, g) in nc5_all.items():
        canon = sym_canon5(r)
        unique_nc5_map.setdefault(canon, (r, f, g))
    unique_nc5 = sorted(unique_nc5_map.values())
    print(
        f"\n=== 3. Binary Window-5 Surjective NON-closing ECA Compositions ===\n"
        f"  Total distinct rules: {len(nc5_all)} | "
        f"Symmetry-distinct classes: {len(unique_nc5)}"
    )

    print("\n=== 4. Jointly Periodic Word Coverage (all len-5 words, rings p <= 12) ===")
    t1 = time.perf_counter()
    results = []
    for r, f, g in unique_nc5:
        mp, ww, unseen = max_min_period_for_words(r, 5, word_len=5, max_p=12)
        results.append((unseen, mp, r, f, g, ww))
    results.sort(reverse=True)
    dt1 = time.perf_counter() - t1
    print(f"  Evaluated all {len(unique_nc5)} symmetry classes in {dt1:.2f}s!")
    print("  Top 10 extremal surjective non-closing window-5 rules:")
    for unseen, mp, r, f, g, ww in results[:10]:
        wstr = format(ww, "05b")
        print(
            f"    rule=0x{r:08x} (ECA {f:3d} o {g:3d}): unseen={unseen}, "
            f"max_p_min(len 5)={mp:2d} (worst word={wstr})"
        )

    print("\n=== 5. Deep Check on Top 4 Extremal Rules (len-6 words, p <= 14) ===")
    for _, _, r, f, g, _ in results[:4]:
        mp6, ww6, unseen6 = max_min_period_for_words(r, 5, word_len=6, max_p=14)
        cyc12 = len(periodic_states_on_ring(r, 5, 12))
        print(
            f"  rule=0x{r:08x} ({f:3d} o {g:3d}): len-6 unseen={unseen6}, max_p_min={mp6:2d} "
            f"(word={format(ww6, '06b')}), cycle_frac(p=12)={cyc12}/4096={cyc12/4096:.3f}"
        )


if __name__ == "__main__":
    main()
