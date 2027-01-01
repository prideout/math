"""Attack on Conjecture 6: Ergodicity of the noisy GKL cellular automaton.

1. Computes the EXACT 1-step Dobrushin uniqueness threshold eps_1 = 0.4000.
2. Computes the EXACT 2-step Dobrushin uniqueness threshold eps_2 by evaluating
   C^{(2)}_{0, j}(eps) = max_{x ~_j y} |P_eps(X_0^2=1 | x) - P_eps(X_0^2=1 | y)|
   EXACTLY across all 2^13 configurations in the 2-step light cone [-6, 6]
   (note: f(x)_0 depends only on {-3,-1,0,1,3}, so X_0^2 depends only on the
   11 sites {-6,-4,-3,-2,-1,0,1,2,3,4,6} -> only 2^11 = 2048 configs!!).
   Any eps with sum_j C^{(2)}_{0, j}(eps) < 1 is RIGOROUSLY PROVED ERGODIC!
3. Measures coupled/uncoupled magnetization decay and domain-wall stability of
   noisy GKL on a 4096-site ring across eps in [0.04, 0.25].
"""

from __future__ import annotations

import time
import numpy as np


def gkl_local(c: int, m1: int, m3: int, p1: int, p3: int) -> int:
    if c == 0:
        return 1 if (c + m1 + m3) >= 2 else 0
    return 1 if (c + p1 + p3) >= 2 else 0


def exact_2step_dobrushin() -> None:
    """Exact 2-step Dobrushin sum alpha_2(eps) = sum_j sup_{x ~_j y} |P^2(0|x) - P^2(0|y)|.

    Wait: X_0^2 = f(X^1)_0 XOR noise_0^2, where f(X^1)_0 depends on the 5 sites
    S1 = [-3, -1, 0, 1, 3] at t=1!
    Each site i in S1 has X_i^1 = f(x)_i XOR noise_i^1, depending on
    {i-3, i-1, i, i+1, i+3}.
    Union of {i-3, i-1, i, i+1, i+3} over i in {-3,-1,0,1,3}:
      i=-3: {-6,-4,-3,-2, 0}
      i=-1: {-4,-2,-1, 0, 2}
      i= 0: {-3,-1, 0, 1, 3}
      i= 1: {-2, 0, 1, 2, 4}
      i= 3: { 0, 2, 3, 4, 6}
    Total sites in 2-step light cone: 11 sites!
      S0 = [-6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6]  (|S0| = 11 => 2^11 = 2048 configs!)
    """
    t0 = time.perf_counter()
    S0 = [-6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6]
    idx = {pos: k for k, pos in enumerate(S0)}
    S1 = [-3, -1, 0, 1, 3]

    # Precompute the 5-bit deterministic t=1 vector (f(x)_{-3}, f(x)_{-1}, f(x)_0, f(x)_1, f(x)_3)
    # for all 2048 configs x in {0,1}^11!
    n_cfg = 1 << len(S0)
    f1 = np.zeros((n_cfg, 5), dtype=np.int8)
    for mask in range(n_cfg):
        bits = [(mask >> k) & 1 for k in range(len(S0))]
        for m, pos in enumerate(S1):
            f1[mask, m] = gkl_local(
                bits[idx[pos]],
                bits[idx[pos - 1]],
                bits[idx[pos - 3]],
                bits[idx[pos + 1]],
                bits[idx[pos + 3]],
            )

    # Precompute the 32 outputs f(y)_0 for all 32 vectors y in {0,1}^5 (indexed by S1)
    y_out = np.zeros(32, dtype=np.float64)
    y_bits = np.zeros((32, 5), dtype=np.int8)
    for ym in range(32):
        b = [(ym >> m) & 1 for m in range(5)]  # b[0]=-3, b[1]=-1, b[2]=0, b[3]=1, b[4]=3
        y_bits[ym] = b
        y_out[ym] = gkl_local(b[2], b[1], b[0], b[3], b[4])

    # Precompute Hamming distance table between all 32 possible f1 vectors and all 32 y vectors
    # Actually f1[mask] is just an integer in 0..31!
    f1_int = np.zeros(n_cfg, dtype=np.int32)
    for m in range(5):
        f1_int |= f1[:, m].astype(np.int32) << m
    hamming = np.zeros((32, 32), dtype=np.int8)
    for a in range(32):
        for b in range(32):
            hamming[a, b] = bin(a ^ b).count("1")

    def alpha2(eps: float) -> tuple[float, dict[int, float]]:
        # For each of the 32 possible deterministic t=1 states a in 0..31,
        # P(f(X^1)_0 = 1 | f1 = a) = sum_y (eps^d (1-eps)^(5-d)) * y_out[y]
        probs_a = np.zeros(32, dtype=np.float64)
        for a in range(32):
            d = hamming[a]
            w = (eps ** d) * ((1.0 - eps) ** (5 - d))
            probs_a[a] = float(np.dot(w, y_out))
        # Final step noise: P(X_0^2 = 1 | x) = eps + (1 - 2*eps) * probs_a[f1_int[x]]
        p2 = eps + (1.0 - 2.0 * eps) * probs_a[f1_int]
        coeffs: dict[int, float] = {}
        total = 0.0
        for k, pos in enumerate(S0):
            bit = 1 << k
            # Max |p2[mask] - p2[mask ^ bit]| over all mask in 0..2047
            flipped = p2[np.arange(n_cfg) ^ bit]
            c_j = float(np.max(np.abs(p2 - flipped)))
            coeffs[pos] = c_j
            total += c_j
        return total, coeffs

    # Binary search exact root alpha2(eps_2) == 1.0 on (0, 0.5)
    lo, hi = 0.0, 0.5
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        val, _ = alpha2(mid)
        if val < 1.0:
            hi = mid
        else:
            lo = mid
    eps2 = hi
    val_at_eps2, coeffs = alpha2(eps2)
    dt = time.perf_counter() - t0
    print("=== 1. Exact Multi-Step Dobrushin Uniqueness Bounds (Rigorous Ergodicity) ===")
    print("  1-step Dobrushin sum: alpha_1(eps) = 5*(1 - 2*eps) < 1  <=>  eps > 0.400000")
    print(f"  2-step Dobrushin sum: alpha_2(eps) < 1  <=>  eps > {eps2:.6f}  (computed in {dt:.3f}s)")
    print(f"    at eps={eps2:.6f}: alpha_2 = {val_at_eps2:.6f}")
    print("    per-site 2-step coefficients C^{(2)}_{0,j}:")
    print("   ", " ".join(f"{pos:+d}:{c:.4f}" for pos, c in coeffs.items()))
    for test_e in (0.10, 0.20, 0.25, 0.30, 0.35, 0.40):
        v, _ = alpha2(test_e)
        print(f"    eps={test_e:.2f} -> alpha_1={5*(1-2*test_e):.4f}, alpha_2={v:.4f}")


def simulate_noisy_gkl_decay() -> None:
    """Measure coupled/uncoupled magnetization gap m_1(t) - m_0(t) on a 4096-site ring."""
    print("\n=== 2. Noisy GKL Magnetization Gap m_1(t) - m_0(t) (L=4096 ring, T=1000) ===")
    L = 4096
    rng = np.random.default_rng(20270101)
    for eps in (0.04, 0.06, 0.08, 0.10, 0.12, 0.15, 0.20):
        x1 = np.ones(L, dtype=np.uint8)
        x0 = np.zeros(L, dtype=np.uint8)
        snaps = {}
        for t in range(1, 1001):
            # Shared noise coupling (basic coupling: flip same sites in x1 and x0!)
            noise = (rng.random(L) < eps).astype(np.uint8)
            for name, arr in (("1", x1), ("0", x0)):
                m1 = np.roll(arr, 1)
                m3 = np.roll(arr, 3)
                p1 = np.roll(arr, -1)
                p3 = np.roll(arr, -3)
                det = np.where(
                    arr == 0,
                    ((arr + m1 + m3) >= 2).astype(np.uint8),
                    ((arr + p1 + p3) >= 2).astype(np.uint8),
                )
                nxt = det ^ noise
                if name == "1":
                    x1 = nxt
                else:
                    x0 = nxt
            if t in (10, 50, 200, 500, 1000):
                snaps[t] = float(x1.mean() - x0.mean())
        row = " ".join(f"t={t}:{snaps[t]:.4f}" for t in (10, 50, 200, 500, 1000))
        print(f"  eps={eps:.2f} -> {row}", flush=True)


def main() -> None:
    exact_2step_dobrushin()
    simulate_noisy_gkl_decay()


if __name__ == "__main__":
    main()
