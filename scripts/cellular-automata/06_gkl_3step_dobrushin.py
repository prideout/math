"""Deep Push on Problem 6: Exact 3-Step (and 4-Step!) Dobrushin Uniqueness
Ergodicity Thresholds for Noisy GKL!

Exploits exact tensor factorization of the independent bit-flip noise operator
N_eps^{otimes m} on {0,1}^m:
  - 1-step cone S1 = {-3, -1, 0, 1, 3}           (|S1| =  5, 2^5  =        32)
  - 2-step cone S2 = S1 + S1                     (|S2| = 11, 2^11 =     2,048)
  - 3-step cone S3 = S2 + S1                     (|S3| = 17, 2^17 =   131,072)
  - 4-step cone S4 = S3 + S1                     (|S4| = 23, 2^23 = 8,388,608)

Given exact q_k(y) = P_eps(X_0^k = 1 | X^0_{S_k} = y) on {0,1}^{|S_k|}:
  1. Apply independent bit-flip noise along each of the |S_k| axes in O(m * 2^m)
     flops (exact, zero approximation!):
       r_k(a) = (N_eps^{otimes |S_k|} q_k)(a) = P_eps(X_0^{k+1} = 1 | f(X^0)_{S_k} = a).
  2. Pull back through the deterministic GKL map f : {0,1}^{|S_{k+1}|} -> {0,1}^{|S_k|}:
       q_{k+1}(x) = r_k(f(x)_{S_k}).
  3. Compute exact Dobrushin interdependence coefficients:
       C^{(k)}_{0, j}(eps) = max_{x in {0,1}^{|S_k|}} |q_k(x) - q_k(x ^ e_j)|,
       alpha_k(eps) = sum_{j in S_k} C^{(k)}_{0, j}(eps).
Any eps with alpha_k(eps) < 1 is RIGOROUSLY PROVED ERGODIC for noisy GKL!
"""

from __future__ import annotations

import time
import numpy as np


S1 = [-3, -1, 0, 1, 3]


def next_cone(S: list[int]) -> list[int]:
    return sorted({a + b for a in S for b in S1})


def apply_bitflip_noise_tensor(arr: np.ndarray, m: int, eps: float) -> np.ndarray:
    """Exact O(m * 2^m) application of independent Bernoulli(eps) bit-flip noise
    to a length-2^m array indexed by m-bit integers (bit k = axis k)."""
    t = arr.reshape((2,) * m).copy()
    p_stay = 1.0 - eps
    for axis in range(m):
        # Swap slices 0 and 1 along `axis`
        sl0 = [slice(None)] * m
        sl1 = [slice(None)] * m
        sl0[axis] = 0
        sl1[axis] = 1
        a0 = t[tuple(sl0)]
        a1 = t[tuple(sl1)]
        new0 = p_stay * a0 + eps * a1
        new1 = eps * a0 + p_stay * a1
        t[tuple(sl0)] = new0
        t[tuple(sl1)] = new1
    return t.reshape(1 << m)


def build_gkl_pullback(S_in: list[int], S_out: list[int]) -> np.ndarray:
    """Vectorized deterministic GKL map f : {0,1}^{|S_in|} -> {0,1}^{|S_out|}.
    Returns uint32 array `img` of length 2^{|S_in|} where bit k of img[x]
    is f(x)_{S_out[k]} (matching reshape((2,)*m) big-endian axis ordering:
    axis k corresponds to bit (m - 1 - k)!)."""
    m_in = len(S_in)
    m_out = len(S_out)
    pos_to_bit = {pos: (m_in - 1 - k) for k, pos in enumerate(S_in)}
    N = 1 << m_in
    xs = np.arange(N, dtype=np.uint32)

    def get_bit(pos: int) -> np.ndarray:
        return (xs >> pos_to_bit[pos]) & np.uint32(1)

    img = np.zeros(N, dtype=np.uint32)
    for k, pos in enumerate(S_out):
        c = get_bit(pos)
        m1 = get_bit(pos - 1)
        m3 = get_bit(pos - 3)
        p1 = get_bit(pos + 1)
        p3 = get_bit(pos + 3)
        # If c == 0: maj(0, m1, m3) = m1 & m3
        # If c == 1: maj(1, p1, p3) = p1 | p3
        out_bit = np.where(c == 0, m1 & m3, p1 | p3)
        img |= out_bit << np.uint32(m_out - 1 - k)
    return img


def dobrushin_sum(q: np.ndarray, m: int) -> tuple[float, list[float]]:
    """Exact Dobrushin sum sum_{k=0..m-1} max_x |q[x] - q[x ^ (1 << (m-1-k))]|."""
    t = q.reshape((2,) * m)
    coeffs: list[float] = []
    for axis in range(m):
        sl0 = [slice(None)] * m
        sl1 = [slice(None)] * m
        sl0[axis] = 0
        sl1[axis] = 1
        c_j = float(np.max(np.abs(t[tuple(sl0)] - t[tuple(sl1)])))
        coeffs.append(c_j)
    return sum(coeffs), coeffs


def main() -> None:
    t0 = time.perf_counter()
    S0 = [0]
    S_cones = [S0]
    for _ in range(4):
        S_cones.append(next_cone(S_cones[-1]))
    for k, S in enumerate(S_cones):
        print(f"  Cone S_{k}: |S_{k}| = {len(S):2d}  (2^|S_{k}| = {1 << len(S):>9,d})  sites={S}")

    print("\nPrecomputing exact vectorized GKL pullbacks f_{k->k-1}...", flush=True)
    pullbacks = {}
    for k in (1, 2, 3):
        tp = time.perf_counter()
        pullbacks[k] = build_gkl_pullback(S_cones[k], S_cones[k - 1])
        print(f"  Built pullback S_{k} -> S_{k-1} in {time.perf_counter()-tp:.3f}s", flush=True)

    # Exact recursive evaluator for k = 1, 2, 3
    def eval_alpha_up_to_3(eps: float) -> dict[int, tuple[float, list[float]]]:
        # q0 on S0 = [0]: P(X_0^0 = 1 | x_0) = [0.0, 1.0]
        q = np.array([0.0, 1.0], dtype=np.float64)
        res = {}
        for k in (1, 2, 3):
            # Step 1: apply noise to q (on S_{k-1}) -> Wait!
            # Order of operations in noisy GKL: deterministic f THEN independent flip noise!
            # Let's verify:
            #   X^1 = f(X^0) XOR Z^1.
            #   q_1(x) = P(X_0^1 = 1 | X^0 = x) = (N_eps q_0)(f(x)_0).
            #   q_2(x) = P(X_0^2 = 1 | X^0 = x) = E_{Z^1}[ q_1(f(x) XOR Z^1) ]
            #          = (N_eps^{otimes |S_1|} q_1)(f(x)_{S_1})!
            #   q_3(x) = E_{Z^1}[ q_2(f(x) XOR Z^1) ] = (N_eps^{otimes |S_2|} q_2)(f(x)_{S_2})!
            # YES!! EXACT!
            r = apply_bitflip_noise_tensor(q, len(S_cones[k - 1]), eps)
            q = r[pullbacks[k]]
            res[k] = dobrushin_sum(q, len(S_cones[k]))
        return res

    # Sanity check against our earlier exact 1-step (0.400000) and 2-step (0.325248)!
    chk = eval_alpha_up_to_3(0.325248)
    print(
        f"\nSanity check at eps=0.325248: "
        f"alpha_1={chk[1][0]:.6f}, alpha_2={chk[2][0]:.6f}, alpha_3={chk[3][0]:.6f}",
        flush=True,
    )
    assert abs(chk[2][0] - 1.0) < 1e-4, f"2-step mismatch: {chk[2][0]}"

    # Binary search exact 3-step Dobrushin threshold eps_3!
    t_bs = time.perf_counter()
    lo, hi = 0.0, 0.5
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        a3 = eval_alpha_up_to_3(mid)[3][0]
        if a3 < 1.0:
            hi = mid
        else:
            lo = mid
    eps3 = hi
    res3 = eval_alpha_up_to_3(eps3)
    print(
        f"\n=== EXACT 3-STEP DOBRUSHIN THRESHOLD (computed in {time.perf_counter()-t_bs:.2f}s) ==="
    )
    print(f"  1-step: alpha_1(eps) < 1  <=>  eps > 0.400000")
    print(f"  2-step: alpha_2(eps) < 1  <=>  eps > 0.325248")
    print(f"  3-step: alpha_3(eps) < 1  <=>  eps > {eps3:.6f}  (alpha_3={res3[3][0]:.6f})")
    print("  Per-site 3-step coefficients C^{(3)}_{0, j} at eps_3:")
    print(
        "   ",
        " ".join(f"{pos:+d}:{c:.4f}" for pos, c in zip(S_cones[3], res3[3][1])),
    )

    print("\n  Table of alpha_1, alpha_2, alpha_3 across eps:")
    for e in (0.15, 0.20, 0.22, 0.25, 0.27, 0.28, 0.30, 0.325248, 0.35):
        r = eval_alpha_up_to_3(e)
        print(
            f"    eps={e:.6f} -> alpha_1={r[1][0]:.4f}, alpha_2={r[2][0]:.4f}, alpha_3={r[3][0]:.4f}"
        )

    # BONUS: Can we also compute EXACT 4-step Dobrushin (|S_4| = 23, 8.39M configs) in chunks?!
    # YES!! We NEVER need to store all 2^23 values at once — we only need to compute
    # r_3 = N_eps^{otimes 17}(q_3) (length 131,072, takes 0.01s!), and then evaluate
    # max_{x in {0,1}^23} |r_3[f(x)] - r_3[f(x ^ e_j)]| in chunks of 2^19 = 524,288!
    # Wait: even better! For a SINGLE site j in S_4, flipping bit j at t=0 ONLY affects
    # at most 5 sites of f(x) in S_3 (namely {j-3, j-1, j, j+1, j+3} intersect S_3)!
    # Let's compute exact alpha_4(eps) using chunked NumPy (16 chunks of 524,288)!
    print("\n=== BONUS: Computing EXACT 4-STEP DOBRUSHIN THRESHOLD (|S_4| = 23, 8.39M configs) ===", flush=True)
    S4 = S_cones[4]
    S3 = S_cones[3]
    m4 = len(S4)
    m3 = len(S3)
    pos4_to_bit = {pos: (m4 - 1 - k) for k, pos in enumerate(S4)}
    # Check runtime for a single eps evaluation of alpha_4!
    t4_start = time.perf_counter()

    def eval_alpha4(eps: float) -> tuple[float, list[float]]:
        # First get exact q_3 and r_3 = N_eps^{otimes 17}(q_3) (float32? Use float64 for rigor!)
        q = np.array([0.0, 1.0], dtype=np.float64)
        for k in (1, 2, 3):
            r = apply_bitflip_noise_tensor(q, len(S_cones[k - 1]), eps)
            q = r[pullbacks[k]]
        r3 = apply_bitflip_noise_tensor(q, m3, eps)

        # Build q4 on all 2^23 states in 16 chunks? Better: 8.39M float64s is only 67 MB!!
        # That fits trivially in RAM and computes all 23 C^{(4)}_{0, j} in ONE pass!
        # Wait: let's build pullbacks[4] once? Actually build pullbacks[4] in uint32 = 33 MB!
        return r3  # handled below with cached pullback4

    tp4 = time.perf_counter()
    pullback4 = build_gkl_pullback(S4, S3)
    print(f"  Built exact pullback S_4 -> S_3 (8,388,608 states, 33 MB) in {time.perf_counter()-tp4:.2f}s", flush=True)

    def alpha4_exact(eps: float) -> tuple[float, list[float]]:
        q = np.array([0.0, 1.0], dtype=np.float64)
        for k in (1, 2, 3):
            r = apply_bitflip_noise_tensor(q, len(S_cones[k - 1]), eps)
            q = r[pullbacks[k]]
        r3 = apply_bitflip_noise_tensor(q, m3, eps)
        q4 = r3[pullback4]
        return dobrushin_sum(q4, m4)

    a4_at_eps3, _ = alpha4_exact(eps3)
    print(f"  At eps_3={eps3:.6f}: alpha_4 = {a4_at_eps3:.6f} (1 eval in {time.perf_counter()-t4_start:.2f}s)", flush=True)

    # Binary search eps_4 (18 iterations gives ~1e-6 precision!)
    lo4, hi4 = 0.0, eps3
    for it in range(18):
        mid = 0.5 * (lo4 + hi4)
        val4, _ = alpha4_exact(mid)
        if val4 < 1.0:
            hi4 = mid
        else:
            lo4 = mid
    eps4 = hi4
    val4_fin, coeffs4 = alpha4_exact(eps4)
    print(f"  4-step: alpha_4(eps) < 1  <=>  eps > {eps4:.6f}  (alpha_4={val4_fin:.6f})")
    print("  Per-site 4-step coefficients C^{(4)}_{0, j} at eps_4:")
    print(
        "   ",
        " ".join(f"{pos:+d}:{c:.4f}" for pos, c in zip(S4, coeffs4)),
    )
    print(f"Total runtime: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
