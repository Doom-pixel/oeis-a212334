"""
Standalone zero-dependency verification script for OEIS A212334
(Peter Bala's supercongruences: Conjecture 1 and Conjecture 2).
"""
import json
import math
from pathlib import Path


def a(n: int) -> int:
    if n == 0:
        return 1
    return sum(
        math.comb(n, k) * math.comb(n - 1, k) * (math.comb(n + k - 1, k) ** 2)
        for k in range(n)
    )


def T(n: int, k: int) -> int:
    return math.comb(n, k) * math.comb(n - 1, k) * (math.comb(n + k - 1, k) ** 2)


def W_apery(n: int) -> int:
    """OEIS A005259 (4th-order Apéry numbers)."""
    return sum((math.comb(n, k) ** 2) * (math.comb(n + k, k) ** 2) for k in range(n + 1))


def vp(x: int, p: int) -> int:
    if x == 0:
        return 999
    x = abs(x)
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0:
            return False
    return True


def main() -> None:
    # 1. Sanity checks a(0..4)
    first_five = [a(i) for i in range(5)]
    assert first_five == [1, 1, 9, 163, 3593], f"Unexpected a(0..4): {first_five}"

    # 2. Conjecture 1: all primes 5 <= p <= 199
    conj1_results = []
    for p in range(5, 200):
        if is_prime(p):
            ap = a(p)
            rem5 = ap % (p**5)
            assert rem5 == 1, f"Conjecture 1 failed at p={p}"
            conj1_results.append({"p": p, "mod_p5": rem5, "vp_a_p_minus_1": vp(ap - 1, p)})

    # 3. Conjecture 2: prime powers (p, r) with r >= 2
    pairs = [(5, 2), (7, 2), (11, 2), (13, 2), (17, 2), (19, 2), (5, 3), (7, 3)]
    conj2_results = []
    for p, r in pairs:
        n = p**r
        m = p ** (r - 1)
        part1 = sum(T(n, p * j) - T(m, j) for j in range(m))
        part2 = sum(T(n, k) for k in range(1, n) if k % p != 0)
        total = part1 + part2
        req = 3 * r + 3
        assert total % (p**req) == 0, f"Conjecture 2 failed at p={p}, r={r}"
        conj2_results.append({
            "p": p,
            "r": r,
            "required_exp": req,
            "vp_part1": vp(part1, p),
            "vp_part2": vp(part2, p),
            "vp_total": vp(total, p),
        })

    # 4. Apery identity 12 * a(n) = W(n) + 7 * W(n - 1) for 1 <= n <= 40
    for n in range(1, 41):
        assert 12 * a(n) == W_apery(n) + 7 * W_apery(n - 1)

    out = {
        "a_0_to_4": first_five,
        "conjecture_1_primes_tested": len(conj1_results),
        "conjecture_1_all_passed": True,
        "conjecture_1_sample": conj1_results[:10],
        "conjecture_2_cases": conj2_results,
        "conjecture_2_all_passed": True,
        "apery_identity_verified_up_to": 40,
    }
    res_dir = Path(__file__).resolve().parent.parent / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    out_path = res_dir / "local_verification.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"ALL_PASSED -> {out_path}")


if __name__ == "__main__":
    main()
