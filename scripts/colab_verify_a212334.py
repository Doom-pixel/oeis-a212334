import json
import time


def vp(p: int, n: int) -> int:
    if n == 0:
        return -1
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def compute_a_and_parts(p: int, r: int) -> dict:
    t0 = time.time()
    n = p ** r
    n_prev = p ** (r - 1)

    # Compute a(n) and split into Part 1 (p | k) and Part 2 (p !| k)
    t_val = 1
    a_n = 1  # k = 0 term is T(n, 0) = 1
    part1_n = 0
    part2_n = 0
    for k in range(1, n):
        num = (n - k + 1) * (n - k) * ((n + k - 1) ** 2)
        t_val = (t_val * num) // (k ** 4)
        a_n += t_val
        if k % p == 0:
            part1_n += t_val
        else:
            part2_n += t_val

    # Compute a(n_prev)
    t_prev = 1
    a_prev = 1
    for j in range(1, n_prev):
        num = (n_prev - j + 1) * (n_prev - j) * ((n_prev + j - 1) ** 2)
        t_prev = (t_prev * num) // (j ** 4)
        a_prev += t_prev

    diff = a_n - a_prev
    part1_diff = part1_n - (a_prev - 1)
    mod_exp = 3 * r + 3
    mod = p ** mod_exp
    elapsed = round(time.time() - t0, 3)

    return {
        "p": p,
        "r": r,
        "n": n,
        "n_prev": n_prev,
        "required_mod_exp": mod_exp,
        "congruence_holds": (diff % mod == 0),
        "part1_holds": (part1_diff % mod == 0),
        "part2_holds": (part2_n % mod == 0),
        "vp_diff": vp(p, diff),
        "vp_part1": vp(p, part1_diff),
        "vp_part2": vp(p, part2_n),
        "elapsed_sec": elapsed,
    }


def main():
    cases = [(p, 2) for p in [23, 29, 31, 37, 41, 43, 47]] + [(5, 4), (11, 3)]
    results = []
    for p, r in cases:
        res = compute_a_and_parts(p, r)
        results.append(res)
        assert res["congruence_holds"], f"Failed for p={p}, r={r}"
        assert res["part1_holds"], f"Part 1 failed for p={p}, r={r}"
        assert res["part2_holds"], f"Part 2 failed for p={p}, r={r}"

    payload = {
        "status": "ALL_PASSED",
        "cases": results,
    }
    print("===COLAB_JSON_START===")
    print(json.dumps(payload, indent=2))
    print("===COLAB_JSON_END===")


if __name__ == "__main__":
    main()
