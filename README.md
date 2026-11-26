# A Lean 4 Proof of Peter Bala's OEIS A212334 Supercongruence Conjectures

Unconditional proof and standalone Lean 4 formalization (**`v4.16.0`, zero Mathlib, zero `sorry`, zero custom axioms**) of both supercongruence conjectures for [OEIS A212334](https://oeis.org/A212334) (listed in [FormalConjectures/OEIS/212334.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/212334.lean)). [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24567855.svg)](https://doi.org/10.5281/zenodo.24567855)

## Statements

Define $a(0) = 1$ and, for $n \ge 1$,

$$a(n) = \sum_{k=0}^{n-1} \binom{n}{k}\binom{n-1}{k}\binom{n+k-1}{k}^2.$$

The first values are $a(0) = 1$, $a(1) = 1$, $a(2) = 9$, $a(3) = 163$, $a(4) = 3593$.

1. **Conjecture 1 (`A212334.conjecture_1`)**: For every prime $p \ge 5$,
   $$a(p) \equiv 1 \pmod{p^5}.$$
2. **Conjecture 2 (`A212334.conjecture_2`, previously open)**: For every prime $p \ge 5$ and every integer $r \ge 2$,
   $$a(p^r) \equiv a(p^{r-1}) \pmod{p^{3r+3}}.$$

## Formal Lean 4 Specification & Axiom Audit

Core definitions from [`formal_lean/A212334Proof/Defs.lean`](formal_lean/A212334Proof/Defs.lean):

```lean
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def T (n k : Nat) : Nat :=
  choose n k * choose (n - 1) k * (choose (n + k - 1) k) ^ 2

def a (n : Nat) : Nat :=
  if n = 0 then 1 else sumNat (fun k => T n k) n

def zmodEq (m x y : Int) : Prop :=
  m ∣ (x - y)
```

Main theorems in [`formal_lean/A212334Proof/MainTheorems.lean`](formal_lean/A212334Proof/MainTheorems.lean):

```lean
theorem conjecture_1 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    zmodEq ((p ^ 5 : Nat) : Int) (a p : Int) 1

theorem conjecture_2 {p r : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    zmodEq ((p ^ (3 * r + 3) : Nat) : Int) (a (p ^ r) : Int) (a (p ^ (r - 1)) : Int)
```

Running `lake env lean VerifyProofs.lean` (`v4.16.0`, zero Mathlib, compiles in < 15s) prints only standard Lean kernel axioms:

```text
'A212334.conjecture_1' depends on axioms: [propext, Quot.sound]
'A212334.conjecture_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'A212334.part1_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
'A212334.part2_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
'A212334.T_exact_int_identity' depends on axioms: [propext, Quot.sound]
'A212334.T_prime_power_ratio' depends on axioms: [propext, Quot.sound]
'A212334.T_dvd_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Architecture

The proof is completely elementary and avoids hypergeometric series or non-elementary $p$-adic analysis:

1. **Exact integer product identity (`T_exact_int_identity`)**: For all $1 \le k \le n$,
   $$(k!)^4 \cdot T(n, k) = n^3 \cdot (n - k) \cdot \prod_{i=1}^{k-1} (n^2 - i^2)^2.$$
   For $n = p^r$ and $1 \le k < p^r$, this yields the $p$-adic valuation bound $p^{3(r - v_p(k))} \mid T(p^r, k)$ (`T_dvd_pow`).
2. **Part 1 (`part1_congruence`, multiples $k = pj$)**: Using the prime-power ratio identity (`T_prime_power_ratio`),
   $$\left(\prod_{\substack{1 \le i < pj \\ p \nmid i}} i^4\right) T(p^r, pj) = T(p^{r-1}, j) \prod_{\substack{1 \le i < pj \\ p \nmid i}} (i^2 - p^{2r})^2,$$
   all layers except $j = u p^{r-2}$ ($1 \le u < p$) vanish modulo $p^{3r+3}$, leaving a sum proportional to $2 p^{3r+1} H_2(p)^2$. Wolstenholme's congruence $p \mid H_2(p)$ (`H2_dvd`) gives $p^{3r+3} \mid \text{Part 1}$.
3. **Part 2 (`part2_congruence`, coprime indices $p \nmid k$)**: Writing $k = q p^{r-1} + y$ ($0 \le q < p$, $1 \le y < p^{r-1}$, $p \nmid y$) and factoring out the auxiliary block polynomial $C_r(q) \equiv 1 \pmod{p^{\min(r, 3)}}$ (`C_r_mod_p3`), the $k \leftrightarrow p^r - k$ pairing $2 H_3(p^r) \equiv -3 p^r H_4(p^r) \pmod{p^{2r}}$ (`pair_inv3_sum`) reduces $2 \cdot \text{Part 2}$ to $5 p^{4r} H_4(p^r) \pmod{p^{3r+3}}$. For $r \ge 3$, $4r \ge 3r + 3$; for $r = 2$, block reduction gives $H_4(p^2) \equiv p H_4(p) \equiv 0 \pmod{p}$, yielding $p^9 \mid 5 p^8 H_4(p^2)$ for all $p \ge 5$ (including $p = 5$).

## Repository Layout

- `formal_lean/` — Standalone Lean 4 (`v4.16.0`) formalization:
  - [`A212334Proof/Defs.lean`](formal_lean/A212334Proof/Defs.lean)
  - [`A212334Proof/ModArith.lean`](formal_lean/A212334Proof/ModArith.lean)
  - [`A212334Proof/Harmonic.lean`](formal_lean/A212334Proof/Harmonic.lean)
  - [`A212334Proof/ProductIdentity.lean`](formal_lean/A212334Proof/ProductIdentity.lean)
  - [`A212334Proof/MainTheorems.lean`](formal_lean/A212334Proof/MainTheorems.lean)
  - [`VerifyProofs.lean`](formal_lean/VerifyProofs.lean)
- `paper/` — Standalone LaTeX preprint ready for arXiv / HAL ([`bala_a212334_supercongruence.tex`](paper/bala_a212334_supercongruence.tex))
- `scripts/` — Independent Python verification scripts ([`verify_a212334.py`](scripts/verify_a212334.py), [`colab_verify_a212334.py`](scripts/colab_verify_a212334.py))
- `results/` — Exact JSON outputs ([`local_verification.json`](results/local_verification.json), [`colab_campaign_results.json`](results/colab_campaign_results.json))
- [`RESOLUTION_CONJECTURE_BALA_A212334.md`](RESOLUTION_CONJECTURE_BALA_A212334.md) — Detailed French report

## Reproduction

```bash
cd formal_lean
lake build
lake exe verify_proofs
```

```bash
python3 scripts/verify_a212334.py
```

## Computational Sharpness Checks

Exact $p$-adic valuations verified computationally up to $47^2 = 2209$, $11^3 = 1331$, and $5^4 = 625$ confirm that the exponent $3r + 3$ is sharp:

| $p$ | $r$ | $n = p^r$ | Required $3r + 3$ | $v_p(\text{Part 1})$ | $v_p(\text{Part 2})$ | $v_p(a(p^r) - a(p^{r-1}))$ |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 25 | 9 | 9 | 9 | 9 |
| 7 | 2 | 49 | 9 | 9 | 10 | 9 |
| 23 | 2 | 529 | 9 | 9 | 10 | 9 |
| 37 | 2 | 1369 | 9 | 9 | 11 | 9 |
| 47 | 2 | 2209 | 9 | 9 | 10 | 9 |
| 5 | 3 | 125 | 12 | 12 | 14 | 12 |
| 11 | 3 | 1331 | 12 | 12 | 15 | 12 |
| 5 | 4 | 625 | 15 | 15 | 19 | 15 |
