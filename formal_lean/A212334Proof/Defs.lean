/-!
# OEIS A212334 — Core Definitions and Sanity Checks

Standalone Lean 4 (`v4.16.0`, zero Mathlib) definitions for:
`a(0) = 1`, `a(n) = ∑_{k=0}^{n-1} C(n, k) * C(n - 1, k) * C(n + k - 1, k)^2`.
-/

namespace A212334

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binomial coefficient via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Falling factorial `n * (n - 1) * ... * (n - k + 1)`. -/
def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => (n - k) * fallingFact n k

/-- Recursive sum over `0, 1, ..., n - 1` in `Nat`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

/-- Recursive sum over `0, 1, ..., n - 1` in `Int`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

/-- Recursive product over `0, 1, ..., n - 1` in `Int`. -/
def prodInt (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => prodInt f n * f n

/-- Individual summand `T(n, k) = C(n, k) * C(n - 1, k) * C(n + k - 1, k)^2`. -/
def T (n k : Nat) : Nat :=
  choose n k * choose (n - 1) k * (choose (n + k - 1) k) ^ 2

/-- OEIS A212334 sequence `a(n)`. -/
def a (n : Nat) : Nat :=
  if n = 0 then 1 else sumNat (fun k => T n k) n

/-- Congruence modulo `m` in `Int`: `m ∣ (x - y)`. -/
def zmodEq (m x y : Int) : Prop :=
  m ∣ (x - y)

-- Sanity checks matching OEIS A212334
theorem a_0 : a 0 = 1 := by rfl
theorem a_1 : a 1 = 1 := by decide
theorem a_2 : a 2 = 9 := by decide
theorem a_3 : a 3 = 163 := by decide
theorem a_4 : a 4 = 3593 := by decide

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    have h1 : n < k := by omega
    have h2 : n < k + 1 := by omega
    simp [choose, choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem T_zero (n : Nat) : T n 0 = 1 := by
  simp [T, choose_zero_right]

theorem sumNat_cast (f : Nat → Nat) (n : Nat) :
    (sumNat f n : Int) = sumInt (fun k => (f k : Int)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, sumInt, ih]

theorem sumInt_succ (f : Nat → Int) (n : Nat) :
    sumInt f (n + 1) = sumInt f n + f n := rfl

theorem prodInt_succ (f : Nat → Int) (n : Nat) :
    prodInt f (n + 1) = prodInt f n * f n := rfl

theorem sumInt_split_zero (f : Nat → Int) (n : Nat) (hn : 0 < n) :
    sumInt f n = f 0 + sumInt (fun k => f (k + 1)) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.succ_sub_one]
  clear hn
  induction m with
  | zero => simp [sumInt]
  | succ m ih =>
    rw [sumInt_succ, ih, sumInt_succ]
    omega

end A212334
