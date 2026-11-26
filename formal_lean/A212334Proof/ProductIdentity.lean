import A212334Proof.Harmonic

/-!
# Exact Integer Product Identities and p-adic Valuation of `T(n, k)`
-/

namespace A212334

theorem prodInt_congr {f g : Nat → Int} (n : Nat) (h : ∀ k, k < n → f k = g k) :
    prodInt f n = prodInt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodInt]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem prodInt_mul (f g : Nat → Int) (n : Nat) :
    prodInt (fun k => f k * g k) n = prodInt f n * prodInt g n := by
  induction n with
  | zero => simp [prodInt]
  | succ n ih =>
    simp only [prodInt, ih]
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm (prodInt g n) (f n) (g n)]

theorem prodInt_pow (f : Nat → Int) (n k : Nat) :
    prodInt (fun i => f i ^ k) n = (prodInt f n) ^ k := by
  induction k with
  | zero =>
    simp only [Int.pow_zero]
    induction n with
    | zero => rfl
    | succ n ih => simp [prodInt, ih]
  | succ k ih =>
    rw [Int.pow_succ, ← ih, ← prodInt_mul]
    apply prodInt_congr
    intro i _
    rw [Int.pow_succ]

theorem int_pow_mul (a : Int) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih => rw [Nat.mul_succ, int_pow_add, Int.pow_succ, ih]

theorem int_pow_ne_zero {a : Int} (ha : a ≠ 0) (k : Nat) : a ^ k ≠ 0 := by
  induction k with
  | zero => simp [Int.pow_zero]
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih ha

theorem fact_eq_prodInt (k : Nat) :
    (fact k : Int) = prodInt (fun i => if i = 0 then 1 else (i : Int)) (k + 1) := by
  induction k with
  | zero => simp [fact, prodInt]
  | succ k ih =>
    rw [fact, Int.natCast_mul, ih,
        prodInt_succ (fun i => if i = 0 then 1 else (i : Int)) (k + 1),
        if_neg (by omega : k + 1 ≠ 0), Int.mul_comm]

theorem fallingFact_succ_left (n k : Nat) :
    fallingFact (n + 1) (k + 1) = (n + 1) * fallingFact n k := by
  induction k generalizing n with
  | zero => simp [fallingFact]
  | succ k ih =>
    -- fallingFact (n+1) (k+2) = (n+1 - (k+1)) * fallingFact (n+1) (k+1) = (n - k) * ((n+1) * fallingFact n k)
    change (n + 1 - (k + 1)) * fallingFact (n + 1) (k + 1) = (n + 1) * ((n - k) * fallingFact n k)
    rw [ih n, show n + 1 - (k + 1) = n - k by omega]
    rw [← Nat.mul_assoc, Nat.mul_comm (n - k) (n + 1), Nat.mul_assoc]

theorem fallingFact_eq_zero_of_lt : ∀ {n k : Nat}, n < k → fallingFact n k = 0
  | _, 0, h => by omega
  | n, k + 1, h => by
    unfold fallingFact
    by_cases hkn : k < n
    · rw [fallingFact_eq_zero_of_lt (by omega : n < k)]
      simp
    · have hsub : n - k = 0 := by omega
      rw [hsub, Nat.zero_mul]

theorem choose_mul_fact (n k : Nat) :
    fact k * choose n k = fallingFact n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [fact, choose, fallingFact]
    | succ k => simp [choose, fallingFact]
  | succ n ih =>
    cases k with
    | zero => simp [fact, choose, fallingFact]
    | succ k =>
      rw [choose, Nat.mul_add]
      have h1 : fact (k + 1) * choose n k = (k + 1) * fallingFact n k := by
        rw [fact, Nat.mul_assoc, ih k]
      have h2 : fact (k + 1) * choose n (k + 1) = fallingFact n (k + 1) := ih (k + 1)
      rw [h1, h2, fallingFact_succ_left]
      by_cases hkn : k ≤ n
      · change (k + 1) * fallingFact n k + (n - k) * fallingFact n k = (n + 1) * fallingFact n k
        rw [← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]
      · have hlt : n < k := by omega
        rw [fallingFact_eq_zero_of_lt hlt, fallingFact_eq_zero_of_lt (by omega : n < k + 1)]
        simp

/-! ## Exact Integer Product Identity $(\star_{\mathbb{Z}})$ -/

theorem fallingFact_cast_sub (n k : Nat) (hkn : k ≤ n) :
    (fallingFact n k : Int) = prodInt (fun i => (n : Int) - (i : Int)) k := by
  induction k with
  | zero => simp [fallingFact, prodInt]
  | succ k ih =>
    rw [fallingFact, Int.natCast_mul, prodInt_succ, ih (by omega)]
    have hsub : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := Int.ofNat_sub (by omega)
    rw [hsub, Int.mul_comm]

theorem fallingFact_cast_add (n k : Nat) (hk : 1 ≤ k) :
    (fallingFact (n + k - 1) k : Int) =
      (n : Int) * prodInt (fun i => if i = 0 then 1 else (n : Int) + (i : Int)) k := by
  -- Proof by induction on k starting at 1: fallingFact (n+k) (k+1) = (n+k) * fallingFact (n+k-1) k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m with
  | zero =>
    simp only [Nat.add_sub_cancel, Nat.sub_zero, fallingFact, prodInt, ↓reduceIte, Int.mul_one, Nat.mul_one]
  | succ m ih =>
    rw [show n + (m + 1 + 1) - 1 = n + m + 1 by omega]
    rw [fallingFact_succ_left]
    rw [show n + m = n + (m + 1) - 1 by omega, Int.natCast_mul, ih]
    rw [prodInt_succ (fun i => if i = 0 then 1 else (n : Int) + (i : Int)) (m + 1)]
    rw [if_neg (by omega : m + 1 ≠ 0)]
    have hcast : ((n + (m + 1) - 1 + 1 : Nat) : Int) = (n : Int) + ((m + 1 : Nat) : Int) := by omega
    rw [hcast, Int.mul_comm ((n : Int) + ((m + 1 : Nat) : Int)), Int.mul_assoc (n : Int),
        Int.mul_comm (n : Int) (prodInt (fun i => if i = 0 then 1 else (n : Int) + (i : Int)) (m + 1) * ((n : Int) + ((m + 1 : Nat) : Int))),
        Int.mul_assoc (prodInt (fun i => if i = 0 then 1 else (n : Int) + (i : Int)) (m + 1))]

theorem fallingFact_sub_split_zero (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) :
    prodInt (fun i => (n : Int) - (i : Int)) k =
      (n : Int) * prodInt (fun i => if i = 0 then 1 else (n : Int) - (i : Int)) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction m with
  | zero =>
    simp only [prodInt, ↓reduceIte, Int.natCast_zero, Int.sub_zero, Int.one_mul, Int.mul_one]
  | succ m ih =>
    rw [prodInt_succ (fun i => (n : Int) - (i : Int)) (m + 1),
        prodInt_succ (fun i => if i = 0 then 1 else (n : Int) - (i : Int)) (m + 1),
        ih (by omega), if_neg (by omega : m + 1 ≠ 0), Int.mul_assoc]

theorem prodInt_neg_square_eq (n k : Nat) :
    (prodInt (fun i => if i = 0 then 1 else (n : Int) - (i : Int)) k) ^ 2 *
    (prodInt (fun i => if i = 0 then 1 else (n : Int) + (i : Int)) k) ^ 2 =
      prodInt (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - (n : Int) ^ 2) ^ 2) k := by
  rw [← prodInt_pow, ← prodInt_pow, ← prodInt_mul]
  apply prodInt_congr
  intro i _
  by_cases hi0 : i = 0
  · subst hi0; simp
  · simp only [hi0, ↓reduceIte]
    have h1 : ((n : Int) - (i : Int)) ^ 2 * ((n : Int) + (i : Int)) ^ 2 =
        (((i : Int) ^ 2 - (n : Int) ^ 2) ^ 2) := by
      have hdiff : ((n : Int) - (i : Int)) * ((n : Int) + (i : Int)) = -((i : Int) ^ 2 - (n : Int) ^ 2) := by
        rw [int_pow_two (i : Int), int_pow_two (n : Int)]
        simp only [Int.sub_mul, Int.mul_add]
        rw [Int.mul_comm (i : Int) (n : Int)]
        omega
      rw [← int_mul_pow, hdiff, int_pow_two, Int.neg_mul_neg, ← int_pow_two]
    exact h1

theorem fallingFact_sub_one_eq (n k : Nat) (hk1 : 1 ≤ k) (hkn : k < n) :
    (fallingFact (n - 1) k : Int) =
      ((n : Int) - (k : Int)) * prodInt (fun i => if i = 0 then 1 else (n : Int) - (i : Int)) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk1
  induction m with
  | zero =>
    simp only [fallingFact, prodInt, ↓reduceIte, Int.mul_one, Nat.mul_one]
    have := Int.ofNat_sub (by omega : 1 ≤ n)
    simpa using this
  | succ m ih =>
    rw [fallingFact, Int.natCast_mul, ih (by omega)]
    rw [prodInt_succ (fun i => if i = 0 then 1 else (n : Int) - (i : Int)) (m + 1)]
    rw [if_neg (by omega : m + 1 ≠ 0)]
    have h1 : ((n - 1 - (m + 1) : Nat) : Int) = (n : Int) - ((m + 1 + 1 : Nat) : Int) := by
      have := Int.ofNat_sub (by omega : m + 2 ≤ n)
      simpa [show n - 1 - (m + 1) = n - (m + 2) by omega] using this
    rw [h1, Int.mul_comm (prodInt (fun i => if i = 0 then 1 else (n : Int) - (i : Int)) (m + 1)) ((n : Int) - ((m + 1 : Nat) : Int)),
        ← Int.mul_assoc, Int.mul_comm ((n : Int) - ((m + 1 + 1 : Nat) : Int)) ((n : Int) - ((m + 1 : Nat) : Int)),
        Int.mul_assoc]

private theorem int_mul4_rearrange (F A B C : Int) :
    F * F * F * F * (A * B * (C * C)) = (F * A) * (F * B) * ((F * C) * (F * C)) := by
  calc F * F * F * F * (A * B * (C * C))
      = F * F * (F * F * (A * B * (C * C))) := by rw [Int.mul_assoc (F * F) F F, Int.mul_assoc (F * F) (F * F)]
    _ = F * F * (A * B * (F * C * (F * C))) := by
        rw [Int.mul_comm (F * F) (A * B * (C * C)), Int.mul_assoc (A * B) (C * C) (F * F)]
        rw [Int.mul_comm (C * C) (F * F), Int.mul_assoc F F (C * C), Int.mul_left_comm F C C,
            ← Int.mul_assoc F C (F * C)]
    _ = (F * A) * (F * B) * ((F * C) * (F * C)) := by
        rw [← Int.mul_assoc (F * F) (A * B), Int.mul_assoc F F (A * B), Int.mul_left_comm F A B,
            ← Int.mul_assoc F A (F * B)]

/-- Exact integer identity $(\star_{\mathbb{Z}})$:
`(k!)^4 * T(n, k) = n^3 * (n - k) * ∏_{i=1}^{k-1} (i^2 - n^2)^2` for `1 ≤ k < n`. -/
theorem T_exact_int_identity (n k : Nat) (hk1 : 1 ≤ k) (hkn : k < n) :
    ((fact k : Int) ^ 4) * (T n k : Int) =
      (n : Int) ^ 3 * ((n : Int) - (k : Int)) *
        prodInt (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - (n : Int) ^ 2) ^ 2) k := by
  have hC1 : (fact k : Int) * (choose n k : Int) =
      (n : Int) * prodInt (fun i => if i = 0 then 1 else (n : Int) - (i : Int)) k := by
    rw [← Int.natCast_mul, choose_mul_fact, fallingFact_cast_sub n k (by omega)]
    exact fallingFact_sub_split_zero n k hk1 (by omega)
  have hC2 : (fact k : Int) * (choose (n - 1) k : Int) =
      ((n : Int) - (k : Int)) * prodInt (fun i => if i = 0 then 1 else (n : Int) - (i : Int)) k := by
    rw [← Int.natCast_mul, choose_mul_fact]
    exact fallingFact_sub_one_eq n k hk1 hkn
  have hC3 : (fact k : Int) * (choose (n + k - 1) k : Int) =
      (n : Int) * prodInt (fun i => if i = 0 then 1 else (n : Int) + (i : Int)) k := by
    rw [← Int.natCast_mul, choose_mul_fact]
    exact fallingFact_cast_add n k hk1
  have hT_cast : ((fact k : Int) ^ 4) * (T n k : Int) =
      ((fact k : Int) * (choose n k : Int)) *
      ((fact k : Int) * (choose (n - 1) k : Int)) *
      ((fact k : Int) * (choose (n + k - 1) k : Int)) ^ 2 := by
    unfold T
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, int_pow_four (fact k : Int)]
    rw [int_pow_two ((fact k : Int) * (choose (n + k - 1) k : Int))]
    rw [int_pow_two (choose (n + k - 1) k : Int)]
    exact int_mul4_rearrange (fact k : Int) (choose n k : Int) (choose (n - 1) k : Int) (choose (n + k - 1) k : Int)
  rw [hT_cast, hC1, hC2, hC3]
  let P1 := prodInt (fun i => if i = 0 then 1 else (n : Int) - (i : Int)) k
  let P2 := prodInt (fun i => if i = 0 then 1 else (n : Int) + (i : Int)) k
  have hsq : ((n : Int) * P2) ^ 2 = (n : Int) ^ 2 * P2 ^ 2 := int_mul_pow (n : Int) P2 2
  rw [hsq, ← prodInt_neg_square_eq n k]
  change ((n : Int) * P1) * (((n : Int) - (k : Int)) * P1) * ((n : Int) ^ 2 * P2 ^ 2) =
    (n : Int) ^ 3 * ((n : Int) - (k : Int)) * (P1 ^ 2 * P2 ^ 2)
  rw [int_pow_two P1, int_pow_three (n : Int), int_pow_two (n : Int)]
  let N : Int := (n : Int)
  let D : Int := (n : Int) - (k : Int)
  let Q : Int := P2 ^ 2
  change (N * P1) * (D * P1) * (N * N * Q) = N * N * N * D * (P1 * P1 * Q)
  calc (N * P1) * (D * P1) * (N * N * Q)
      = N * (P1 * D * P1) * (N * N * Q) := by simp only [Int.mul_assoc]
    _ = N * (D * (P1 * P1)) * (N * N * Q) := by rw [Int.mul_comm P1 D, Int.mul_assoc D P1 P1]
    _ = N * D * (N * N * (P1 * P1 * Q)) := by
        rw [← Int.mul_assoc N D (P1 * P1), Int.mul_assoc (N * D) (P1 * P1) (N * N * Q)]
        rw [Int.mul_comm (P1 * P1) (N * N * Q), Int.mul_assoc (N * N) Q (P1 * P1), Int.mul_comm Q (P1 * P1)]
    _ = N * (N * N * D) * (P1 * P1 * Q) := by
        rw [← Int.mul_assoc (N * D) (N * N) (P1 * P1 * Q), Int.mul_assoc N D (N * N),
            Int.mul_comm D (N * N), ← Int.mul_assoc N (N * N) D]
    _ = N * N * N * D * (P1 * P1 * Q) := by simp only [Int.mul_assoc]

/-! ## Prime-Power Ratio $(\dagger_1)$ and Valuation Identity $(\dagger_2)$ -/

theorem prodInt_add_split (f : Nat → Int) (a b : Nat) :
    prodInt f (a + b) = prodInt f a * prodInt (fun m => f (a + m)) b := by
  induction b with
  | zero => simp [prodInt]
  | succ b ih =>
    rw [← Nat.add_assoc, prodInt_succ, ih, prodInt_succ, Int.mul_assoc]

theorem prodInt_split_mul_p {p : Nat} (hp : IsPrime p) (f : Nat → Int) (j : Nat) :
    prodInt f (p * j) =
      prodInt (fun t => f (p * t)) j * prodInt (fun i => if p ∣ i then 1 else f i) (p * j) := by
  induction j with
  | zero => simp [prodInt]
  | succ j ih =>
    rw [Nat.mul_succ, prodInt_add_split, ih, prodInt_add_split, prodInt_succ]
    have hblock : prodInt (fun m => f (p * j + m)) p =
        f (p * j) * prodInt (fun m => if p ∣ (p * j + m) then 1 else f (p * j + m)) p := by
      have hp_pos : 0 < p := hp.pos
      obtain ⟨pm, hpm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp_pos)
      -- Split at m = 0
      have hsplit0 : ∀ (g : Nat → Int),
          prodInt g (pm + 1) = g 0 * prodInt (fun m => g (m + 1)) pm := by
        intro g
        clear hpm hp_pos ih
        induction pm with
        | zero => simp [prodInt]
        | succ pm ihp =>
          rw [prodInt_succ, ihp, prodInt_succ, Int.mul_assoc]
      rw [hpm, hsplit0, hsplit0]
      simp only [Nat.add_zero, Nat.dvd_mul_right, ↓reduceIte, Int.one_mul]
      congr 1
      apply prodInt_congr
      intro m hm
      have hnd : ¬ p ∣ (p * j + (m + 1)) := by
        intro hd
        have hd1 : p ∣ m + 1 := nat_dvd_of_dvd_add_left (Nat.dvd_mul_right p j) hd
        rcases hd1 with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q =>
          have : p * (q + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos q)
          omega
      rw [← hpm, if_neg hnd]
    rw [hblock]
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm (prodInt (fun i => if p ∣ i then 1 else f i) (p * j)) (f (p * j))]
    rw [← prodInt_add_split (fun i => if p ∣ i then 1 else f i) (p * j) p]
    simp [prodInt, Nat.add_zero]

theorem prodInt_nonzero_const (c : Int) (j : Nat) :
    prodInt (fun t => if t = 0 then 1 else c) (j + 1) = c ^ j := by
  induction j with
  | zero => simp [prodInt, Int.pow_zero]
  | succ j ih =>
    rw [prodInt_succ (fun t => if t = 0 then 1 else c) (j + 1), ih, if_neg (by omega : j + 1 ≠ 0), Int.pow_succ]

private theorem nat_pow_pred_mul {p r : Nat} (hr : 1 ≤ r) : p ^ r = p * p ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp [Nat.pow_succ, Nat.mul_comm]

private theorem int_pow_pred_mul (p : Int) {r : Nat} (hr : 1 ≤ r) : p ^ r = p * p ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp [Int.pow_succ, Int.mul_comm]

theorem T_prime_power_ratio {p r j : Nat} (hp : IsPrime p) (hr : 2 ≤ r)
    (hj1 : 1 ≤ j) (hj2 : j < p ^ (r - 1)) :
    (prodInt (fun i => if p ∣ i then 1 else (i : Int) ^ 4) (p * j)) * (T (p ^ r) (p * j) : Int) =
      (T (p ^ (r - 1)) j : Int) *
      prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2) (p * j) := by
  have hpj_lt : p * j < p ^ r := by
    rw [nat_pow_pred_mul (by omega : 1 ≤ r)]
    exact Nat.mul_lt_mul_of_pos_left hj2 hp.pos
  have hpj_ge1 : 1 ≤ p * j := Nat.mul_pos hp.pos hj1
  have hstar_big := T_exact_int_identity (p ^ r) (p * j) hpj_ge1 hpj_lt
  have hstar_small := T_exact_int_identity (p ^ (r - 1)) j hj1 hj2
  -- Split fact (p * j) using prodInt_split_mul_p
  have hfact_pj : (fact (p * j) : Int) =
      (p : Int) ^ j * (fact j : Int) * prodInt (fun i => if p ∣ i then 1 else (i : Int)) (p * j) := by
    rw [fact_eq_prodInt (p * j)]
    rw [prodInt_succ]
    have hsp := prodInt_split_mul_p hp (fun i => if i = 0 then 1 else (i : Int)) j
    have hmul_t : prodInt (fun t => if p * t = 0 then 1 else ((p * t : Nat) : Int)) j =
        (p : Int) ^ (j - 1) * prodInt (fun t => if t = 0 then 1 else (t : Int)) j := by
      have hp_ne : p ≠ 0 := Nat.ne_of_gt hp.pos
      have heq : prodInt (fun t => if p * t = 0 then 1 else ((p * t : Nat) : Int)) j =
          prodInt (fun t => (if t = 0 then 1 else (p : Int)) * (if t = 0 then 1 else (t : Int))) j := by
        apply prodInt_congr; intro t _
        by_cases ht0 : t = 0
        · subst ht0; simp
        · have hpt : p * t ≠ 0 := Nat.mul_ne_zero hp_ne ht0
          simp [ht0, hpt, Int.natCast_mul]
      rw [heq, prodInt_mul]
      congr 1
      obtain ⟨jm, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [Nat.succ_sub_one]
      exact prodInt_nonzero_const (p : Int) jm
    have hcop : prodInt (fun i => if p ∣ i then 1 else if i = 0 then 1 else (i : Int)) (p * j) =
        prodInt (fun i => if p ∣ i then 1 else (i : Int)) (p * j) := by
      apply prodInt_congr; intro i _
      by_cases hpi : p ∣ i <;> simp [hpi]
      intro hi0; subst hi0; exact absurd (Nat.dvd_zero p) hpi
    rw [hsp, hmul_t, hcop]
    have hpj_ne : p * j ≠ 0 := by omega
    rw [if_neg hpj_ne, Int.natCast_mul]
    rw [fact_eq_prodInt j, prodInt_succ, if_neg (by omega : j ≠ 0)]
    have hp_pow_j : (p : Int) ^ (j - 1) * (p : Int) = (p : Int) ^ j := by
      rw [← Int.pow_succ, show j - 1 + 1 = j by omega]
    let Pt := prodInt (fun t => if t = 0 then 1 else (t : Int)) j
    let Pcop := prodInt (fun i => if p ∣ i then 1 else (i : Int)) (p * j)
    change ((p : Int) ^ (j - 1) * Pt * Pcop) * ((p : Int) * (j : Int)) =
      (p : Int) ^ j * (Pt * (j : Int)) * Pcop
    calc ((p : Int) ^ (j - 1) * Pt * Pcop) * ((p : Int) * (j : Int))
        = (p : Int) ^ (j - 1) * Pt * (Pcop * ((p : Int) * (j : Int))) := by rw [Int.mul_assoc]
      _ = (p : Int) ^ (j - 1) * Pt * (((p : Int) * (j : Int)) * Pcop) := by rw [Int.mul_comm Pcop]
      _ = (p : Int) ^ (j - 1) * ((p : Int) * (Pt * (j : Int))) * Pcop := by
          rw [← Int.mul_assoc, Int.mul_assoc ((p : Int) ^ (j - 1)) Pt ((p : Int) * (j : Int)),
              Int.mul_left_comm Pt (p : Int) (j : Int), ← Int.mul_assoc ((p : Int) ^ (j - 1))]
      _ = ((p : Int) ^ (j - 1) * (p : Int)) * (Pt * (j : Int)) * Pcop := by
          rw [← Int.mul_assoc ((p : Int) ^ (j - 1)) (p : Int)]
      _ = (p : Int) ^ j * (Pt * (j : Int)) * Pcop := by rw [hp_pow_j]
  have hfact_pj4 : (fact (p * j) : Int) ^ 4 =
      (p : Int) ^ (4 * j) * (fact j : Int) ^ 4 * prodInt (fun i => if p ∣ i then 1 else (i : Int) ^ 4) (p * j) := by
    rw [hfact_pj, int_mul_pow, int_mul_pow, ← int_pow_mul, Nat.mul_comm j 4, ← prodInt_pow]
    congr 1
    apply prodInt_congr; intro i _; by_cases hpi : p ∣ i <;> simp [hpi]
  have hprod_big : prodInt (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (p * j) =
      (p : Int) ^ (4 * (j - 1)) *
      prodInt (fun t => if t = 0 then 1 else ((t : Int) ^ 2 - ((p ^ (r - 1) : Nat) : Int) ^ 2) ^ 2) j *
      prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2) (p * j) := by
    rw [prodInt_split_mul_p hp _ j]
    congr 1
    · have hp_ne : p ≠ 0 := Nat.ne_of_gt hp.pos
      have hpow_r : (p : Int) ^ r = (p : Int) * (p : Int) ^ (r - 1) := int_pow_pred_mul (p : Int) (by omega)
      have heq : prodInt (fun t => if p * t = 0 then 1 else (((p * t : Nat) : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) j =
          prodInt (fun t => (if t = 0 then 1 else (p : Int) ^ 4) *
            (if t = 0 then 1 else ((t : Int) ^ 2 - ((p ^ (r - 1) : Nat) : Int) ^ 2) ^ 2)) j := by
        apply prodInt_congr; intro t _
        by_cases ht0 : t = 0
        · subst ht0; simp
        · have hpt : p * t ≠ 0 := Nat.mul_ne_zero hp_ne ht0
          simp only [ht0, hpt, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]
          rw [hpow_r, int_mul_pow, int_mul_pow, ← Int.mul_sub, int_mul_pow, ← int_pow_mul]
      rw [heq, prodInt_mul]
      congr 1
      obtain ⟨jm, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [Nat.succ_sub_one]
      have hpc := prodInt_nonzero_const ((p : Int) ^ 4) jm
      rw [← int_pow_mul] at hpc
      exact hpc
    · apply prodInt_congr; intro i _
      by_cases hpi : p ∣ i
      · simp [hpi]
      · have hi0 : i ≠ 0 := fun h => hpi (h ▸ Nat.dvd_zero p)
        simp only [hpi, hi0, ↓reduceIte, Int.natCast_pow]
        rw [← int_pow_mul, Nat.mul_comm r 2]
  have hfront : ((p ^ r : Nat) : Int) ^ 3 * (((p ^ r : Nat) : Int) - ((p * j : Nat) : Int)) =
      (p : Int) ^ 4 * (((p ^ (r - 1) : Nat) : Int) ^ 3 * (((p ^ (r - 1) : Nat) : Int) - (j : Int))) := by
    have hpow_r : ((p ^ r : Nat) : Int) = (p : Int) * ((p ^ (r - 1) : Nat) : Int) := by
      rw [nat_pow_pred_mul (by omega : 1 ≤ r), Int.natCast_mul]
    rw [hpow_r, Int.natCast_mul, int_mul_pow, ← Int.mul_sub]
    let Pr := ((p ^ (r - 1) : Nat) : Int)
    let D := Pr - (j : Int)
    calc (p : Int) ^ 3 * Pr ^ 3 * ((p : Int) * D)
        = (p : Int) ^ 3 * (p : Int) * (Pr ^ 3 * D) := by
          rw [Int.mul_assoc ((p : Int) ^ 3), Int.mul_left_comm (Pr ^ 3) (p : Int) D, ← Int.mul_assoc]
      _ = (p : Int) ^ 4 * (Pr ^ 3 * D) := by rw [← Int.pow_succ]
  have hp4j : (p : Int) ^ 4 * (p : Int) ^ (4 * (j - 1)) = (p : Int) ^ (4 * j) := by
    rw [← int_pow_add, show 4 + 4 * (j - 1) = 4 * j by omega]
  have hC_ne : (p : Int) ^ (4 * j) * (fact j : Int) ^ 4 ≠ 0 := by
    have hp_ne : (p : Int) ≠ 0 := by have := hp.pos; omega
    have hf_ne : (fact j : Int) ≠ 0 := by have := fact_pos j; omega
    exact Int.mul_ne_zero (int_pow_ne_zero hp_ne (4 * j)) (int_pow_ne_zero hf_ne 4)
  apply Int.eq_of_mul_eq_mul_left hC_ne
  calc ((p : Int) ^ (4 * j) * (fact j : Int) ^ 4) *
        (prodInt (fun i => if p ∣ i then 1 else (i : Int) ^ 4) (p * j) * (T (p ^ r) (p * j) : Int))
      = ((p : Int) ^ (4 * j) * (fact j : Int) ^ 4 *
          prodInt (fun i => if p ∣ i then 1 else (i : Int) ^ 4) (p * j)) * (T (p ^ r) (p * j) : Int) := by
          rw [← Int.mul_assoc]
    _ = ((fact (p * j) : Int) ^ 4) * (T (p ^ r) (p * j) : Int) := by rw [hfact_pj4]
    _ = ((p ^ r : Nat) : Int) ^ 3 * (((p ^ r : Nat) : Int) - ((p * j : Nat) : Int)) *
          prodInt (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (p * j) := hstar_big
    _ = ((p : Int) ^ 4 * (((p ^ (r - 1) : Nat) : Int) ^ 3 * (((p ^ (r - 1) : Nat) : Int) - (j : Int)))) *
          ((p : Int) ^ (4 * (j - 1)) *
            prodInt (fun t => if t = 0 then 1 else ((t : Int) ^ 2 - ((p ^ (r - 1) : Nat) : Int) ^ 2) ^ 2) j *
            prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2) (p * j)) := by
          rw [hfront, hprod_big]
    _ = ((p : Int) ^ 4 * (p : Int) ^ (4 * (j - 1))) *
          ((((p ^ (r - 1) : Nat) : Int) ^ 3 * (((p ^ (r - 1) : Nat) : Int) - (j : Int))) *
            prodInt (fun t => if t = 0 then 1 else ((t : Int) ^ 2 - ((p ^ (r - 1) : Nat) : Int) ^ 2) ^ 2) j) *
          prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2) (p * j) := by
          let A1 := ((p ^ (r - 1) : Nat) : Int) ^ 3 * (((p ^ (r - 1) : Nat) : Int) - (j : Int))
          let A2 := prodInt (fun t => if t = 0 then 1 else ((t : Int) ^ 2 - ((p ^ (r - 1) : Nat) : Int) ^ 2) ^ 2) j
          let A3 := prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2) (p * j)
          let P4 := (p : Int) ^ 4
          let P4j := (p : Int) ^ (4 * (j - 1))
          change (P4 * A1) * (P4j * A2 * A3) = (P4 * P4j) * (A1 * A2) * A3
          rw [← Int.mul_assoc (P4 * A1), Int.mul_assoc P4 A1 (P4j * A2), Int.mul_left_comm A1 P4j A2,
              ← Int.mul_assoc P4 P4j (A1 * A2)]
    _ = (p : Int) ^ (4 * j) * ((fact j : Int) ^ 4 * (T (p ^ (r - 1)) j : Int)) *
          prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2) (p * j) := by
          rw [hp4j, ← hstar_small]
    _ = ((p : Int) ^ (4 * j) * (fact j : Int) ^ 4) *
          ((T (p ^ (r - 1)) j : Int) *
            prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2) (p * j)) := by
          simp only [Int.mul_assoc]

theorem choose_mul_k_eq (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k * choose n k = n * choose (n - 1) (k - 1) := by
  have hf_pos : 0 < fact (k - 1) := fact_pos (k - 1)
  apply Nat.eq_of_mul_eq_mul_left hf_pos
  obtain ⟨km, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨nm, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  calc fact km * ((km + 1) * choose (nm + 1) (km + 1))
      = ((km + 1) * fact km) * choose (nm + 1) (km + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (fact km) (km + 1)]
    _ = fact (km + 1) * choose (nm + 1) (km + 1) := by rw [fact]
    _ = fallingFact (nm + 1) (km + 1) := choose_mul_fact (nm + 1) (km + 1)
    _ = (nm + 1) * fallingFact nm km := fallingFact_succ_left nm km
    _ = (nm + 1) * (fact km * choose nm km) := by rw [choose_mul_fact nm km]
    _ = fact km * ((nm + 1) * choose nm km) := by rw [Nat.mul_left_comm]

theorem choose_add_mul_k_eq (n k : Nat) (hk1 : 1 ≤ k) :
    k * choose (n + k - 1) k = n * choose (n + k - 1) (k - 1) := by
  have hf_pos : 0 < fact (k - 1) := fact_pos (k - 1)
  apply Nat.eq_of_mul_eq_mul_left hf_pos
  obtain ⟨km, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  calc fact km * ((km + 1) * choose (n + (km + 1) - 1) (km + 1))
      = ((km + 1) * fact km) * choose (n + (km + 1) - 1) (km + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (fact km) (km + 1)]
    _ = fact (km + 1) * choose (n + (km + 1) - 1) (km + 1) := by rw [fact]
    _ = fallingFact (n + (km + 1) - 1) (km + 1) := choose_mul_fact _ _
    _ = fallingFact (n + (km + 1) - 1) km * ((n + (km + 1) - 1) - km) := by
        rw [fallingFact, Nat.mul_comm]
    _ = (fact km * choose (n + (km + 1) - 1) km) * n := by
        rw [choose_mul_fact, show n + (km + 1) - 1 - km = n by omega]
    _ = fact km * (n * choose (n + (km + 1) - 1) km) := by
        rw [Nat.mul_assoc, Nat.mul_comm (choose _ km) n]

private theorem nat_mul3_rearrange (a b c d e : Nat) :
    (a * a * a) * (b * c * (d * e)) = (a * b) * c * ((a * d) * (a * e)) := by
  calc (a * a * a) * (b * c * (d * e))
      = a * (a * (a * (b * (c * (d * e))))) := by simp only [Nat.mul_assoc]
    _ = a * (b * (c * (a * (a * (d * e))))) := by
        rw [Nat.mul_left_comm a b, Nat.mul_left_comm a c, Nat.mul_left_comm a b, Nat.mul_left_comm a c]
    _ = a * (b * (c * (a * (d * (a * e))))) := by
        rw [Nat.mul_left_comm a d e]
    _ = (a * b) * c * ((a * d) * (a * e)) := by simp only [Nat.mul_assoc]

theorem T_valuation_identity (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k ^ 3 * T n k =
      n ^ 3 * choose (n - 1) (k - 1) * choose (n - 1) k * (choose (n + k - 1) (k - 1)) ^ 2 := by
  have h1 := choose_mul_k_eq n k hk1 hkn
  have h2 := choose_add_mul_k_eq n k hk1
  unfold T
  rw [Nat.pow_succ, Nat.pow_two, Nat.pow_succ n 2, Nat.pow_two n, Nat.pow_two (choose (n + k - 1) k),
      Nat.pow_two (choose (n + k - 1) (k - 1))]
  let C1 := choose n k
  let C2 := choose (n - 1) k
  let C3 := choose (n + k - 1) k
  let D1 := choose (n - 1) (k - 1)
  let D3 := choose (n + k - 1) (k - 1)
  change (k * k * k) * (C1 * C2 * (C3 * C3)) = (n * n * n) * D1 * C2 * (D3 * D3)
  calc (k * k * k) * (C1 * C2 * (C3 * C3))
      = (k * C1) * C2 * ((k * C3) * (k * C3)) := nat_mul3_rearrange k C1 C2 C3 C3
    _ = (n * D1) * C2 * ((n * D3) * (n * D3)) := by rw [h1, h2]
    _ = (n * n * n) * (D1 * C2 * (D3 * D3)) := (nat_mul3_rearrange n D1 C2 D3 D3).symm
    _ = (n * n * n) * D1 * C2 * (D3 * D3) := by simp only [Nat.mul_assoc]

theorem not_dvd_pow {p : Nat} (hp : IsPrime p) {x : Int} (hx : ¬ (p : Int) ∣ x) (k : Nat) :
    ¬ (p : Int) ∣ x ^ k := by
  induction k with
  | zero =>
    simp only [Int.pow_zero]
    intro hd; have := Int.le_of_dvd (by decide) hd; have := hp.two_le; omega
  | succ k ih =>
    rw [Int.pow_succ]
    have h := not_dvd_mul_pows hp ih hx 1 1
    have hp1 : ∀ y : Int, y ^ 1 = y := fun y => by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
    simpa [hp1] using h

theorem T_dvd_pow {p m k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkm : k < p ^ m) :
    ((p ^ (3 * (m - vp p k)) : Nat) : Int) ∣ (T (p ^ m) k : Int) := by
  have hvp := vp_spec hp (by omega : 0 < k)
  let s := vp p k
  let u := pPartFree p k
  have hk_eq : k = p ^ s * u := hvp.1
  have hu_nd : ¬ p ∣ u := hvp.2
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu_pos
    · rw [hu0, Nat.mul_zero] at hk_eq; omega
    · exact hu_pos
  have hsm : s < m := by
    apply Classical.byContradiction
    intro hms
    have hm_le_s : m ≤ s := by omega
    have hpow_le : p ^ m ≤ p ^ s := Nat.pow_le_pow_right hp.pos hm_le_s
    have hps_le_k : p ^ s ≤ p ^ s * u := Nat.le_mul_of_pos_right (p ^ s) hu_pos
    omega
  have hid := T_valuation_identity (p ^ m) k hk1 (by omega)
  have hk3 : k ^ 3 = p ^ (3 * s) * u ^ 3 := by
    rw [hk_eq, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm s 3]
  have hpm3 : (p ^ m) ^ 3 = p ^ (3 * s) * p ^ (3 * (m - s)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, show 3 * s + 3 * (m - s) = m * 3 by omega]
  rw [hk3, hpm3, Nat.mul_assoc (p ^ (3 * s)) (u ^ 3), Nat.mul_assoc (p ^ (3 * s)) (p ^ (3 * (m - s)))] at hid
  simp only [Nat.mul_assoc] at hid
  have hp3s_pos : 0 < p ^ (3 * s) := Nat.pow_pos hp.pos
  have hred := Nat.eq_of_mul_eq_mul_left hp3s_pos hid
  have hz : zmodEq ((p ^ (3 * (m - s)) : Nat) : Int) ((u : Int) ^ 3 * (T (p ^ m) k : Int)) ((u : Int) ^ 3 * 0) := by
    rw [Int.mul_zero]
    refine ⟨(choose (p ^ m - 1) (k - 1) * (choose (p ^ m - 1) k * choose (p ^ m + k - 1) (k - 1) ^ 2) : Nat), ?_⟩
    rw [Int.sub_zero, ← Int.natCast_pow, ← Int.natCast_mul, ← Int.natCast_mul]
    exact congrArg Int.ofNat hred
  have hu3_nd : ¬ (p : Int) ∣ (u : Int) ^ 3 := by
    have hu_int : ¬ (p : Int) ∣ (u : Int) := fun h => hu_nd (Int.ofNat_dvd.mp h)
    exact not_dvd_pow hp hu_int 3
  have hres := zmodEq_cancel_coprime hp (3 * (m - s)) hu3_nd hz
  simpa [zmodEq, Int.sub_zero] using hres

theorem not_dvd_prodInt {p : Nat} (hp : IsPrime p) (f : Nat → Int) (n : Nat)
    (hf : ∀ i, i < n → ¬ (p : Int) ∣ f i) : ¬ (p : Int) ∣ prodInt f n := by
  induction n with
  | zero =>
    simp only [prodInt]
    intro hd
    have := Int.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  | succ n ih =>
    rw [prodInt_succ]
    have ih' := ih (fun i hi => hf i (by omega))
    have hfn := hf n (by omega)
    have h := not_dvd_mul_pows hp ih' hfn 1 1
    have hp1 : ∀ x : Int, x ^ 1 = x := fun x => by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
    simpa [hp1] using h

theorem T_prime_power_congr_step {p m j : Nat} (hp : IsPrime p) (hm : 2 ≤ m)
    (hj1 : 1 ≤ j) (hj2 : j < p ^ (m - 1)) :
    zmodEq ((p ^ (2 * m) : Nat) : Int) (T (p ^ m) (p * j) : Int) (T (p ^ (m - 1)) j : Int) := by
  have hratio := T_prime_power_ratio hp hm hj1 hj2
  let Pcop := prodInt (fun i => if p ∣ i then 1 else (i : Int) ^ 4) (p * j)
  have hPcop_nd : ¬ (p : Int) ∣ Pcop := by
    apply not_dvd_prodInt hp
    intro i _
    by_cases hpi : p ∣ i
    · simp only [hpi, ↓reduceIte]
      intro hd; have := Int.le_of_dvd (by decide) hd; have := hp.two_le; omega
    · simp only [hpi, ↓reduceIte]
      have hi_int : ¬ (p : Int) ∣ (i : Int) := fun h => hpi (Int.ofNat_dvd.mp h)
      exact not_dvd_pow hp hi_int 4
  apply zmodEq_cancel_coprime hp (2 * m) hPcop_nd
  change zmodEq ((p ^ (2 * m) : Nat) : Int) (Pcop * (T (p ^ m) (p * j) : Int)) (Pcop * (T (p ^ (m - 1)) j : Int))
  rw [hratio, Int.mul_comm Pcop (T (p ^ (m - 1)) j : Int)]
  apply zmodEq_mul_left
  apply zmodEq_prodInt
  intro i _
  by_cases hpi : p ∣ i
  · simp [hpi, zmodEq_refl]
  · simp only [hpi, ↓reduceIte]
    have hsub : zmodEq ((p ^ (2 * m) : Nat) : Int) ((i : Int) ^ 2 - (p : Int) ^ (2 * m)) ((i : Int) ^ 2) := by
      refine ⟨-1, ?_⟩
      rw [Int.natCast_pow]
      omega
    have hsq := zmodEq_pow 2 hsub
    rw [← int_pow_mul, show 2 * 2 = 4 by rfl] at hsq
    exact hsq

theorem T_top_mod_p4 {p r u E : Nat} (hp : IsPrime p) (hr : 2 ≤ r)
    (hu1 : 1 ≤ u) (hup : u < p) (hE : 4 ≤ E) :
    zmodEq ((p ^ 4 : Nat) : Int)
      (T (p ^ (r - 1)) (u * p ^ (r - 2)) : Int)
      (-(p : Int) ^ 3 * invMod p E u ^ 3) := by
  have hstep : ∀ s, zmodEq ((p ^ 4 : Nat) : Int) (T (p ^ (s + 1)) (u * p ^ s) : Int) (T p u : Int) := by
    intro s
    induction s with
    | zero => simp [Nat.pow_one, zmodEq_refl]
    | succ s ih =>
      have hj1 : 1 ≤ u * p ^ s := Nat.mul_pos hu1 (Nat.pow_pos hp.pos)
      have hj2 : u * p ^ s < p ^ (s + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (p ^ s) p]
        exact Nat.mul_lt_mul_of_pos_right hup (Nat.pow_pos hp.pos)
      have hcs := T_prime_power_congr_step hp (by omega : 2 ≤ s + 2) hj1 (by simpa using hj2)
      have hdvd : ((p ^ 4 : Nat) : Int) ∣ ((p ^ (2 * (s + 2)) : Nat) : Int) :=
        Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
      have hcs4 := zmodEq_of_dvd hdvd hcs
      have heq_mul : p * (u * p ^ s) = u * p ^ (s + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (p ^ s) p, ← Nat.mul_assoc, Nat.mul_comm p u, Nat.mul_assoc]
      rw [heq_mul] at hcs4
      exact zmodEq_trans hcs4 ih
  have h1 := hstep (r - 2)
  rw [show r - 2 + 1 = r - 1 by omega] at h1
  have hpu := T_exact_int_identity p u hu1 hup
  let P_u := prodInt (fun i => if i = 0 then 1 else (i : Int) ^ 4) u
  have hP_nd : ¬ (p : Int) ∣ P_u := by
    apply not_dvd_prodInt hp
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte]
      intro hd; have := Int.le_of_dvd (by decide) hd; have := hp.two_le; omega
    · simp only [hi0, ↓reduceIte]
      have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have hi_lt_p : i < p := by omega
      have hi_nd : ¬ (p : Int) ∣ (i : Int) := not_int_dvd_of_lt hi_pos hi_lt_p
      exact not_dvd_pow hp hi_nd 4
  have hu_nd : ¬ (p : Int) ∣ (u : Int) := not_int_dvd_of_lt (by omega) hup
  have hfact_u4 : (fact u : Int) ^ 4 = (u : Int) ^ 4 * P_u := by
    rw [fact_eq_prodInt u, prodInt_succ, if_neg (by omega : u ≠ 0), int_mul_pow, Int.mul_comm _ ((u : Int) ^ 4)]
    congr 1
    rw [← prodInt_pow]
    apply prodInt_congr; intro i _; by_cases hi0 : i = 0 <;> simp [hi0]
  have hcongr_rhs : zmodEq ((p ^ 4 : Nat) : Int)
      ((p : Int) ^ 3 * ((p : Int) - (u : Int)) * prodInt (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - (p : Int) ^ 2) ^ 2) u)
      (-(p : Int) ^ 3 * (u : Int) * P_u) := by
    have hdiff : zmodEq (p : Int) ((p : Int) - (u : Int)) (-(u : Int)) := ⟨1, by omega⟩
    have hprod : zmodEq (p : Int)
        (prodInt (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - (p : Int) ^ 2) ^ 2) u) P_u := by
      apply zmodEq_prodInt; intro i _
      by_cases hi0 : i = 0
      · subst hi0; simp [zmodEq_refl]
      · simp only [hi0, ↓reduceIte]
        have hsq : zmodEq (p : Int) ((i : Int) ^ 2 - (p : Int) ^ 2) ((i : Int) ^ 2) := by
          refine ⟨-(p : Int), ?_⟩; rw [int_pow_two (p : Int), Int.mul_neg]; omega
        have h4 := zmodEq_pow 2 hsq
        rw [← int_pow_mul, show 2 * 2 = 4 by rfl] at h4
        exact h4
    have hmul := zmodEq_mul hdiff hprod
    have hlift := zmodEq_mul_lift (c := (p : Int) ^ 3) hmul
    have hp4_eq : (p : Int) ^ 3 * (p : Int) = ((p ^ 4 : Nat) : Int) := by
      rw [Int.natCast_pow, ← Int.pow_succ]
    rw [hp4_eq] at hlift
    simpa [Int.mul_assoc, Int.mul_neg, Int.neg_mul] using hlift
  have hTpu_eq : zmodEq ((p ^ 4 : Nat) : Int)
      ((u : Int) ^ 4 * P_u * (T p u : Int)) (-(p : Int) ^ 3 * (u : Int) * P_u) := by
    rw [← hfact_u4, hpu]
    exact hcongr_rhs
  have hTpu_u : zmodEq ((p ^ 4 : Nat) : Int)
      ((u : Int) ^ 4 * (T p u : Int)) (-(p : Int) ^ 3 * (u : Int)) := by
    apply zmodEq_cancel_coprime hp 4 hP_nd
    rw [← Int.mul_assoc P_u ((u : Int) ^ 4), Int.mul_comm P_u ((u : Int) ^ 4),
        Int.mul_comm P_u (-(p : Int) ^ 3 * (u : Int))]
    exact hTpu_eq
  have hTpu_u3 : zmodEq ((p ^ 4 : Nat) : Int)
      ((u : Int) ^ 3 * (T p u : Int)) (-(p : Int) ^ 3) := by
    apply zmodEq_cancel_coprime hp 4 hu_nd
    rw [← Int.mul_assoc, Int.mul_comm (u : Int) ((u : Int) ^ 3), ← Int.pow_succ, Int.mul_comm (u : Int) (-(p : Int) ^ 3)]
    exact hTpu_u
  have hinv_u : zmodEq ((p ^ 4 : Nat) : Int) ((u : Int) * invMod p E u) 1 :=
    zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hE)) (mul_invMod_zmodEq hp E hu_nd)
  have hinv_u3 : zmodEq ((p ^ 4 : Nat) : Int) ((u : Int) ^ 3 * invMod p E u ^ 3) 1 := by
    rw [← int_mul_pow]; simpa using zmodEq_pow 3 hinv_u
  have hm := zmodEq_mul_right (c := invMod p E u ^ 3) hTpu_u3
  have hm2 : zmodEq ((p ^ 4 : Nat) : Int)
      ((invMod p E u ^ 3 * (u : Int) ^ 3) * (T p u : Int))
      (-(p : Int) ^ 3 * invMod p E u ^ 3) := by
    rw [Int.mul_assoc ((u : Int) ^ 3) (T p u : Int) (invMod p E u ^ 3),
        Int.mul_comm (T p u : Int) (invMod p E u ^ 3),
        ← Int.mul_assoc ((u : Int) ^ 3) (invMod p E u ^ 3) (T p u : Int),
        Int.mul_comm ((u : Int) ^ 3) (invMod p E u ^ 3)] at hm
    exact hm
  have hTpu_fin : zmodEq ((p ^ 4 : Nat) : Int) (T p u : Int) (-(p : Int) ^ 3 * invMod p E u ^ 3) := by
    have h1' : zmodEq ((p ^ 4 : Nat) : Int)
        (1 * (T p u : Int)) ((invMod p E u ^ 3 * (u : Int) ^ 3) * (T p u : Int)) := by
      apply zmodEq_mul_right
      rw [Int.mul_comm (invMod p E u ^ 3)]
      exact zmodEq_symm hinv_u3
    simpa [Int.one_mul] using zmodEq_trans h1' hm2
  exact zmodEq_trans h1 hTpu_fin

/-! ## Coprime-Term Congruence via $C_r(q)$ -/

theorem prodInt_split_p_any {p : Nat} (hp : IsPrime p) (f : Nat → Int) (n : Nat) (hn : 1 ≤ n) :
    prodInt f n =
      prodInt (fun s => f (p * s)) ((n - 1) / p + 1) *
      prodInt (fun t => if p ∣ t then 1 else f t) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m with
  | zero =>
    simp [prodInt, Nat.dvd_zero]
  | succ m ih =>
    rw [Nat.succ_sub_one] at ih
    rw [prodInt_succ, ih, prodInt_succ (fun t => if p ∣ t then 1 else f t) (m + 1), Nat.succ_sub_one]
    by_cases hpm : p ∣ (m + 1)
    · have hdiv : m / p + 1 = (m + 1) / p := by
        rcases hpm with ⟨k, hk⟩
        have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, Nat.mul_zero] at hk; omega
        obtain ⟨km, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
        have hm_eq : m = p * km + (p - 1) := by
          have hp_pos := hp.pos
          rw [Nat.mul_succ] at hk
          omega
        rw [hk, Nat.mul_div_cancel_left (km + 1) hp.pos, hm_eq]
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), Nat.add_zero]
      have hdiv_succ : (m + 1) / p + 1 = (m / p + 1) + 1 := by omega
      rw [hdiv_succ, prodInt_succ (fun s => f (p * s)) (m / p + 1), if_pos hpm, Int.mul_one]
      have hpm_eq : p * (m / p + 1) = m + 1 := by
        rw [hdiv]; exact Nat.mul_div_cancel' hpm
      rw [hpm_eq]
      rw [Int.mul_assoc, Int.mul_comm (prodInt (fun t => if p ∣ t then 1 else f t) (m + 1)) (f (m + 1)), ← Int.mul_assoc]
    · have hdiv : (m + 1) / p = m / p := by
        have hlt : m % p + 1 < p := by
          have hmod_lt := Nat.mod_lt m hp.pos
          have hmod_ne : m % p + 1 ≠ p := by
            intro heq
            apply hpm
            have := Nat.div_add_mod m p
            have : m + 1 = p * (m / p + 1) := by rw [Nat.mul_succ]; omega
            exact ⟨m / p + 1, this⟩
          omega
        have hm_eq : m + 1 = p * (m / p) + (m % p + 1) := by
          have := Nat.div_add_mod m p; omega
        rw [hm_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hdiv, if_neg hpm, Int.mul_assoc]

def C_r (p r q : Nat) : Nat :=
  (choose (p ^ (r - 1) - 1) q) ^ 2 * (choose (p ^ (r - 1) + q) q) ^ 2

theorem fallingFact_add_self_eq (N q : Nat) :
    (fallingFact (N + q) q : Int) =
      prodInt (fun t => if t = 0 then 1 else (N : Int) + (t : Int)) (q + 1) := by
  induction q with
  | zero => simp [fallingFact, prodInt]
  | succ q ih =>
    have hshift : (fallingFact (N + (q + 1)) (q + 1) : Int) =
        ((N : Int) + ((q + 1 : Nat) : Int)) * (fallingFact (N + q) q : Int) := by
      rw [show N + (q + 1) = (N + q) + 1 by omega, fallingFact_succ_left, Int.natCast_mul]
      simp [Int.natCast_add, Int.natCast_one, Int.add_assoc]
    rw [hshift, ih, prodInt_succ (fun t => if t = 0 then 1 else (N : Int) + (t : Int)) (q + 1),
        if_neg (by omega : q + 1 ≠ 0), Int.mul_comm]

theorem C_r_exact_identity {p r q : Nat} (hp : IsPrime p) (_hr : 2 ≤ r) (hq : q < p ^ (r - 1)) :
    ((fact q : Int) ^ 4) * (C_r p r q : Int) =
      prodInt (fun t => if t = 0 then 1 else ((t : Int) ^ 2 - ((p ^ (r - 1) : Nat) : Int) ^ 2) ^ 2) (q + 1) := by
  let N := p ^ (r - 1)
  have hN_pos : 1 ≤ N := Nat.pow_pos hp.pos
  have h1 : (fact q : Int) * (choose (N - 1) q : Int) =
      prodInt (fun t => if t = 0 then 1 else (N : Int) - (t : Int)) (q + 1) := by
    rw [← Int.natCast_mul, choose_mul_fact]
    clear hN_pos
    induction q with
    | zero => simp [fallingFact, prodInt]
    | succ q ih =>
      rw [fallingFact, Int.natCast_mul, ih (by omega),
          prodInt_succ (fun t => if t = 0 then 1 else (N : Int) - (t : Int)) (q + 1),
          if_neg (by omega : q + 1 ≠ 0)]
      have hsub' : ((N - 1 - q : Nat) : Int) = (N : Int) - ((q + 1 : Nat) : Int) := by
        rw [show N - 1 - q = N - (q + 1) by omega]
        exact Int.ofNat_sub (by omega : q + 1 ≤ N)
      rw [hsub', Int.mul_comm]
  have h2 : (fact q : Int) * (choose (N + q) q : Int) =
      prodInt (fun t => if t = 0 then 1 else (N : Int) + (t : Int)) (q + 1) := by
    rw [← Int.natCast_mul, choose_mul_fact]
    exact fallingFact_add_self_eq N q
  have hC : ((fact q : Int) ^ 4) * (C_r p r q : Int) =
      ((fact q : Int) * (choose (N - 1) q : Int)) ^ 2 * ((fact q : Int) * (choose (N + q) q : Int)) ^ 2 := by
    unfold C_r
    change ((fact q : Int) ^ 4) * (((choose (N - 1) q : Int) ^ 2) * ((choose (N + q) q : Int) ^ 2)) = _
    rw [int_pow_four (fact q : Int), int_pow_two (choose (N - 1) q : Int), int_pow_two (choose (N + q) q : Int),
        int_pow_two ((fact q : Int) * (choose (N - 1) q : Int)), int_pow_two ((fact q : Int) * (choose (N + q) q : Int))]
    let F := (fact q : Int)
    let A := (choose (N - 1) q : Int)
    let B := (choose (N + q) q : Int)
    change F * F * F * F * ((A * A) * (B * B)) = (F * A * (F * A)) * (F * B * (F * B))
    calc F * F * F * F * ((A * A) * (B * B))
        = (F * F) * (F * F * ((A * A) * (B * B))) := by
          rw [Int.mul_assoc (F * F) F F, Int.mul_assoc (F * F) (F * F) ((A * A) * (B * B))]
      _ = F * F * ((A * A) * (F * F * (B * B))) := by
          rw [Int.mul_left_comm (F * F) (A * A) (B * B)]
      _ = (F * F * (A * A)) * (F * F * (B * B)) := by rw [← Int.mul_assoc (F * F) (A * A)]
      _ = (F * A * (F * A)) * (F * B * (F * B)) := by
          have hsq_eq : ∀ x y : Int, x * x * (y * y) = x * y * (x * y) := fun x y => by
            rw [Int.mul_assoc x x (y * y), Int.mul_left_comm x y y, ← Int.mul_assoc x y (x * y)]
          rw [hsq_eq F A, hsq_eq F B]
  rw [hC, h1, h2]
  exact prodInt_neg_square_eq N (q + 1)

theorem C_2_mod_p2 {p q : Nat} (hp : IsPrime p) (hq : q < p) :
    zmodEq ((p ^ 2 : Nat) : Int) (C_r p 2 q : Int) 1 := by
  have hid := C_r_exact_identity hp (by decide : 2 ≤ 2) (by simpa [Nat.pow_one] using hq)
  rw [show 2 - 1 = 1 by rfl, Nat.pow_one] at hid
  let F := (fact q : Int) ^ 4
  have hF_nd : ¬ (p : Int) ∣ F := by
    dsimp only [F]
    rw [fact_eq_prodInt q, ← prodInt_pow]
    apply not_dvd_prodInt hp
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have h1p : (1 : Int) ^ 4 = 1 := rfl
      simp only [↓reduceIte, h1p]
      intro hd; have := Int.le_of_dvd (by decide) hd; have := hp.two_le; omega
    · simp only [ht0, ↓reduceIte]
      have ht_nd : ¬ (p : Int) ∣ (t : Int) := not_int_dvd_of_lt (by omega) (by omega)
      exact not_dvd_pow hp ht_nd 4
  apply zmodEq_cancel_coprime hp 2 hF_nd
  rw [Int.mul_one, hid]
  have hprod_eq : F = prodInt (fun t => if t = 0 then 1 else (t : Int) ^ 4) (q + 1) := by
    dsimp only [F]
    rw [fact_eq_prodInt q, ← prodInt_pow]
    apply prodInt_congr; intro t _; by_cases ht0 : t = 0 <;> simp [ht0]
  rw [hprod_eq]
  apply zmodEq_prodInt; intro t _
  by_cases ht0 : t = 0
  · subst ht0; simp [zmodEq_refl]
  · simp only [ht0, ↓reduceIte]
    have hsub : zmodEq ((p ^ 2 : Nat) : Int) ((t : Int) ^ 2 - (p : Int) ^ 2) ((t : Int) ^ 2) := by
      refine ⟨-1, ?_⟩; rw [Int.natCast_pow]; omega
    have h4 := zmodEq_pow 2 hsub
    rw [← int_pow_mul, show 2 * 2 = 4 by rfl] at h4
    exact h4

theorem C_r_step_mod_p3 {p r q : Nat} (hp : IsPrime p) (hr : 2 ≤ r) (hq : q < p ^ r) :
    zmodEq ((p ^ 3 : Nat) : Int) (C_r p (r + 1) q : Int) (C_r p r (q / p) : Int) := by
  have hid_big := C_r_exact_identity hp (by omega : 2 ≤ r + 1) (by simpa using hq)
  simp only [Nat.add_sub_cancel] at hid_big
  have hqm : q / p < p ^ (r - 1) := by
    rw [nat_pow_pred_mul (by omega : 1 ≤ r)] at hq
    exact Nat.div_lt_of_lt_mul hq
  have hid_small := C_r_exact_identity hp hr hqm
  have hfact_split : (fact q : Int) =
      (p : Int) ^ (q / p) * (fact (q / p) : Int) * prodInt (fun t => if p ∣ t then 1 else (t : Int)) (q + 1) := by
    rw [fact_eq_prodInt q]
    have hsp := prodInt_split_p_any hp (fun t => if t = 0 then 1 else (t : Int)) (q + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hsp
    have hmul_s : prodInt (fun s => if p * s = 0 then 1 else ((p * s : Nat) : Int)) (q / p + 1) =
        (p : Int) ^ (q / p) * prodInt (fun s => if s = 0 then 1 else (s : Int)) (q / p + 1) := by
      have hp_ne : p ≠ 0 := Nat.ne_of_gt hp.pos
      have heq : prodInt (fun s => if p * s = 0 then 1 else ((p * s : Nat) : Int)) (q / p + 1) =
          prodInt (fun s => (if s = 0 then 1 else (p : Int)) * (if s = 0 then 1 else (s : Int))) (q / p + 1) := by
        apply prodInt_congr; intro s _
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hps : p * s ≠ 0 := Nat.mul_ne_zero hp_ne hs0
          simp [hs0, hps, Int.natCast_mul]
      rw [heq, prodInt_mul]
      congr 1
      clear hsp hid_big hid_small hqm hq
      induction (q / p) with
      | zero => simp [prodInt, Int.pow_zero]
      | succ k ih =>
        rw [prodInt_succ (fun s => if s = 0 then 1 else (p : Int)) (k + 1), ih,
            if_neg (by omega : k + 1 ≠ 0), Int.pow_succ, Int.mul_comm]
    have hcop : prodInt (fun t => if p ∣ t then 1 else if t = 0 then 1 else (t : Int)) (q + 1) =
        prodInt (fun t => if p ∣ t then 1 else (t : Int)) (q + 1) := by
      apply prodInt_congr; intro t _
      by_cases hpt : p ∣ t <;> simp [hpt]
      intro ht0; subst ht0; exact absurd (Nat.dvd_zero p) hpt
    rw [hsp, hmul_s, hcop, ← fact_eq_prodInt (q / p), Int.mul_assoc]
  have hfact4 : (fact q : Int) ^ 4 =
      (p : Int) ^ (4 * (q / p)) * (fact (q / p) : Int) ^ 4 * prodInt (fun t => if p ∣ t then 1 else (t : Int) ^ 4) (q + 1) := by
    rw [hfact_split, int_mul_pow, int_mul_pow, ← int_pow_mul, Nat.mul_comm (q / p) 4, ← prodInt_pow]
    congr 1
    apply prodInt_congr; intro t _; by_cases hpt : p ∣ t <;> simp [hpt]
  have hprod_split : prodInt (fun t => if t = 0 then 1 else ((t : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (q + 1) =
      (p : Int) ^ (4 * (q / p)) *
      prodInt (fun s => if s = 0 then 1 else ((s : Int) ^ 2 - ((p ^ (r - 1) : Nat) : Int) ^ 2) ^ 2) (q / p + 1) *
      prodInt (fun t => if p ∣ t then 1 else ((t : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (q + 1) := by
    have hsp := prodInt_split_p_any hp (fun t => if t = 0 then 1 else ((t : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (q + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hsp
    rw [hsp]
    congr 1
    · have hp_ne : p ≠ 0 := Nat.ne_of_gt hp.pos
      have hpow_r : (p : Int) ^ r = (p : Int) * (p : Int) ^ (r - 1) := int_pow_pred_mul (p : Int) (by omega)
      have heq : prodInt (fun s => if p * s = 0 then 1 else (((p * s : Nat) : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (q / p + 1) =
          prodInt (fun s => (if s = 0 then 1 else (p : Int) ^ 4) *
            (if s = 0 then 1 else ((s : Int) ^ 2 - ((p ^ (r - 1) : Nat) : Int) ^ 2) ^ 2)) (q / p + 1) := by
        apply prodInt_congr; intro s _
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hps : p * s ≠ 0 := Nat.mul_ne_zero hp_ne hs0
          simp only [hs0, hps, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]
          rw [hpow_r, int_mul_pow, int_mul_pow, ← Int.mul_sub, int_mul_pow, ← int_pow_mul]
      rw [heq, prodInt_mul]
      congr 1
      clear hsp hid_big hid_small hfact_split hfact4 hqm hq
      induction (q / p) with
      | zero => simp [prodInt, Int.pow_zero]
      | succ k ih =>
        rw [prodInt_succ, ih, if_neg (by omega : k + 1 ≠ 0),
            show 4 * (k + 1) = 4 * k + 4 by omega, int_pow_add, Int.mul_comm]
    · apply prodInt_congr; intro t _
      by_cases hpt : p ∣ t
      · simp [hpt]
      · have ht0 : t ≠ 0 := fun h => hpt (h ▸ Nat.dvd_zero p)
        simp [hpt, ht0]
  let Pcop := prodInt (fun t => if p ∣ t then 1 else (t : Int) ^ 4) (q + 1)
  have hC_ne : (p : Int) ^ (4 * (q / p)) * (fact (q / p) : Int) ^ 4 ≠ 0 := by
    have hp_ne : (p : Int) ≠ 0 := by have := hp.pos; omega
    have hf_ne : (fact (q / p) : Int) ≠ 0 := by have := fact_pos (q / p); omega
    exact Int.mul_ne_zero (int_pow_ne_zero hp_ne (4 * (q / p))) (int_pow_ne_zero hf_ne 4)
  have hid_cancel : Pcop * (C_r p (r + 1) q : Int) =
      (C_r p r (q / p) : Int) * prodInt (fun t => if p ∣ t then 1 else ((t : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (q + 1) := by
    apply Int.eq_of_mul_eq_mul_left hC_ne
    calc ((p : Int) ^ (4 * (q / p)) * (fact (q / p) : Int) ^ 4) * (Pcop * (C_r p (r + 1) q : Int))
        = (fact q : Int) ^ 4 * (C_r p (r + 1) q : Int) := by rw [← Int.mul_assoc, hfact4]
      _ = prodInt (fun t => if t = 0 then 1 else ((t : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (q + 1) := hid_big
      _ = (p : Int) ^ (4 * (q / p)) * ((fact (q / p) : Int) ^ 4 * (C_r p r (q / p) : Int)) *
            prodInt (fun t => if p ∣ t then 1 else ((t : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (q + 1) := by
          rw [hprod_split, ← hid_small]
      _ = ((p : Int) ^ (4 * (q / p)) * (fact (q / p) : Int) ^ 4) *
            ((C_r p r (q / p) : Int) * prodInt (fun t => if p ∣ t then 1 else ((t : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (q + 1)) := by
          rw [← Int.mul_assoc ((p : Int) ^ (4 * (q / p))), Int.mul_assoc ((p : Int) ^ (4 * (q / p)) * (fact (q / p) : Int) ^ 4)]
  have hPcop_nd : ¬ (p : Int) ∣ Pcop := by
    apply not_dvd_prodInt hp
    intro t _
    by_cases hpt : p ∣ t
    · simp only [hpt, ↓reduceIte]
      intro hd; have := Int.le_of_dvd (by decide) hd; have := hp.two_le; omega
    · simp only [hpt, ↓reduceIte]
      exact not_dvd_pow hp (fun h => hpt (Int.ofNat_dvd.mp h)) 4
  apply zmodEq_cancel_coprime hp 3 hPcop_nd
  rw [hid_cancel, Int.mul_comm Pcop (C_r p r (q / p) : Int)]
  apply zmodEq_mul_left
  apply zmodEq_prodInt; intro t _
  by_cases hpt : p ∣ t
  · simp [hpt, zmodEq_refl]
  · simp only [hpt, ↓reduceIte]
    have hp3_dvd : ((p ^ 3 : Nat) : Int) ∣ ((p ^ (2 * r) : Nat) : Int) :=
      Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
    have hsub : zmodEq ((p ^ 3 : Nat) : Int) ((t : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ((t : Int) ^ 2) := by
      apply zmodEq_of_dvd hp3_dvd
      refine ⟨-1, ?_⟩
      rw [Int.natCast_pow, Int.natCast_pow, ← int_pow_mul, Nat.mul_comm r 2, int_pow_mul]
      omega
    have h4 := zmodEq_pow 2 hsub
    rw [← int_pow_mul, show 2 * 2 = 4 by rfl] at h4
    exact h4

theorem C_r_mod_p3 {p r q : Nat} (hp : IsPrime p) (hr : 2 ≤ r) (hq : q < p ^ (r - 1)) :
    zmodEq ((p ^ 3 : Nat) : Int) (C_r p r q : Int) (C_r p 2 (q / p ^ (r - 2)) : Int) := by
  obtain ⟨s, hs⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  subst hs
  induction s generalizing q with
  | zero => simp [zmodEq_refl]
  | succ s ih =>
    have hstep := C_r_step_mod_p3 hp (by omega : 2 ≤ s + 2) (by simpa using hq)
    have hqm : q / p < p ^ (s + 2 - 1) := by
      have hpow : p ^ (s + 3 - 1) = p * p ^ (s + 2 - 1) := by
        rw [show s + 3 - 1 = (s + 2 - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hq
      exact Nat.div_lt_of_lt_mul hq
    have ih' := ih (by omega) hqm
    have hdiv_eq : (q / p) / p ^ (s + 2 - 2) = q / p ^ (s + 1 + 2 - 2) := by
      rw [Nat.div_div_eq_div_mul, show s + 2 - 2 = s by omega, show s + 1 + 2 - 2 = s + 1 by omega,
          Nat.pow_succ, Nat.mul_comm]
    rw [hdiv_eq] at ih'
    exact zmodEq_trans hstep ih'

theorem T_coprime_mod_three_extra {p r k E : Nat} (hp : IsPrime p) (hr : 2 ≤ r)
    (hk1 : 1 ≤ k) (hkr : k < p ^ r) (hpk : ¬ p ∣ k) (hE : 3 ≤ E) :
    zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (T (p ^ r) k : Int)
      ((p : Int) ^ (3 * r) * (C_r p r (k / p) : Int) * ((p : Int) ^ r * invMod p E k ^ 4 - invMod p E k ^ 3)) := by
  have hstar := T_exact_int_identity (p ^ r) k hk1 hkr
  let q := k / p
  have hqm : q < p ^ (r - 1) := by
    rw [nat_pow_pred_mul (by omega : 1 ≤ r)] at hkr
    exact Nat.div_lt_of_lt_mul hkr
  have hk_sub1_div : (k - 1) / p = q := by
    dsimp [q]
    have hmod_pos : 0 < k % p := Nat.pos_of_ne_zero (fun h => hpk (Nat.dvd_of_mod_eq_zero h))
    have hk_eq : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
    have hm1 : k - 1 = p * (k / p) + (k % p - 1) := by omega
    have hdiv_lt : (k % p - 1) / p = 0 := Nat.div_eq_of_lt (by have := Nat.mod_lt k hp.pos; omega)
    rw [hm1, Nat.mul_add_div hp.pos, hdiv_lt, Nat.add_zero]
  have hfact_split : (fact k : Int) =
      (p : Int) ^ q * (fact q : Int) * (k : Int) * prodInt (fun i => if p ∣ i then 1 else (i : Int)) k := by
    rw [fact_eq_prodInt k, prodInt_succ]
    have hsp := prodInt_split_p_any hp (fun i => if i = 0 then 1 else (i : Int)) k hk1
    rw [hk_sub1_div] at hsp
    have hmul_s : prodInt (fun s => if p * s = 0 then 1 else ((p * s : Nat) : Int)) (q + 1) =
        (p : Int) ^ q * prodInt (fun s => if s = 0 then 1 else (s : Int)) (q + 1) := by
      have hp_ne : p ≠ 0 := Nat.ne_of_gt hp.pos
      have heq : prodInt (fun s => if p * s = 0 then 1 else ((p * s : Nat) : Int)) (q + 1) =
          prodInt (fun s => (if s = 0 then 1 else (p : Int)) * (if s = 0 then 1 else (s : Int))) (q + 1) := by
        apply prodInt_congr; intro s _
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hps : p * s ≠ 0 := Nat.mul_ne_zero hp_ne hs0
          simp [hs0, hps, Int.natCast_mul]
      rw [heq, prodInt_mul]
      congr 1
      clear hsp hstar hqm hk_sub1_div hkr
      induction q with
      | zero => simp [prodInt, Int.pow_zero]
      | succ m ih =>
        rw [prodInt_succ (fun s => if s = 0 then 1 else (p : Int)) (m + 1), ih,
            if_neg (by omega : m + 1 ≠ 0), Int.pow_succ, Int.mul_comm]
    have hcop : prodInt (fun i => if p ∣ i then 1 else if i = 0 then 1 else (i : Int)) k =
        prodInt (fun i => if p ∣ i then 1 else (i : Int)) k := by
      apply prodInt_congr; intro i _
      by_cases hpi : p ∣ i <;> simp [hpi]
      intro hi0; subst hi0; exact absurd (Nat.dvd_zero p) hpi
    rw [hsp, hmul_s, hcop, ← fact_eq_prodInt q, if_neg (by omega : k ≠ 0)]
    rw [Int.mul_assoc ((p : Int) ^ q * (fact q : Int)),
        Int.mul_comm (prodInt (fun i => if p ∣ i then 1 else (i : Int)) k) (k : Int),
        ← Int.mul_assoc ((p : Int) ^ q * (fact q : Int))]
  let Pcop := prodInt (fun i => if p ∣ i then 1 else (i : Int) ^ 4) k
  have hfact4 : (fact k : Int) ^ 4 =
      (p : Int) ^ (4 * q) * (fact q : Int) ^ 4 * ((k : Int) ^ 4 * Pcop) := by
    rw [hfact_split, int_mul_pow, int_mul_pow, int_mul_pow, ← int_pow_mul, Nat.mul_comm q 4, ← prodInt_pow]
    have hpc : prodInt (fun i => (if p ∣ i then 1 else (i : Int)) ^ 4) k = Pcop := by
      apply prodInt_congr; intro i _; by_cases hpi : p ∣ i <;> simp [hpi]
    rw [hpc, Int.mul_assoc ((p : Int) ^ (4 * q) * (fact q : Int) ^ 4)]
  have hprod_split : prodInt (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) k =
      (p : Int) ^ (4 * q) * ((fact q : Int) ^ 4 * (C_r p r q : Int)) *
      prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) k := by
    have hsp := prodInt_split_p_any hp (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) k hk1
    rw [hk_sub1_div] at hsp
    rw [hsp, C_r_exact_identity hp hr hqm]
    congr 1
    · have hp_ne : p ≠ 0 := Nat.ne_of_gt hp.pos
      have hpow_r : (p : Int) ^ r = (p : Int) * (p : Int) ^ (r - 1) := int_pow_pred_mul (p : Int) (by omega)
      have heq : prodInt (fun s => if p * s = 0 then 1 else (((p * s : Nat) : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) (q + 1) =
          prodInt (fun s => (if s = 0 then 1 else (p : Int) ^ 4) *
            (if s = 0 then 1 else ((s : Int) ^ 2 - ((p ^ (r - 1) : Nat) : Int) ^ 2) ^ 2)) (q + 1) := by
        apply prodInt_congr; intro s _
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hps : p * s ≠ 0 := Nat.mul_ne_zero hp_ne hs0
          simp only [hs0, hps, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]
          rw [hpow_r, int_mul_pow, int_mul_pow, ← Int.mul_sub, int_mul_pow, ← int_pow_mul]
      rw [heq, prodInt_mul]
      congr 1
      clear hsp hstar hfact_split hfact4 hqm hk_sub1_div hkr
      induction q with
      | zero => simp [prodInt, Int.pow_zero]
      | succ m ih =>
        rw [prodInt_succ (fun s => if s = 0 then 1 else (p : Int) ^ 4) (m + 1), ih,
            if_neg (by omega : m + 1 ≠ 0), show 4 * (m + 1) = 4 * m + 4 by omega, int_pow_add, Int.mul_comm]
    · apply prodInt_congr; intro i _
      by_cases hpi : p ∣ i
      · simp [hpi]
      · have hi0 : i ≠ 0 := fun h => hpi (h ▸ Nat.dvd_zero p)
        simp only [hpi, hi0, ↓reduceIte]
  have hC_ne : (p : Int) ^ (4 * q) * (fact q : Int) ^ 4 ≠ 0 := by
    have hp_ne : (p : Int) ≠ 0 := by have := hp.pos; omega
    have hf_ne : (fact q : Int) ≠ 0 := by have := fact_pos q; omega
    exact Int.mul_ne_zero (int_pow_ne_zero hp_ne (4 * q)) (int_pow_ne_zero hf_ne 4)
  have hcancel_nat : ((k : Int) ^ 4 * Pcop) * (T (p ^ r) k : Int) =
      ((p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) *
      prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) k := by
    apply Int.eq_of_mul_eq_mul_left hC_ne
    calc ((p : Int) ^ (4 * q) * (fact q : Int) ^ 4) * (((k : Int) ^ 4 * Pcop) * (T (p ^ r) k : Int))
        = (fact k : Int) ^ 4 * (T (p ^ r) k : Int) := by rw [← Int.mul_assoc, hfact4]
      _ = ((p ^ r : Nat) : Int) ^ 3 * (((p ^ r : Nat) : Int) - (k : Int)) *
            prodInt (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) k := hstar
      _ = ((p : Int) ^ (4 * q) * (fact q : Int) ^ 4) *
            (((p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) *
              prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) k) := by
          rw [hprod_split, Int.natCast_pow, ← int_pow_mul, Nat.mul_comm r 3]
          let A1 := (p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int))
          let C1 := (C_r p r q : Int)
          let Q1 := prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - ((p : Int) ^ r) ^ 2) ^ 2) k
          let P4q := (p : Int) ^ (4 * q)
          let F4 := (fact q : Int) ^ 4
          change A1 * (P4q * (F4 * C1) * Q1) = P4q * F4 * (A1 * C1 * Q1)
          rw [← Int.mul_assoc P4q F4 C1, Int.mul_assoc (P4q * F4) C1 Q1, Int.mul_left_comm A1 (P4q * F4) (C1 * Q1),
              ← Int.mul_assoc A1 C1 Q1]
  have hPcop_nd : ¬ (p : Int) ∣ Pcop := by
    apply not_dvd_prodInt hp
    intro i _
    by_cases hpi : p ∣ i
    · simp only [hpi, ↓reduceIte]
      intro hd; have := Int.le_of_dvd (by decide) hd; have := hp.two_le; omega
    · simp only [hpi, ↓reduceIte]
      exact not_dvd_pow hp (fun h => hpi (Int.ofNat_dvd.mp h)) 4
  have hmod_prod : zmodEq ((p ^ 3 : Nat) : Int)
      (prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ^ 2) k) Pcop := by
    apply zmodEq_prodInt; intro i _
    by_cases hpi : p ∣ i
    · simp [hpi, zmodEq_refl]
    · simp only [hpi, ↓reduceIte]
      have hp3_dvd : ((p ^ 3 : Nat) : Int) ∣ ((p ^ (2 * r) : Nat) : Int) :=
        Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
      have hsub : zmodEq ((p ^ 3 : Nat) : Int) ((i : Int) ^ 2 - ((p ^ r : Nat) : Int) ^ 2) ((i : Int) ^ 2) := by
        apply zmodEq_of_dvd hp3_dvd
        refine ⟨-1, ?_⟩
        rw [Int.natCast_pow, Int.natCast_pow, ← int_pow_mul, Nat.mul_comm r 2, int_pow_mul]
        omega
      have h4 := zmodEq_pow 2 hsub
      rw [← int_pow_mul, show 2 * 2 = 4 by rfl] at h4
      exact h4
  have hlift : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (((k : Int) ^ 4 * Pcop) * (T (p ^ r) k : Int))
      (((p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) * Pcop) := by
    rw [hcancel_nat]
    have hL := zmodEq_mul_lift (c := (p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) hmod_prod
    have hpow_eq : ((p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) * ((p ^ 3 : Nat) : Int) =
        ((p ^ (3 * r + 3) : Nat) : Int) * (((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) := by
      rw [Int.natCast_pow, Int.natCast_pow, int_pow_add]
      let R1 := (p : Int) ^ (3 * r)
      let R2 := (p : Int) ^ 3
      let D := ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)
      change (R1 * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) * R2 = R1 * R2 * D
      rw [Int.mul_assoc R1 ((p : Int) ^ r - (k : Int)) (C_r p r q : Int), Int.mul_assoc R1 D R2, Int.mul_comm D R2, ← Int.mul_assoc R1 R2 D]
    -- Simpler: use zmodEq_mul_lift on (p : Int)^(3*r) first, then zmodEq_mul_left!
    have hL1 := zmodEq_mul_lift (c := (p : Int) ^ (3 * r)) hmod_prod
    have hp3r3 : (p : Int) ^ (3 * r) * ((p ^ 3 : Nat) : Int) = ((p ^ (3 * r + 3) : Nat) : Int) := by
      rw [Int.natCast_pow, Int.natCast_pow, ← int_pow_add]
    rw [hp3r3] at hL1
    have hL2 := zmodEq_mul_left (c := ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) hL1
    simpa [Int.mul_assoc, Int.mul_left_comm (((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) ((p : Int) ^ (3 * r))] using hL2
  have hcancel_Pcop : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      ((k : Int) ^ 4 * (T (p ^ r) k : Int))
      ((p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) := by
    apply zmodEq_cancel_coprime hp (3 * r + 3) hPcop_nd
    rw [Int.mul_comm Pcop ((k : Int) ^ 4 * (T (p ^ r) k : Int)),
        Int.mul_comm Pcop ((p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)),
        Int.mul_assoc ((k : Int) ^ 4) (T (p ^ r) k : Int) Pcop,
        Int.mul_comm (T (p ^ r) k : Int) Pcop,
        ← Int.mul_assoc ((k : Int) ^ 4) Pcop (T (p ^ r) k : Int)]
    exact hlift
  have hk_int : ¬ (p : Int) ∣ (k : Int) := fun h => hpk (Int.ofNat_dvd.mp h)
  have hinv1 : zmodEq ((p ^ 3 : Nat) : Int) ((k : Int) * invMod p E k) 1 :=
    zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hE)) (mul_invMod_zmodEq hp E hk_int)
  have hinv4 : zmodEq ((p ^ 3 : Nat) : Int) ((k : Int) ^ 4 * invMod p E k ^ 4) 1 := by
    rw [← int_mul_pow]; simpa using zmodEq_pow 4 hinv1
  have hdvd_T : ((p ^ (3 * r) : Nat) : Int) ∣ (T (p ^ r) k : Int) := by
    have hvp0 : vp p k = 0 := by
      have := vp_spec hp (by omega : 0 < k)
      by_cases hv : vp p k = 0
      · exact hv
      · exfalso; apply hpk
        have hp_dvd : p ∣ p ^ vp p k := nat_dvd_pow_self (by omega)
        rw [this.1]
        exact Nat.dvd_trans hp_dvd (Nat.dvd_mul_right _ _)
    have htd := T_dvd_pow hp hk1 hkr
    rw [hvp0, Nat.sub_zero] at htd
    exact htd
  rcases hdvd_T with ⟨T0, hT0⟩
  have hT_mod : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (T (p ^ r) k : Int) (invMod p E k ^ 4 * ((k : Int) ^ 4 * (T (p ^ r) k : Int))) := by
    have hL := zmodEq_mul_lift (c := (p : Int) ^ (3 * r) * T0) (zmodEq_symm hinv4)
    have hp3r3 : ((p : Int) ^ (3 * r) * T0) * ((p ^ 3 : Nat) : Int) = ((p ^ (3 * r + 3) : Nat) : Int) * T0 := by
      rw [Int.natCast_pow, Int.natCast_pow, int_pow_add]
      rw [Int.mul_assoc ((p : Int) ^ (3 * r)) T0 ((p : Int) ^ 3), Int.mul_comm T0 ((p : Int) ^ 3), ← Int.mul_assoc]
    have hL' : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
        (T (p ^ r) k : Int) (((p : Int) ^ (3 * r) * T0) * ((k : Int) ^ 4 * invMod p E k ^ 4)) := by
      rw [hp3r3, ← Int.natCast_pow, ← hT0, Int.mul_one] at hL
      rw [← Int.natCast_pow, ← hT0]
      exact zmodEq_of_dvd ⟨T0, rfl⟩ hL
    have heq : ((p : Int) ^ (3 * r) * T0) * ((k : Int) ^ 4 * invMod p E k ^ 4) =
        invMod p E k ^ 4 * ((k : Int) ^ 4 * (T (p ^ r) k : Int)) := by
      rw [← Int.natCast_pow, ← hT0]
      rw [Int.mul_comm ((k : Int) ^ 4) (invMod p E k ^ 4),
          Int.mul_comm (T (p ^ r) k : Int) (invMod p E k ^ 4 * (k : Int) ^ 4),
          Int.mul_assoc (invMod p E k ^ 4) ((k : Int) ^ 4) (T (p ^ r) k : Int)]
    rw [← heq]
    exact hL'
  have hmul_inv := zmodEq_mul_left (c := invMod p E k ^ 4) hcancel_Pcop
  have hdiff_mod : zmodEq ((p ^ 3 : Nat) : Int)
      (invMod p E k ^ 4 * ((p : Int) ^ r - (k : Int)))
      ((p : Int) ^ r * invMod p E k ^ 4 - invMod p E k ^ 3) := by
    rw [Int.mul_sub, Int.mul_comm (invMod p E k ^ 4) ((p : Int) ^ r)]
    apply zmodEq_sub (zmodEq_refl _ _)
    have h4eq : invMod p E k ^ 4 * (k : Int) = ((k : Int) * invMod p E k) * invMod p E k ^ 3 := by
      rw [int_pow_four, int_pow_three, Int.mul_comm (invMod p E k * invMod p E k * invMod p E k * invMod p E k) (k : Int)]
      simp only [Int.mul_assoc]
    rw [h4eq]
    simpa [Int.one_mul] using zmodEq_mul_right (c := invMod p E k ^ 3) hinv1
  have hlift2 := zmodEq_mul_lift (c := (p : Int) ^ (3 * r) * (C_r p r q : Int)) hdiff_mod
  have hp3r3' : ((p : Int) ^ (3 * r) * (C_r p r q : Int)) * ((p ^ 3 : Nat) : Int) =
      ((p ^ (3 * r + 3) : Nat) : Int) * (C_r p r q : Int) := by
    rw [Int.natCast_pow, Int.natCast_pow, int_pow_add]
    rw [Int.mul_assoc ((p : Int) ^ (3 * r)) (C_r p r q : Int) ((p : Int) ^ 3),
        Int.mul_comm (C_r p r q : Int) ((p : Int) ^ 3), ← Int.mul_assoc]
  have hlift2' : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (invMod p E k ^ 4 * ((p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)))
      ((p : Int) ^ (3 * r) * (C_r p r q : Int) * ((p : Int) ^ r * invMod p E k ^ 4 - invMod p E k ^ 3)) := by
    have hsub := zmodEq_of_dvd ⟨(C_r p r q : Int), rfl⟩ (by rw [← hp3r3']; exact hlift2)
    have hre1 : invMod p E k ^ 4 * ((p : Int) ^ (3 * r) * ((p : Int) ^ r - (k : Int)) * (C_r p r q : Int)) =
        ((p : Int) ^ (3 * r) * (C_r p r q : Int)) * (invMod p E k ^ 4 * ((p : Int) ^ r - (k : Int))) := by
      let A := (p : Int) ^ (3 * r)
      let B := (p : Int) ^ r - (k : Int)
      let C := (C_r p r q : Int)
      let I4 := invMod p E k ^ 4
      change I4 * (A * B * C) = A * C * (I4 * B)
      rw [Int.mul_comm I4 (A * B * C), Int.mul_assoc A B C, Int.mul_comm B C, ← Int.mul_assoc A C B,
          Int.mul_assoc (A * C) B I4, Int.mul_comm B I4]
    rw [hre1]
    exact hsub
  exact zmodEq_trans hT_mod (zmodEq_trans hmul_inv hlift2')

end A212334
