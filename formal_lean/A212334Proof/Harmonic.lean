import A212334Proof.ModArith

/-!
# Harmonic and Modular Power-Sum Congruences

All proofs are elementary over `Nat` and `Int` (no rationals, no primitive roots).
-/

namespace A212334

theorem int_pow_two (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero]

theorem int_pow_three (x : Int) : x ^ 3 = x * x * x := by
  simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

theorem int_pow_four (x : Int) : x ^ 4 = x * x * x * x := by
  simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

theorem int_pow_add (x : Int) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => simp [Int.pow_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

theorem int_mul_pow (a b : Int) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => simp [Int.pow_zero]
  | succ k ih =>
    rw [Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm (b ^ k) a b]

theorem nat_dvd_pow_self {p M : Nat} (hM : 1 ≤ M) : p ∣ p ^ M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [Nat.pow_succ]
  exact Nat.dvd_mul_left p (p ^ m)

theorem nat_dvd_of_dvd_add_left {d a b : Nat} (hd : d ∣ a) (hab : d ∣ a + b) : d ∣ b := by
  rcases hd with ⟨ka, hka⟩
  rcases hab with ⟨kab, hkab⟩
  refine ⟨kab - ka, ?_⟩
  rw [Nat.mul_sub_left_distrib, ← hka, ← hkab]
  omega

theorem nat_dvd_sub {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a - b := by
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  refine ⟨ka - kb, ?_⟩
  rw [Nat.mul_sub_left_distrib, ← hka, ← hkb]

/-- Sum of `0, 1, ..., n - 1`: `2 * ∑ c = n * (n - 1)`. -/
theorem two_mul_sumInt_id (n : Nat) :
    2 * sumInt (fun c => (c : Int)) n = (n : Int) * ((n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt_succ, Int.mul_add, ih]
    simp only [Int.natCast_add, Int.natCast_one]
    have h1 : (n : Int) * ((n : Int) - 1) + 2 * (n : Int) = ((n : Int) + 1) * (n : Int) := by
      rw [Int.mul_sub, Int.mul_one, Int.add_mul, Int.one_mul]
      omega
    rw [h1]
    congr 1
    omega

/-- For odd prime `p`, `p ∣ ∑_{c=0}^{p-1} c`. -/
theorem sumInt_id_dvd {p : Nat} (hp : IsPrime p) (hp_odd : p ≠ 2) :
    (p : Int) ∣ sumInt (fun c => (c : Int)) p := by
  have h2not : ¬ (p : Int) ∣ 2 := by
    intro hd
    have hd_nat : p ∣ 2 := Int.ofNat_dvd.mp hd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd_nat
    have := hp.two_le
    omega
  have hmul : zmodEq (p : Int) (2 * sumInt (fun c => (c : Int)) p) 0 := by
    rw [two_mul_sumInt_id]
    exact ⟨(p : Int) - 1, by omega⟩
  have hpow : zmodEq ((p ^ 1 : Nat) : Int) (2 * sumInt (fun c => (c : Int)) p) (2 * 0) := by
    simpa [Nat.pow_one] using hmul
  have hres := zmodEq_cancel_coprime hp 1 h2not hpow
  simpa [Nat.pow_one, zmodEq] using hres

/-- Sum of squares: `6 * ∑_{c=0}^{n-1} c^2 = n * (n - 1) * (2 * n - 1)`. -/
theorem six_mul_sumInt_sq (n : Nat) :
    6 * sumInt (fun c => (c : Int) ^ 2) n =
      (n : Int) * ((n : Int) - 1) * (2 * (n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt_succ, Int.mul_add, ih]
    simp only [Int.natCast_add, Int.natCast_one]
    let x : Int := (n : Int)
    change x * (x - 1) * (2 * x - 1) + 6 * x ^ 2 = (x + 1) * (x + 1 - 1) * (2 * (x + 1) - 1)
    have hsub : x + 1 - 1 = x := by omega
    rw [hsub, int_pow_two x]
    have hL : x * (x - 1) * (2 * x - 1) = 2 * (x * x * x) - 3 * (x * x) + x := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
      have h1 : x * (2 * x) = 2 * (x * x) := by rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
      have h2 : x * x * (2 * x) = 2 * (x * x * x) := by
        rw [Int.mul_comm (x * x) (2 * x), Int.mul_assoc 2, Int.mul_assoc x x x]
      rw [h2, h1]
      omega
    have hR : (x + 1) * x * (2 * (x + 1) - 1) = 2 * (x * x * x) + 3 * (x * x) + x := by
      have h21 : 2 * (x + 1) - 1 = 2 * x + 1 := by omega
      rw [h21]
      simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
      have h1 : x * (2 * x) = 2 * (x * x) := by rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
      have h2 : x * x * (2 * x) = 2 * (x * x * x) := by
        rw [Int.mul_comm (x * x) (2 * x), Int.mul_assoc 2, Int.mul_assoc x x x]
      rw [h2, h1]
      omega
    rw [hL, hR]
    omega

/-- For prime `p ≥ 5`, `p ∣ ∑_{c=0}^{p-1} c^2`. -/
theorem sumInt_sq_dvd {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    (p : Int) ∣ sumInt (fun c => (c : Int) ^ 2) p := by
  have h6not : ¬ (p : Int) ∣ 6 := by
    intro hd
    have hd_nat : p ∣ 6 := Int.ofNat_dvd.mp hd
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd_nat
    have h56 : p = 5 ∨ p = 6 := by omega
    rcases h56 with rfl | rfl
    · exact absurd hd_nat (by decide)
    · have := hp.2 2 (by decide)
      omega
  have hmul : zmodEq (p : Int) (6 * sumInt (fun c => (c : Int) ^ 2) p) (6 * 0) := by
    rw [six_mul_sumInt_sq, Int.mul_zero]
    refine ⟨((p : Int) - 1) * (2 * (p : Int) - 1), ?_⟩
    rw [Int.mul_assoc]
    omega
  have hpow : zmodEq ((p ^ 1 : Nat) : Int) (6 * sumInt (fun c => (c : Int) ^ 2) p) (6 * 0) := by
    simpa [Nat.pow_one] using hmul
  have hres := zmodEq_cancel_coprime hp 1 h6not hpow
  simpa [Nat.pow_one, zmodEq] using hres

/-! ## `invMod` algebraic properties -/

theorem invMod_unique {p : Nat} (hp : IsPrime p) (E : Nat) {x y : Int}
    (hx : ¬ (p : Int) ∣ x) (hxy : zmodEq ((p ^ E : Nat) : Int) (x * y) 1) :
    zmodEq ((p ^ E : Nat) : Int) y (invMod p E x) := by
  apply zmodEq_cancel_coprime hp E hx
  exact zmodEq_trans hxy (zmodEq_symm (mul_invMod_zmodEq hp E hx))

theorem invMod_neg {p : Nat} (hp : IsPrime p) (E : Nat) {x : Int}
    (hx : ¬ (p : Int) ∣ x) :
    zmodEq ((p ^ E : Nat) : Int) (invMod p E (-x)) (-invMod p E x) := by
  have hnx : ¬ (p : Int) ∣ -x := fun hd => hx (Int.dvd_neg.mp hd)
  apply zmodEq_symm
  apply invMod_unique hp E hnx
  have : (-x) * (-invMod p E x) = x * invMod p E x := Int.neg_mul_neg x (invMod p E x)
  rw [this]
  exact mul_invMod_zmodEq hp E hx

theorem invMod_mul {p : Nat} (hp : IsPrime p) (E : Nat) {a b : Int}
    (ha : ¬ (p : Int) ∣ a) (hb : ¬ (p : Int) ∣ b) :
    zmodEq ((p ^ E : Nat) : Int) (invMod p E (a * b)) (invMod p E a * invMod p E b) := by
  have hab : ¬ (p : Int) ∣ a * b := by
    intro hd
    have hnat : p ∣ a.natAbs * b.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.ofNat_dvd_left.mp hd
    rcases hp.dvd_mul hnat with h1 | h2
    · exact ha (Int.ofNat_dvd_left.mpr h1)
    · exact hb (Int.ofNat_dvd_left.mpr h2)
  apply zmodEq_symm
  apply invMod_unique hp E hab
  have h1 : (a * b) * (invMod p E a * invMod p E b) = (a * invMod p E a) * (b * invMod p E b) := by
    rw [Int.mul_assoc a b _, Int.mul_left_comm b (invMod p E a), ← Int.mul_assoc]
  rw [h1]
  simpa [Int.mul_one] using zmodEq_mul (mul_invMod_zmodEq hp E ha) (mul_invMod_zmodEq hp E hb)

theorem invMod_congr_arg {p : Nat} (hp : IsPrime p) (E : Nat) {a b : Int}
    (ha : ¬ (p : Int) ∣ a) (hab : zmodEq ((p ^ E : Nat) : Int) a b) (hE : 1 ≤ E) :
    zmodEq ((p ^ E : Nat) : Int) (invMod p E a) (invMod p E b) := by
  have hb : ¬ (p : Int) ∣ b := by
    intro hpb
    apply ha
    have hpE : (p : Int) ∣ ((p ^ E : Nat) : Int) :=
      Int.ofNat_dvd.mpr (nat_dvd_pow_self hE)
    have hsub : (p : Int) ∣ (a - b) := Int.dvd_trans hpE hab
    have : a = (a - b) + b := by omega
    rw [this]
    exact Int.dvd_add hsub hpb
  apply zmodEq_symm
  apply invMod_unique hp E ha
  have h1 : zmodEq ((p ^ E : Nat) : Int) (a * invMod p E b) (b * invMod p E b) :=
    zmodEq_mul_right hab
  exact zmodEq_trans h1 (mul_invMod_zmodEq hp E hb)

theorem invMod_pow_le {p : Nat} (hp : IsPrime p) {E1 E2 : Nat} (hE : E1 ≤ E2) {x : Int}
    (hx : ¬ (p : Int) ∣ x) :
    zmodEq ((p ^ E1 : Nat) : Int) (invMod p E2 x) (invMod p E1 x) := by
  apply invMod_unique hp E1 hx
  apply zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hE))
  exact mul_invMod_zmodEq hp E2 hx

/-! ## Coprime sums and pairing `k` with `p^M - k` -/

/-- Sum of `f k` over `0 ≤ k < p^M` skipping multiples of `p`. -/
def sumCoprime (p M : Nat) (f : Nat → Int) : Int :=
  sumInt (fun k => if p ∣ k then 0 else f k) (p ^ M)

theorem sumInt_congr {f g : Nat → Int} (n : Nat) (h : ∀ k, k < n → f k = g k) :
    sumInt f n = sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumInt_reverse_nonzero (f : Nat → Int) (N : Nat) :
    sumInt (fun k => if k = 0 then 0 else f (N - k)) N =
      sumInt (fun k => if k = 0 then 0 else f k) N := by
  cases N with
  | zero => rfl
  | succ N =>
    have hinv : ∀ m, 1 ≤ m → m ≤ N + 1 →
        sumInt (fun k => if k = 0 then 0 else f (N + 1 - k)) m +
          sumInt (fun k => if k = 0 then 0 else f k) (N + 2 - m) =
        sumInt (fun k => if k = 0 then 0 else f k) (N + 1) := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          have h0 : sumInt (fun k => if k = 0 then 0 else f (N + 1 - k)) 1 = 0 := by
            simp [sumInt]
          have hsub : N + 2 - 1 = N + 1 := by omega
          rw [h0, hsub, Int.zero_add]
        | succ m =>
          have ih' := ih (by omega) (by omega)
          have hstep : N + 2 - (m + 1) = N + 2 - (m + 2) + 1 := by omega
          rw [hstep, sumInt_succ (fun k => if k = 0 then 0 else f k)] at ih'
          rw [sumInt_succ]
          have hne : m + 1 ≠ 0 := by omega
          have hnz : N + 2 - (m + 2) ≠ 0 := by omega
          have heq : N + 1 - (m + 1) = N + 2 - (m + 2) := by omega
          have ht1 : (if m + 1 = 0 then (0 : Int) else f (N + 1 - (m + 1))) = f (N + 2 - (m + 2)) := by
            rw [if_neg hne, heq]
          have ht2 : (if N + 2 - (m + 2) = 0 then (0 : Int) else f (N + 2 - (m + 2))) = f (N + 2 - (m + 2)) := by
            rw [if_neg hnz]
          rw [ht1]
          rw [ht2] at ih'
          have hsub2 : N + 2 - (m + 1 + 1) = N + 2 - (m + 2) := by omega
          rw [hsub2]
          omega
    have hfin := hinv (N + 1) (by omega) (Nat.le_refl _)
    have h1 : N + 2 - (N + 1) = 1 := by omega
    rw [h1] at hfin
    have hs1 : sumInt (fun k => if k = 0 then 0 else f k) 1 = 0 := by simp [sumInt]
    rw [hs1, Int.add_zero] at hfin
    exact hfin

theorem sumCoprime_reverse {p M : Nat} (hM : 1 ≤ M) (f : Nat → Int) :
    sumCoprime p M (fun k => f (p ^ M - k)) = sumCoprime p M f := by
  unfold sumCoprime
  have hp_dvd : p ∣ p ^ M := nat_dvd_pow_self hM
  have h1 : sumInt (fun k => if p ∣ k then 0 else f (p ^ M - k)) (p ^ M) =
      sumInt (fun k => if k = 0 then 0 else (fun t => if p ∣ t then 0 else f t) (p ^ M - k)) (p ^ M) := by
    apply sumInt_congr
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [Nat.dvd_zero]
    · by_cases hpk : p ∣ k
      · have hsub : p ∣ p ^ M - k := nat_dvd_sub hp_dvd hpk
        simp [hk0, hpk, hsub]
      · have hsub : ¬ p ∣ p ^ M - k := by
          intro hd
          apply hpk
          have hadd : p ^ M - k + k = p ^ M := Nat.sub_add_cancel (Nat.le_of_lt hk)
          exact nat_dvd_of_dvd_add_left hd (by rw [hadd]; exact hp_dvd)
        simp [hk0, hpk, hsub]
  have h2 : sumInt (fun k => if k = 0 then 0 else (fun t => if p ∣ t then 0 else f t) k) (p ^ M) =
      sumInt (fun k => if p ∣ k then 0 else f k) (p ^ M) := by
    apply sumInt_congr
    intro k _
    by_cases hk0 : k = 0
    · subst hk0; simp [Nat.dvd_zero]
    · simp [hk0]
  rw [h1, sumInt_reverse_nonzero (fun t => if p ∣ t then 0 else f t) (p ^ M), h2]

/-- Pairing `k` with `p^M - k`: `2 * ∑ k^{-3} ≡ -3 * p^M * ∑ k^{-4} [ZMOD p^(2*M)]`. -/
theorem pair_inv3_sum {p M E : Nat} (hp : IsPrime p) (hM : 1 ≤ M) (hE : 2 * M ≤ E) :
    zmodEq ((p ^ (2 * M) : Nat) : Int)
      (2 * sumCoprime p M (fun k => invMod p E k ^ 3))
      (-3 * (p : Int) ^ M * sumCoprime p M (fun k => invMod p E k ^ 4)) := by
  have h2sum : 2 * sumCoprime p M (fun k => invMod p E k ^ 3) =
      sumCoprime p M (fun k => invMod p E (k : Int) ^ 3 + invMod p E ((p ^ M - k : Nat) : Int) ^ 3) := by
    have hrev := @sumCoprime_reverse p M hM (fun k => invMod p E (k : Int) ^ 3)
    have hadd : sumCoprime p M (fun k => invMod p E (k : Int) ^ 3) +
        sumCoprime p M (fun k => invMod p E ((p ^ M - k : Nat) : Int) ^ 3) =
        sumCoprime p M (fun k => invMod p E (k : Int) ^ 3 + invMod p E ((p ^ M - k : Nat) : Int) ^ 3) := by
      unfold sumCoprime
      rw [← sumInt_add]
      apply sumInt_congr
      intro k _
      by_cases hpk : p ∣ k <;> simp [hpk]
    rw [← hadd]
    change 2 * sumCoprime p M (fun k => invMod p E ↑k ^ 3) =
      sumCoprime p M (fun k => invMod p E ↑k ^ 3) +
        sumCoprime p M (fun k => invMod p E ↑(p ^ M - k) ^ 3)
    rw [hrev]
    omega
  have hrhs : -3 * (p : Int) ^ M * sumCoprime p M (fun k => invMod p E k ^ 4) =
      sumCoprime p M (fun k => -3 * (p : Int) ^ M * invMod p E k ^ 4) := by
    unfold sumCoprime
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro k _
    by_cases hpk : p ∣ k <;> simp [hpk]
  rw [h2sum, hrhs]
  unfold sumCoprime
  apply zmodEq_sumInt
  intro k hk
  by_cases hpk : p ∣ k
  · simp [hpk, zmodEq_refl]
  · simp only [hpk, ↓reduceIte]
    have hpk_int : ¬ (p : Int) ∣ (k : Int) := fun hd => hpk (Int.ofNat_dvd.mp hd)
    have hp_dvd : p ∣ p ^ M := nat_dvd_pow_self hM
    have hsub_not : ¬ p ∣ (p ^ M - k) := by
      intro hd
      apply hpk
      have hadd : p ^ M - k + k = p ^ M := Nat.sub_add_cancel (Nat.le_of_lt hk)
      exact nat_dvd_of_dvd_add_left hd (by rw [hadd]; exact hp_dvd)
    have hsub_int : ¬ (p : Int) ∣ ((p ^ M - k : Nat) : Int) :=
      fun hd => hsub_not (Int.ofNat_dvd.mp hd)
    let u := invMod p E (k : Int)
    let v := invMod p E ((p ^ M - k : Nat) : Int)
    have hu : zmodEq ((p ^ (2 * M) : Nat) : Int) ((k : Int) * u) 1 :=
      zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hE)) (mul_invMod_zmodEq hp E hpk_int)
    have hv : zmodEq ((p ^ (2 * M) : Nat) : Int) (((p ^ M - k : Nat) : Int) * v) 1 :=
      zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hE)) (mul_invMod_zmodEq hp E hsub_int)
    let P : Int := (p : Int) ^ M
    have hP2 : ((p ^ (2 * M) : Nat) : Int) = P * P := by
      dsimp only [P]
      rw [Int.natCast_pow, show 2 * M = M + M by omega, int_pow_add]
    have hsub_cast : ((p ^ M - k : Nat) : Int) = P - (k : Int) := by
      have hle : k ≤ p ^ M := Nat.le_of_lt hk
      have := Int.ofNat_sub hle
      simpa [P, Int.natCast_pow] using this
    have hcube_sum : zmodEq (P * P) (((p ^ M - k : Nat) : Int) ^ 3 + (k : Int) ^ 3)
        (3 * P * (k : Int) ^ 2) := by
      rw [hsub_cast]
      refine ⟨P - 3 * (k : Int), ?_⟩
      let K : Int := (k : Int)
      have hsub3 : (P - K) ^ 3 = P * P * P - 3 * P * P * K + 3 * P * (K * K) - K * K * K := by
        rw [int_pow_three (P - K)]
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
        have hc1 : P * (K * P) = P * (P * K) := by rw [Int.mul_comm K P]
        have hc2 : K * (P * P) = P * (P * K) := by rw [Int.mul_comm K (P * P), Int.mul_assoc]
        have hc4 : K * (P * K) = P * (K * K) := by rw [Int.mul_left_comm K P K]
        have hc5 : K * (K * P) = P * (K * K) := by rw [← Int.mul_assoc, Int.mul_comm (K * K) P]
        rw [hc1, hc2, hc4, hc5]
        omega
      rw [hsub3, int_pow_three K, int_pow_two K]
      simp only [Int.mul_sub, Int.mul_assoc]
      have h3 : P * (P * (3 * K)) = 3 * (P * (P * K)) := by
        rw [Int.mul_left_comm P 3 K, Int.mul_left_comm P 3 (P * K)]
      rw [h3]
      omega
    have hp_vu : zmodEq (P * P) (P * v ^ 3) (-P * u ^ 3) := by
      have hsub_mod : zmodEq P ((p ^ M - k : Nat) : Int) (-(k : Int)) := by
        rw [hsub_cast]
        exact ⟨1, by omega⟩
      have hcube_mod : zmodEq P (((p ^ M - k : Nat) : Int) ^ 3) ((-(k : Int)) ^ 3) :=
        zmodEq_pow 3 hsub_mod
      have hneg3 : (-(k : Int)) ^ 3 = -((k : Int) ^ 3) := by
        simp only [int_pow_three, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [hneg3] at hcube_mod
      have hmul_P : zmodEq (P * P) (P * ((p ^ M - k : Nat) : Int) ^ 3) (P * (-((k : Int) ^ 3))) :=
        zmodEq_mul_lift hcube_mod
      have huv3 : zmodEq (P * P) ((P * ((p ^ M - k : Nat) : Int) ^ 3) * (u ^ 3 * v ^ 3))
          ((P * (-((k : Int) ^ 3))) * (u ^ 3 * v ^ 3)) := zmodEq_mul_right hmul_P
      have hv3 : zmodEq (P * P) ((((p ^ M - k : Nat) : Int) * v) ^ 3) 1 := by
        rw [← hP2]; simpa using zmodEq_pow 3 hv
      have hu3 : zmodEq (P * P) (((k : Int) * u) ^ 3) 1 := by
        rw [← hP2]; simpa using zmodEq_pow 3 hu
      have hlhs : zmodEq (P * P) ((P * ((p ^ M - k : Nat) : Int) ^ 3) * (u ^ 3 * v ^ 3)) (P * u ^ 3) := by
        have hre : (P * ((p ^ M - k : Nat) : Int) ^ 3) * (u ^ 3 * v ^ 3) =
            P * ((((p ^ M - k : Nat) : Int) * v) ^ 3 * u ^ 3) := by
          rw [int_mul_pow, Int.mul_comm (u ^ 3) (v ^ 3)]
          simp only [Int.mul_assoc]
        rw [hre]
        have := zmodEq_mul_left (c := P) (zmodEq_mul_right (c := u ^ 3) hv3)
        simpa [Int.one_mul] using this
      have hrhs' : zmodEq (P * P) ((P * (-((k : Int) ^ 3))) * (u ^ 3 * v ^ 3)) (-P * v ^ 3) := by
        have hre : (P * (-((k : Int) ^ 3))) * (u ^ 3 * v ^ 3) =
            (-P) * ((((k : Int) * u) ^ 3) * v ^ 3) := by
          rw [int_mul_pow, Int.mul_neg, Int.neg_mul]
          simp only [Int.mul_assoc, Int.neg_mul]
        rw [hre]
        have := zmodEq_mul_left (c := -P) (zmodEq_mul_right (c := v ^ 3) hu3)
        simpa [Int.one_mul] using this
      have hneg := zmodEq_neg (zmodEq_trans (zmodEq_symm hlhs) (zmodEq_trans huv3 hrhs'))
      simpa [Int.neg_mul] using zmodEq_symm hneg
    have hmul_uv := zmodEq_mul_right (c := u ^ 3 * v ^ 3) hcube_sum
    have hv3 : zmodEq (P * P) ((((p ^ M - k : Nat) : Int) * v) ^ 3) 1 := by
      rw [← hP2]; simpa using zmodEq_pow 3 hv
    have hu3 : zmodEq (P * P) (((k : Int) * u) ^ 3) 1 := by
      rw [← hP2]; simpa using zmodEq_pow 3 hu
    have hlhs_uv : zmodEq (P * P) ((((p ^ M - k : Nat) : Int) ^ 3 + (k : Int) ^ 3) * (u ^ 3 * v ^ 3))
        (u ^ 3 + v ^ 3) := by
      rw [Int.add_mul]
      have ha : zmodEq (P * P) (((p ^ M - k : Nat) : Int) ^ 3 * (u ^ 3 * v ^ 3)) (u ^ 3) := by
        have hre : ((p ^ M - k : Nat) : Int) ^ 3 * (u ^ 3 * v ^ 3) =
            (((p ^ M - k : Nat) : Int) * v) ^ 3 * u ^ 3 := by
          rw [int_mul_pow, Int.mul_comm (u ^ 3) (v ^ 3), Int.mul_assoc]
        rw [hre]
        simpa [Int.one_mul] using zmodEq_mul_right (c := u ^ 3) hv3
      have hb : zmodEq (P * P) ((k : Int) ^ 3 * (u ^ 3 * v ^ 3)) (v ^ 3) := by
        have hre : (k : Int) ^ 3 * (u ^ 3 * v ^ 3) = ((k : Int) * u) ^ 3 * v ^ 3 := by
          rw [int_mul_pow, Int.mul_assoc]
        rw [hre]
        simpa [Int.one_mul] using zmodEq_mul_right (c := v ^ 3) hu3
      exact zmodEq_add ha hb
    have hu2 : zmodEq (P * P) (((k : Int) * u) ^ 2) 1 := by
      rw [← hP2]; simpa using zmodEq_pow 2 hu
    have hrhs_uv : zmodEq (P * P) ((3 * P * (k : Int) ^ 2) * (u ^ 3 * v ^ 3)) (-3 * P * u ^ 4) := by
      have hu3_eq : u ^ 3 = u ^ 2 * u := by rw [int_pow_three, int_pow_two]
      have hu4_eq : u ^ 4 = u * u ^ 3 := by rw [int_pow_four, int_pow_three, Int.mul_comm]
      have hre : (3 * P * (k : Int) ^ 2) * (u ^ 3 * v ^ 3) =
          3 * (((k : Int) * u) ^ 2) * u * (P * v ^ 3) := by
        rw [int_mul_pow, hu3_eq]
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm P ((k : Int) ^ 2)]
        rw [Int.mul_left_comm P (u ^ 2)]
        rw [Int.mul_left_comm P u]
      rw [hre]
      have hstep := zmodEq_mul
        (zmodEq_mul_right (c := u) (zmodEq_mul_left (c := 3) hu2)) hp_vu
      simp only [Int.mul_one] at hstep
      have hre2 : 3 * u * (-P * u ^ 3) = -3 * P * u ^ 4 := by
        rw [hu4_eq]
        simp only [Int.mul_neg, Int.neg_mul, Int.mul_assoc]
        rw [Int.mul_left_comm u P]
      rw [← hre2]
      exact hstep
    rw [hP2]
    exact zmodEq_trans (zmodEq_symm hlhs_uv) (zmodEq_trans hmul_uv hrhs_uv)

theorem sumInt_add_split (f : Nat → Int) (a b : Nat) :
    sumInt f (a + b) = sumInt f a + sumInt (fun m => f (a + m)) b := by
  induction b with
  | zero => simp [sumInt]
  | succ b ih =>
    rw [← Nat.add_assoc, sumInt_succ, ih, sumInt_succ]
    omega

theorem not_int_dvd_of_lt {p c : Nat} (hc : 0 < c) (hlt : c < p) : ¬ (p : Int) ∣ (c : Int) := by
  intro hd
  have hnat : p ∣ c := Int.ofNat_dvd.mp hd
  have hle : p ≤ c := Nat.le_of_dvd hc hnat
  omega

theorem sumCoprime_split_p1 (p : Nat) (f : Nat → Int) :
    sumCoprime p 1 f = sumInt (fun u => if u = 0 then 0 else f u) p := by
  unfold sumCoprime
  rw [Nat.pow_one]
  apply sumInt_congr
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0; simp [Nat.dvd_zero]
  · have hnd : ¬ p ∣ k := by
      intro hd
      rcases hd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q =>
        have : p * (q + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos q)
        omega
    simp [hk0, hnd]

theorem H3_dvd {p E : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hE : 1 ≤ E) :
    zmodEq (p : Int) (sumCoprime p 1 (fun u => invMod p E u ^ 3)) 0 := by
  have hp_odd : ¬ (p : Int) ∣ (2 : Nat) := not_int_dvd_of_lt (by decide) (by omega)
  have hpair := @pair_inv3_sum p 1 2 hp (by decide) (by decide)
  have hpair_p : zmodEq (p : Int)
      (2 * sumCoprime p 1 (fun k => invMod p 2 k ^ 3)) 0 := by
    have hdvd : (p : Int) ∣ ((p ^ (2 * 1) : Nat) : Int) :=
      Int.ofNat_dvd.mpr (nat_dvd_pow_self (by decide))
    have h1 := zmodEq_of_dvd hdvd hpair
    have h2 : zmodEq (p : Int) (-3 * (p : Int) ^ 1 * sumCoprime p 1 (fun k => invMod p 2 k ^ 4)) 0 := by
      refine ⟨-3 * sumCoprime p 1 (fun k => invMod p 2 k ^ 4), ?_⟩
      have hp1 : (p : Int) ^ 1 = (p : Int) := by simp [Int.pow_succ, Int.pow_zero]
      rw [hp1, Int.sub_zero]
      rw [Int.mul_comm (-3) (p : Int), Int.mul_assoc (p : Int)]
    exact zmodEq_trans h1 h2
  have h2_E : zmodEq (p : Int)
      (2 * sumCoprime p 1 (fun u => invMod p E u ^ 3))
      (2 * sumCoprime p 1 (fun u => invMod p 2 u ^ 3)) := by
    apply zmodEq_mul_left
    unfold sumCoprime
    apply zmodEq_sumInt
    intro k hk
    by_cases hpk : p ∣ k
    · simp [hpk, zmodEq_refl]
    · simp only [hpk, ↓reduceIte]
      have hpk_int : ¬ (p : Int) ∣ (k : Int) := fun hd => hpk (Int.ofNat_dvd.mp hd)
      have hle1 : zmodEq ((p ^ 1 : Nat) : Int) (invMod p E k) (invMod p 1 k) :=
        invMod_pow_le hp hE hpk_int
      have hle2 : zmodEq ((p ^ 1 : Nat) : Int) (invMod p 2 k) (invMod p 1 k) :=
        invMod_pow_le hp (by decide) hpk_int
      rw [Nat.pow_one] at hle1 hle2
      exact zmodEq_pow 3 (zmodEq_trans hle1 (zmodEq_symm hle2))
  have hcomb := zmodEq_trans h2_E hpair_p
  have hpow : zmodEq ((p ^ 1 : Nat) : Int) (2 * sumCoprime p 1 (fun u => invMod p E u ^ 3)) (2 * 0) := by
    simpa [Nat.pow_one] using hcomb
  have hres := zmodEq_cancel_coprime hp 1 hp_odd hpow
  simpa [Nat.pow_one] using hres

theorem sumCoprime_double_mod {p : Nat} (hp : IsPrime p) (hp_odd : p ≠ 2) (g : Nat → Int)
    (hg : ∀ x y : Nat, zmodEq (p : Int) (x : Int) (y : Int) → zmodEq (p : Int) (g x) (g y)) :
    zmodEq (p : Int) (sumCoprime p 1 (fun u => g (2 * u))) (sumCoprime p 1 g) := by
  rw [sumCoprime_split_p1 p, sumCoprime_split_p1 p]
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_mod2 : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.2 2 hd with h1' | h2' <;> omega
    · exact h1
  let h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by dsimp [h]; omega
  have hsplit_lhs : sumInt (fun u => if u = 0 then 0 else g (2 * u)) p =
      sumInt (fun u => if u = 0 then 0 else g (2 * u)) (h + 1) +
      sumInt (fun m => g (2 * (h + 1 + m))) h := by
    rw [hp_eq, show 2 * h + 1 = (h + 1) + h by omega, sumInt_add_split]
    congr 1
    apply sumInt_congr
    intro m _
    have hne : h + 1 + m ≠ 0 := by omega
    rw [if_neg hne]
  have hsplit_rhs : sumInt (fun x => if x = 0 then 0 else g x) p =
      sumInt (fun x => if x = 0 then 0 else if x % 2 = 0 then g x else 0) p +
      sumInt (fun x => if x = 0 then 0 else if x % 2 = 1 then g x else 0) p := by
    rw [← sumInt_add]
    apply sumInt_congr
    intro x _
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hx2 : x % 2 = 0
      · simp [hx0, hx2]
      · have hx1 : x % 2 = 1 := by omega
        simp [hx0, hx2, hx1]
  have heven : ∀ m, sumInt (fun u => if u = 0 then 0 else g (2 * u)) (m + 1) =
      sumInt (fun x => if x = 0 then 0 else if x % 2 = 0 then g x else 0) (2 * m + 1) := by
    intro m
    induction m with
    | zero => simp [sumInt]
    | succ m ih =>
      have h1 : (2 * m + 1) ≠ 0 := by omega
      have h1m : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 2) ≠ 0 := by omega
      have h2m : (2 * m + 2) % 2 = 0 := by omega
      have hne : m + 1 ≠ 0 := by omega
      have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
      have hstep2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [sumInt_succ, ih, hstep]
      have hs1 : sumInt (fun x => if x = 0 then 0 else if x % 2 = 0 then g x else 0) ((2 * m + 1) + 1 + 1) =
          sumInt (fun x => if x = 0 then 0 else if x % 2 = 0 then g x else 0) (2 * m + 1) +
          (if 2 * m + 1 = 0 then 0 else if (2 * m + 1) % 2 = 0 then g (2 * m + 1) else 0) +
          (if 2 * m + 2 = 0 then 0 else if (2 * m + 2) % 2 = 0 then g (2 * m + 2) else 0) := by
        rw [sumInt_succ, sumInt_succ]
      rw [hs1, if_neg hne, if_neg h1, if_neg (by omega : (2 * m + 1) % 2 ≠ 0), if_neg h2, if_pos h2m, hstep2]
      omega
  have hodd : ∀ m, sumInt (fun m => g (2 * m + 1)) m =
      sumInt (fun x => if x = 0 then 0 else if x % 2 = 1 then g x else 0) (2 * m + 1) := by
    intro m
    induction m with
    | zero => simp [sumInt]
    | succ m ih =>
      have h1 : (2 * m + 1) ≠ 0 := by omega
      have h1m : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 2) ≠ 0 := by omega
      have h2m : (2 * m + 2) % 2 = 0 := by omega
      have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
      rw [sumInt_succ, ih, hstep]
      have hs1 : sumInt (fun x => if x = 0 then 0 else if x % 2 = 1 then g x else 0) ((2 * m + 1) + 1 + 1) =
          sumInt (fun x => if x = 0 then 0 else if x % 2 = 1 then g x else 0) (2 * m + 1) +
          (if 2 * m + 1 = 0 then 0 else if (2 * m + 1) % 2 = 1 then g (2 * m + 1) else 0) +
          (if 2 * m + 2 = 0 then 0 else if (2 * m + 2) % 2 = 1 then g (2 * m + 2) else 0) := by
        rw [sumInt_succ, sumInt_succ]
      rw [hs1, if_neg h1, if_pos h1m, if_neg h2, if_neg (by omega : (2 * m + 2) % 2 ≠ 1)]
      omega
  have hcong_odd : zmodEq (p : Int)
      (sumInt (fun m => g (2 * (h + 1 + m))) h)
      (sumInt (fun m => g (2 * m + 1)) h) := by
    apply zmodEq_sumInt
    intro m _
    apply hg
    refine ⟨1, ?_⟩
    have : 2 * (h + 1 + m) = p + (2 * m + 1) := by omega
    rw [this, Int.natCast_add]
    omega
  rw [hsplit_lhs, hsplit_rhs]
  have h1e : sumInt (fun u => if u = 0 then 0 else g (2 * u)) (h + 1) =
      sumInt (fun x => if x = 0 then 0 else if x % 2 = 0 then g x else 0) p := by
    rw [hp_eq]; exact heven h
  have h2o : sumInt (fun m => g (2 * m + 1)) h =
      sumInt (fun x => if x = 0 then 0 else if x % 2 = 1 then g x else 0) p := by
    rw [hp_eq]; exact hodd h
  rw [h1e, ← h2o]
  exact zmodEq_add (zmodEq_refl _ _) hcong_odd

theorem sumCoprime_pow_dvd {p E k : Nat} (hp : IsPrime p) (hp_odd : p ≠ 2)
    (hc : ¬ (p : Int) ∣ ((2 ^ k - 1 : Nat) : Int)) (hE : 1 ≤ E) :
    zmodEq (p : Int) (sumCoprime p 1 (fun u => invMod p E u ^ k)) 0 := by
  let g : Nat → Int := fun u => if p ∣ u then 0 else invMod p E u ^ k
  have hg : ∀ x y : Nat, zmodEq (p : Int) (x : Int) (y : Int) → zmodEq (p : Int) (g x) (g y) := by
    intro x y hxy
    by_cases hpx : p ∣ x
    · have hpy : p ∣ y := by
        have hpxi : (p : Int) ∣ (x : Int) := Int.ofNat_dvd.mpr hpx
        have hyi : (p : Int) ∣ (y : Int) := by
          have : (y : Int) = (x : Int) - ((x : Int) - (y : Int)) := by omega
          rw [this]; exact Int.dvd_sub hpxi hxy
        exact Int.ofNat_dvd.mp hyi
      simp [g, hpx, hpy, zmodEq_refl]
    · have hpy : ¬ p ∣ y := by
        intro hpy
        apply hpx
        have hpyi : (p : Int) ∣ (y : Int) := Int.ofNat_dvd.mpr hpy
        have hxi : (p : Int) ∣ (x : Int) := by
          have : (x : Int) = (y : Int) + ((x : Int) - (y : Int)) := by omega
          rw [this]; exact Int.dvd_add hpyi hxy
        exact Int.ofNat_dvd.mp hxi
      simp only [g, hpx, hpy, ↓reduceIte]
      have hx_int : ¬ (p : Int) ∣ (x : Int) := fun hd => hpx (Int.ofNat_dvd.mp hd)
      have hpow1 : zmodEq ((p ^ 1 : Nat) : Int) (x : Int) (y : Int) := by simpa [Nat.pow_one] using hxy
      have hinv1 := invMod_congr_arg hp 1 hx_int hpow1 (by decide)
      have hle_x := invMod_pow_le hp hE hx_int
      have hy_int : ¬ (p : Int) ∣ (y : Int) := fun hd => hpy (Int.ofNat_dvd.mp hd)
      have hle_y := invMod_pow_le hp hE hy_int
      rw [Nat.pow_one] at hinv1 hle_x hle_y
      exact zmodEq_pow k (zmodEq_trans hle_x (zmodEq_trans hinv1 (zmodEq_symm hle_y)))
  have hdbl := sumCoprime_double_mod hp hp_odd g hg
  have hsum_g : sumCoprime p 1 g = sumCoprime p 1 (fun u => invMod p E u ^ k) := by
    unfold sumCoprime
    apply sumInt_congr
    intro u _
    by_cases hpu : p ∣ u <;> simp [g, hpu]
  have h2not : ¬ (p : Int) ∣ (2 : Nat) := not_int_dvd_of_lt (by decide) (by have := hp.two_le; omega)
  have hscale : zmodEq (p : Int) ((2 : Int) ^ k * sumCoprime p 1 (fun u => g (2 * u))) (sumCoprime p 1 g) := by
    have hmul : (2 : Int) ^ k * sumCoprime p 1 (fun u => g (2 * u)) =
        sumCoprime p 1 (fun u => (2 : Int) ^ k * g (2 * u)) := by
      unfold sumCoprime
      rw [← sumInt_mul_left]
      apply sumInt_congr
      intro u _
      by_cases hpu : p ∣ u <;> simp [hpu]
    rw [hmul]
    unfold sumCoprime
    apply zmodEq_sumInt
    intro u _
    by_cases hpu : p ∣ u
    · simp [hpu, zmodEq_refl]
    · simp only [hpu, ↓reduceIte]
      have hpu2 : ¬ p ∣ 2 * u := by
        intro hd
        rcases hp.dvd_mul hd with h2 | hu
        · exact h2not (Int.ofNat_dvd.mpr h2)
        · exact hpu hu
      simp only [g, hpu, hpu2, ↓reduceIte]
      rw [← int_mul_pow]
      apply zmodEq_pow k
      have hu_int : ¬ (p : Int) ∣ (u : Int) := fun hd => hpu (Int.ofNat_dvd.mp hd)
      have h2u_int : ¬ (p : Int) ∣ ((2 * u : Nat) : Int) := fun hd => hpu2 (Int.ofNat_dvd.mp hd)
      have hinv2u : zmodEq (p : Int) (((2 * u : Nat) : Int) * invMod p E ((2 * u : Nat) : Int)) 1 :=
        zmodEq_of_dvd (Int.ofNat_dvd.mpr (nat_dvd_pow_self hE)) (mul_invMod_zmodEq hp E h2u_int)
      have hpow1 : zmodEq ((p ^ 1 : Nat) : Int) (2 * invMod p E ((2 * u : Nat) : Int)) (invMod p 1 (u : Int)) := by
        apply invMod_unique hp 1 hu_int
        rw [Nat.pow_one]
        have hre : (u : Int) * (2 * invMod p E ((2 * u : Nat) : Int)) =
            ((2 * u : Nat) : Int) * invMod p E ((2 * u : Nat) : Int) := by
          rw [Int.natCast_mul]
          change (u : Int) * (2 * invMod p E (2 * (u : Int))) =
            2 * (u : Int) * invMod p E (2 * (u : Int))
          rw [← Int.mul_assoc, Int.mul_comm (u : Int) 2]
        rw [hre]
        exact hinv2u
      have hle_u := invMod_pow_le hp hE hu_int
      rw [Nat.pow_one] at hle_u hpow1
      exact zmodEq_trans hpow1 (zmodEq_symm hle_u)
  have hcomb : zmodEq (p : Int) (((2 ^ k - 1 : Nat) : Int) * sumCoprime p 1 g) 0 := by
    have h1 : zmodEq (p : Int) ((2 : Int) ^ k * sumCoprime p 1 (fun u => g (2 * u)))
        ((2 : Int) ^ k * sumCoprime p 1 g) := zmodEq_mul_left hdbl
    have h2 : zmodEq (p : Int) ((2 : Int) ^ k * sumCoprime p 1 g) (sumCoprime p 1 g) :=
      zmodEq_trans (zmodEq_symm h1) hscale
    have hsub := zmodEq_sub h2 (zmodEq_refl (p : Int) (sumCoprime p 1 g))
    have hpow_ge : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have hcast : (((2 ^ k - 1 : Nat) : Int)) = (2 : Int) ^ k - 1 := by
      have := Int.ofNat_sub hpow_ge
      simpa [Int.natCast_pow] using this
    rw [hcast, Int.sub_mul, Int.one_mul]
    simpa [Int.sub_self] using hsub
  rw [← hsum_g]
  have hpow : zmodEq ((p ^ 1 : Nat) : Int) (((2 ^ k - 1 : Nat) : Int) * sumCoprime p 1 g)
      (((2 ^ k - 1 : Nat) : Int) * 0) := by
    simpa [Nat.pow_one, Int.mul_zero] using hcomb
  have hres := zmodEq_cancel_coprime hp 1 hc hpow
  simpa [Nat.pow_one] using hres

theorem H2_dvd {p E : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hE : 1 ≤ E) :
    zmodEq (p : Int) (sumCoprime p 1 (fun u => invMod p E u ^ 2)) 0 := by
  have hp_odd : p ≠ 2 := by omega
  have hc : ¬ (p : Int) ∣ ((2 ^ 2 - 1 : Nat) : Int) := not_int_dvd_of_lt (by decide) (by omega)
  exact sumCoprime_pow_dvd hp hp_odd hc hE

theorem H4_dvd_ge7 {p E : Nat} (hp : IsPrime p) (hp7 : 7 ≤ p) (hE : 1 ≤ E) :
    zmodEq (p : Int) (sumCoprime p 1 (fun u => invMod p E u ^ 4)) 0 := by
  have hp_odd : p ≠ 2 := by omega
  have hc : ¬ (p : Int) ∣ ((2 ^ 4 - 1 : Nat) : Int) := by
    intro hd
    have hnat : p ∣ 15 := Int.ofNat_dvd.mp hd
    have hle : p ≤ 15 := Nat.le_of_dvd (by decide) hnat
    have h35 : p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by omega
    rcases h35 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hnat (by decide)
    · have := hp.2 2 (by decide); omega
    · have := hp.2 3 (by decide); omega
    · have := hp.2 2 (by decide); omega
    · exact absurd hnat (by decide)
    · have := hp.2 2 (by decide); omega
    · exact absurd hnat (by decide)
    · have := hp.2 2 (by decide); omega
    · have := hp.2 3 (by decide); omega
  exact sumCoprime_pow_dvd hp hp_odd hc hE

/-! ## Modular `A_s` and `S_2` congruences -/

theorem sumInt_mul_blocks (f : Nat → Int) (q N : Nat) :
    sumInt f (q * N) = sumInt (fun c => sumInt (fun y => f (c * N + y)) N) q := by
  induction q with
  | zero => simp [sumInt]
  | succ q ih =>
    rw [Nat.succ_mul, sumInt_add_split, ih, sumInt_succ]

theorem int_natAbs_pow (x : Int) (k : Nat) : (x ^ k).natAbs = x.natAbs ^ k := by
  induction k with
  | zero => simp [Int.pow_zero]
  | succ k ih => rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]

theorem not_dvd_mul_pows {p : Nat} (hp : IsPrime p) {a b : Int} (ha : ¬ (p : Int) ∣ a)
    (hb : ¬ (p : Int) ∣ b) (ka kb : Nat) : ¬ (p : Int) ∣ (a ^ ka * b ^ kb) := by
  intro hd
  have hnat : p ∣ (a.natAbs ^ ka) * (b.natAbs ^ kb) := by
    have h1 : (a ^ ka * b ^ kb).natAbs = a.natAbs ^ ka * b.natAbs ^ kb := by
      rw [Int.natAbs_mul, int_natAbs_pow, int_natAbs_pow]
    rw [← h1]
    exact Int.ofNat_dvd_left.mp hd
  rcases hp.dvd_mul hnat with h1 | h2
  · exact ha (Int.ofNat_dvd_left.mpr (hp.dvd_pow h1))
  · exact hb (Int.ofNat_dvd_left.mpr (hp.dvd_pow h2))

theorem int_add_sq_rev (a b : Int) : (a + b) ^ 2 = b ^ 2 + 2 * a * b + a ^ 2 := by
  rw [int_pow_two, int_pow_two a, int_pow_two b]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  rw [Int.mul_comm b a]
  omega

theorem inv_shift_sq_3 {p E K : Nat} (hp : IsPrime p) (hK : 1 ≤ K) (hE : 3 * K ≤ E)
    (c y : Int) (hy : ¬ (p : Int) ∣ y) :
    let P : Int := (p : Int) ^ K
    zmodEq ((p ^ (3 * K) : Nat) : Int)
      (invMod p E (c * P + y) ^ 2)
      (invMod p E y ^ 2 - 2 * c * P * invMod p E y ^ 3 + 3 * c ^ 2 * P ^ 2 * invMod p E y ^ 4) := by
  intro P
  have hcy : ¬ (p : Int) ∣ (c * P + y) := by
    intro hd
    apply hy
    have hpP : (p : Int) ∣ P := by
      dsimp only [P]
      rw [← Int.natCast_pow]
      exact Int.ofNat_dvd.mpr (nat_dvd_pow_self hK)
    have hcP : (p : Int) ∣ c * P := Int.dvd_trans hpP (Int.dvd_mul_left c P)
    have : y = (c * P + y) - c * P := by omega
    rw [this]
    exact Int.dvd_sub hd hcP
  have hc_cop : ¬ (p : Int) ∣ ((c * P + y) ^ 2 * y ^ 4) := not_dvd_mul_pows hp hcy hy 2 4
  apply zmodEq_cancel_coprime hp (3 * K) hc_cop
  have hu : zmodEq ((p ^ (3 * K) : Nat) : Int) ((c * P + y) * invMod p E (c * P + y)) 1 :=
    zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hE)) (mul_invMod_zmodEq hp E hcy)
  have hv : zmodEq ((p ^ (3 * K) : Nat) : Int) (y * invMod p E y) 1 :=
    zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hE)) (mul_invMod_zmodEq hp E hy)
  have hu2 : zmodEq ((p ^ (3 * K) : Nat) : Int) ((c * P + y) ^ 2 * invMod p E (c * P + y) ^ 2) 1 := by
    rw [← int_mul_pow]; simpa using zmodEq_pow 2 hu
  have hv2 : zmodEq ((p ^ (3 * K) : Nat) : Int) (y ^ 2 * invMod p E y ^ 2) 1 := by
    rw [← int_mul_pow]; simpa using zmodEq_pow 2 hv
  have hv3 : zmodEq ((p ^ (3 * K) : Nat) : Int) (y ^ 3 * invMod p E y ^ 3) 1 := by
    rw [← int_mul_pow]; simpa using zmodEq_pow 3 hv
  have hv4 : zmodEq ((p ^ (3 * K) : Nat) : Int) (y ^ 4 * invMod p E y ^ 4) 1 := by
    rw [← int_mul_pow]; simpa using zmodEq_pow 4 hv
  have hlhs : zmodEq ((p ^ (3 * K) : Nat) : Int)
      (((c * P + y) ^ 2 * y ^ 4) * invMod p E (c * P + y) ^ 2) (y ^ 4) := by
    have hre : ((c * P + y) ^ 2 * y ^ 4) * invMod p E (c * P + y) ^ 2 =
        y ^ 4 * ((c * P + y) ^ 2 * invMod p E (c * P + y) ^ 2) := by
      rw [Int.mul_comm ((c * P + y) ^ 2) (y ^ 4), Int.mul_assoc]
    rw [hre]
    simpa [Int.mul_one] using zmodEq_mul_left (c := y ^ 4) hu2
  let rhs1 := (c * P + y) ^ 2 * (y ^ 2 - 2 * c * P * y + 3 * c ^ 2 * P ^ 2)
  have hrhs1 : zmodEq ((p ^ (3 * K) : Nat) : Int)
      (((c * P + y) ^ 2 * y ^ 4) * (invMod p E y ^ 2 - 2 * c * P * invMod p E y ^ 3 + 3 * c ^ 2 * P ^ 2 * invMod p E y ^ 4))
      rhs1 := by
    dsimp only [rhs1]
    rw [Int.mul_assoc ((c * P + y) ^ 2) (y ^ 4)]
    apply zmodEq_mul_left
    rw [Int.mul_add, Int.mul_sub]
    have hy4_22 : y ^ 4 = y ^ 2 * y ^ 2 := by
      rw [int_pow_four, int_pow_two, ← Int.mul_assoc]
    have hy4_13 : y ^ 4 = y * y ^ 3 := by
      rw [int_pow_four, int_pow_three, Int.mul_comm (y * y * y) y]
    have ht1 : y ^ 4 * invMod p E y ^ 2 = y ^ 2 * (y ^ 2 * invMod p E y ^ 2) := by
      rw [hy4_22, Int.mul_assoc]
    have ht2 : y ^ 4 * (2 * c * P * invMod p E y ^ 3) = (2 * c * P * y) * (y ^ 3 * invMod p E y ^ 3) := by
      rw [hy4_13, Int.mul_assoc y (y ^ 3), Int.mul_left_comm (y ^ 3) (2 * c * P),
        Int.mul_left_comm y (2 * c * P), Int.mul_assoc (2 * c * P) y]
    have ht3 : y ^ 4 * (3 * c ^ 2 * P ^ 2 * invMod p E y ^ 4) =
        (3 * c ^ 2 * P ^ 2) * (y ^ 4 * invMod p E y ^ 4) := by
      rw [Int.mul_left_comm (y ^ 4) (3 * c ^ 2 * P ^ 2)]
    rw [ht1, ht2, ht3]
    apply zmodEq_add
    · apply zmodEq_sub
      · simpa [Int.mul_one] using zmodEq_mul_left (c := y ^ 2) hv2
      · simpa [Int.mul_one] using zmodEq_mul_left (c := 2 * c * P * y) hv3
    · simpa [Int.mul_one] using zmodEq_mul_left (c := 3 * c ^ 2 * P ^ 2) hv4
  have hrhs2 : zmodEq ((p ^ (3 * K) : Nat) : Int) rhs1 (y ^ 4) := by
    have hP3 : ((p ^ (3 * K) : Nat) : Int) = P * P * P := by
      dsimp only [P]
      rw [Int.natCast_pow, show 3 * K = K + K + K by omega, int_pow_add, int_pow_add]
    rw [hP3]
    dsimp only [rhs1]
    refine ⟨4 * c ^ 3 * y + 3 * c ^ 4 * P, ?_⟩
    let A := c * P
    have hsq1 : (c * P + y) ^ 2 = (y ^ 2 + 2 * A * y) + A ^ 2 := int_add_sq_rev A y
    have h2 : y ^ 2 - 2 * c * P * y + 3 * c ^ 2 * P ^ 2 = (y ^ 2 - 2 * A * y) + 3 * A ^ 2 := by
      dsimp only [A]
      rw [int_pow_two (c * P), int_pow_two c, int_pow_two P]
      simp only [Int.mul_assoc, Int.mul_left_comm P c P]
    rw [hsq1, h2]
    have hdiff : (y ^ 2 + 2 * A * y) * (y ^ 2 - 2 * A * y) = y ^ 4 - 4 * A ^ 2 * y ^ 2 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      have hc : (2 * A * y) * (y ^ 2) = y ^ 2 * (2 * A * y) := Int.mul_comm _ _
      have hs : (2 * A * y) * (2 * A * y) = 4 * A ^ 2 * y ^ 2 := by
        rw [int_pow_two A, int_pow_two y]
        simp only [Int.mul_assoc, Int.mul_left_comm A 2, Int.mul_left_comm y 2, Int.mul_left_comm y A]
        have : 2 * 2 = (4 : Int) := rfl
        rw [← Int.mul_assoc 2 2, this]
      have hy4_22 : y ^ 2 * y ^ 2 = y ^ 4 := by
        rw [int_pow_four, int_pow_two, ← Int.mul_assoc]
      rw [hc, hs, hy4_22]
      omega
    have hrem : (y ^ 2 + 2 * A * y) * (3 * A ^ 2) + A ^ 2 * ((y ^ 2 - 2 * A * y) + 3 * A ^ 2) =
        4 * A ^ 2 * y ^ 2 + 4 * A ^ 3 * y + 3 * A ^ 4 := by
      have h31 : y ^ 2 * (3 * A ^ 2) = 3 * (A ^ 2 * y ^ 2) := by
        rw [Int.mul_left_comm (y ^ 2) 3, Int.mul_comm (y ^ 2) (A ^ 2)]
      have h32 : (2 * A * y) * (3 * A ^ 2) = 6 * (A ^ 3 * y) := by
        rw [int_pow_three A, int_pow_two A]
        simp only [Int.mul_assoc, Int.mul_left_comm y 3, Int.mul_left_comm A 3, Int.mul_left_comm y A]
        have : 2 * 3 = (6 : Int) := rfl
        rw [← Int.mul_assoc 2 3, this, Int.mul_comm y A]
      have h33 : A ^ 2 * (y ^ 2 - 2 * A * y) = A ^ 2 * y ^ 2 - 2 * (A ^ 3 * y) := by
        rw [Int.mul_sub, int_pow_three A, int_pow_two A]
        simp only [Int.mul_assoc, Int.mul_left_comm A 2]
      have h34 : A ^ 2 * (3 * A ^ 2) = 3 * A ^ 4 := by
        rw [Int.mul_left_comm (A ^ 2) 3, int_pow_four, int_pow_two A, ← Int.mul_assoc (A * A) A A]
      rw [Int.add_mul, Int.mul_add (A ^ 2), h31, h32, h33, h34]
      simp only [Int.mul_assoc]
      omega
    have hexp : ((y ^ 2 + 2 * A * y) + A ^ 2) * ((y ^ 2 - 2 * A * y) + 3 * A ^ 2) =
        y ^ 4 + 4 * A ^ 3 * y + 3 * A ^ 4 := by
      rw [Int.add_mul, Int.mul_add (y ^ 2 + 2 * A * y), hdiff, Int.add_assoc, hrem]
      omega
    rw [hexp]
    have hA3 : A ^ 3 = c ^ 3 * (P * P * P) := by
      dsimp only [A]; rw [int_mul_pow, int_pow_three P]
    have hA4 : A ^ 4 = c ^ 4 * P * (P * P * P) := by
      dsimp only [A]; rw [int_mul_pow, int_pow_four P]
      simp only [Int.mul_assoc]
    rw [hA3, hA4]
    simp only [Int.mul_assoc, Int.mul_add]
    have hm1 : 4 * (c ^ 3 * (P * (P * (P * y)))) = P * (P * (P * (4 * (c ^ 3 * y)))) := by
      rw [Int.mul_left_comm (c ^ 3) P, Int.mul_left_comm 4 P, Int.mul_left_comm (c ^ 3) P, Int.mul_left_comm 4 P, Int.mul_left_comm (c ^ 3) P, Int.mul_left_comm 4 P]
    have hm2 : 3 * (c ^ 4 * (P * (P * (P * P)))) = P * (P * (P * (3 * (c ^ 4 * P)))) := by
      rw [Int.mul_left_comm (c ^ 4) P, Int.mul_left_comm 3 P, Int.mul_left_comm (c ^ 4) P, Int.mul_left_comm 3 P, Int.mul_left_comm (c ^ 4) P, Int.mul_left_comm 3 P]
    rw [hm1, hm2]
    rw [Int.add_assoc (y ^ 4)]
    have hadd_sub : ∀ a b : Int, a + b - a = b := fun a b => by omega
    rw [hadd_sub]
  exact zmodEq_trans hlhs (zmodEq_symm (zmodEq_trans hrhs1 hrhs2))

theorem inv_shift_sq_2 {p E K : Nat} (hp : IsPrime p) (hK : 1 ≤ K) (hE : 2 * K ≤ E)
    (c y : Int) (hy : ¬ (p : Int) ∣ y) :
    let P : Int := (p : Int) ^ K
    zmodEq ((p ^ (2 * K) : Nat) : Int)
      (invMod p E (c * P + y) ^ 2)
      (invMod p E y ^ 2 - 2 * c * P * invMod p E y ^ 3) := by
  intro P
  have hcy : ¬ (p : Int) ∣ (c * P + y) := by
    intro hd
    apply hy
    have hpP : (p : Int) ∣ P := by
      dsimp only [P]
      rw [← Int.natCast_pow]
      exact Int.ofNat_dvd.mpr (nat_dvd_pow_self hK)
    have hcP : (p : Int) ∣ c * P := Int.dvd_trans hpP (Int.dvd_mul_left c P)
    have : y = (c * P + y) - c * P := by omega
    rw [this]
    exact Int.dvd_sub hd hcP
  have hc_cop : ¬ (p : Int) ∣ ((c * P + y) ^ 2 * y ^ 3) := not_dvd_mul_pows hp hcy hy 2 3
  apply zmodEq_cancel_coprime hp (2 * K) hc_cop
  have hu : zmodEq ((p ^ (2 * K) : Nat) : Int) ((c * P + y) * invMod p E (c * P + y)) 1 :=
    zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hE)) (mul_invMod_zmodEq hp E hcy)
  have hv : zmodEq ((p ^ (2 * K) : Nat) : Int) (y * invMod p E y) 1 :=
    zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hE)) (mul_invMod_zmodEq hp E hy)
  have hu2 : zmodEq ((p ^ (2 * K) : Nat) : Int) ((c * P + y) ^ 2 * invMod p E (c * P + y) ^ 2) 1 := by
    rw [← int_mul_pow]; simpa using zmodEq_pow 2 hu
  have hv2 : zmodEq ((p ^ (2 * K) : Nat) : Int) (y ^ 2 * invMod p E y ^ 2) 1 := by
    rw [← int_mul_pow]; simpa using zmodEq_pow 2 hv
  have hv3 : zmodEq ((p ^ (2 * K) : Nat) : Int) (y ^ 3 * invMod p E y ^ 3) 1 := by
    rw [← int_mul_pow]; simpa using zmodEq_pow 3 hv
  have hlhs : zmodEq ((p ^ (2 * K) : Nat) : Int)
      (((c * P + y) ^ 2 * y ^ 3) * invMod p E (c * P + y) ^ 2) (y ^ 3) := by
    have hre : ((c * P + y) ^ 2 * y ^ 3) * invMod p E (c * P + y) ^ 2 =
        y ^ 3 * ((c * P + y) ^ 2 * invMod p E (c * P + y) ^ 2) := by
      rw [Int.mul_comm ((c * P + y) ^ 2) (y ^ 3), Int.mul_assoc]
    rw [hre]
    simpa [Int.mul_one] using zmodEq_mul_left (c := y ^ 3) hu2
  let rhs1 := (c * P + y) ^ 2 * (y - 2 * c * P)
  have hrhs1 : zmodEq ((p ^ (2 * K) : Nat) : Int)
      (((c * P + y) ^ 2 * y ^ 3) * (invMod p E y ^ 2 - 2 * c * P * invMod p E y ^ 3))
      rhs1 := by
    dsimp only [rhs1]
    rw [Int.mul_assoc ((c * P + y) ^ 2) (y ^ 3)]
    apply zmodEq_mul_left
    rw [Int.mul_sub]
    have ht1 : y ^ 3 * invMod p E y ^ 2 = y * (y ^ 2 * invMod p E y ^ 2) := by
      rw [int_pow_three, Int.mul_assoc (y * y) y _, Int.mul_assoc y y (y * _), ← Int.mul_assoc y y (invMod p E y ^ 2), ← int_pow_two]
    have ht2 : y ^ 3 * (2 * c * P * invMod p E y ^ 3) = (2 * c * P) * (y ^ 3 * invMod p E y ^ 3) := by
      rw [Int.mul_left_comm (y ^ 3) (2 * c * P)]
    rw [ht1, ht2]
    apply zmodEq_sub
    · simpa [Int.mul_one] using zmodEq_mul_left (c := y) hv2
    · simpa [Int.mul_one] using zmodEq_mul_left (c := 2 * c * P) hv3
  have hrhs2 : zmodEq ((p ^ (2 * K) : Nat) : Int) rhs1 (y ^ 3) := by
    have hP2 : ((p ^ (2 * K) : Nat) : Int) = P * P := by
      dsimp only [P]
      rw [Int.natCast_pow, show 2 * K = K + K by omega, int_pow_add]
    rw [hP2]
    dsimp only [rhs1]
    refine ⟨-3 * c ^ 2 * y - 2 * c ^ 3 * P, ?_⟩
    let A := c * P
    have hsq1 : (c * P + y) ^ 2 = y ^ 2 + 2 * A * y + A ^ 2 := int_add_sq_rev A y
    have h2 : y - 2 * c * P = y - 2 * A := by dsimp only [A]; rw [Int.mul_assoc 2 c P]
    rw [hsq1, h2]
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have t1 : y ^ 2 * y = y ^ 3 := by rw [int_pow_three, int_pow_two]
    have t2 : y ^ 2 * (2 * A) = 2 * (A * y ^ 2) := by
      rw [Int.mul_left_comm (y ^ 2) 2, Int.mul_comm (y ^ 2) A]
    have t3 : (2 * A * y) * y = 2 * (A * y ^ 2) := by
      rw [int_pow_two y, Int.mul_assoc 2 A y, Int.mul_assoc 2 (A * y) y, Int.mul_assoc A y y]
    have t4 : (2 * A * y) * (2 * A) = 4 * (A ^ 2 * y) := by
      rw [int_pow_two A]
      simp only [Int.mul_assoc, Int.mul_left_comm y 2, Int.mul_left_comm A 2, Int.mul_left_comm y A]
      have : 2 * 2 = (4 : Int) := rfl
      rw [← Int.mul_assoc 2 2, this, Int.mul_comm y A]
    have t5 : A ^ 2 * (2 * A) = 2 * A ^ 3 := by
      rw [Int.mul_left_comm (A ^ 2) 2, int_pow_three, int_pow_two A]
    rw [t1, t2, t3, t4, t5]
    have hA2 : A ^ 2 = c ^ 2 * (P * P) := by dsimp only [A]; rw [int_mul_pow, int_pow_two P]
    have hA3 : A ^ 3 = c ^ 3 * P * (P * P) := by
      dsimp only [A]; rw [int_mul_pow, int_pow_three P, Int.mul_assoc (c ^ 3), Int.mul_comm (P * P) P]
    rw [hA2, hA3]
    have hL : y ^ 3 - 2 * (A * y ^ 2) + (2 * (A * y ^ 2) - 4 * (c ^ 2 * (P * P) * y)) +
        (c ^ 2 * (P * P) * y - 2 * (c ^ 3 * P * (P * P))) - y ^ 3 =
        -3 * (c ^ 2 * (P * P) * y) - 2 * (c ^ 3 * P * (P * P)) := by
      omega
    have hR : P * (P * (-3 * c ^ 2 * y - 2 * c ^ 3 * P)) =
        -3 * (c ^ 2 * (P * P) * y) - 2 * (c ^ 3 * P * (P * P)) := by
      have hm1 : P * (P * (3 * (c ^ 2 * y))) = 3 * (c ^ 2 * (P * P) * y) := by
        calc P * (P * (3 * (c ^ 2 * y)))
            = 3 * (P * (P * (c ^ 2 * y))) := by rw [Int.mul_left_comm P 3, Int.mul_left_comm P 3]
          _ = 3 * (c ^ 2 * (P * (P * y))) := by rw [Int.mul_left_comm P (c ^ 2), Int.mul_left_comm P (c ^ 2)]
          _ = 3 * (c ^ 2 * (P * P) * y) := by rw [← Int.mul_assoc P P y, ← Int.mul_assoc (c ^ 2) (P * P) y]
      have hm2 : P * (P * (2 * (c ^ 3 * P))) = 2 * (c ^ 3 * P * (P * P)) := by
        rw [Int.mul_left_comm P 2, Int.mul_left_comm P 2, Int.mul_left_comm P (c ^ 3), Int.mul_left_comm P (c ^ 3)]
        simp only [Int.mul_assoc]
      have hneg : -3 * c ^ 2 * y - 2 * c ^ 3 * P = -(3 * (c ^ 2 * y)) - 2 * (c ^ 3 * P) := by
        simp only [Int.neg_mul, Int.mul_assoc]
      rw [hneg, Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_neg, hm1, hm2, Int.neg_mul]
    rw [hL, Int.mul_assoc P P, hR]
  exact zmodEq_trans hlhs (zmodEq_symm (zmodEq_trans hrhs1 hrhs2))

theorem coprime_cube_sum_dvd {p M E : Nat} (hp : IsPrime p) (hp_odd : p ≠ 2)
    (hM : 1 ≤ M) (hE : 2 * M ≤ E) :
    zmodEq (p : Int) (sumCoprime p M (fun x => invMod p E x ^ 3)) 0 := by
  have h2not : ¬ (p : Int) ∣ (2 : Nat) := not_int_dvd_of_lt (by decide) (by have := hp.two_le; omega)
  have hpair := @pair_inv3_sum p M E hp hM hE
  have hdvd : (p : Int) ∣ ((p ^ (2 * M) : Nat) : Int) :=
    Int.ofNat_dvd.mpr (nat_dvd_pow_self (by omega))
  have h1 := zmodEq_of_dvd hdvd hpair
  have h2 : zmodEq (p : Int) (-3 * (p : Int) ^ M * sumCoprime p M (fun k => invMod p E k ^ 4)) 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    have hpowM : (p : Int) ^ M = (p : Int) * (p : Int) ^ m := by
      rw [hm, Int.pow_succ, Int.mul_comm]
    rw [hpowM]
    refine ⟨-3 * (p : Int) ^ m * sumCoprime p M (fun k => invMod p E k ^ 4), ?_⟩
    rw [Int.sub_zero]
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm (p : Int) (-3)]
  have hcomb := zmodEq_trans h1 h2
  have hpow : zmodEq ((p ^ 1 : Nat) : Int)
      (2 * sumCoprime p M (fun x => invMod p E x ^ 3)) (2 * 0) := by
    simpa [Nat.pow_one] using hcomb
  have hres := zmodEq_cancel_coprime hp 1 h2not hpow
  simpa [Nat.pow_one] using hres

theorem sumInt_const (c : Int) (n : Nat) : sumInt (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt_succ, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

def A_s (p s E : Nat) : Int :=
  sumCoprime p (s + 1) (fun x => invMod p E x ^ 2)

theorem A_s_congr {p s E : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hE : 3 ≤ E) (hE2 : 2 * s + 1 ≤ E) :
    zmodEq ((p ^ (s + 2) : Nat) : Int)
      (A_s p s E)
      ((p : Int) ^ s * sumCoprime p 1 (fun u => invMod p E u ^ 2)) := by
  induction s with
  | zero =>
    unfold A_s
    simp only [Nat.zero_add, Int.pow_zero, Int.one_mul]
    exact zmodEq_refl _ _
  | succ s ih =>
    cases s with
    | zero =>
      -- s + 1 = 1: mod p^3, use inv_shift_sq_3 with K = 1
      unfold A_s
      rw [show 1 + 1 = 2 by rfl, sumCoprime]
      rw [Nat.pow_two, sumInt_mul_blocks]
      have hterm : ∀ c, c < p →
          zmodEq ((p ^ 3 : Nat) : Int)
            (sumInt (fun y => if p ∣ (c * p + y) then 0 else invMod p E (c * p + y) ^ 2) p)
            (sumCoprime p 1 (fun y => invMod p E y ^ 2) -
              2 * (c : Int) * (p : Int) * sumCoprime p 1 (fun y => invMod p E y ^ 3) +
              3 * (c : Int) ^ 2 * (p : Int) ^ 2 * sumCoprime p 1 (fun y => invMod p E y ^ 4)) := by
        intro c _
        have hs1 : sumInt (fun y => if p ∣ (c * p + y) then 0 else invMod p E (c * p + y) ^ 2) p =
            sumInt (fun y => if p ∣ y then 0 else invMod p E ((c : Int) * (p : Int) + (y : Int)) ^ 2) p := by
          apply sumInt_congr
          intro y _
          have hd : p ∣ (c * p + y) ↔ p ∣ y := by
            constructor
            · intro h; exact nat_dvd_of_dvd_add_left (Nat.dvd_mul_left p c) h
            · intro h; exact Nat.dvd_add (Nat.dvd_mul_left p c) h
          by_cases hpy : p ∣ y
          · have hcp : p ∣ c * p + y := hd.mpr hpy
            simp [hpy, hcp]
          · have hcp : ¬ p ∣ c * p + y := fun h => hpy (hd.mp h)
            simp [hpy, hcp, Int.natCast_add, Int.natCast_mul]
        rw [hs1]
        have hcong : zmodEq ((p ^ 3 : Nat) : Int)
            (sumInt (fun y => if p ∣ y then 0 else invMod p E ((c : Int) * (p : Int) + (y : Int)) ^ 2) p)
            (sumInt (fun y => if p ∣ y then 0 else
              (invMod p E y ^ 2 - 2 * (c : Int) * (p : Int) * invMod p E y ^ 3 +
                3 * (c : Int) ^ 2 * (p : Int) ^ 2 * invMod p E y ^ 4)) p) := by
          apply zmodEq_sumInt
          intro y _
          by_cases hpy : p ∣ y
          · simp [hpy, zmodEq_refl]
          · simp only [hpy, ↓reduceIte]
            have hy_int : ¬ (p : Int) ∣ (y : Int) := fun h => hpy (Int.ofNat_dvd.mp h)
            have hsh := @inv_shift_sq_3 p E 1 hp (by decide) (by omega) (c : Int) (y : Int) hy_int
            have hp1 : (p : Int) ^ 1 = (p : Int) := by simp [Int.pow_succ, Int.pow_zero]
            rw [hp1, show 3 * 1 = 3 by rfl] at hsh
            exact hsh
        -- Split the RHS sumInt into 3 sumCoprime terms
        have hsplit : sumInt (fun y => if p ∣ y then 0 else
              (invMod p E y ^ 2 - 2 * (c : Int) * (p : Int) * invMod p E y ^ 3 +
                3 * (c : Int) ^ 2 * (p : Int) ^ 2 * invMod p E y ^ 4)) p =
            sumCoprime p 1 (fun y => invMod p E y ^ 2) -
              2 * (c : Int) * (p : Int) * sumCoprime p 1 (fun y => invMod p E y ^ 3) +
              3 * (c : Int) ^ 2 * (p : Int) ^ 2 * sumCoprime p 1 (fun y => invMod p E y ^ 4) := by
          unfold sumCoprime
          rw [Nat.pow_one]
          have hadd : ∀ (f g h : Nat → Int),
              sumInt (fun y => if p ∣ y then 0 else (f y - g y + h y)) p =
              sumInt (fun y => if p ∣ y then 0 else f y) p -
              sumInt (fun y => if p ∣ y then 0 else g y) p +
              sumInt (fun y => if p ∣ y then 0 else h y) p := by
            intro f g h
            rw [← sumInt_sub, ← sumInt_add]
            apply sumInt_congr
            intro y _
            by_cases hpy : p ∣ y <;> simp [hpy]
          rw [hadd]
          congr 1
          · congr 1
            rw [← sumInt_mul_left]
            apply sumInt_congr
            intro y _; by_cases hpy : p ∣ y <;> simp [hpy]
          · rw [← sumInt_mul_left]
            apply sumInt_congr
            intro y _; by_cases hpy : p ∣ y <;> simp [hpy]
        rw [← hsplit]
        exact hcong
      have hsum := zmodEq_sumInt p hterm
      -- Sum over c < p
      have hrhs_split : sumInt (fun c =>
            sumCoprime p 1 (fun y => invMod p E y ^ 2) -
              2 * (c : Int) * (p : Int) * sumCoprime p 1 (fun y => invMod p E y ^ 3) +
              3 * (c : Int) ^ 2 * (p : Int) ^ 2 * sumCoprime p 1 (fun y => invMod p E y ^ 4)) p =
          (p : Int) * sumCoprime p 1 (fun y => invMod p E y ^ 2) -
            2 * (p : Int) * sumInt (fun c => (c : Int)) p * sumCoprime p 1 (fun y => invMod p E y ^ 3) +
            3 * (p : Int) ^ 2 * sumInt (fun c => (c : Int) ^ 2) p * sumCoprime p 1 (fun y => invMod p E y ^ 4) := by
        rw [sumInt_add, sumInt_sub]
        have hc0 : sumInt (fun _ => sumCoprime p 1 (fun y => invMod p E y ^ 2)) p =
            (p : Int) * sumCoprime p 1 (fun y => invMod p E y ^ 2) := sumInt_const _ p
        have hc1 : sumInt (fun c => 2 * (c : Int) * (p : Int) * sumCoprime p 1 (fun y => invMod p E y ^ 3)) p =
            2 * (p : Int) * sumInt (fun c => (c : Int)) p * sumCoprime p 1 (fun y => invMod p E y ^ 3) := by
          have hpull : sumInt (fun c => 2 * (c : Int) * (p : Int) * sumCoprime p 1 (fun y => invMod p E y ^ 3)) p =
              sumInt (fun c => (2 * (p : Int) * (c : Int)) * sumCoprime p 1 (fun y => invMod p E y ^ 3)) p := by
            apply sumInt_congr; intro c _
            rw [Int.mul_assoc 2 (c : Int) (p : Int), Int.mul_comm (c : Int) (p : Int), ← Int.mul_assoc 2]
          rw [hpull, sumInt_mul_right, sumInt_mul_left]
        have hc2 : sumInt (fun c => 3 * (c : Int) ^ 2 * (p : Int) ^ 2 * sumCoprime p 1 (fun y => invMod p E y ^ 4)) p =
            3 * (p : Int) ^ 2 * sumInt (fun c => (c : Int) ^ 2) p * sumCoprime p 1 (fun y => invMod p E y ^ 4) := by
          have hpull : sumInt (fun c => 3 * (c : Int) ^ 2 * (p : Int) ^ 2 * sumCoprime p 1 (fun y => invMod p E y ^ 4)) p =
              sumInt (fun c => (3 * (p : Int) ^ 2 * (c : Int) ^ 2) * sumCoprime p 1 (fun y => invMod p E y ^ 4)) p := by
            apply sumInt_congr; intro c _
            rw [Int.mul_assoc 3 ((c : Int) ^ 2) ((p : Int) ^ 2), Int.mul_comm ((c : Int) ^ 2) ((p : Int) ^ 2), ← Int.mul_assoc 3]
          rw [hpull, sumInt_mul_right, sumInt_mul_left]
        rw [hc0, hc1, hc2]
      rw [hrhs_split] at hsum
      have hp3_eq : ((p ^ 3 : Nat) : Int) = (p : Int) * (p : Int) * (p : Int) := by
        rw [Int.natCast_pow, int_pow_three]
      have hkill1 : zmodEq ((p ^ 3 : Nat) : Int)
          (2 * (p : Int) * sumInt (fun c => (c : Int)) p * sumCoprime p 1 (fun y => invMod p E y ^ 3)) 0 := by
        rcases sumInt_id_dvd hp (by omega) with ⟨k1, hk1⟩
        rcases @H3_dvd p E hp hp5 (by omega) with ⟨k2, hk2⟩
        rw [Int.sub_zero] at hk2
        rw [hp3_eq]
        refine ⟨2 * k1 * k2, ?_⟩
        rw [hk1, hk2, Int.sub_zero]
        calc 2 * (p : Int) * ((p : Int) * k1) * ((p : Int) * k2)
            = (p : Int) * (2 * ((p : Int) * k1)) * ((p : Int) * k2) := by
              rw [Int.mul_comm 2 (p : Int), Int.mul_assoc (p : Int) 2 ((p : Int) * k1)]
          _ = (p : Int) * ((p : Int) * (2 * k1)) * ((p : Int) * k2) := by
              rw [Int.mul_left_comm 2 (p : Int) k1]
          _ = (p : Int) * (p : Int) * ((2 * k1) * ((p : Int) * k2)) := by
              simp only [Int.mul_assoc]
          _ = (p : Int) * (p : Int) * ((p : Int) * (2 * k1 * k2)) := by
              rw [Int.mul_left_comm (2 * k1) (p : Int) k2, Int.mul_assoc]
          _ = (p : Int) * (p : Int) * (p : Int) * (2 * k1 * k2) := by
              rw [← Int.mul_assoc ((p : Int) * (p : Int)) (p : Int)]
      have hkill2 : zmodEq ((p ^ 3 : Nat) : Int)
          (3 * (p : Int) ^ 2 * sumInt (fun c => (c : Int) ^ 2) p * sumCoprime p 1 (fun y => invMod p E y ^ 4)) 0 := by
        rcases sumInt_sq_dvd hp hp5 with ⟨k1, hk1⟩
        rw [hp3_eq]
        refine ⟨3 * k1 * sumCoprime p 1 (fun y => invMod p E y ^ 4), ?_⟩
        rw [hk1, Int.sub_zero, int_pow_two (p : Int)]
        calc 3 * ((p : Int) * (p : Int)) * ((p : Int) * k1) * sumCoprime p 1 (fun y => invMod p E y ^ 4)
            = ((p : Int) * (p : Int)) * (3 * ((p : Int) * k1)) * sumCoprime p 1 (fun y => invMod p E y ^ 4) := by
              rw [Int.mul_comm 3 ((p : Int) * (p : Int)), Int.mul_assoc ((p : Int) * (p : Int)) 3]
          _ = ((p : Int) * (p : Int)) * ((p : Int) * (3 * k1)) * sumCoprime p 1 (fun y => invMod p E y ^ 4) := by
              rw [Int.mul_left_comm 3 (p : Int) k1]
          _ = (p : Int) * (p : Int) * (p : Int) * (3 * k1 * sumCoprime p 1 (fun y => invMod p E y ^ 4)) := by
              simp only [Int.mul_assoc]
      have hfinal := zmodEq_trans hsum (zmodEq_add (zmodEq_sub (zmodEq_refl _ _) hkill1) hkill2)
      rw [Int.sub_zero, Int.add_zero] at hfinal
      have hp1 : (p : Int) ^ 1 = (p : Int) := by simp [Int.pow_succ, Int.pow_zero]
      rw [show (0 + 1 : Nat) = 1 by rfl, hp1, show 1 + 2 = 3 by rfl]
      exact hfinal
    | succ s' =>
      have ih' := ih (by omega)
      unfold A_s
      have hexp_s : s' + 1 + 1 + 1 = (s' + 2) + 1 := by omega
      have hpow_s : p ^ (s' + 1 + 1 + 1) = p * p ^ (s' + 2) := by
        rw [hexp_s, Nat.pow_succ, Nat.mul_comm]
      have hlhs_rw : sumCoprime p (s' + 1 + 1 + 1) (fun x => invMod p E ↑x ^ 2) =
          sumInt (fun c => sumInt (fun y => if p ∣ (c * p ^ (s' + 2) + y) then 0 else invMod p E (c * p ^ (s' + 2) + y) ^ 2) (p ^ (s' + 2))) p := by
        unfold sumCoprime
        rw [hpow_s, sumInt_mul_blocks]
        apply sumInt_congr; intro c _; apply sumInt_congr; intro y _
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      rw [hlhs_rw]
      have hterm : ∀ c, c < p →
          zmodEq ((p ^ (s' + 4) : Nat) : Int)
            (sumInt (fun y => if p ∣ (c * p ^ (s' + 2) + y) then 0 else invMod p E (c * p ^ (s' + 2) + y) ^ 2) (p ^ (s' + 2)))
            (A_s p (s' + 1) E -
              2 * (c : Int) * (p : Int) ^ (s' + 2) * sumCoprime p (s' + 2) (fun y => invMod p E y ^ 3)) := by
        intro c _
        have hp_dvd : p ∣ p ^ (s' + 2) := nat_dvd_pow_self (by omega)
        have hs1 : sumInt (fun y => if p ∣ (c * p ^ (s' + 2) + y) then 0 else invMod p E (c * p ^ (s' + 2) + y) ^ 2) (p ^ (s' + 2)) =
            sumInt (fun y => if p ∣ y then 0 else invMod p E ((c : Int) * (p : Int) ^ (s' + 2) + (y : Int)) ^ 2) (p ^ (s' + 2)) := by
          apply sumInt_congr
          intro y _
          have hd : p ∣ (c * p ^ (s' + 2) + y) ↔ p ∣ y := by
            have hcp_dvd : p ∣ c * p ^ (s' + 2) := Nat.dvd_trans hp_dvd (Nat.dvd_mul_left _ _)
            constructor
            · intro h; exact nat_dvd_of_dvd_add_left hcp_dvd h
            · intro h; exact Nat.dvd_add hcp_dvd h
          by_cases hpy : p ∣ y
          · have hcp : p ∣ c * p ^ (s' + 2) + y := hd.mpr hpy
            simp [hpy, hcp]
          · have hcp : ¬ p ∣ c * p ^ (s' + 2) + y := fun h => hpy (hd.mp h)
            simp [hpy, hcp, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
        rw [hs1]
        have hcong : zmodEq ((p ^ (s' + 4) : Nat) : Int)
            (sumInt (fun y => if p ∣ y then 0 else invMod p E ((c : Int) * (p : Int) ^ (s' + 2) + (y : Int)) ^ 2) (p ^ (s' + 2)))
            (sumInt (fun y => if p ∣ y then 0 else
              (invMod p E y ^ 2 - 2 * (c : Int) * (p : Int) ^ (s' + 2) * invMod p E y ^ 3)) (p ^ (s' + 2))) := by
          apply zmodEq_sumInt
          intro y _
          by_cases hpy : p ∣ y
          · simp [hpy, zmodEq_refl]
          · simp only [hpy, ↓reduceIte]
            have hy_int : ¬ (p : Int) ∣ (y : Int) := fun h => hpy (Int.ofNat_dvd.mp h)
            have hsh := @inv_shift_sq_2 p E (s' + 2) hp (by omega) (by omega) (c : Int) (y : Int) hy_int
            have hdvd : ((p ^ (s' + 4) : Nat) : Int) ∣ ((p ^ (2 * (s' + 2)) : Nat) : Int) :=
              Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
            exact zmodEq_of_dvd hdvd (by simpa using hsh)
        have hsplit : sumInt (fun y => if p ∣ y then 0 else
              (invMod p E y ^ 2 - 2 * (c : Int) * (p : Int) ^ (s' + 2) * invMod p E y ^ 3)) (p ^ (s' + 2)) =
            A_s p (s' + 1) E -
              2 * (c : Int) * (p : Int) ^ (s' + 2) * sumCoprime p (s' + 2) (fun y => invMod p E y ^ 3) := by
          unfold A_s sumCoprime
          rw [show s' + 1 + 1 = s' + 2 by omega]
          have hsub : sumInt (fun y => if p ∣ y then 0 else
              (invMod p E y ^ 2 - 2 * (c : Int) * (p : Int) ^ (s' + 2) * invMod p E y ^ 3)) (p ^ (s' + 2)) =
              sumInt (fun y => if p ∣ y then 0 else invMod p E y ^ 2) (p ^ (s' + 2)) -
              sumInt (fun y => if p ∣ y then 0 else 2 * (c : Int) * (p : Int) ^ (s' + 2) * invMod p E y ^ 3) (p ^ (s' + 2)) := by
            rw [← sumInt_sub]
            apply sumInt_congr; intro y _; by_cases hpy : p ∣ y <;> simp [hpy]
          rw [hsub]
          congr 1
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro y _; by_cases hpy : p ∣ y <;> simp [hpy]
        rw [← hsplit]
        exact hcong
      have hsum := zmodEq_sumInt p hterm
      have hrhs_split : sumInt (fun c =>
            A_s p (s' + 1) E -
              2 * (c : Int) * (p : Int) ^ (s' + 2) * sumCoprime p (s' + 2) (fun y => invMod p E y ^ 3)) p =
          (p : Int) * A_s p (s' + 1) E -
            2 * (p : Int) ^ (s' + 2) * sumInt (fun c => (c : Int)) p * sumCoprime p (s' + 2) (fun y => invMod p E y ^ 3) := by
        rw [sumInt_sub]
        have hc0 : sumInt (fun _ => A_s p (s' + 1) E) p = (p : Int) * A_s p (s' + 1) E :=
          sumInt_const _ p
        have hc1 : sumInt (fun c => 2 * (c : Int) * (p : Int) ^ (s' + 2) * sumCoprime p (s' + 2) (fun y => invMod p E y ^ 3)) p =
            2 * (p : Int) ^ (s' + 2) * sumInt (fun c => (c : Int)) p * sumCoprime p (s' + 2) (fun y => invMod p E y ^ 3) := by
          have hpull : sumInt (fun c => 2 * (c : Int) * (p : Int) ^ (s' + 2) * sumCoprime p (s' + 2) (fun y => invMod p E y ^ 3)) p =
              sumInt (fun c => (2 * (p : Int) ^ (s' + 2) * (c : Int)) * sumCoprime p (s' + 2) (fun y => invMod p E y ^ 3)) p := by
            apply sumInt_congr; intro c _
            rw [Int.mul_assoc 2 (c : Int) ((p : Int) ^ (s' + 2)), Int.mul_comm (c : Int) ((p : Int) ^ (s' + 2)), ← Int.mul_assoc 2]
          rw [hpull, sumInt_mul_right, sumInt_mul_left]
        rw [hc0, hc1]
      rw [hrhs_split] at hsum
      have hlift : zmodEq ((p ^ (s' + 4) : Nat) : Int)
          ((p : Int) * A_s p (s' + 1) E)
          ((p : Int) ^ (s' + 2) * sumCoprime p 1 (fun u => invMod p E u ^ 2)) := by
        have hl := zmodEq_mul_lift (c := (p : Int)) ih'
        have hp_eq : (p : Int) * ((p ^ (s' + 1 + 2) : Nat) : Int) = ((p ^ (s' + 4) : Nat) : Int) := by
          rw [← Int.natCast_mul, Nat.mul_comm p, ← Nat.pow_succ]
        rw [hp_eq] at hl
        have hp_pow : (p : Int) * ((p : Int) ^ (s' + 1) * sumCoprime p 1 (fun u => invMod p E u ^ 2)) =
            (p : Int) ^ (s' + 2) * sumCoprime p 1 (fun u => invMod p E u ^ 2) := by
          rw [← Int.mul_assoc, Int.mul_comm (p : Int) ((p : Int) ^ (s' + 1)), ← Int.pow_succ]
        rw [← hp_pow]
        exact hl
      have hkill : zmodEq ((p ^ (s' + 4) : Nat) : Int)
          (2 * (p : Int) ^ (s' + 2) * sumInt (fun c => (c : Int)) p * sumCoprime p (s' + 2) (fun y => invMod p E y ^ 3)) 0 := by
        rcases sumInt_id_dvd hp (by omega) with ⟨k1, hk1⟩
        rcases @coprime_cube_sum_dvd p (s' + 2) E hp (by omega) (by omega) (by omega) with ⟨k2, hk2⟩
        rw [Int.sub_zero] at hk2
        rw [show ((p ^ (s' + 4) : Nat) : Int) = (p : Int) ^ (s' + 2) * (p : Int) * (p : Int) by
          rw [Int.natCast_pow, show s' + 4 = (s' + 2) + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]]
        refine ⟨2 * k1 * k2, ?_⟩
        rw [hk1, hk2, Int.sub_zero]
        have hre : ∀ P q a b : Int,
            2 * P * (q * a) * (q * b) = P * q * q * (2 * a * b) := by
          intro P q a b
          calc 2 * P * (q * a) * (q * b)
              = P * (2 * (q * a)) * (q * b) := by rw [Int.mul_comm 2 P, Int.mul_assoc P 2 (q * a)]
            _ = P * (q * (2 * a)) * (q * b) := by rw [Int.mul_left_comm 2 q a]
            _ = P * q * (2 * a * (q * b)) := by simp only [Int.mul_assoc]
            _ = P * q * (q * (2 * a * b)) := by rw [Int.mul_left_comm (2 * a) q b, Int.mul_assoc]
            _ = P * q * q * (2 * a * b) := by rw [← Int.mul_assoc (P * q) q]
        exact hre ((p : Int) ^ (s' + 2)) (p : Int) k1 k2
      have hfinal := zmodEq_trans hsum (zmodEq_sub hlift hkill)
      rw [Int.sub_zero] at hfinal
      rw [show s' + 1 + 1 + 2 = s' + 4 by omega, show s' + 1 + 1 = s' + 2 by omega]
      exact hfinal

theorem S2_congr {p s E u : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hE : 3 ≤ E) (hE2 : 2 * s + 2 ≤ E) :
    zmodEq ((p ^ (s + 2) : Nat) : Int)
      (sumInt (fun x => if p ∣ x then 0 else invMod p E x ^ 2) (u * p ^ (s + 1)))
      ((u : Int) * (p : Int) ^ s * sumCoprime p 1 (fun w => invMod p E w ^ 2)) := by
  rw [sumInt_mul_blocks]
  have hterm : ∀ q, q < u →
      zmodEq ((p ^ (s + 2) : Nat) : Int)
        (sumInt (fun y => if p ∣ (q * p ^ (s + 1) + y) then 0 else invMod p E (q * p ^ (s + 1) + y) ^ 2) (p ^ (s + 1)))
        (A_s p s E -
          2 * (q : Int) * (p : Int) ^ (s + 1) * sumCoprime p (s + 1) (fun y => invMod p E y ^ 3)) := by
    intro q _
    have hp_dvd : p ∣ p ^ (s + 1) := nat_dvd_pow_self (by omega)
    have hs1 : sumInt (fun y => if p ∣ (q * p ^ (s + 1) + y) then 0 else invMod p E (q * p ^ (s + 1) + y) ^ 2) (p ^ (s + 1)) =
        sumInt (fun y => if p ∣ y then 0 else invMod p E ((q : Int) * (p : Int) ^ (s + 1) + (y : Int)) ^ 2) (p ^ (s + 1)) := by
      apply sumInt_congr
      intro y _
      have hd : p ∣ (q * p ^ (s + 1) + y) ↔ p ∣ y := by
        have hqp_dvd : p ∣ q * p ^ (s + 1) := Nat.dvd_trans hp_dvd (Nat.dvd_mul_left _ _)
        constructor
        · intro h; exact nat_dvd_of_dvd_add_left hqp_dvd h
        · intro h; exact Nat.dvd_add hqp_dvd h
      by_cases hpy : p ∣ y
      · have hcp : p ∣ q * p ^ (s + 1) + y := hd.mpr hpy
        simp [hpy, hcp]
      · have hcp : ¬ p ∣ q * p ^ (s + 1) + y := fun h => hpy (hd.mp h)
        simp [hpy, hcp, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [hs1]
    have hcong : zmodEq ((p ^ (s + 2) : Nat) : Int)
        (sumInt (fun y => if p ∣ y then 0 else invMod p E ((q : Int) * (p : Int) ^ (s + 1) + (y : Int)) ^ 2) (p ^ (s + 1)))
        (sumInt (fun y => if p ∣ y then 0 else
          (invMod p E y ^ 2 - 2 * (q : Int) * (p : Int) ^ (s + 1) * invMod p E y ^ 3)) (p ^ (s + 1))) := by
      apply zmodEq_sumInt
      intro y _
      by_cases hpy : p ∣ y
      · simp [hpy, zmodEq_refl]
      · simp only [hpy, ↓reduceIte]
        have hy_int : ¬ (p : Int) ∣ (y : Int) := fun h => hpy (Int.ofNat_dvd.mp h)
        have hsh := @inv_shift_sq_2 p E (s + 1) hp (by omega) (by omega) (q : Int) (y : Int) hy_int
        have hdvd : ((p ^ (s + 2) : Nat) : Int) ∣ ((p ^ (2 * (s + 1)) : Nat) : Int) :=
          Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
        exact zmodEq_of_dvd hdvd (by simpa using hsh)
    have hsplit : sumInt (fun y => if p ∣ y then 0 else
          (invMod p E y ^ 2 - 2 * (q : Int) * (p : Int) ^ (s + 1) * invMod p E y ^ 3)) (p ^ (s + 1)) =
        A_s p s E -
          2 * (q : Int) * (p : Int) ^ (s + 1) * sumCoprime p (s + 1) (fun y => invMod p E y ^ 3) := by
      unfold A_s sumCoprime
      have hsub : sumInt (fun y => if p ∣ y then 0 else
          (invMod p E y ^ 2 - 2 * (q : Int) * (p : Int) ^ (s + 1) * invMod p E y ^ 3)) (p ^ (s + 1)) =
          sumInt (fun y => if p ∣ y then 0 else invMod p E y ^ 2) (p ^ (s + 1)) -
          sumInt (fun y => if p ∣ y then 0 else 2 * (q : Int) * (p : Int) ^ (s + 1) * invMod p E y ^ 3) (p ^ (s + 1)) := by
        rw [← sumInt_sub]
        apply sumInt_congr; intro y _; by_cases hpy : p ∣ y <;> simp [hpy]
      rw [hsub]
      congr 1
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro y _; by_cases hpy : p ∣ y <;> simp [hpy]
    rw [← hsplit]
    exact hcong
  have hsum := zmodEq_sumInt u hterm
  have hrhs_split : sumInt (fun q =>
        A_s p s E -
          2 * (q : Int) * (p : Int) ^ (s + 1) * sumCoprime p (s + 1) (fun y => invMod p E y ^ 3)) u =
      (u : Int) * A_s p s E -
        2 * (p : Int) ^ (s + 1) * sumInt (fun q => (q : Int)) u * sumCoprime p (s + 1) (fun y => invMod p E y ^ 3) := by
    rw [sumInt_sub]
    have hc0 : sumInt (fun _ => A_s p s E) u = (u : Int) * A_s p s E := sumInt_const _ u
    have hc1 : sumInt (fun q => 2 * (q : Int) * (p : Int) ^ (s + 1) * sumCoprime p (s + 1) (fun y => invMod p E y ^ 3)) u =
        2 * (p : Int) ^ (s + 1) * sumInt (fun q => (q : Int)) u * sumCoprime p (s + 1) (fun y => invMod p E y ^ 3) := by
      have hpull : sumInt (fun q => 2 * (q : Int) * (p : Int) ^ (s + 1) * sumCoprime p (s + 1) (fun y => invMod p E y ^ 3)) u =
          sumInt (fun q => (2 * (p : Int) ^ (s + 1) * (q : Int)) * sumCoprime p (s + 1) (fun y => invMod p E y ^ 3)) u := by
        apply sumInt_congr; intro q _
        rw [Int.mul_assoc 2 (q : Int) ((p : Int) ^ (s + 1)), Int.mul_comm (q : Int) ((p : Int) ^ (s + 1)), ← Int.mul_assoc 2]
      rw [hpull, sumInt_mul_right, sumInt_mul_left]
    rw [hc0, hc1]
  rw [hrhs_split] at hsum
  have hAs := zmodEq_mul_left (c := (u : Int)) (A_s_congr hp hp5 hE (by omega) :
    zmodEq ((p ^ (s + 2) : Nat) : Int) (A_s p s E) ((p : Int) ^ s * sumCoprime p 1 (fun w => invMod p E w ^ 2)))
  have hkill : zmodEq ((p ^ (s + 2) : Nat) : Int)
      (2 * (p : Int) ^ (s + 1) * sumInt (fun q => (q : Int)) u * sumCoprime p (s + 1) (fun y => invMod p E y ^ 3)) 0 := by
    rcases @coprime_cube_sum_dvd p (s + 1) E hp (by omega) (by omega) (by omega) with ⟨k2, hk2⟩
    rw [Int.sub_zero] at hk2
    rw [show ((p ^ (s + 2) : Nat) : Int) = (p : Int) ^ (s + 1) * (p : Int) by
      rw [Int.natCast_pow, Int.pow_succ]]
    refine ⟨2 * sumInt (fun q => (q : Int)) u * k2, ?_⟩
    rw [hk2, Int.sub_zero]
    rw [Int.mul_assoc 2 ((p : Int) ^ (s + 1)) (sumInt (fun q => (q : Int)) u)]
    rw [Int.mul_comm ((p : Int) ^ (s + 1)) (sumInt (fun q => (q : Int)) u)]
    rw [← Int.mul_assoc 2 (sumInt (fun q => (q : Int)) u) ((p : Int) ^ (s + 1))]
    rw [Int.mul_assoc (2 * sumInt (fun q => (q : Int)) u) ((p : Int) ^ (s + 1)) ((p : Int) * k2)]
    rw [Int.mul_comm (2 * sumInt (fun q => (q : Int)) u) (((p : Int) ^ (s + 1)) * ((p : Int) * k2))]
    rw [← Int.mul_assoc ((p : Int) ^ (s + 1)) (p : Int) k2]
    rw [Int.mul_assoc (((p : Int) ^ (s + 1)) * (p : Int)) k2 (2 * sumInt (fun q => (q : Int)) u)]
    congr 1
    rw [Int.mul_comm k2]
  have hfinal := zmodEq_trans hsum (zmodEq_sub hAs hkill)
  rw [Int.sub_zero, ← Int.mul_assoc] at hfinal
  have hcongr_lhs : sumInt (fun c => sumInt (fun y => if p ∣ c * p ^ (s + 1) + y then 0 else invMod p E ↑(c * p ^ (s + 1) + y) ^ 2) (p ^ (s + 1))) u =
      sumInt (fun k => sumInt (fun y => if p ∣ k * p ^ (s + 1) + y then 0 else invMod p E (↑k * ↑p ^ (s + 1) + ↑y) ^ 2) (p ^ (s + 1))) u := by
    apply sumInt_congr; intro c _
    apply sumInt_congr; intro y _
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rw [hcongr_lhs]
  exact hfinal

end A212334
