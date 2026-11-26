import A212334Proof.ProductIdentity

/-!
# Main Theorems: Bala's Supercongruence Conjectures (OEIS A212334)

We prove both conjectures unconditionally in pure Lean 4 (zero Mathlib, zero `sorry`):
- `conjecture_1`: ∀ prime p ≥ 5, a(p) ≡ 1 (mod p^5).
- `conjecture_2`: ∀ prime p ≥ 5, ∀ r ≥ 2, a(p^r) ≡ a(p^(r-1)) (mod p^(3r+3)).
-/

namespace A212334

private theorem pow_pred_mul {p r : Nat} (hr : 1 ≤ r) : p ^ r = p * p ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp [Nat.pow_succ, Nat.mul_comm]

private theorem sumInt_neg (f : Nat → Int) (n : Nat) : sumInt (fun k => -f k) n = -sumInt f n := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt_succ, sumInt_succ, ih]; omega

private theorem sumInt_zero (n : Nat) : sumInt (fun _ => (0 : Int)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumInt_succ, ih, Int.add_zero]

private theorem sumInt_split_if_zero (f : Nat → Int) (n : Nat) (hn : 0 < n) :
    sumInt f n = f 0 + sumInt (fun k => if k = 0 then 0 else f k) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m with
  | zero => simp [sumInt]
  | succ m ih =>
    rw [sumInt_succ f (m + 1), sumInt_succ (fun k => if k = 0 then 0 else f k) (m + 1),
        ih, if_neg (by omega : m + 1 ≠ 0), Int.add_assoc]

/-! ## Helper: Product Expansion `(1 + M * f i)` mod `M^2` -/

theorem prod_one_add_mod (M : Int) (f : Nat → Int) (n : Nat) :
    zmodEq (M ^ 2) (prodInt (fun i => 1 + M * f i) n) (1 + M * sumInt f n) := by
  induction n with
  | zero => simp [prodInt, sumInt, zmodEq_refl]
  | succ n ih =>
    rw [prodInt_succ, sumInt_succ]
    have hmul := zmodEq_mul_right (c := 1 + M * f n) ih
    have hexp : (1 + M * sumInt f n) * (1 + M * f n) =
        (1 + M * (sumInt f n + f n)) + M ^ 2 * (sumInt f n * f n) := by
      rw [int_pow_two M]
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      let S := sumInt f n
      let F := f n
      change 1 + M * S + (M * F + M * S * (M * F)) = 1 + (M * S + M * F) + M * M * (S * F)
      have hre : M * S * (M * F) = M * M * (S * F) := by
        rw [Int.mul_assoc M S (M * F), Int.mul_left_comm S M F, ← Int.mul_assoc M M (S * F)]
      rw [hre]
      omega
    have hkill : zmodEq (M ^ 2) ((1 + M * (sumInt f n + f n)) + M ^ 2 * (sumInt f n * f n))
        (1 + M * (sumInt f n + f n)) := by
      refine ⟨sumInt f n * f n, ?_⟩
      omega
    rw [hexp] at hmul
    exact zmodEq_trans hmul hkill

/-! ## Conjecture 1: `a(p) ≡ 1 (mod p^5)` for all primes `p ≥ 5` -/

theorem conjecture_1 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    zmodEq ((p ^ 5 : Nat) : Int) (a p : Int) 1 := by
  have hp_ne : p ≠ 0 := Nat.ne_of_gt hp.pos
  have ha_eq : (a p : Int) - 1 = sumInt (fun k => if k = 0 then 0 else (T p k : Int)) p := by
    unfold a
    rw [if_neg hp_ne, sumNat_cast, sumInt_split_if_zero (fun k => (T p k : Int)) p hp.pos, T_zero]
    omega
  change ((p ^ 5 : Nat) : Int) ∣ ((a p : Int) - 1)
  rw [ha_eq]
  suffices h : zmodEq ((p ^ 5 : Nat) : Int) (sumInt (fun k => if k = 0 then 0 else (T p k : Int)) p) 0 by
    simpa [zmodEq, Int.sub_zero] using h
  have hterm : ∀ k, k < p →
      zmodEq ((p ^ 5 : Nat) : Int)
        (if k = 0 then 0 else (T p k : Int))
        (if k = 0 then 0 else (p : Int) ^ 4 * invMod p 5 k ^ 4 - (p : Int) ^ 3 * invMod p 5 k ^ 3) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [zmodEq_refl]
    · simp only [hk0, ↓reduceIte]
      have hk1 : 1 ≤ k := by omega
      have hstar := T_exact_int_identity p k hk1 hk
      let P_k := prodInt (fun i => if i = 0 then 1 else (i : Int) ^ 4) k
      have hk_nd : ¬ (p : Int) ∣ (k : Int) := not_int_dvd_of_lt hk1 hk
      have hP_nd : ¬ (p : Int) ∣ P_k := by
        apply not_dvd_prodInt hp
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; simp only [↓reduceIte]
          intro hd; have := Int.le_of_dvd (by decide) hd; have := hp.two_le; omega
        · simp only [hi0, ↓reduceIte]
          have hi_lt : i < p := by omega
          exact not_dvd_pow hp (not_int_dvd_of_lt (by omega) hi_lt) 4
      have hfact_k4 : (fact k : Int) ^ 4 = (k : Int) ^ 4 * P_k := by
        rw [fact_eq_prodInt k, prodInt_succ, if_neg hk0, int_mul_pow, Int.mul_comm _ ((k : Int) ^ 4)]
        congr 1
        rw [← prodInt_pow]
        apply prodInt_congr; intro i _; by_cases hi0 : i = 0 <;> simp [hi0]
      have hprod_mod : zmodEq ((p ^ 2 : Nat) : Int)
          (prodInt (fun i => if i = 0 then 1 else ((i : Int) ^ 2 - (p : Int) ^ 2) ^ 2) k) P_k := by
        apply zmodEq_prodInt; intro i _
        by_cases hi0 : i = 0
        · subst hi0; simp [zmodEq_refl]
        · simp only [hi0, ↓reduceIte]
          have hsub : zmodEq ((p ^ 2 : Nat) : Int) ((i : Int) ^ 2 - (p : Int) ^ 2) ((i : Int) ^ 2) := by
            refine ⟨-1, ?_⟩; rw [Int.natCast_pow]; omega
          have h4 := zmodEq_pow 2 hsub
          rw [← int_pow_mul, show 2 * 2 = 4 by rfl] at h4
          exact h4
      have hlift1 := zmodEq_mul_lift (c := (p : Int) ^ 3 * ((p : Int) - (k : Int))) hprod_mod
      have hp5_eq : ((p : Int) ^ 3 * ((p : Int) - (k : Int))) * ((p ^ 2 : Nat) : Int) =
          ((p ^ 5 : Nat) : Int) * ((p : Int) - (k : Int)) := by
        rw [Int.natCast_pow, Int.natCast_pow, Int.mul_assoc ((p : Int) ^ 3),
            Int.mul_comm ((p : Int) - (k : Int)) ((p : Int) ^ 2), ← Int.mul_assoc, ← int_pow_add]
      have hstar_mod : zmodEq ((p ^ 5 : Nat) : Int)
          ((k : Int) ^ 4 * P_k * (T p k : Int))
          ((p : Int) ^ 3 * ((p : Int) - (k : Int)) * P_k) := by
        rw [← hfact_k4, hstar]
        rw [hp5_eq] at hlift1
        exact zmodEq_of_dvd ⟨(p : Int) - (k : Int), rfl⟩ hlift1
      have hcancel_P : zmodEq ((p ^ 5 : Nat) : Int)
          ((k : Int) ^ 4 * (T p k : Int))
          ((p : Int) ^ 3 * ((p : Int) - (k : Int))) := by
        apply zmodEq_cancel_coprime hp 5 hP_nd
        rw [Int.mul_comm P_k ((k : Int) ^ 4 * (T p k : Int)),
            Int.mul_comm P_k ((p : Int) ^ 3 * ((p : Int) - (k : Int))),
            Int.mul_assoc ((k : Int) ^ 4) (T p k : Int) P_k,
            Int.mul_comm (T p k : Int) P_k,
            ← Int.mul_assoc ((k : Int) ^ 4) P_k (T p k : Int)]
        exact hstar_mod
      have hinv1 : zmodEq ((p ^ 5 : Nat) : Int) ((k : Int) * invMod p 5 k) 1 :=
        mul_invMod_zmodEq hp 5 hk_nd
      have hinv4 : zmodEq ((p ^ 5 : Nat) : Int) ((k : Int) ^ 4 * invMod p 5 k ^ 4) 1 := by
        rw [← int_mul_pow]; simpa using zmodEq_pow 4 hinv1
      have hT_left : zmodEq ((p ^ 5 : Nat) : Int)
          (T p k : Int) (invMod p 5 k ^ 4 * ((k : Int) ^ 4 * (T p k : Int))) := by
        have hL := zmodEq_mul_right (c := (T p k : Int)) (zmodEq_symm hinv4)
        rw [Int.one_mul, Int.mul_comm ((k : Int) ^ 4) (invMod p 5 k ^ 4),
            Int.mul_assoc (invMod p 5 k ^ 4) ((k : Int) ^ 4) (T p k : Int)] at hL
        exact hL
      have hT_right := zmodEq_mul_left (c := invMod p 5 k ^ 4) hcancel_P
      have hdiff_mod : zmodEq ((p ^ 2 : Nat) : Int)
          (invMod p 5 k ^ 4 * ((p : Int) - (k : Int)))
          ((p : Int) * invMod p 5 k ^ 4 - invMod p 5 k ^ 3) := by
        rw [Int.mul_sub, Int.mul_comm (invMod p 5 k ^ 4) (p : Int)]
        apply zmodEq_sub (zmodEq_refl _ _)
        have h4eq : invMod p 5 k ^ 4 * (k : Int) = ((k : Int) * invMod p 5 k) * invMod p 5 k ^ 3 := by
          rw [int_pow_four, int_pow_three, Int.mul_comm (invMod p 5 k * invMod p 5 k * invMod p 5 k * invMod p 5 k) (k : Int)]
          simp only [Int.mul_assoc]
        rw [h4eq]
        have hinv1_2 : zmodEq ((p ^ 2 : Nat) : Int) ((k : Int) * invMod p 5 k) 1 :=
          zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by decide : 2 ≤ 5))) hinv1
        simpa [Int.one_mul] using zmodEq_mul_right (c := invMod p 5 k ^ 3) hinv1_2
      have hlift2 := zmodEq_mul_lift (c := (p : Int) ^ 3) hdiff_mod
      have hp5_eq2 : (p : Int) ^ 3 * ((p ^ 2 : Nat) : Int) = ((p ^ 5 : Nat) : Int) := by
        rw [Int.natCast_pow, Int.natCast_pow, ← int_pow_add]
      rw [hp5_eq2] at hlift2
      have hre_lhs : invMod p 5 k ^ 4 * ((p : Int) ^ 3 * ((p : Int) - (k : Int))) =
          (p : Int) ^ 3 * (invMod p 5 k ^ 4 * ((p : Int) - (k : Int))) := by
        rw [Int.mul_left_comm]
      have hre_rhs : (p : Int) ^ 3 * ((p : Int) * invMod p 5 k ^ 4 - invMod p 5 k ^ 3) =
          (p : Int) ^ 4 * invMod p 5 k ^ 4 - (p : Int) ^ 3 * invMod p 5 k ^ 3 := by
        rw [Int.mul_sub, ← Int.mul_assoc, ← Int.pow_succ]
      rw [← hre_lhs, hre_rhs] at hlift2
      exact zmodEq_trans hT_left (zmodEq_trans hT_right hlift2)
  have hsum := zmodEq_sumInt p hterm
  have hsum_split : sumInt (fun k => if k = 0 then 0 else (p : Int) ^ 4 * invMod p 5 k ^ 4 - (p : Int) ^ 3 * invMod p 5 k ^ 3) p =
      (p : Int) ^ 4 * sumCoprime p 1 (fun k => invMod p 5 k ^ 4) -
      (p : Int) ^ 3 * sumCoprime p 1 (fun k => invMod p 5 k ^ 3) := by
    unfold sumCoprime
    rw [Nat.pow_one, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub]
    apply sumInt_congr; intro k hk
    have hpk : p ∣ k ↔ k = 0 := by
      constructor
      · intro hd
        rcases hd with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q => have : p * (q + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos q); omega
      · intro hk0; subst hk0; exact Nat.dvd_zero p
    by_cases hk0 : k = 0
    · subst hk0; simp [Nat.dvd_zero]
    · have hp_nd : ¬ p ∣ k := fun h => hk0 (hpk.mp h); simp [hk0, hp_nd]
  rw [hsum_split] at hsum
  have h2_nd : ¬ (p : Int) ∣ (2 : Int) := not_int_dvd_of_lt (by decide : (0 : Nat) < 2) (by omega : (2 : Nat) < p)
  apply zmodEq_cancel_coprime hp 5 h2_nd
  rw [Int.mul_zero]
  have h2sum := zmodEq_mul_left (c := (2 : Int)) hsum
  have hpair := @pair_inv3_sum p 1 5 hp (by decide) (by decide)
  have hp1_int : (p : Int) ^ 1 = (p : Int) := by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [Nat.mul_one, hp1_int] at hpair
  have hpair_lift := zmodEq_mul_lift (c := (p : Int) ^ 3) hpair
  have hp5_eq : (p : Int) ^ 3 * ((p ^ 2 : Nat) : Int) = ((p ^ 5 : Nat) : Int) := by
    rw [Int.natCast_pow, Int.natCast_pow, ← int_pow_add]
  rw [hp5_eq] at hpair_lift
  have hcomb : zmodEq ((p ^ 5 : Nat) : Int)
      (2 * ((p : Int) ^ 4 * sumCoprime p 1 (fun k => invMod p 5 k ^ 4) -
            (p : Int) ^ 3 * sumCoprime p 1 (fun k => invMod p 5 k ^ 3)))
      (5 * (p : Int) ^ 4 * sumCoprime p 1 (fun k => invMod p 5 k ^ 4)) := by
    let H4 := sumCoprime p 1 (fun k => invMod p 5 k ^ 4)
    let H3 := sumCoprime p 1 (fun k => invMod p 5 k ^ 3)
    have hre1 : 2 * ((p : Int) ^ 4 * H4 - (p : Int) ^ 3 * H3) =
        2 * (p : Int) ^ 4 * H4 - (p : Int) ^ 3 * (2 * H3) := by
      rw [Int.mul_sub, Int.mul_assoc 2 ((p : Int) ^ 4) H4, Int.mul_left_comm 2 ((p : Int) ^ 3) H3]
    have hre2 : 2 * (p : Int) ^ 4 * H4 - (p : Int) ^ 3 * (-3 * (p : Int) * H4) =
        5 * (p : Int) ^ 4 * H4 := by
      simp only [Int.neg_mul]
      rw [Int.mul_neg]
      have h3p : (p : Int) ^ 3 * (3 * (p : Int) * H4) = 3 * (p : Int) ^ 4 * H4 := by
        rw [Int.mul_assoc 3 (p : Int) H4, Int.mul_left_comm ((p : Int) ^ 3) 3 ((p : Int) * H4),
            ← Int.mul_assoc ((p : Int) ^ 3) (p : Int) H4, ← Int.pow_succ, Int.mul_assoc 3]
      rw [h3p]
      rw [Int.mul_assoc 2 ((p : Int) ^ 4) H4, Int.mul_assoc 3 ((p : Int) ^ 4) H4, Int.mul_assoc 5 ((p : Int) ^ 4) H4]
      generalize (p : Int) ^ 4 * H4 = A
      omega
    rw [hre1]
    have hsub := zmodEq_sub (zmodEq_refl ((p ^ 5 : Nat) : Int) (2 * (p : Int) ^ 4 * H4)) hpair_lift
    rw [hre2] at hsub
    exact hsub
  have hkill : zmodEq ((p ^ 5 : Nat) : Int)
      (5 * (p : Int) ^ 4 * sumCoprime p 1 (fun k => invMod p 5 k ^ 4)) 0 := by
    by_cases hp5_eq : p = 5
    · subst hp5_eq
      refine ⟨sumCoprime 5 1 (fun k => invMod 5 5 k ^ 4), ?_⟩
      have h55 : ((5 ^ 5 : Nat) : Int) = 5 * (5 : Int) ^ 4 := by decide
      rw [Int.sub_zero, h55]
      rfl
    · have hp7 : 7 ≤ p := by
        have hne6 : p ≠ 6 := by
          intro h6; subst h6
          have hd : 2 ∣ 6 := by decide
          rcases hp.2 2 hd with h | h <;> omega
        omega
      rcases @H4_dvd_ge7 p 5 hp hp7 (by decide) with ⟨k4, hk4⟩
      rw [Int.sub_zero] at hk4
      refine ⟨5 * k4, ?_⟩
      rw [Int.sub_zero, Int.natCast_pow, hk4]
      rw [Int.pow_succ (p : Int) 4,
          Int.mul_comm 5 ((p : Int) ^ 4),
          Int.mul_assoc ((p : Int) ^ 4) 5 ((p : Int) * k4),
          Int.mul_left_comm 5 (p : Int) k4,
          ← Int.mul_assoc ((p : Int) ^ 4) (p : Int) (5 * k4)]
  exact zmodEq_trans h2sum (zmodEq_trans hcomb hkill)

/-! ## Conjecture 2, Part 1: Multiples of `p` (`k = p * j`) -/

theorem part1_congruence {p r : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (sumInt (fun j => if j = 0 then 0 else (T (p ^ r) (p * j) : Int) - (T (p ^ (r - 1)) j : Int)) (p ^ (r - 1)))
      0 := by
  let E := 4 * r
  let H2 := sumCoprime p 1 (fun w => invMod p E w ^ 2)
  have hp_pow_sub : p ^ (r - 1) = p * p ^ (r - 2) := pow_pred_mul (by omega)
  have hterm : ∀ j, j < p ^ (r - 1) →
      zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
        (if j = 0 then 0 else (T (p ^ r) (p * j) : Int) - (T (p ^ (r - 1)) j : Int))
        (if p ^ (r - 2) ∣ j then
          (if j = 0 then 0 else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E ((j / p ^ (r - 2) : Nat) : Int) ^ 2)
         else 0) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have hd0 : p ^ (r - 2) ∣ 0 := Nat.dvd_zero _
      simp [hd0, zmodEq_refl]
    · simp only [hj0, ↓reduceIte]
      have hj1 : 1 ≤ j := by omega
      have hratio := T_prime_power_ratio hp hr hj1 hj
      let Pcop := prodInt (fun i => if p ∣ i then 1 else (i : Int) ^ 4) (p * j)
      let Pdiff := prodInt (fun i => if p ∣ i then 1 else ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2) (p * j)
      let Pinv := prodInt (fun i => if p ∣ i then 1 else invMod p E i ^ 4) (p * j)
      let S2 := sumInt (fun i => if p ∣ i then 0 else invMod p E i ^ 2) (p * j)
      have hPcop_inv : zmodEq ((p ^ (4 * r) : Nat) : Int) (Pinv * Pcop) 1 := by
        have h1_eq : prodInt (fun _ => (1 : Int)) (p * j) = 1 := by
          clear hratio hj1 hj; induction (p * j) with
          | zero => simp [prodInt]
          | succ n ih => rw [prodInt_succ, ih, Int.mul_one]
        have h2 : zmodEq ((p ^ (4 * r) : Nat) : Int) (Pinv * Pcop) (prodInt (fun _ => (1 : Int)) (p * j)) := by
          dsimp only [Pinv, Pcop]
          rw [← prodInt_mul]
          apply zmodEq_prodInt; intro i _
          by_cases hpi : p ∣ i
          · simp [hpi, zmodEq_refl]
          · simp only [hpi, ↓reduceIte]
            have hi_int : ¬ (p : Int) ∣ (i : Int) := fun h => hpi (Int.ofNat_dvd.mp h)
            have h1 := mul_invMod_zmodEq hp E hi_int
            have h4 := zmodEq_pow 4 h1
            rw [int_mul_pow, Int.mul_comm ((i : Int) ^ 4)] at h4
            simpa using h4
        rw [h1_eq] at h2
        exact h2
      have hPdiff_inv : zmodEq ((p ^ (4 * r) : Nat) : Int) (Pdiff * Pinv) (1 - 2 * (p : Int) ^ (2 * r) * S2) := by
        let M := -2 * (p : Int) ^ (2 * r)
        have hprod1 : zmodEq ((p ^ (4 * r) : Nat) : Int)
            (Pdiff * Pinv)
            (prodInt (fun i => 1 + M * (if p ∣ i then 0 else invMod p E i ^ 2)) (p * j)) := by
          dsimp only [Pdiff, Pinv]
          rw [← prodInt_mul]
          apply zmodEq_prodInt; intro i _
          by_cases hpi : p ∣ i
          · simp [hpi, zmodEq_refl]
          · simp only [hpi, ↓reduceIte]
            have hi_int : ¬ (p : Int) ∣ (i : Int) := fun h => hpi (Int.ofNat_dvd.mp h)
            have h1 := mul_invMod_zmodEq hp E hi_int
            have h2 := zmodEq_pow 2 h1
            have h4 := zmodEq_pow 4 h1
            rw [int_mul_pow] at h2 h4
            have hexp : ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2 * invMod p E i ^ 4 =
                ((i : Int) ^ 4 * invMod p E i ^ 4) +
                M * (((i : Int) ^ 2 * invMod p E i ^ 2) * invMod p E i ^ 2) +
                (p : Int) ^ (4 * r) * invMod p E i ^ 4 := by
              have hsq2 : ((i : Int) ^ 2 - (p : Int) ^ (2 * r)) ^ 2 =
                  (i : Int) ^ 4 - 2 * (p : Int) ^ (2 * r) * (i : Int) ^ 2 + (p : Int) ^ (4 * r) := by
                rw [int_pow_two ((i : Int) ^ 2 - (p : Int) ^ (2 * r)),
                    int_pow_four (i : Int), int_pow_two (i : Int),
                    Int.sub_mul, Int.mul_sub, Int.mul_sub,
                    Int.mul_comm ((p : Int) ^ (2 * r)) ((i : Int) * (i : Int)),
                    ← Int.mul_assoc ((i : Int) * (i : Int)) (i : Int) (i : Int)]
                have hp4r : (p : Int) ^ (2 * r) * (p : Int) ^ (2 * r) = (p : Int) ^ (4 * r) := by
                  rw [← int_pow_add, show 2 * r + 2 * r = 4 * r by omega]
                rw [hp4r]
                let ii := (i : Int) * (i : Int)
                let P2r := (p : Int) ^ (2 * r)
                rw [Int.mul_comm ii P2r, Int.mul_assoc 2 P2r ii]
                generalize (i : Int) * (i : Int) * (i : Int) * (i : Int) = X
                generalize P2r * ii = Y
                generalize (p : Int) ^ (4 * r) = Z
                omega
              rw [hsq2, Int.add_mul, Int.sub_mul]
              have h2r_eq : (2 * (p : Int) ^ (2 * r) * (i : Int) ^ 2) * invMod p E i ^ 4 =
                  -(M * (((i : Int) ^ 2 * invMod p E i ^ 2) * invMod p E i ^ 2)) := by
                dsimp only [M]
                rw [int_pow_four (invMod p E i), int_pow_two (invMod p E i), int_pow_two (i : Int)]
                simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]
              rw [h2r_eq]; omega
            rw [hexp]
            have hz1 : zmodEq ((p ^ (4 * r) : Nat) : Int)
                ((i : Int) ^ 4 * invMod p E i ^ 4 + M * (((i : Int) ^ 2 * invMod p E i ^ 2) * invMod p E i ^ 2))
                (1 + M * (1 * invMod p E i ^ 2)) := by
              apply zmodEq_add (by simpa using h4)
              apply zmodEq_mul_left
              exact zmodEq_mul_right (by simpa using h2)
            have hz2 : zmodEq ((p ^ (4 * r) : Nat) : Int) ((p : Int) ^ (4 * r) * invMod p E i ^ 4) 0 := by
              refine ⟨invMod p E i ^ 4, ?_⟩; rw [Int.sub_zero, Int.natCast_pow]
            have hz3 := zmodEq_add hz1 hz2
            rw [Int.add_zero, Int.one_mul] at hz3
            exact hz3
        have hprod2 := prod_one_add_mod M (fun i => if p ∣ i then 0 else invMod p E i ^ 2) (p * j)
        have hM2_dvd : ((p ^ (4 * r) : Nat) : Int) ∣ M ^ 2 := by
          dsimp only [M]
          rw [int_mul_pow, ← int_pow_mul, show 2 * r * 2 = 4 * r by omega, Int.natCast_pow]
          exact ⟨(-2 : Int) ^ 2, Int.mul_comm _ _⟩
        have hprod2' := zmodEq_of_dvd hM2_dvd hprod2
        have hcomb := zmodEq_trans hprod1 hprod2'
        have hS2_eq : 1 + M * sumInt (fun i => if p ∣ i then 0 else invMod p E i ^ 2) (p * j) =
            1 - 2 * (p : Int) ^ (2 * r) * S2 := by
          dsimp only [M, S2]; rw [Int.neg_mul, Int.neg_mul]; omega
        rw [hS2_eq] at hcomb
        exact hcomb
      -- Lift both by T(p^(r-1), j) and T(p^r, p*j) using T_dvd_pow
      have hvp_j := vp_spec hp (by omega : 0 < j)
      let s := vp p j
      let u := pPartFree p j
      have hj_eq : j = p ^ s * u := hvp_j.1
      have hu_nd : ¬ p ∣ u := hvp_j.2
      have hu_pos : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with hu0 | hup
        · rw [hu0, Nat.mul_zero] at hj_eq; omega
        · exact hup
      have hs_lt : s < r - 1 := by
        apply Classical.byContradiction; intro hge
        have hle : p ^ (r - 1) ≤ p ^ s := Nat.pow_le_pow_right hp.pos (by omega)
        have hle2 : p ^ s ≤ j := by rw [hj_eq]; exact Nat.le_mul_of_pos_right (p ^ s) hu_pos
        omega
      have hdvd_Tsmall : ((p ^ (3 * (r - 1 - s)) : Nat) : Int) ∣ (T (p ^ (r - 1)) j : Int) :=
        T_dvd_pow hp hj1 hj
      have hdvd_Tsmall3 : ((p ^ 3 : Nat) : Int) ∣ (T (p ^ (r - 1)) j : Int) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))) hdvd_Tsmall
      have hpj_lt : p * j < p ^ r := by
        rw [pow_pred_mul (by omega : 1 ≤ r)]; exact Nat.mul_lt_mul_of_pos_left hj hp.pos
      have hvp_pj : vp p (p * j) = s + 1 := by
        have := vp_mul_p_add hp (by omega : 0 < j); omega
      have hdvd_Tbig : ((p ^ (3 * (r - (s + 1))) : Nat) : Int) ∣ (T (p ^ r) (p * j) : Int) := by
        have h := T_dvd_pow hp (Nat.mul_pos hp.pos hj1) hpj_lt
        rw [hvp_pj] at h; exact h
      have hdvd_Tbig3 : ((p ^ 3 : Nat) : Int) ∣ (T (p ^ r) (p * j) : Int) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))) hdvd_Tbig
      have hmod_ge : 3 * r + 3 ≤ 4 * r + 3 := by omega
      have hstep1 : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
          (T (p ^ r) (p * j) : Int) (Pinv * (Pcop * (T (p ^ r) (p * j) : Int))) := by
        rcases hdvd_Tbig3 with ⟨Tb, hTb⟩
        have hdvd_mod : ((p ^ (3 * r + 3) : Nat) : Int) ∣ ((p ^ (4 * r) : Nat) : Int) * ((p ^ 3 : Nat) : Int) := by
          rw [← Int.natCast_mul, ← Nat.pow_add]
          exact Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hmod_ge)
        have hL' : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
            (T (p ^ r) (p * j) : Int) ((T (p ^ r) (p * j) : Int) * (Pinv * Pcop)) := by
          apply zmodEq_of_dvd hdvd_mod
          have hlift := zmodEq_mul_lift (c := ((p ^ 3 : Nat) : Int) * Tb) (zmodEq_symm hPcop_inv)
          rw [Int.mul_one] at hlift
          have hre_mod : ((p ^ 3 : Nat) : Int) * Tb * ((p ^ (4 * r) : Nat) : Int) =
              ((p ^ (4 * r) : Nat) : Int) * ((p ^ 3 : Nat) : Int) * Tb := by
            rw [Int.mul_comm (((p ^ 3 : Nat) : Int) * Tb), ← Int.mul_assoc]
          rw [hre_mod, ← hTb] at hlift
          exact zmodEq_of_dvd ⟨Tb, rfl⟩ hlift
        have hre : (T (p ^ r) (p * j) : Int) * (Pinv * Pcop) = Pinv * (Pcop * (T (p ^ r) (p * j) : Int)) := by
          rw [Int.mul_comm (T (p ^ r) (p * j) : Int) (Pinv * Pcop), Int.mul_assoc Pinv Pcop]
        rw [← hre]; exact hL'
      have hstep2 : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
          (Pinv * ((T (p ^ (r - 1)) j : Int) * Pdiff))
          ((T (p ^ (r - 1)) j : Int) * (1 - 2 * (p : Int) ^ (2 * r) * S2)) := by
        rcases hdvd_Tsmall3 with ⟨Ts, hTs⟩
        have hdvd_mod : ((p ^ (3 * r + 3) : Nat) : Int) ∣ ((p ^ (4 * r) : Nat) : Int) * ((p ^ 3 : Nat) : Int) := by
          rw [← Int.natCast_mul, ← Nat.pow_add]
          exact Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hmod_ge)
        have hlift := zmodEq_mul_lift (c := ((p ^ 3 : Nat) : Int) * Ts) hPdiff_inv
        have hre_mod : ((p ^ 3 : Nat) : Int) * Ts * ((p ^ (4 * r) : Nat) : Int) =
            ((p ^ (4 * r) : Nat) : Int) * ((p ^ 3 : Nat) : Int) * Ts := by
          rw [Int.mul_comm (((p ^ 3 : Nat) : Int) * Ts), ← Int.mul_assoc]
        rw [hre_mod] at hlift
        have hlift' := zmodEq_of_dvd hdvd_mod (zmodEq_of_dvd ⟨Ts, rfl⟩ hlift)
        rw [← hTs] at hlift'
        have hre : Pinv * ((T (p ^ (r - 1)) j : Int) * Pdiff) = (T (p ^ (r - 1)) j : Int) * (Pdiff * Pinv) := by
          rw [Int.mul_comm Pinv, Int.mul_assoc (T (p ^ (r - 1)) j : Int) Pdiff Pinv]
        rw [hre]; exact hlift'
      have hdiff_main : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
          ((T (p ^ r) (p * j) : Int) - (T (p ^ (r - 1)) j : Int))
          (-2 * (p : Int) ^ (2 * r) * (T (p ^ (r - 1)) j : Int) * S2) := by
        rw [hratio] at hstep1
        have hcomb := zmodEq_sub (zmodEq_trans hstep1 hstep2) (zmodEq_refl _ (T (p ^ (r - 1)) j : Int))
        have hexp : (T (p ^ (r - 1)) j : Int) * (1 - 2 * (p : Int) ^ (2 * r) * S2) - (T (p ^ (r - 1)) j : Int) =
            -2 * (p : Int) ^ (2 * r) * (T (p ^ (r - 1)) j : Int) * S2 := by
          rw [Int.mul_sub, Int.mul_one]
          have hre : (T (p ^ (r - 1)) j : Int) * (2 * (p : Int) ^ (2 * r) * S2) =
              2 * (p : Int) ^ (2 * r) * (T (p ^ (r - 1)) j : Int) * S2 := by
            rw [Int.mul_comm (T (p ^ (r - 1)) j : Int), Int.mul_assoc (2 * (p : Int) ^ (2 * r)) S2,
                Int.mul_comm S2 (T (p ^ (r - 1)) j : Int), ← Int.mul_assoc]
          rw [hre]; simp only [Int.neg_mul]; omega
        rw [hexp] at hcomb
        exact hcomb
      -- Now evaluate S2 via S2_congr with p*j = u * p^(s+1)
      have hpj_eq : p * j = u * p ^ (s + 1) := by
        rw [hj_eq, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm p (p ^ s), Nat.mul_comm (p ^ s * p) u]
      have hS2_congr : zmodEq ((p ^ (s + 2) : Nat) : Int) S2 ((u : Int) * (p : Int) ^ s * H2) := by
        dsimp only [S2, H2]
        rw [hpj_eq]
        exact @S2_congr p s E u hp hp5 (by omega) (by omega)
      have hdvd_H2 : (p : Int) ∣ H2 := by
        have h := @H2_dvd p E hp hp5 (by omega)
        simpa [zmodEq, Int.sub_zero] using h
      have hdvd_S2 : ((p ^ (s + 1) : Nat) : Int) ∣ S2 := by
        have h1 : ((p ^ (s + 1) : Nat) : Int) ∣ ((p ^ (s + 2) : Nat) : Int) :=
          Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
        have h2 := zmodEq_of_dvd h1 hS2_congr
        rcases hdvd_H2 with ⟨k2, hk2⟩
        have hrhs : ((p ^ (s + 1) : Nat) : Int) ∣ ((u : Int) * (p : Int) ^ s * H2) := by
          rw [hk2, Int.natCast_pow, Int.pow_succ]
          refine ⟨(u : Int) * k2, ?_⟩
          rw [Int.mul_assoc (u : Int) ((p : Int) ^ s) ((p : Int) * k2),
              ← Int.mul_assoc ((p : Int) ^ s) (p : Int) k2,
              Int.mul_comm (u : Int) (((p : Int) ^ s * (p : Int)) * k2),
              Int.mul_assoc (((p : Int) ^ s * (p : Int))) k2 (u : Int),
              Int.mul_comm k2 (u : Int)]
        rcases h2 with ⟨q2, hq2⟩
        rcases hrhs with ⟨q3, hq3⟩
        refine ⟨q2 + q3, ?_⟩; rw [Int.mul_add]; omega
      by_cases hdiv : p ^ (r - 2) ∣ j
      · -- Case s = r - 2: j = u * p^(r-2), 1 ≤ u < p
        have hs_eq : s = r - 2 := by
          have hs_ge : r - 2 ≤ s := by
            apply Classical.byContradiction; intro hlt
            have hnot : ¬ p ^ (r - 2) ∣ p ^ s * u := by
              intro hdiv_p
              have hdiv_s : p ^ (r - 2) = p ^ s * p ^ (r - 2 - s) := by
                rw [← Nat.pow_add, show s + (r - 2 - s) = r - 2 by omega]
              rw [hdiv_s] at hdiv_p
              rcases hdiv_p with ⟨m, hm⟩
              rw [Nat.mul_assoc] at hm
              have hred := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hm
              have hp_dvd_pow : p ∣ p ^ (r - 2 - s) := nat_dvd_pow_self (by omega)
              apply hu_nd
              rw [hred]
              exact Nat.dvd_trans hp_dvd_pow (Nat.dvd_mul_right _ _)
            exact absurd (hj_eq ▸ hdiv) hnot
          omega
        have hup : u < p := by
          have : p ^ (r - 2) * u < p ^ (r - 2) * p := by
            rw [← hs_eq, ← hj_eq, hs_eq, Nat.mul_comm (p ^ (r - 2)) p, ← hp_pow_sub]; exact hj
          exact Nat.lt_of_mul_lt_mul_left this
        have hj_div : j / p ^ (r - 2) = u := by
          rw [hj_eq, hs_eq, Nat.mul_div_cancel_left u (Nat.pow_pos hp.pos)]
        rw [if_pos hdiv, hj_div]
        have hT_top := @T_top_mod_p4 p r u E hp hr hu_pos hup (by omega)
        rw [Nat.mul_comm u (p ^ (r - 2)), ← hs_eq, ← hj_eq] at hT_top
        have hS2_top : zmodEq ((p ^ r : Nat) : Int) S2 ((u : Int) * (p : Int) ^ (r - 2) * H2) := by
          simpa [hs_eq, show r - 2 + 2 = r by omega] using hS2_congr
        have hdvd_S2_r1 : ((p ^ (r - 1) : Nat) : Int) ∣ S2 := by
          simpa [hs_eq, show r - 2 + 1 = r - 1 by omega] using hdvd_S2
        have hdvd_T_top3 : ((p ^ 3 : Nat) : Int) ∣ (-(p : Int) ^ 3 * invMod p E u ^ 3) := by
          refine ⟨-invMod p E u ^ 3, ?_⟩; rw [Int.natCast_pow]; simp [Int.neg_mul]
        -- Combine T * S2 ≡ (-p^3 * u^(-3)) * (u * p^(r-2) * H2) (mod p^(r+3))!
        have hTS_1 : zmodEq ((p ^ (r + 3) : Nat) : Int)
            ((T (p ^ (r - 1)) j : Int) * S2)
            ((-(p : Int) ^ 3 * invMod p E u ^ 3) * S2) := by
          rcases hdvd_S2_r1 with ⟨S0, hS0⟩
          have hL := zmodEq_mul_lift (c := ((p ^ (r - 1) : Nat) : Int) * S0) hT_top
          have hp_eq : ((p ^ (r - 1) : Nat) : Int) * S0 * ((p ^ 4 : Nat) : Int) = ((p ^ (r + 3) : Nat) : Int) * S0 := by
            rw [Int.natCast_pow, Int.natCast_pow, Int.natCast_pow]
            rw [Int.mul_assoc ((p : Int) ^ (r - 1)) S0 ((p : Int) ^ 4), Int.mul_comm S0 ((p : Int) ^ 4),
                ← Int.mul_assoc, ← int_pow_add, show r - 1 + 4 = r + 3 by omega]
          rw [hp_eq] at hL
          have hL' := zmodEq_of_dvd ⟨S0, rfl⟩ hL
          rw [← hS0] at hL'
          simpa [Int.mul_comm S2] using hL'
        have hTS_2 : zmodEq ((p ^ (r + 3) : Nat) : Int)
            ((-(p : Int) ^ 3 * invMod p E u ^ 3) * S2)
            ((-(p : Int) ^ 3 * invMod p E u ^ 3) * ((u : Int) * (p : Int) ^ (r - 2) * H2)) := by
          have hL := zmodEq_mul_lift (c := (-(p : Int) ^ 3) * invMod p E u ^ 3) hS2_top
          have hp_eq : (-(p : Int) ^ 3 * invMod p E u ^ 3) * ((p ^ r : Nat) : Int) =
              ((p ^ (r + 3) : Nat) : Int) * (-invMod p E u ^ 3) := by
            rw [Int.natCast_pow, Int.natCast_pow, show r + 3 = 3 + r by omega, int_pow_add]
            simp only [Int.neg_mul, Int.mul_neg]
            congr 1
            rw [Int.mul_assoc ((p : Int) ^ 3) (invMod p E u ^ 3) ((p : Int) ^ r),
                Int.mul_comm (invMod p E u ^ 3) ((p : Int) ^ r), ← Int.mul_assoc]
          rw [hp_eq] at hL
          exact zmodEq_of_dvd ⟨-invMod p E u ^ 3, rfl⟩ hL
        have hTS := zmodEq_trans hTS_1 hTS_2
        have hTS_lift := zmodEq_mul_lift (c := -2 * (p : Int) ^ (2 * r)) hTS
        have hp_3r3 : (-2 * (p : Int) ^ (2 * r)) * ((p ^ (r + 3) : Nat) : Int) =
            ((p ^ (3 * r + 3) : Nat) : Int) * (-2) := by
          rw [Int.natCast_pow, Int.natCast_pow]
          rw [Int.mul_assoc (-2) ((p : Int) ^ (2 * r)) ((p : Int) ^ (r + 3)),
              ← int_pow_add, show 2 * r + (r + 3) = 3 * r + 3 by omega,
              Int.mul_comm (-2) ((p : Int) ^ (3 * r + 3))]
        rw [hp_3r3] at hTS_lift
        have hTS_lift' := zmodEq_of_dvd ⟨-2, rfl⟩ hTS_lift
        have hre_lhs : (-2 * (p : Int) ^ (2 * r)) * ((T (p ^ (r - 1)) j : Int) * S2) =
            -2 * (p : Int) ^ (2 * r) * (T (p ^ (r - 1)) j : Int) * S2 := by
          rw [← Int.mul_assoc (-2 * (p : Int) ^ (2 * r)) (T (p ^ (r - 1)) j : Int) S2]
        rw [hre_lhs] at hTS_lift'
        have hu_int : ¬ (p : Int) ∣ (u : Int) := fun h => hu_nd (Int.ofNat_dvd.mp h)
        have hinv_u : zmodEq ((p ^ 1 : Nat) : Int) ((u : Int) * invMod p E u) 1 :=
          zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : 1 ≤ E))) (mul_invMod_zmodEq hp E hu_int)
        -- Lift u * invMod p E u ≡ 1 (mod p) by 2 * p^(3r+1) * H2 * invMod^2 (which has p^(3r+2)!)
        rcases hdvd_H2 with ⟨k2, hk2⟩
        have hfin_eq : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
            ((-2 * (p : Int) ^ (2 * r)) * ((-(p : Int) ^ 3 * invMod p E u ^ 3) * ((u : Int) * (p : Int) ^ (r - 2) * H2)))
            (2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E u ^ 2) := by
          have hexp1 : (-2 * (p : Int) ^ (2 * r)) * ((-(p : Int) ^ 3 * invMod p E u ^ 3) * ((u : Int) * (p : Int) ^ (r - 2) * H2)) =
              (2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E u ^ 2) * ((u : Int) * invMod p E u) := by
            have hp_comb : (p : Int) ^ (2 * r) * (p : Int) ^ 3 * (p : Int) ^ (r - 2) = (p : Int) ^ (3 * r + 1) := by
              rw [← int_pow_add, ← int_pow_add, show 2 * r + 3 + (r - 2) = 3 * r + 1 by omega]
            let I := invMod p E u
            let P2r := (p : Int) ^ (2 * r)
            let P3 := (p : Int) ^ 3
            let Pr2 := (p : Int) ^ (r - 2)
            rw [int_pow_three I, int_pow_two I]
            change (-2 * P2r) * ((-P3 * (I * I * I)) * ((u : Int) * Pr2 * H2)) =
              (2 * (p : Int) ^ (3 * r + 1) * H2 * (I * I)) * ((u : Int) * I)
            calc (-2 * P2r) * ((-P3 * (I * I * I)) * ((u : Int) * Pr2 * H2))
                = (2 * P2r) * ((P3 * (I * I * I)) * ((u : Int) * Pr2 * H2)) := by
                  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
              _ = 2 * (P2r * P3 * Pr2) * H2 * (I * I * ((u : Int) * I)) := by
                  simp only [Int.mul_assoc]
                  congr 1; congr 1; congr 1
                  rw [Int.mul_comm (u : Int) (Pr2 * H2),
                      Int.mul_left_comm I (Pr2 * H2) (u : Int),
                      Int.mul_left_comm I (Pr2 * H2) (I * (u : Int)),
                      Int.mul_left_comm I (Pr2 * H2) (I * (I * (u : Int))),
                      Int.mul_assoc Pr2 H2 _]
                  congr 1; congr 1; congr 1; congr 1
                  exact Int.mul_comm I (u : Int)
              _ = (2 * (p : Int) ^ (3 * r + 1) * H2 * (I * I)) * ((u : Int) * I) := by
                  rw [hp_comb]; simp only [Int.mul_assoc]
          rw [hexp1]
          have hL := zmodEq_mul_lift (c := 2 * (p : Int) ^ (3 * r + 1) * (p : Int) * k2 * invMod p E u ^ 2) hinv_u
          have hp_3r3' : (2 * (p : Int) ^ (3 * r + 1) * (p : Int) * k2 * invMod p E u ^ 2) * ((p ^ 1 : Nat) : Int) =
              ((p ^ (3 * r + 3) : Nat) : Int) * (2 * k2 * invMod p E u ^ 2) := by
            rw [Nat.pow_one, Int.natCast_pow, show 3 * r + 3 = (3 * r + 1) + 1 + 1 by omega,
                int_pow_add, int_pow_add, Int.pow_succ, Int.pow_zero, Int.one_mul]
            let P3r1 := (p : Int) ^ (3 * r + 1)
            let P := (p : Int)
            let I2 := invMod p E u ^ 2
            change (2 * P3r1 * P * k2 * I2) * P = (P3r1 * P * P) * (2 * k2 * I2)
            rw [Int.mul_comm 2 P3r1, Int.mul_assoc P3r1 2 P, Int.mul_comm 2 P, ← Int.mul_assoc P3r1 P 2,
                Int.mul_assoc (P3r1 * P) 2 k2, Int.mul_assoc (P3r1 * P) (2 * k2) I2,
                Int.mul_assoc (P3r1 * P) (2 * k2 * I2) P, Int.mul_comm (2 * k2 * I2) P,
                ← Int.mul_assoc (P3r1 * P) P (2 * k2 * I2)]
          rw [hp_3r3'] at hL
          have hL' := zmodEq_of_dvd ⟨2 * k2 * invMod p E u ^ 2, rfl⟩ hL
          rw [Int.mul_one] at hL'
          have hH2_eq : 2 * (p : Int) ^ (3 * r + 1) * (p : Int) * k2 * invMod p E u ^ 2 =
              2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E u ^ 2 := by
            rw [hk2, Int.mul_assoc (2 * (p : Int) ^ (3 * r + 1)) (p : Int) k2]
          rw [← hH2_eq]
          exact hL'
        exact zmodEq_trans hdiff_main (zmodEq_trans hTS_lift' hfin_eq)
      · -- Case ¬ p^(r-2) ∣ j: s < r - 2, total p-power ≥ 3r + 4 ≥ 3r + 3
        rw [if_neg hdiv]
        have hs_lt2 : s < r - 2 := by
          apply Classical.byContradiction; intro hge
          apply hdiv
          have hle : r - 2 ≤ s := by omega
          have hdvd_s : p ^ (r - 2) ∣ p ^ s := Nat.pow_dvd_pow p hle
          rw [hj_eq]
          exact Nat.dvd_trans hdvd_s (Nat.dvd_mul_right _ _)
        rcases hdvd_Tsmall with ⟨Ts, hTs⟩
        rcases hdvd_S2 with ⟨Ss, hSs⟩
        apply zmodEq_trans hdiff_main
        refine ⟨-2 * Ts * Ss * (p : Int) ^ (5 * r - 2 - 2 * s - (3 * r + 3)), ?_⟩
        rw [Int.sub_zero, hTs, hSs]
        have hexp_ge : 3 * r + 3 ≤ 2 * r + 3 * (r - 1 - s) + (s + 1) := by omega
        have hp_eq : ((p ^ (3 * r + 3) : Nat) : Int) * (p : Int) ^ (5 * r - 2 - 2 * s - (3 * r + 3)) =
            (p : Int) ^ (2 * r) * ((p ^ (3 * (r - 1 - s)) : Nat) : Int) * ((p ^ (s + 1) : Nat) : Int) := by
          rw [Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, ← int_pow_add, ← int_pow_add, ← int_pow_add]
          congr 1; omega
        calc -2 * (p : Int) ^ (2 * r) * (((p ^ (3 * (r - 1 - s)) : Nat) : Int) * Ts) * (((p ^ (s + 1) : Nat) : Int) * Ss)
            = (p : Int) ^ (2 * r) * (-2 * (((p ^ (3 * (r - 1 - s)) : Nat) : Int) * Ts)) * (((p ^ (s + 1) : Nat) : Int) * Ss) := by
              rw [Int.mul_comm (-2) ((p : Int) ^ (2 * r)), Int.mul_assoc ((p : Int) ^ (2 * r)) (-2)]
          _ = (p : Int) ^ (2 * r) * (((p ^ (3 * (r - 1 - s)) : Nat) : Int) * (-2 * Ts)) * (((p ^ (s + 1) : Nat) : Int) * Ss) := by
              rw [Int.mul_left_comm (-2) ((p ^ (3 * (r - 1 - s)) : Nat) : Int) Ts]
          _ = (p : Int) ^ (2 * r) * ((p ^ (3 * (r - 1 - s)) : Nat) : Int) * ((-2 * Ts) * (((p ^ (s + 1) : Nat) : Int) * Ss)) := by
              simp only [Int.mul_assoc]
          _ = (p : Int) ^ (2 * r) * ((p ^ (3 * (r - 1 - s)) : Nat) : Int) * (((p ^ (s + 1) : Nat) : Int) * (-2 * Ts * Ss)) := by
              rw [Int.mul_left_comm (-2 * Ts) ((p ^ (s + 1) : Nat) : Int) Ss, Int.mul_assoc]
          _ = ((p : Int) ^ (2 * r) * ((p ^ (3 * (r - 1 - s)) : Nat) : Int) * ((p ^ (s + 1) : Nat) : Int)) * (-2 * Ts * Ss) := by
              rw [← Int.mul_assoc ((p : Int) ^ (2 * r) * ((p ^ (3 * (r - 1 - s)) : Nat) : Int))]
          _ = ((p ^ (3 * r + 3) : Nat) : Int) * (-2 * Ts * Ss * (p : Int) ^ (5 * r - 2 - 2 * s - (3 * r + 3))) := by
              rw [← hp_eq, Int.mul_assoc ((p ^ (3 * r + 3) : Nat) : Int),
                  Int.mul_comm ((p : Int) ^ (5 * r - 2 - 2 * s - (3 * r + 3))) (-2 * Ts * Ss)]
  have hsum := zmodEq_sumInt (p ^ (r - 1)) hterm
  have hrhs_blocks : sumInt (fun j => if p ^ (r - 2) ∣ j then
      (if j = 0 then 0 else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E ((j / p ^ (r - 2) : Nat) : Int) ^ 2) else 0) (p ^ (r - 1)) =
      2 * (p : Int) ^ (3 * r + 1) * H2 * H2 := by
    have hblk := sumInt_mul_blocks (fun j => if p ^ (r - 2) ∣ j then
      (if j = 0 then 0 else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E ((j / p ^ (r - 2) : Nat) : Int) ^ 2) else 0) p (p ^ (r - 2))
    rw [← hp_pow_sub] at hblk
    rw [hblk]
    have hinner : sumInt (fun c => sumInt (fun y =>
        if p ^ (r - 2) ∣ (c * p ^ (r - 2) + y) then
          (if c * p ^ (r - 2) + y = 0 then 0
           else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E (((c * p ^ (r - 2) + y) / p ^ (r - 2) : Nat) : Int) ^ 2)
        else 0) (p ^ (r - 2))) p =
        sumInt (fun c => if c = 0 then 0 else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E c ^ 2) p := by
      apply sumInt_congr; intro c hc
      have hpos : 0 < p ^ (r - 2) := Nat.pow_pos hp.pos
      rw [sumInt_split_zero _ (p ^ (r - 2)) hpos]
      have h0 : (if p ^ (r - 2) ∣ (c * p ^ (r - 2) + 0) then
          (if c * p ^ (r - 2) + 0 = 0 then 0
           else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E (((c * p ^ (r - 2) + 0) / p ^ (r - 2) : Nat) : Int) ^ 2)
          else 0) =
          (if c = 0 then 0 else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E c ^ 2) := by
        rw [Nat.add_zero, if_pos (Nat.dvd_mul_left (p ^ (r - 2)) c)]
        by_cases hc0 : c = 0
        · subst hc0; simp
        · have hne : c * p ^ (r - 2) ≠ 0 := Nat.mul_ne_zero hc0 (Nat.ne_of_gt hpos)
          rw [if_neg hc0, if_neg hne, Nat.mul_div_cancel c hpos]
      have hrest : sumInt (fun k =>
          if p ^ (r - 2) ∣ (c * p ^ (r - 2) + (k + 1)) then
            (if c * p ^ (r - 2) + (k + 1) = 0 then 0
             else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E (((c * p ^ (r - 2) + (k + 1)) / p ^ (r - 2) : Nat) : Int) ^ 2)
          else 0) (p ^ (r - 2) - 1) = 0 := by
        clear h0
        have hzero : ∀ k, k < p ^ (r - 2) - 1 → (
            if p ^ (r - 2) ∣ (c * p ^ (r - 2) + (k + 1)) then
              (if c * p ^ (r - 2) + (k + 1) = 0 then 0
               else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E (((c * p ^ (r - 2) + (k + 1)) / p ^ (r - 2) : Nat) : Int) ^ 2)
            else 0) = 0 := by
          intro k hk
          have hnd : ¬ p ^ (r - 2) ∣ (c * p ^ (r - 2) + (k + 1)) := by
            intro hd
            have hdy := nat_dvd_of_dvd_add_left (Nat.dvd_mul_left (p ^ (r - 2)) c) hd
            rcases hdy with ⟨q, hq⟩
            cases q with
            | zero => omega
            | succ q =>
              have : p ^ (r - 2) * (q + 1) ≥ p ^ (r - 2) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
              omega
          simp [hnd]
        rw [sumInt_congr (p ^ (r - 2) - 1) hzero, sumInt_zero]
      rw [h0, hrest, Int.add_zero]
    have hpull : sumInt (fun c => if c = 0 then 0 else 2 * (p : Int) ^ (3 * r + 1) * H2 * invMod p E c ^ 2) p =
        (2 * (p : Int) ^ (3 * r + 1) * H2) * sumInt (fun c => if c = 0 then 0 else invMod p E c ^ 2) p := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro c _; by_cases hc0 : c = 0 <;> simp [hc0]
    rw [hinner, hpull]
    congr 1
    unfold H2 sumCoprime
    rw [Nat.pow_one]
    apply sumInt_congr; intro c hc
    have hpc : p ∣ c ↔ c = 0 := by
      constructor
      · intro hd; rcases hd with ⟨q, hq⟩; cases q with | zero => omega | succ q =>
        have : p * (q + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos q); omega
      · intro hc0; subst hc0; exact Nat.dvd_zero p
    by_cases hc0 : c = 0
    · subst hc0; simp [Nat.dvd_zero]
    · have hpc0 : ¬ p ∣ c := fun h => hc0 (hpc.mp h)
      simp only [hc0, hpc0, ↓reduceIte]
  rw [hrhs_blocks] at hsum
  have hH2_dvd : (p : Int) ∣ H2 := by
    have h := @H2_dvd p E hp hp5 (by omega)
    simpa [zmodEq, Int.sub_zero] using h
  rcases hH2_dvd with ⟨k2, hk2⟩
  have hkill : zmodEq ((p ^ (3 * r + 3) : Nat) : Int) (2 * (p : Int) ^ (3 * r + 1) * H2 * H2) 0 := by
    refine ⟨2 * k2 * k2, ?_⟩
    rw [Int.sub_zero, hk2, Int.natCast_pow, show 3 * r + 3 = (3 * r + 1) + 1 + 1 by omega,
        int_pow_add, int_pow_add, Int.pow_succ, Int.pow_zero, Int.one_mul]
    let P3r1 := (p : Int) ^ (3 * r + 1)
    let P := (p : Int)
    change 2 * P3r1 * (P * k2) * (P * k2) = P3r1 * P * P * (2 * k2 * k2)
    calc 2 * P3r1 * (P * k2) * (P * k2)
        = P3r1 * (2 * (P * k2)) * (P * k2) := by rw [Int.mul_comm 2 P3r1, Int.mul_assoc P3r1 2 (P * k2)]
      _ = P3r1 * (P * (2 * k2)) * (P * k2) := by rw [Int.mul_left_comm 2 P k2]
      _ = P3r1 * P * ((2 * k2) * (P * k2)) := by simp only [Int.mul_assoc]
      _ = P3r1 * P * (P * (2 * k2 * k2)) := by rw [Int.mul_left_comm (2 * k2) P k2, Int.mul_assoc]
      _ = P3r1 * P * P * (2 * k2 * k2) := by rw [← Int.mul_assoc (P3r1 * P) P]
  exact zmodEq_trans hsum hkill

theorem part2_congruence {p r : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (sumInt (fun k => if p ∣ k then 0 else (T (p ^ r) k : Int)) (p ^ r))
      0 := by
  let E := 4 * r
  have hp_pow_r : p ^ r = p * p ^ (r - 1) := pow_pred_mul (by omega)
  have hp_pow_r1 : p ^ (r - 1) = p * p ^ (r - 2) := pow_pred_mul (by omega)
  have hp_dvd_r1 : p ∣ p ^ (r - 1) := nat_dvd_pow_self (by omega)
  -- Block sum over q0 < p and y < p^(r-1)
  have hblock_step : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (sumInt (fun k => if p ∣ k then 0 else (T (p ^ r) k : Int)) (p ^ r))
      (sumInt (fun q0 => sumInt (fun y =>
        if p ∣ (q0 * p ^ (r - 1) + y) then 0
        else (p : Int) ^ (3 * r) * (C_r p 2 q0 : Int) *
          ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
            invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1))) p) := by
    have hblk := sumInt_mul_blocks (fun k => if p ∣ k then 0 else (T (p ^ r) k : Int)) p (p ^ (r - 1))
    rw [← hp_pow_r] at hblk
    rw [hblk]
    apply zmodEq_sumInt; intro q0 hq0
    apply zmodEq_sumInt; intro y hy
    let k := q0 * p ^ (r - 1) + y
    by_cases hpk : p ∣ k
    · simp [k, hpk, zmodEq_refl]
    · simp only [k, hpk, ↓reduceIte]
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · rw [hk0] at hpk; exact absurd (Nat.dvd_zero p) hpk
        · exact hk_pos
      have hkr : k < p ^ r := by
        have hk_lt : k < (q0 + 1) * p ^ (r - 1) := by
          dsimp [k]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hq1_le : (q0 + 1) * p ^ (r - 1) ≤ p * p ^ (r - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [hp_pow_r]; omega
      have hT_k := @T_coprime_mod_three_extra p r k E hp hr hk1 hkr hpk (by omega)
      have hq_lt : k / p < p ^ (r - 1) := by
        rw [hp_pow_r] at hkr
        exact Nat.div_lt_of_lt_mul hkr
      have hC_mod := C_r_mod_p3 hp hr hq_lt
      have hk_div_top : (k / p) / p ^ (r - 2) = q0 := by
        have hk_eq : k = q0 * (p * p ^ (r - 2)) + y := by dsimp [k]; rw [← hp_pow_r1]
        have hk_eq2 : k = p * (q0 * p ^ (r - 2)) + y := by
          rw [hk_eq, ← Nat.mul_assoc, Nat.mul_comm q0 p, Nat.mul_assoc]
        have hk_div1 : k / p = q0 * p ^ (r - 2) + y / p := by
          rw [hk_eq2, Nat.mul_add_div hp.pos]
        have hy_div : y / p < p ^ (r - 2) := by
          rw [hp_pow_r1] at hy
          exact Nat.div_lt_of_lt_mul hy
        rw [hk_div1, Nat.mul_comm q0 (p ^ (r - 2)), Nat.mul_add_div (Nat.pow_pos hp.pos),
            Nat.div_eq_of_lt hy_div, Nat.add_zero]
      rw [hk_div_top] at hC_mod
      have hC_lift := zmodEq_mul_lift (c := (p : Int) ^ (3 * r)) hC_mod
      have hp_3r3 : (p : Int) ^ (3 * r) * ((p ^ 3 : Nat) : Int) = ((p ^ (3 * r + 3) : Nat) : Int) := by
        rw [Int.natCast_pow, Int.natCast_pow, ← int_pow_add]
      rw [hp_3r3] at hC_lift
      have hC_mul := zmodEq_mul_right (c := (p : Int) ^ r * invMod p E k ^ 4 - invMod p E k ^ 3) hC_lift
      have hre1 : ((p : Int) ^ (3 * r) * (C_r p r (k / p) : Int)) *
          ((p : Int) ^ r * invMod p E k ^ 4 - invMod p E k ^ 3) =
          (p : Int) ^ (3 * r) * (C_r p r (k / p) : Int) *
          ((p : Int) ^ r * invMod p E k ^ 4 - invMod p E k ^ 3) := rfl
      have hre2 : ((p : Int) ^ (3 * r) * (C_r p 2 q0 : Int)) *
          ((p : Int) ^ r * invMod p E k ^ 4 - invMod p E k ^ 3) =
          (p : Int) ^ (3 * r) * (C_r p 2 q0 : Int) *
          ((p : Int) ^ r * invMod p E k ^ 4 - invMod p E k ^ 3) := rfl
      rw [hre1, hre2] at hC_mul
      have hfin := zmodEq_trans hT_k hC_mul
      simpa [k, Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hfin
  -- Replace C_r p 2 q0 with 1 using C_2_mod_p2 and coprime_cube_sum_dvd
  have hreplace_C2 : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (sumInt (fun q0 => sumInt (fun y =>
        if p ∣ (q0 * p ^ (r - 1) + y) then 0
        else (p : Int) ^ (3 * r) * (C_r p 2 q0 : Int) *
          ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
            invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1))) p)
      (sumInt (fun q0 => sumInt (fun y =>
        if p ∣ (q0 * p ^ (r - 1) + y) then 0
        else (p : Int) ^ (3 * r) *
          ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
            invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1))) p) := by
    apply zmodEq_sumInt; intro q0 hq0
    rcases C_2_mod_p2 hp hq0 with ⟨d, hd⟩
    have hC2_eq : (C_r p 2 q0 : Int) = 1 + ((p ^ 2 : Nat) : Int) * d := by omega
    have hsplit_inner : sumInt (fun y =>
        if p ∣ (q0 * p ^ (r - 1) + y) then 0
        else (p : Int) ^ (3 * r) * (C_r p 2 q0 : Int) *
          ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
            invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1)) =
        sumInt (fun y =>
          if p ∣ (q0 * p ^ (r - 1) + y) then 0
          else (p : Int) ^ (3 * r) *
            ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
              invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1)) +
        (p : Int) ^ (3 * r + 2) * d * sumInt (fun y =>
          if p ∣ (q0 * p ^ (r - 1) + y) then 0
          else ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
            invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1)) := by
      rw [← sumInt_mul_left, ← sumInt_add]
      apply sumInt_congr; intro y _
      by_cases hpk : p ∣ (q0 * p ^ (r - 1) + y)
      · simp [hpk]
      · simp only [hpk, ↓reduceIte, hC2_eq, Int.mul_add, Int.mul_one, Int.add_mul]
        congr 1
        rw [Int.natCast_pow, show 3 * r + 2 = 3 * r + 2 by rfl, int_pow_add]
        let D := (p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 - invMod p E (q0 * p ^ (r - 1) + y) ^ 3
        change (p : Int) ^ (3 * r) * ((p : Int) ^ 2 * d) * D = (p : Int) ^ (3 * r) * (p : Int) ^ 2 * d * D
        rw [Int.mul_assoc ((p : Int) ^ (3 * r)) ((p : Int) ^ 2) d]
    rw [hsplit_inner]
    have hkill_d : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
        ((p : Int) ^ (3 * r + 2) * d * sumInt (fun y =>
          if p ∣ (q0 * p ^ (r - 1) + y) then 0
          else ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
            invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1))) 0 := by
      have hsum_mod_p : zmodEq (p : Int)
          (sumInt (fun y =>
            if p ∣ (q0 * p ^ (r - 1) + y) then 0
            else ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
              invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1))) 0 := by
        have h1 : zmodEq (p : Int)
            (sumInt (fun y =>
              if p ∣ (q0 * p ^ (r - 1) + y) then 0
              else ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
                invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1)))
            (-sumCoprime p (r - 1) (fun y => invMod p E y ^ 3)) := by
          unfold sumCoprime
          rw [← sumInt_neg]
          apply zmodEq_sumInt; intro y _
          have hd_iff : p ∣ (q0 * p ^ (r - 1) + y) ↔ p ∣ y := by
            have hq_dvd : p ∣ q0 * p ^ (r - 1) := Nat.dvd_trans hp_dvd_r1 (Nat.dvd_mul_left _ _)
            constructor
            · intro h; exact nat_dvd_of_dvd_add_left hq_dvd h
            · intro h; exact Nat.dvd_add hq_dvd h
          by_cases hpy : p ∣ y
          · have hpk : p ∣ (q0 * p ^ (r - 1) + y) := hd_iff.mpr hpy
            simp [hpy, hpk, zmodEq_refl]
          · have hpk : ¬ p ∣ (q0 * p ^ (r - 1) + y) := fun h => hpy (hd_iff.mp h)
            simp only [hpy, hpk, ↓reduceIte]
            have hy_int : ¬ (p : Int) ∣ (y : Int) := fun h => hpy (Int.ofNat_dvd.mp h)
            have hk_int : ¬ (p : Int) ∣ (q0 * p ^ (r - 1) + y : Int) := by
              simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using
                (fun h => hpk (Int.ofNat_dvd.mp h))
            have hp_r0 : zmodEq (p : Int) ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4) 0 := by
              have hr1 : r = (r - 1) + 1 := by omega
              refine ⟨(p : Int) ^ (r - 1) * invMod p E (q0 * p ^ (r - 1) + y) ^ 4, ?_⟩
              rw [Int.sub_zero, show (p : Int) ^ r = (p : Int) * (p : Int) ^ (r - 1) by
                rw [← Int.mul_comm ((p : Int) ^ (r - 1)), ← Int.pow_succ, ← hr1], Int.mul_assoc]
            have hinv_eq : zmodEq (p : Int) (invMod p E (q0 * p ^ (r - 1) + y)) (invMod p E y) := by
              have hxy : zmodEq (p : Int) (q0 * p ^ (r - 1) + y : Int) (y : Int) := by
                refine ⟨(q0 : Int) * (p : Int) ^ (r - 2), ?_⟩
                have hp_eq : (p : Int) ^ (r - 1) = (p : Int) * (p : Int) ^ (r - 2) := by
                  rw [← Int.natCast_pow, hp_pow_r1, Int.natCast_mul, Int.natCast_pow]
                rw [hp_eq, ← Int.mul_assoc, Int.mul_comm (q0 : Int) (p : Int), Int.mul_assoc]
                omega
              have h1' := zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : 1 ≤ E)))
                (mul_invMod_zmodEq hp E hk_int)
              have h2' := zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : 1 ≤ E)))
                (mul_invMod_zmodEq hp E hy_int)
              have hpow1 : zmodEq ((p ^ 1 : Nat) : Int)
                  ((y : Int) * invMod p E (q0 * p ^ (r - 1) + y)) ((y : Int) * invMod p E y) := by
                have hxy1 : zmodEq ((p ^ 1 : Nat) : Int) (q0 * p ^ (r - 1) + y : Int) (y : Int) := by
                  simpa [Nat.pow_one] using hxy
                have hm := zmodEq_mul_right (c := invMod p E (q0 * p ^ (r - 1) + y)) (zmodEq_symm hxy1)
                exact zmodEq_trans (zmodEq_trans hm h1') (zmodEq_symm h2')
              have hfin := zmodEq_cancel_coprime hp 1 hy_int hpow1
              rw [Nat.pow_one] at hfin
              exact hfin
            have hinv3 := zmodEq_pow 3 hinv_eq
            have hsub := zmodEq_sub hp_r0 hinv3
            simpa [Int.zero_sub] using hsub
        have hp_odd : p ≠ 2 := by omega
        have hcube := @coprime_cube_sum_dvd p (r - 1) E hp hp_odd (by omega) (by omega)
        exact zmodEq_trans h1 (by simpa using zmodEq_neg hcube)
      rcases hsum_mod_p with ⟨k3, hk3⟩
      rw [Int.sub_zero] at hk3
      refine ⟨d * k3, ?_⟩
      rw [Int.sub_zero, hk3, Int.natCast_pow, Int.pow_succ (p : Int) (3 * r + 2)]
      rw [Int.mul_assoc ((p : Int) ^ (3 * r + 2)) d ((p : Int) * k3),
          Int.mul_comm d ((p : Int) * k3), Int.mul_assoc (p : Int) k3 d,
          ← Int.mul_assoc ((p : Int) ^ (3 * r + 2)) (p : Int) (k3 * d),
          Int.mul_comm k3 d]
    have hadd := zmodEq_add
      (zmodEq_refl ((p ^ (3 * r + 3) : Nat) : Int)
        (sumInt (fun y => if p ∣ (q0 * p ^ (r - 1) + y) then 0 else
          (p : Int) ^ (3 * r) * ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
            invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1))))
      hkill_d
    simpa [Int.add_zero] using hadd
  -- Recombine the sum over (q0, y) back into sumInt over k < p^r
  have hrecombine : sumInt (fun q0 => sumInt (fun y =>
      if p ∣ (q0 * p ^ (r - 1) + y) then 0
      else (p : Int) ^ (3 * r) *
        ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
          invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1))) p =
      (p : Int) ^ (4 * r) * sumCoprime p r (fun k => invMod p E k ^ 4) -
      (p : Int) ^ (3 * r) * sumCoprime p r (fun k => invMod p E k ^ 3) := by
    have hflat : sumInt (fun q0 => sumInt (fun y =>
        if p ∣ (q0 * p ^ (r - 1) + y) then 0
        else (p : Int) ^ (3 * r) *
          ((p : Int) ^ r * invMod p E (q0 * p ^ (r - 1) + y) ^ 4 -
            invMod p E (q0 * p ^ (r - 1) + y) ^ 3)) (p ^ (r - 1))) p =
        sumInt (fun k => if p ∣ k then 0
          else (p : Int) ^ (3 * r) * ((p : Int) ^ r * invMod p E k ^ 4 - invMod p E k ^ 3)) (p ^ r) := by
      rw [hp_pow_r, sumInt_mul_blocks]
      apply sumInt_congr; intro q0 _
      apply sumInt_congr; intro y _
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [hflat]
    unfold sumCoprime
    rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub]
    apply sumInt_congr; intro k _
    by_cases hpk : p ∣ k
    · simp [hpk]
    · simp only [hpk, ↓reduceIte, Int.mul_sub]
      congr 1
      rw [← Int.mul_assoc, ← int_pow_add, show 3 * r + r = 4 * r by omega]
  have hcomb1 := zmodEq_trans hblock_step hreplace_C2
  rw [hrecombine] at hcomb1
  -- Multiply by 2 and apply pair_inv3_sum (M = r)
  have h2_nd : ¬ (p : Int) ∣ (2 : Int) := not_int_dvd_of_lt (by decide : (0 : Nat) < 2) (by omega : (2 : Nat) < p)
  apply zmodEq_cancel_coprime hp (3 * r + 3) h2_nd
  rw [Int.mul_zero]
  have h2sum := zmodEq_mul_left (c := (2 : Int)) hcomb1
  have hpair := @pair_inv3_sum p r E hp (by omega) (by omega)
  have hpair_lift := zmodEq_mul_lift (c := (p : Int) ^ (3 * r)) hpair
  have hp_5r : (p : Int) ^ (3 * r) * ((p ^ (2 * r) : Nat) : Int) = ((p ^ (5 * r) : Nat) : Int) := by
    rw [Int.natCast_pow, Int.natCast_pow, ← int_pow_add, show 3 * r + 2 * r = 5 * r by omega]
  rw [hp_5r] at hpair_lift
  have hpair_mod := zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : 3 * r + 3 ≤ 5 * r))) hpair_lift
  have h5_eq : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (2 * ((p : Int) ^ (4 * r) * sumCoprime p r (fun k => invMod p E k ^ 4) -
            (p : Int) ^ (3 * r) * sumCoprime p r (fun k => invMod p E k ^ 3)))
      (5 * (p : Int) ^ (4 * r) * sumCoprime p r (fun k => invMod p E k ^ 4)) := by
    let H4r := sumCoprime p r (fun k => invMod p E k ^ 4)
    let H3r := sumCoprime p r (fun k => invMod p E k ^ 3)
    have hre1 : 2 * ((p : Int) ^ (4 * r) * H4r - (p : Int) ^ (3 * r) * H3r) =
        2 * (p : Int) ^ (4 * r) * H4r - (p : Int) ^ (3 * r) * (2 * H3r) := by
      rw [Int.mul_sub, Int.mul_assoc 2 ((p : Int) ^ (4 * r)) H4r, Int.mul_left_comm 2 ((p : Int) ^ (3 * r)) H3r]
    have hre2 : 2 * (p : Int) ^ (4 * r) * H4r - (p : Int) ^ (3 * r) * (-3 * (p : Int) ^ r * H4r) =
        5 * (p : Int) ^ (4 * r) * H4r := by
      simp only [Int.neg_mul]
      rw [Int.mul_neg]
      have h3p : (p : Int) ^ (3 * r) * (3 * (p : Int) ^ r * H4r) = 3 * (p : Int) ^ (4 * r) * H4r := by
        rw [Int.mul_assoc 3 ((p : Int) ^ r) H4r,
            Int.mul_left_comm ((p : Int) ^ (3 * r)) 3 ((p : Int) ^ r * H4r),
            ← Int.mul_assoc ((p : Int) ^ (3 * r)) ((p : Int) ^ r) H4r,
            ← int_pow_add, show 3 * r + r = 4 * r by omega, Int.mul_assoc 3]
      rw [h3p]
      rw [Int.mul_assoc 2 ((p : Int) ^ (4 * r)) H4r, Int.mul_assoc 3 ((p : Int) ^ (4 * r)) H4r, Int.mul_assoc 5 ((p : Int) ^ (4 * r)) H4r]
      generalize (p : Int) ^ (4 * r) * H4r = A
      omega
    rw [hre1]
    have hsub := zmodEq_sub (zmodEq_refl ((p ^ (3 * r + 3) : Nat) : Int) (2 * (p : Int) ^ (4 * r) * H4r)) hpair_mod
    rw [hre2] at hsub
    exact hsub
  have hkill_final : zmodEq ((p ^ (3 * r + 3) : Nat) : Int)
      (5 * (p : Int) ^ (4 * r) * sumCoprime p r (fun k => invMod p E k ^ 4)) 0 := by
    by_cases hr3 : 3 ≤ r
    · refine ⟨5 * (p : Int) ^ (4 * r - (3 * r + 3)) * sumCoprime p r (fun k => invMod p E k ^ 4), ?_⟩
      rw [Int.sub_zero, Int.natCast_pow,
          Int.mul_assoc 5 ((p : Int) ^ (4 * r - (3 * r + 3))) _,
          Int.mul_left_comm ((p : Int) ^ (3 * r + 3)) 5,
          ← Int.mul_assoc ((p : Int) ^ (3 * r + 3)) ((p : Int) ^ (4 * r - (3 * r + 3))),
          ← int_pow_add, show 3 * r + 3 + (4 * r - (3 * r + 3)) = 4 * r by omega,
          ← Int.mul_assoc 5]
    · have hr2 : r = 2 := by omega
      subst hr2
      -- r = 2: p^8 * H4(p^2) ≡ 0 (mod p^9) because H4(p^2) ≡ p * H4(p) ≡ 0 (mod p)!
      have hH4_p : zmodEq (p : Int) (sumCoprime p 2 (fun k => invMod p E k ^ 4)) 0 := by
        unfold sumCoprime
        rw [Nat.pow_two, sumInt_mul_blocks]
        have hzero : ∀ c, c < p → zmodEq (p : Int)
            (sumInt (fun y => if p ∣ (c * p + y) then 0 else invMod p E ↑(c * p + y) ^ 4) p)
            (sumCoprime p 1 (fun y => invMod p E y ^ 4)) := by
          intro c _
          unfold sumCoprime
          rw [Nat.pow_one]
          apply zmodEq_sumInt; intro y _
          have hd : p ∣ (c * p + y) ↔ p ∣ y := by
            constructor
            · intro h; exact nat_dvd_of_dvd_add_left (Nat.dvd_mul_left p c) h
            · intro h; exact Nat.dvd_add (Nat.dvd_mul_left p c) h
          by_cases hpy : p ∣ y
          · simp [hpy, hd.mpr hpy, zmodEq_refl]
          · have hpk : ¬ p ∣ (c * p + y) := fun h => hpy (hd.mp h)
            simp only [hpy, hpk, ↓reduceIte]
            have hy_int : ¬ (p : Int) ∣ (y : Int) := fun h => hpy (Int.ofNat_dvd.mp h)
            have hk_int : ¬ (p : Int) ∣ (c * p + y : Int) := by
              simpa [Int.natCast_add, Int.natCast_mul] using (fun h => hpk (Int.ofNat_dvd.mp h))
            have hxy : zmodEq (p : Int) (c * p + y : Int) (y : Int) :=
              ⟨(c : Int), by rw [Int.mul_comm (p : Int) (c : Int)]; omega⟩
            have h1' := zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : 1 ≤ E)))
              (mul_invMod_zmodEq hp E hk_int)
            have h2' := zmodEq_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : 1 ≤ E)))
              (mul_invMod_zmodEq hp E hy_int)
            have hpow1 : zmodEq ((p ^ 1 : Nat) : Int) ((y : Int) * invMod p E (c * p + y)) ((y : Int) * invMod p E y) := by
              have hxy1 : zmodEq ((p ^ 1 : Nat) : Int) (c * p + y : Int) (y : Int) := by simpa [Nat.pow_one] using hxy
              have hm := zmodEq_mul_right (c := invMod p E (c * p + y)) (zmodEq_symm hxy1)
              exact zmodEq_trans (zmodEq_trans hm h1') (zmodEq_symm h2')
            have hfin := zmodEq_cancel_coprime hp 1 hy_int hpow1
            rw [Nat.pow_one] at hfin
            exact zmodEq_pow 4 hfin
        have hsum_p := zmodEq_sumInt p hzero
        rw [sumInt_const] at hsum_p
        exact zmodEq_trans hsum_p ⟨sumCoprime p 1 (fun y => invMod p E y ^ 4), by omega⟩
      rcases hH4_p with ⟨k4, hk4⟩
      rw [Int.sub_zero] at hk4
      refine ⟨5 * k4, ?_⟩
      rw [Int.sub_zero, hk4, Int.natCast_pow, show 3 * 2 + 3 = 9 by rfl, show 4 * 2 = 8 by rfl]
      rw [Int.pow_succ (p : Int) 8, Int.mul_comm 5 ((p : Int) ^ 8),
          Int.mul_assoc ((p : Int) ^ 8) 5 ((p : Int) * k4),
          Int.mul_left_comm 5 (p : Int) k4,
          ← Int.mul_assoc ((p : Int) ^ 8) (p : Int) (5 * k4)]
  exact zmodEq_trans h2sum (zmodEq_trans h5_eq hkill_final)

/-! ## Conjecture 2: `a(p^r) ≡ a(p^(r-1)) (mod p^(3r+3))` for all primes `p ≥ 5` and `r ≥ 2` -/

theorem conjecture_2 {p r : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    zmodEq ((p ^ (3 * r + 3) : Nat) : Int) (a (p ^ r) : Int) (a (p ^ (r - 1)) : Int) := by
  have hpr_pos : 0 < p ^ r := Nat.pow_pos hp.pos
  have hpr1_pos : 0 < p ^ (r - 1) := Nat.pow_pos hp.pos
  have hp_pow_r : p ^ r = p * p ^ (r - 1) := pow_pred_mul (by omega)
  have ha_big : (a (p ^ r) : Int) =
      1 + sumInt (fun k => if p ∣ k then (if k = 0 then 0 else (T (p ^ r) k : Int)) else 0) (p ^ r) +
      sumInt (fun k => if p ∣ k then 0 else (T (p ^ r) k : Int)) (p ^ r) := by
    unfold a
    rw [if_neg (Nat.ne_of_gt hpr_pos), sumNat_cast, sumInt_split_if_zero _ (p ^ r) hpr_pos, T_zero]
    have hsplit : sumInt (fun k => if k = 0 then 0 else (T (p ^ r) k : Int)) (p ^ r) =
        sumInt (fun k => if p ∣ k then (if k = 0 then 0 else (T (p ^ r) k : Int)) else 0) (p ^ r) +
        sumInt (fun k => if p ∣ k then 0 else (T (p ^ r) k : Int)) (p ^ r) := by
      rw [← sumInt_add]
      apply sumInt_congr; intro k _
      by_cases hpk : p ∣ k
      · simp [hpk]
      · have hk0 : k ≠ 0 := fun h => hpk (h ▸ Nat.dvd_zero p)
        simp [hpk, hk0]
    rw [hsplit]; omega
  have ha_small : (a (p ^ (r - 1)) : Int) =
      1 + sumInt (fun j => if j = 0 then 0 else (T (p ^ (r - 1)) j : Int)) (p ^ (r - 1)) := by
    unfold a
    rw [if_neg (Nat.ne_of_gt hpr1_pos), sumNat_cast, sumInt_split_if_zero _ (p ^ (r - 1)) hpr1_pos, T_zero, Int.natCast_one]
  have hmul_sum : sumInt (fun k => if p ∣ k then (if k = 0 then 0 else (T (p ^ r) k : Int)) else 0) (p ^ r) =
      sumInt (fun j => if j = 0 then 0 else (T (p ^ r) (p * j) : Int)) (p ^ (r - 1)) := by
    have hblk := sumInt_mul_blocks (fun k => if p ∣ k then (if k = 0 then 0 else (T (p ^ r) k : Int)) else 0) (p ^ (r - 1)) p
    rw [Nat.mul_comm (p ^ (r - 1)) p, ← hp_pow_r] at hblk
    rw [hblk]
    apply sumInt_congr; intro j _
    rw [sumInt_split_zero _ p hp.pos]
    have h0 : (if p ∣ (j * p + 0) then (if j * p + 0 = 0 then 0 else (T (p ^ r) (j * p + 0) : Int)) else 0) =
        (if j = 0 then 0 else (T (p ^ r) (p * j) : Int)) := by
      rw [Nat.add_zero, Nat.mul_comm j p, if_pos (Nat.dvd_mul_right p j)]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hne : p * j ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hp.pos) hj0
        rw [if_neg hj0, if_neg hne]
    have hrest : sumInt (fun k =>
        if p ∣ (j * p + (k + 1)) then (if j * p + (k + 1) = 0 then 0 else (T (p ^ r) (j * p + (k + 1)) : Int)) else 0) (p - 1) = 0 := by
      have hzero : ∀ k, k < p - 1 → (
          if p ∣ (j * p + (k + 1)) then (if j * p + (k + 1) = 0 then 0 else (T (p ^ r) (j * p + (k + 1)) : Int)) else 0) = 0 := by
        intro k hk
        have hnd : ¬ p ∣ (j * p + (k + 1)) := by
          intro hd
          have hdm := nat_dvd_of_dvd_add_left (Nat.dvd_mul_left p j) hd
          rcases hdm with ⟨q, hq⟩
          cases q with
          | zero => omega
          | succ q =>
            have : p * (q + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos q)
            omega
        simp [hnd]
      rw [sumInt_congr (p - 1) hzero, sumInt_zero]
    rw [h0, hrest, Int.add_zero]
  have hdiff_eq : (a (p ^ r) : Int) - (a (p ^ (r - 1)) : Int) =
      sumInt (fun j => if j = 0 then 0 else (T (p ^ r) (p * j) : Int) - (T (p ^ (r - 1)) j : Int)) (p ^ (r - 1)) +
      sumInt (fun k => if p ∣ k then 0 else (T (p ^ r) k : Int)) (p ^ r) := by
    rw [ha_big, ha_small, hmul_sum]
    have hsub : sumInt (fun j => if j = 0 then 0 else (T (p ^ r) (p * j) : Int)) (p ^ (r - 1)) -
        sumInt (fun j => if j = 0 then 0 else (T (p ^ (r - 1)) j : Int)) (p ^ (r - 1)) =
        sumInt (fun j => if j = 0 then 0 else (T (p ^ r) (p * j) : Int) - (T (p ^ (r - 1)) j : Int)) (p ^ (r - 1)) := by
      rw [← sumInt_sub]
      apply sumInt_congr; intro j _; by_cases hj0 : j = 0 <;> simp [hj0]
    omega
  change ((p ^ (3 * r + 3) : Nat) : Int) ∣ ((a (p ^ r) : Int) - (a (p ^ (r - 1)) : Int))
  rw [hdiff_eq]
  have hp1 := @part1_congruence p r hp hp5 hr
  have hp2 := @part2_congruence p r hp hp5 hr
  have hcomb := zmodEq_add hp1 hp2
  simpa [zmodEq, Int.add_zero, Int.sub_zero] using hcomb

end A212334

