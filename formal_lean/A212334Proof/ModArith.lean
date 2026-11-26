import A212334Proof.Defs

/-!
# Modular Arithmetic, Extended-GCD Inverses, and p-adic Decomposition
-/

namespace A212334

/-! ## Basic congruence properties for `zmodEq` -/

theorem zmodEq_refl (m x : Int) : zmodEq m x x := by
  simp only [zmodEq, Int.sub_self]
  exact Int.dvd_zero m

theorem zmodEq_symm {m x y : Int} (h : zmodEq m x y) : zmodEq m y x := by
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  rw [Int.mul_neg]
  omega

theorem zmodEq_trans {m x y z : Int} (h1 : zmodEq m x y) (h2 : zmodEq m y z) :
    zmodEq m x z := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add]
  omega

theorem zmodEq_add {m x1 y1 x2 y2 : Int} (h1 : zmodEq m x1 y1) (h2 : zmodEq m x2 y2) :
    zmodEq m (x1 + x2) (y1 + y2) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add]
  omega

theorem zmodEq_sub {m x1 y1 x2 y2 : Int} (h1 : zmodEq m x1 y1) (h2 : zmodEq m x2 y2) :
    zmodEq m (x1 - x2) (y1 - y2) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 - k2, ?_⟩
  rw [Int.mul_sub]
  omega

theorem zmodEq_neg {m x y : Int} (h : zmodEq m x y) : zmodEq m (-x) (-y) := by
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  rw [Int.mul_neg]
  omega

theorem zmodEq_mul_left {m c x y : Int} (h : zmodEq m x y) : zmodEq m (c * x) (c * y) := by
  rcases h with ⟨k, hk⟩
  refine ⟨c * k, ?_⟩
  calc c * x - c * y = c * (x - y) := (Int.mul_sub c x y).symm
    _ = c * (m * k) := by rw [hk]
    _ = m * (c * k) := by rw [← Int.mul_assoc, Int.mul_comm c m, Int.mul_assoc]

theorem zmodEq_mul_right {m c x y : Int} (h : zmodEq m x y) : zmodEq m (x * c) (y * c) := by
  rw [Int.mul_comm x c, Int.mul_comm y c]
  exact zmodEq_mul_left h

theorem zmodEq_mul {m x1 y1 x2 y2 : Int} (h1 : zmodEq m x1 y1) (h2 : zmodEq m x2 y2) :
    zmodEq m (x1 * x2) (y1 * y2) :=
  zmodEq_trans (zmodEq_mul_right h1) (zmodEq_mul_left h2)

theorem zmodEq_pow {m x y : Int} (k : Nat) (h : zmodEq m x y) :
    zmodEq m (x ^ k) (y ^ k) := by
  induction k with
  | zero => exact zmodEq_refl m 1
  | succ k ih => exact zmodEq_mul ih h

theorem zmodEq_of_dvd {m₁ m₂ x y : Int} (hd : m₁ ∣ m₂) (h : zmodEq m₂ x y) : zmodEq m₁ x y :=
  Int.dvd_trans hd h

theorem zmodEq_mul_lift {m c x y : Int} (h : zmodEq m x y) : zmodEq (c * m) (c * x) (c * y) := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  calc c * x - c * y = c * (x - y) := (Int.mul_sub c x y).symm
    _ = c * (m * k) := by rw [hk]
    _ = (c * m) * k := (Int.mul_assoc c m k).symm

theorem zmodEq_sumInt {m : Int} {f g : Nat → Int} (n : Nat)
    (h : ∀ k, k < n → zmodEq m (f k) (g k)) :
    zmodEq m (sumInt f n) (sumInt g n) := by
  induction n with
  | zero => exact zmodEq_refl m 0
  | succ n ih =>
    simp only [sumInt]
    exact zmodEq_add (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

theorem zmodEq_prodInt {m : Int} {f g : Nat → Int} (n : Nat)
    (h : ∀ k, k < n → zmodEq m (f k) (g k)) :
    zmodEq m (prodInt f n) (prodInt g n) := by
  induction n with
  | zero => exact zmodEq_refl m 1
  | succ n ih =>
    simp only [prodInt]
    exact zmodEq_mul (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

theorem sumInt_add (f g : Nat → Int) (n : Nat) :
    sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_sub (f g : Nat → Int) (n : Nat) :
    sumInt (fun k => f k - g k) n = sumInt f n - sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumInt (fun k => c * f k) n = c * sumInt f n := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    sumInt (fun k => f k * c) n = sumInt f n * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Int.add_mul]

/-! ## Extended Euclidean Algorithm (Bezout) -/

/-- Extended Euclidean algorithm on `Nat`: returns `(u, v)` with `a * u + b * v = gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let q : Int := (b / (a + 1) : Nat)
    let (u, v) := extGcd (b % (a + 1)) (a + 1)
    (v - q * u, u)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem gcd_succ_eq (a b : Nat) : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left (a + 1) b)).mpr (Nat.gcd_dvd_right (a + 1) b)
    · exact Nat.gcd_dvd_left (a + 1) b
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_right (b % (a + 1)) (a + 1)
    · exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right (b % (a + 1)) (a + 1))).mp
        (Nat.gcd_dvd_left (b % (a + 1)) (a + 1))

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  match a with
  | 0 => simp [extGcd, Nat.gcd_zero_left]
  | a + 1 =>
    unfold extGcd
    dsimp only []
    have ih := extGcd_spec (b % (a + 1)) (a + 1)
    rw [gcd_succ_eq a b, ← ih]
    have hdiv : (b : Int) = ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) +
        ((b % (a + 1) : Nat) : Int) := by
      have := Nat.div_add_mod b (a + 1)
      have h1 : (b : Int) = (((a + 1) * (b / (a + 1)) + b % (a + 1) : Nat) : Int) :=
        congrArg Nat.cast this.symm
      rw [Int.natCast_add, Int.natCast_mul] at h1
      rw [Int.mul_comm ((b / (a + 1) : Nat) : Int) ((a + 1 : Nat) : Int)]
      exact h1
    let q : Int := ((b / (a + 1) : Nat) : Int)
    let u : Int := (extGcd (b % (a + 1)) (a + 1)).1
    let v : Int := (extGcd (b % (a + 1)) (a + 1)).2
    have hr : ((b % (a + 1) : Nat) : Int) = (b : Int) - q * ((a + 1 : Nat) : Int) := by
      dsimp only [q]; omega
    have hcomm : q * ((a + 1 : Nat) : Int) * u = ((a + 1 : Nat) : Int) * (q * u) := by
      rw [Int.mul_comm q ((a + 1 : Nat) : Int), Int.mul_assoc]
    have halg : ((a + 1 : Nat) : Int) * (v - q * u) + (b : Int) * u =
        ((b : Int) - q * ((a + 1 : Nat) : Int)) * u + ((a + 1 : Nat) : Int) * v := by
      rw [Int.mul_sub, Int.sub_mul, hcomm]
      omega
    change ((a + 1 : Nat) : Int) * (v - q * u) + (b : Int) * u =
      ((b % (a + 1) : Nat) : Int) * u + ((a + 1 : Nat) : Int) * v
    rw [hr]
    exact halg
termination_by a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

/-- Bezout for `Int` via `Int.natAbs`: `a * u + b * v = gcd a b`. -/
def intExtGcd (a b : Int) : Int × Int :=
  (if a < 0 then -(extGcd a.natAbs b.natAbs).1 else (extGcd a.natAbs b.natAbs).1,
   if b < 0 then -(extGcd a.natAbs b.natAbs).2 else (extGcd a.natAbs b.natAbs).2)

theorem intExtGcd_spec (a b : Int) :
    a * (intExtGcd a b).1 + b * (intExtGcd a b).2 = (Nat.gcd a.natAbs b.natAbs : Int) := by
  unfold intExtGcd
  have ha : a * (if a < 0 then -(extGcd a.natAbs b.natAbs).1 else (extGcd a.natAbs b.natAbs).1) =
      (a.natAbs : Int) * (extGcd a.natAbs b.natAbs).1 := by
    by_cases h : a < 0
    · simp only [h, ↓reduceIte, Int.mul_neg]
      have : (a.natAbs : Int) = -a := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)
      rw [this, Int.neg_mul]
    · simp only [h, ↓reduceIte]
      have : (a.natAbs : Int) = a := Int.natAbs_of_nonneg (Int.not_lt.mp h)
      rw [this]
  have hb : b * (if b < 0 then -(extGcd a.natAbs b.natAbs).2 else (extGcd a.natAbs b.natAbs).2) =
      (b.natAbs : Int) * (extGcd a.natAbs b.natAbs).2 := by
    by_cases h : b < 0
    · simp only [h, ↓reduceIte, Int.mul_neg]
      have : (b.natAbs : Int) = -b := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)
      rw [this, Int.neg_mul]
    · simp only [h, ↓reduceIte]
      have : (b.natAbs : Int) = b := Int.natAbs_of_nonneg (Int.not_lt.mp h)
      rw [this]
  rw [ha, hb]
  exact extGcd_spec a.natAbs b.natAbs

/-! ## Primality and coprimality -/

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | hp_eq
  · right
    have hbez := extGcd_spec p a
    rw [h1] at hbez
    have hmul : (b : Int) = (p : Int) * ((b : Int) * (extGcd p a).1) +
        ((a * b : Nat) : Int) * (extGcd p a).2 := by
      have h1b := congrArg (fun t => (b : Int) * t) hbez
      dsimp only at h1b
      rw [Int.natCast_one, Int.mul_one] at h1b
      calc (b : Int) = (b : Int) * ((p : Int) * (extGcd p a).1 + (a : Int) * (extGcd p a).2) := h1b.symm
        _ = (b : Int) * ((p : Int) * (extGcd p a).1) + (b : Int) * ((a : Int) * (extGcd p a).2) := Int.mul_add _ _ _
        _ = (p : Int) * ((b : Int) * (extGcd p a).1) + ((a * b : Nat) : Int) * (extGcd p a).2 := by
          congr 1
          · rw [← Int.mul_assoc, Int.mul_comm (b : Int) (p : Int), Int.mul_assoc]
          · rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm (b : Int) (a : Int), Int.mul_assoc]
    have hp_int : (p : Int) ∣ (b : Int) := by
      rw [hmul]
      apply Int.dvd_add
      · exact Int.dvd_mul_right _ _
      · exact Int.dvd_trans (Int.ofNat_dvd.mpr h) (Int.dvd_mul_right _ _)
    exact Int.ofNat_dvd.mp hp_int
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem IsPrime.coprime_of_not_dvd {p : Nat} (hp : IsPrime p) {x : Int} (hx : ¬ (p : Int) ∣ x) :
    Nat.gcd p x.natAbs = 1 := by
  have hd : Nat.gcd p x.natAbs ∣ p := Nat.gcd_dvd_left p x.natAbs
  rcases hp.2 _ hd with h1 | hp_eq
  · exact h1
  · exfalso
    apply hx
    have h2 : p ∣ x.natAbs := by
      rw [← hp_eq]
      exact Nat.gcd_dvd_right p x.natAbs
    exact Int.ofNat_dvd_left.mpr h2

theorem coprime_pow_left {p : Nat} (hp : IsPrime p) (E : Nat) {x : Int}
    (hx : ¬ (p : Int) ∣ x) : Nat.gcd (p ^ E) x.natAbs = 1 := by
  have h1 : Nat.gcd p x.natAbs = 1 := hp.coprime_of_not_dvd hx
  induction E with
  | zero => simp
  | succ E ih =>
    have hb1 := extGcd_spec (p ^ E) x.natAbs
    rw [ih] at hb1
    have hb2 := extGcd_spec p x.natAbs
    rw [h1] at hb2
    let d := Nat.gcd (p ^ (E + 1)) x.natAbs
    have hd1 : (d : Int) ∣ ((p ^ (E + 1) : Nat) : Int) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (d : Int) ∣ (x.natAbs : Int) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hP : (d : Int) ∣ (((p ^ E : Nat) : Int) * (p : Int)) := by
      rw [← Int.natCast_mul, ← Nat.pow_succ]
      exact hd1
    have hmul : (1 : Int) = (((p ^ E : Nat) : Int) * (extGcd (p ^ E) x.natAbs).1 +
          (x.natAbs : Int) * (extGcd (p ^ E) x.natAbs).2) *
        ((p : Int) * (extGcd p x.natAbs).1 + (x.natAbs : Int) * (extGcd p x.natAbs).2) := by
      rw [hb1, hb2]
      rfl
    have hd_one : (d : Int) ∣ (1 : Int) := by
      rw [hmul, Int.add_mul, Int.mul_add]
      apply Int.dvd_add
      · apply Int.dvd_add
        · have h12 : (((p ^ E : Nat) : Int) * (extGcd (p ^ E) x.natAbs).1) *
              ((p : Int) * (extGcd p x.natAbs).1) =
              (((p ^ E : Nat) : Int) * (p : Int)) *
              ((extGcd (p ^ E) x.natAbs).1 * (extGcd p x.natAbs).1) := by
            rw [Int.mul_assoc, Int.mul_left_comm (extGcd (p ^ E) x.natAbs).1 (p : Int), ← Int.mul_assoc]
          rw [h12]
          exact Int.dvd_trans hP (Int.dvd_mul_right _ _)
        · have h13 : (((p ^ E : Nat) : Int) * (extGcd (p ^ E) x.natAbs).1) *
              ((x.natAbs : Int) * (extGcd p x.natAbs).2) =
              (x.natAbs : Int) * (((p ^ E : Nat) : Int) * (extGcd (p ^ E) x.natAbs).1 * (extGcd p x.natAbs).2) := by
            rw [Int.mul_left_comm _ (x.natAbs : Int), ← Int.mul_assoc]
          rw [h13]
          exact Int.dvd_trans hd2 (Int.dvd_mul_right _ _)
      · rw [Int.mul_assoc (x.natAbs : Int)]
        exact Int.dvd_trans hd2 (Int.dvd_mul_right _ _)
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd_one)

/-- Modular inverse of `x` modulo `p^E`, defined via `intExtGcd`. -/
def invMod (p E : Nat) (x : Int) : Int :=
  (intExtGcd ((p ^ E : Nat) : Int) x).2

theorem mul_invMod_zmodEq {p : Nat} (hp : IsPrime p) (E : Nat) {x : Int}
    (hx : ¬ (p : Int) ∣ x) : zmodEq ((p ^ E : Nat) : Int) (x * invMod p E x) 1 := by
  have hgcd := coprime_pow_left hp E hx
  have hbez := intExtGcd_spec ((p ^ E : Nat) : Int) x
  have habs : (((p ^ E : Nat) : Int)).natAbs = p ^ E := Int.natAbs_ofNat (p ^ E)
  rw [habs, hgcd] at hbez
  refine ⟨-(intExtGcd ((p ^ E : Nat) : Int) x).1, ?_⟩
  unfold invMod
  rw [Int.mul_neg]
  omega

theorem invMod_mul_zmodEq {p : Nat} (hp : IsPrime p) (E : Nat) {x : Int}
    (hx : ¬ (p : Int) ∣ x) : zmodEq ((p ^ E : Nat) : Int) (invMod p E x * x) 1 := by
  rw [Int.mul_comm]
  exact mul_invMod_zmodEq hp E hx

theorem zmodEq_cancel_coprime {p : Nat} (hp : IsPrime p) (E : Nat) {c a b : Int}
    (hc : ¬ (p : Int) ∣ c) (h : zmodEq ((p ^ E : Nat) : Int) (c * a) (c * b)) :
    zmodEq ((p ^ E : Nat) : Int) a b := by
  have h1 := zmodEq_mul_left (c := invMod p E c) h
  have hinv := invMod_mul_zmodEq hp E hc
  have ha : zmodEq ((p ^ E : Nat) : Int) a (invMod p E c * (c * a)) := by
    rw [← Int.mul_assoc]
    have := zmodEq_mul_right (c := a) (zmodEq_symm hinv)
    simpa [Int.one_mul] using this
  have hb : zmodEq ((p ^ E : Nat) : Int) (invMod p E c * (c * b)) b := by
    rw [← Int.mul_assoc]
    have := zmodEq_mul_right (c := b) hinv
    simpa [Int.one_mul] using this
  exact zmodEq_trans ha (zmodEq_trans h1 hb)

/-! ## `p`-adic valuation and `p`-free part -/

/-- `p`-adic valuation of `n` (returns `0` when `n = 0` or `p < 2`). -/
def vp (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if 2 ≤ p ∧ p ∣ (n + 1) then
      1 + vp p ((n + 1) / p)
    else 0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

/-- `p`-free part of `n`: `n / p ^ (vp p n)`. -/
def pPartFree (p n : Nat) : Nat :=
  n / p ^ (vp p n)

theorem vp_spec {p n : Nat} (hp : IsPrime p) (hn : 0 < n) :
    n = p ^ vp p n * pPartFree p n ∧ ¬ p ∣ pPartFree p n := by
  match n with
  | 0 => omega
  | m + 1 =>
    by_cases hdiv : 2 ≤ p ∧ p ∣ (m + 1)
    · have hmul_q : m + 1 = p * ((m + 1) / p) := (Nat.mul_div_cancel' hdiv.2).symm
      have hpos_q : 0 < (m + 1) / p := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, Nat.mul_zero] at hmul_q
        omega
      obtain ⟨hq1, hq2⟩ := vp_spec hp hpos_q (p := p)
      have hvp_eq : vp p (m + 1) = 1 + vp p ((m + 1) / p) := by
        rw [vp]
        simp [hdiv]
      have hpow_eq : p ^ vp p (m + 1) = p * p ^ vp p ((m + 1) / p) := by
        rw [hvp_eq, Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      have hdiv_eq : pPartFree p (m + 1) = pPartFree p ((m + 1) / p) := by
        unfold pPartFree
        rw [hpow_eq, ← Nat.div_div_eq_div_mul]
      constructor
      · rw [hpow_eq, hdiv_eq, Nat.mul_assoc, ← hq1, ← hmul_q]
      · rw [hdiv_eq]
        exact hq2
    · have hnot : ¬ p ∣ (m + 1) := fun hd => hdiv ⟨hp.two_le, hd⟩
      have hvp0 : vp p (m + 1) = 0 := by
        rw [vp]
        simp [hdiv]
      have hpf : pPartFree p (m + 1) = m + 1 := by
        unfold pPartFree; rw [hvp0, Nat.pow_zero, Nat.div_one]
      rw [hvp0, hpf, Nat.pow_zero, Nat.one_mul]
      exact ⟨rfl, hnot⟩
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos m) hp.two_le

theorem vp_mul_p_add {p j : Nat} (hp : IsPrime p) (hj : 0 < j) :
    vp p (p * j) = 1 + vp p j := by
  have hpos : 0 < p * j := Nat.mul_pos hp.pos hj
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hm]
  rw [vp]
  have hd : p ∣ (m + 1) := by
    change p ∣ m.succ
    rw [← hm]
    exact Nat.dvd_mul_right p j
  have hdiv : 2 ≤ p ∧ p ∣ (m + 1) := ⟨hp.two_le, hd⟩
  simp [hdiv]
  have hq : (m + 1) / p = j := by
    change m.succ / p = j
    rw [← hm, Nat.mul_div_right j hp.pos]
  rw [hq]

end A212334
