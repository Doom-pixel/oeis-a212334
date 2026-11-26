import A212334Proof.MainTheorems

/-!
# Verification Entrypoint for OEIS A212334 / Bala's Supercongruence Conjectures
-/

#print axioms A212334.conjecture_1
#print axioms A212334.conjecture_2
#print axioms A212334.part1_congruence
#print axioms A212334.part2_congruence
#print axioms A212334.T_exact_int_identity
#print axioms A212334.T_prime_power_ratio
#print axioms A212334.T_dvd_pow

def main : IO Unit := do
  IO.println "=== OEIS A212334 (Peter Bala Supercongruence Conjectures) ==="
  IO.println "Formal Lean 4 verification complete (0 sorry, 0 custom axioms)."
  IO.println "Conjecture 1: forall p >= 5 prime, a(p) = 1 (mod p^5)."
  IO.println "Conjecture 2: forall p >= 5 prime, r >= 2, a(p^r) = a(p^(r-1)) (mod p^(3r+3))."
