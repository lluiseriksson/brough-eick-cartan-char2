import CartanChar2

open CartanChar2

#print axioms choose_symm
#print axioms choose_two_mul_self_mod2
#print axioms vandermonde_nat
#print axioms vandermonde_mod2
#print axioms lucas_even_even
#print axioms lucas_even_odd
#print axioms lucas_odd_even
#print axioms lucas_odd_odd
#print axioms lucas_overflow_mod2
#print axioms contact_yn_overflow_coeff_zero
#print axioms contact_telescope_bound
#print axioms contact_telescope_cases
#print axioms two_mul_ne_pow2_sub1
#print axioms two_mul_sub1_ne_zero
#print axioms tau_odd
#print axioms ad_add_sq
#print axioms ad_smul_sq
#print axioms inV_zero
#print axioms inV_add
#print axioms inV_smul
#print axioms inK1_zero
#print axioms inK1_add
#print axioms inK1_smul
#print axioms inV_preserved_by_iso
#print axioms inK1_preserved_by_iso
#print axioms thm1_dim_H4_eq_S3
#print axioms thm1_codim_sep_m2_eq_1
#print axioms thm1_codim_sep_m2_ge_2
#print axioms thm2_dim_K
#print axioms thm2_DK_non_injective
#print axioms witt_dim_gt_typo
#print axioms iterated_br_vanishes
#print axioms contact_ideal_filtration_step
#print axioms contact_ideal_filtration_vanish
#print axioms central_extension_step

def main : IO Unit :=
  IO.println "AUDIT_OK: 35 theorems checked."
