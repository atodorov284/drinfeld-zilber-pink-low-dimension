module

import DrinfeldZilberPinkLowDim

/-! Prints the axioms used by the two main theorems of `Main.lean` and by the auxiliary lemmas
that the definitions in `Spec.lean` use, which are also compared by Comparator. Run with
`lake env lean scripts/PrintAxioms.lean`. -/

#print axioms ZilberPinkLowDim.main
#print axioms ZilberPinkLowDim.cor_main
#print axioms ZilberPink.Infra.FFHeight.finite_mulSupport_placeAbsVal
#print axioms ZilberPink.Infra.FFHeight.finprod_placeAbsVal
#print axioms ZilberPink.Infra.FFHeight.finprod_rpow_degree
#print axioms ZilberPink.Infra.FFHeight.isNonarchimedean_placeAbsVal
#print axioms ZilberPink.Infra.FFHeight.one_lt_card
#print axioms ZilberPink.Infra.FFHeight.placeAbsVal_apply
#print axioms ZilberPink.Infra.FFHeight.placeAbsVal_eq_one
#print axioms ZilberPink.Infra.FFHeight.placeAbsVal_injective
#print axioms ZilberPink.Infra.FFHeight.placeAbsVal_le_one_iff
#print axioms ZilberPink.Infra.FFHeight.placeFun_add_le_max
#print axioms ZilberPink.Infra.FFHeight.placeFun_eq_zero
#print axioms ZilberPink.Infra.FFHeight.placeFun_mul
#print axioms ZilberPink.Infra.FFHeight.placeFun_nonneg
#print axioms ZilberPink.Infra.FFHeight.placeFun_of_ne_zero
#print axioms ZilberPink.Infra.FFHeight.placeFun_zero
#print axioms ZilberPinkLowDim.SkewLaurent.add_mul'
#print axioms ZilberPinkLowDim.SkewLaurent.bdd_nonneg
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_add
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_injective
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_mul
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_mul_eq_sum
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_neg
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_nsmul
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_ofBddAbove
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_one
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_sub
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_zero
#print axioms ZilberPinkLowDim.SkewLaurent.coeff_zsmul
#print axioms ZilberPinkLowDim.SkewLaurent.mulCoeff_bdd
#print axioms ZilberPinkLowDim.SkewLaurent.mulCoeff_eq_sum
#print axioms ZilberPinkLowDim.SkewLaurent.mul_add'
#print axioms ZilberPinkLowDim.SkewLaurent.mul_assoc'
#print axioms ZilberPinkLowDim.SkewLaurent.mul_one'
#print axioms ZilberPinkLowDim.SkewLaurent.mul_zero'
#print axioms ZilberPinkLowDim.SkewLaurent.one_mul'
#print axioms ZilberPinkLowDim.SkewLaurent.sum_Icc_shift_eq
#print axioms ZilberPinkLowDim.SkewLaurent.zero_mul'
