module

public import DrinfeldZilberPinkLowDim.Infra.SkewPolyRow
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Algind
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UltraFields
public import DrinfeldZilberPinkLowDim.Proofs.ZL6
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SubmoduleLinear

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:row` (for `w = [x]`): proof of `Sec9Draft.row`

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`, Lemma `lem:row`. Target: `row_proof`, the exact type of the frozen
draft `Sec9Draft.row` (proved, no `sorry`, standard axioms).

For `w = [x]` the hypotheses say that the partial sums of `Q 𝐓^m` applied to `x` stabilize at
elements of `F_0`, and the proof follows the manuscript inside `𝒦/F_0` (the completion is not
needed; neither are `𝔥(x_j) < ∞`, `IsNormalized`, `HasMaxOrders`):

* `InR`: the rows `R ∈ F_0[τ_0]^g` with `R 𝐓^m [x] = 0` for all `m`, a left `F_0[τ_0]`-module stable
  under right multiplication by `𝐓` (`InR.sub`, `InR.mul_left`, `InR.mul_right`).
* `row_core`: `R` of least support, `h` in the support, `deg R_h` least; right division
  `R_h Φ_h = C' R_h + J` (`SkewPolyRow.exists_div`) gives `J = 0` and `R_j Φ_j = C' R_j`; lowest
  terms (`θ` transcendental) and minimality give `R_h(0) ≠ 0`, so `ker R_h` has `p^{deg R_h}`
  elements (`exists_roots_finset`) and is `Φ_h`-stable; pigeonhole on `Φ_h^m|_{ker R_h}` gives
  `b = X^j - X^i` with `b(Φ_h) = D' R_h`, and `P = D' R` satisfies `P_j Φ_j = Φ_h P_j`.
* `descend`: an intertwiner `P Φ_ψ = Φ_{ψ'} P` in `𝒦{τ_0}` comes from a morphism `ψ → ψ'` over
  `k̄`: its coefficients are diagonal (`coeff_mem_range_of_intertwine`, Łoś on the equation of
  degree `q^r` of each coefficient, `mem_range_of_aeval_eq_zero`), it only involves exponents in
  `wℤ` (`dvd_of_intertwine`, `𝔽_q`-linearity via `P - c^{-1} P c` and `coeff_zero_ne_of_intertwine`),
  and equal ranks (`r_eq_of_intertwine`).
* Blocks: `P_j = 0` for `λ(j) ≠ λ(h)` is `ClassData.sep`.

Author: `opus-zpl-s9j` (2026-12-26).
-/

namespace ZilberPinkLowDim.Sec9Row

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft
open ZilberPinkLowDim.SkewPolyRow SkewLaurent Finset Filter
open scoped ENNReal

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ)

local notation "𝒦" => Kst (Kb := Kb) U
local notation "ι" => algebraMap Kb (Kst (Kb := Kb) U)
local notation "sK" => (frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut (Kst (Kb := Kb) U))

/-! ## The embedding of additive polynomials -/

/-- `∑ e_i τ^i ↦ ∑ e_i τ_0^{w i}` in `𝒦((τ_0^{-1}))`. -/
def Emb (e : ℕ → Kb) : LL p U (Kb := Kb) := embedL p w (Kst (Kb := Kb) U) (addSkew p w e)

theorem coeff_Emb (hw : 0 < w) (e : ℕ → Kb) (N : ℕ) (he : ∀ i, N < i → e i = 0) (n : ℤ) :
    (Emb p w U e).coeff n = if 0 ≤ n ∧ (w : ℤ) ∣ n then ι (e (n / w).toNat) else 0 := by
  classical
  have hA : (addSkew p w e).coeff = twOfAdd e := by
    unfold addSkew
    refine Sec9Algind.skewOf_coeff _ (Sec9Algind.bddAbove_support_of_le _ N fun k hk => ?_)
    unfold twOfAdd
    rw [if_pos (by omega)]
    exact he _ (by omega)
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  set g : ℤ → Kst (Kb := Kb) U := fun n => if (w : ℤ) ∣ n then
    algebraMap Kb (Kst (Kb := Kb) U) ((addSkew p w e).coeff (n / w)) else 0 with hg
  have hgz : ∀ k, (w * N : ℤ) < k → g k = 0 := by
    intro k hk
    simp only [hg]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hwz.ne', hA]
      unfold twOfAdd
      split_ifs with hm
      · rw [he _ (by
          have : (N : ℤ) < m := by nlinarith
          omega), map_zero]
      · exact map_zero _
    · rfl
  have hE : (Emb p w U e).coeff = g :=
    Sec9Algind.skewOf_coeff _ (Sec9Algind.bddAbove_support_of_le _ _ hgz)
  rw [hE]
  simp only [hg, hA]
  by_cases hd : (w : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [Int.mul_ediv_cancel_left _ hwz.ne']
    unfold twOfAdd
    by_cases hm : 0 ≤ m
    · have h1 : 0 ≤ (w : ℤ) * m := mul_nonneg (by positivity) hm
      simp [hm, h1]
    · have h1 : ¬ 0 ≤ (w : ℤ) * m := fun h => hm (by nlinarith)
      simp [hm, h1]
  · rw [if_neg hd, if_neg (fun h => hd h.2)]

theorem polyB_Emb (hw : 0 < w) (e : ℕ → Kb) (N : ℕ) (he : ∀ i, N < i → e i = 0) :
    PolyB (Emb p w U e) (w * N) := by
  intro k hk
  rw [coeff_Emb p w U hw e N he]
  split_ifs with h
  · obtain ⟨h0, m, rfl⟩ := h
    have hwz : (0 : ℤ) < w := by exact_mod_cast hw
    rcases hk with hk | hk
    · omega
    · rw [Int.mul_ediv_cancel_left _ hwz.ne', he _ (by
        have : (N : ℤ) < m := by push_cast at hk; nlinarith
        omega), map_zero]
  · rfl

theorem coeff_Emb_mul (hw : 0 < w) (e : ℕ → Kb) (N : ℕ) (he : ∀ i, N < i → e i = 0) (i : ℕ) :
    (Emb p w U e).coeff ((w * i : ℕ) : ℤ) = ι (e i) := by
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  rw [coeff_Emb p w U hw e N he, if_pos ⟨by positivity, ⟨i, by push_cast; ring⟩⟩]
  congr 2
  push_cast
  rw [Int.mul_ediv_cancel_left _ hwz.ne', Int.toNat_natCast]

theorem coeff_Emb_of_not_dvd (hw : 0 < w) (e : ℕ → Kb) (N : ℕ) (he : ∀ i, N < i → e i = 0)
    (k : ℤ) (hk : ¬ (w : ℤ) ∣ k) : (Emb p w U e).coeff k = 0 := by
  rw [coeff_Emb p w U hw e N he, if_neg (fun h => hk h.2)]

theorem truncApply_eq_act {f : LL p U (Kb := Kb)} {B : ℕ} (hf : PolyB f B) (N : ℕ) (hN : B ≤ N)
    (y : Kst (Kb := Kb) U) : truncApply f N y = act f y := by
  rw [act_eq_sum hf y (L := N) (by exact_mod_cast hN), truncApply]
  symm
  apply Finset.sum_subset
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; constructor <;> omega
  · intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    rw [hf k (Or.inl (by omega)), zero_mul]

theorem act_Emb (hw : 0 < w) (e : ℕ → Kb) (N : ℕ) (he : ∀ i, N < i → e i = 0)
    (y : Kst (Kb := Kb) U) : act (Emb p w U e) y = evalAdd (p ^ w) e y := by
  rw [← truncApply_eq_act p U (polyB_Emb p w U hw e N he) (w * N) le_rfl]
  exact Sec9Algind.truncApply_embedL_addSkew p w U hw e N he (w * N) le_rfl y

theorem sK_pow_iota (k : ℕ) (c : Kb) : (sK ^ (k : ℤ)) (ι c) = ι (c ^ (p ^ k)) := by
  rw [frobK_pow_nat, map_pow]

theorem iota_injective : Function.Injective ι := (algebraMap Kb (Kst (Kb := Kb) U)).injective

/-! ## `Φ = ψ_T` in `𝒦{τ_0}` -/

theorem phiAG_X_eq (ψ : DrinfeldData Fq Kb) : phiAG ψ Polynomial.X = ψ.phiCoeffsG := by
  have := ZL6.phiAG_X_pow ψ 1
  rw [pow_one] at this
  rw [this]
  simp only [addCompPowG]
  exact addCompG_addIdG_right _

/-- `Φ_ψ = embedL (ψ_T)`. -/
abbrev Phi (ψ : DrinfeldData Fq Kb) : LL p U (Kb := Kb) := Emb p w U (phiAG ψ Polynomial.X)

theorem Phi_eq (ψ : DrinfeldData Fq Kb) :
    embedL p w (Kst (Kb := Kb) U) (psiSkew p w ψ Polynomial.X) = Phi p w U ψ := rfl

theorem phiX_supp (ψ : DrinfeldData Fq Kb) : ∀ i, ψ.r < i → phiAG ψ Polynomial.X i = 0 := by
  rw [phiAG_X_eq]; exact phiCoeffsG_support ψ

theorem polyB_Phi (hw : 0 < w) (ψ : DrinfeldData Fq Kb) : PolyB (Phi p w U ψ) (w * ψ.r) :=
  polyB_Emb p w U hw _ _ (phiX_supp ψ)

theorem isPoly_Phi (hw : 0 < w) (ψ : DrinfeldData Fq Kb) : (Phi p w U ψ).IsPoly :=
  (polyB_Phi p w U hw ψ).isPoly

theorem Phi_coeff_mul (hw : 0 < w) (ψ : DrinfeldData Fq Kb) (i : ℕ) :
    (Phi p w U ψ).coeff ((w * i : ℕ) : ℤ) = ι (ψ.phiCoeffsG i) := by
  rw [coeff_Emb_mul p w U hw _ _ (phiX_supp ψ), phiAG_X_eq]

theorem Phi_coeff_zero (hw : 0 < w) (ψ : DrinfeldData Fq Kb) :
    (Phi p w U ψ).coeff 0 = ι (theta Fq Kb) := by
  have := Phi_coeff_mul p w U hw ψ 0
  simpa [DrinfeldData.phiCoeffsG] using this

theorem Phi_coeff_top (hw : 0 < w) (ψ : DrinfeldData Fq Kb) :
    (Phi p w U ψ).coeff ((w * ψ.r : ℕ) : ℤ) ≠ 0 := by
  rw [Phi_coeff_mul p w U hw ψ, ne_eq, map_eq_zero_iff _ (iota_injective U)]
  exact phiCoeffsG_top ψ

theorem Phi_coeff_not_dvd (hw : 0 < w) (ψ : DrinfeldData Fq Kb) (k : ℤ) (hk : ¬ (w : ℤ) ∣ k) :
    (Phi p w U ψ).coeff k = 0 :=
  coeff_Emb_of_not_dvd p w U hw _ _ (phiX_supp ψ) k hk

theorem Phi_coeff_mem (hw : 0 < w) (ψ : DrinfeldData Fq Kb) (k : ℤ) :
    (Phi p w U ψ).coeff k ∈ (algebraMap Kb (Kst (Kb := Kb) U)).range := by
  rw [coeff_Emb p w U hw _ _ (phiX_supp ψ)]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, map_zero _⟩

/-! ## Intertwiners `P Φ_ψ = Φ_{ψ'} P` descend to morphisms `ψ → ψ'` -/

theorem theta_pow_eq_self {v : ℕ} (h : theta Fq Kb ^ (p ^ v) = theta Fq Kb) : v = 0 := by
  unfold theta at h
  rw [← map_pow] at h
  have h1 := (algebraMap (RatFunc Fq) Kb).injective h
  rw [← RatFunc.algebraMap_X, ← map_pow] at h1
  have h2 := IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) h1
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h3
  exact (Nat.pow_eq_one.1 h3).resolve_left (Fact.out : p.Prime).one_lt.ne'

theorem sK_zero_apply (y : Kst (Kb := Kb) U) : (sK ^ (0 : ℤ)) y = y := by
  rw [zpow_zero]; rfl

/-- A nonzero intertwiner has nonzero constant term (`θ` is transcendental). -/
theorem coeff_zero_ne_of_intertwine (hw : 0 < w) {ψ ψ' : DrinfeldData Fq Kb}
    {E : LL p U (Kb := Kb)} (hE : E.IsPoly) (hint : E * Phi p w U ψ = Phi p w U ψ' * E)
    (hE0 : E ≠ 0) : E.coeff 0 ≠ 0 := by
  obtain ⟨v, hv0, hv⟩ := exists_bot hE hE0
  obtain ⟨B, hB⟩ := exists_polyB hE
  have h1 := coeff_mul_bot hB (polyB_Phi p w U hw ψ) hv (u := 0)
    (fun k hk => isPoly_Phi p w U hw ψ k (by exact_mod_cast hk))
  have h2 := coeff_mul_bot (polyB_Phi p w U hw ψ') hB (v := 0) (u := v)
    (fun k hk => isPoly_Phi p w U hw ψ' k (by exact_mod_cast hk)) hv
  rw [hint] at h1
  simp only [Nat.add_zero, Nat.zero_add, Nat.cast_zero] at h1 h2
  rw [h1, Phi_coeff_zero p w U hw, Phi_coeff_zero p w U hw, sK_pow_iota, sK_zero_apply,
    mul_comm] at h2
  have h3 := mul_right_cancel₀ hv0 h2
  have h4 := theta_pow_eq_self p ((iota_injective U) h3)
  subst h4
  simpa using hv0

/-- `𝔽_q → 𝒦`. -/
def gam : Fq →+* Kst (Kb := Kb) U :=
  (algebraMap Kb (Kst (Kb := Kb) U)).comp
    ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq)))

theorem gam_pow_q (hq : Fintype.card Fq = p ^ w) (c : Fq) (i : ℕ) :
    (gam U c) ^ (p ^ (w * i)) = (gam U c : Kst (Kb := Kb) U) := by
  rw [← map_pow, pow_mul, ← hq, FiniteField.pow_card_pow]

theorem isPoly_C (a : Kst (Kb := Kb) U) : (C sK a).IsPoly := by
  rw [C_apply]; exact (polyB_single (s := sK) 0 a).isPoly

theorem C_gam_comm (hw : 0 < w) (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb) (c : Fq) :
    C sK (gam U c) * Phi p w U ψ = Phi p w U ψ * C sK (gam U c) := by
  ext m
  simp only [C_apply]
  rw [coeff_single_mul, coeff_mul_single]
  simp only [sub_zero]
  rw [sK_zero_apply]
  by_cases hm : (Phi p w U ψ).coeff m = 0
  · rw [hm, mul_zero, zero_mul]
  · have hm' := hm
    rw [coeff_Emb p w U hw _ _ (phiX_supp ψ)] at hm'
    split_ifs at hm' with h
    · obtain ⟨h0, i, rfl⟩ := h
      have hi : 0 ≤ i := by
        rcases lt_or_ge i 0 with h | h
        · nlinarith [show (0 : ℤ) < w by exact_mod_cast hw]
        · exact h
      have : (w : ℤ) * i = ((w * i.toNat : ℕ) : ℤ) := by push_cast; rw [Int.toNat_of_nonneg hi]
      rw [this, frobK_pow_nat, gam_pow_q p w U hq, mul_comm]
    · exact absurd rfl hm'

theorem dvd_of_frob_fix (hq : Fintype.card Fq = p ^ w) (k : ℕ) (h : ∀ c : Fq, c ^ (p ^ k) = c) :
    w ∣ k := by
  classical
  have hp := (Fact.out : p.Prime).one_lt
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := Fintype.one_lt_card (α := Fq); rw [hq, pow_zero] at this; omega
    · exact hw
  set r := k % w with hr
  have hk : k = w * (k / w) + r := (Nat.div_add_mod k w).symm
  have hrf : ∀ c : Fq, c ^ (p ^ r) = c := by
    intro c
    have := h c
    rw [hk, pow_add, pow_mul c, pow_mul p, ← hq, FiniteField.pow_card_pow] at this
    exact this
  by_contra hdvd
  have hr0 : r ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hrw : r < w := Nat.mod_lt _ hw
  set f : Polynomial Fq := Polynomial.X ^ (p ^ r) - Polynomial.X with hf
  have h2 : 1 < p ^ r := Nat.one_lt_pow hr0 hp
  have hdeg : f.natDegree = p ^ r := by
    rw [hf, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      simp [h2]
  have hf0 : f = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (f := id)
      Function.injective_id (fun c => by simp [hf, hrf c]) ?_
    rw [hdeg, hq]
    exact Nat.pow_lt_pow_right hp hrw
  rw [hf0, Polynomial.natDegree_zero] at hdeg
  omega

/-- An intertwiner only involves `τ_0`-exponents divisible by `w` (it is `𝔽_q`-linear). -/
theorem dvd_of_intertwine (hw : 0 < w) (hq : Fintype.card Fq = p ^ w) {ψ ψ' : DrinfeldData Fq Kb}
    {P : LL p U (Kb := Kb)} (hP : P.IsPoly) (hint : P * Phi p w U ψ = Phi p w U ψ' * P)
    (k : ℤ) (hk : P.coeff k ≠ 0) : (w : ℤ) ∣ k := by
  have hk0 : 0 ≤ k := by by_contra h; exact hk (hP k (by omega))
  have hfix : ∀ c : Fq, c ^ (p ^ k.toNat) = c := by
    intro c
    by_cases hc : c = 0
    · subst hc; exact zero_pow (pow_pos (Fact.out : p.Prime).pos _).ne'
    · set a : Kst (Kb := Kb) U := gam U c with ha
      have ha0 : a ≠ 0 := by rw [ha]; exact (map_ne_zero _).2 hc
      have hcomm := C_gam_comm (Fq := Fq) (Kb := Kb) p w U hw hq
      have hcomm1 : ∀ ψ'' : DrinfeldData Fq Kb, C sK a * Phi p w U ψ'' = Phi p w U ψ'' * C sK a :=
        fun ψ'' => hcomm ψ'' c
      have hcomm2 : ∀ ψ'' : DrinfeldData Fq Kb,
          C sK a⁻¹ * Phi p w U ψ'' = Phi p w U ψ'' * C sK a⁻¹ := by
        intro ψ''; rw [ha, ← map_inv₀]; exact hcomm ψ'' c⁻¹
      set Pc := C sK a⁻¹ * P * C sK a with hPcdef
      have hPc : Pc * Phi p w U ψ = Phi p w U ψ' * Pc := by
        calc Pc * Phi p w U ψ = C sK a⁻¹ * (P * (C sK a * Phi p w U ψ)) := by
              simp only [hPcdef, mul_assoc]
          _ = C sK a⁻¹ * ((P * Phi p w U ψ) * C sK a) := by rw [hcomm1]; simp only [mul_assoc]
          _ = (C sK a⁻¹ * Phi p w U ψ') * (P * C sK a) := by rw [hint]; simp only [mul_assoc]
          _ = Phi p w U ψ' * Pc := by rw [hcomm2]; simp only [hPcdef, mul_assoc]
      have hPcc : ∀ m, Pc.coeff m = a⁻¹ * (P.coeff m * (sK ^ m) a) := by
        intro m
        rw [hPcdef, mul_assoc, C_apply, coeff_single_mul, sub_zero, sK_zero_apply, C_apply,
          coeff_mul_single, sub_zero]
      set E := P - Pc with hE
      have hEp : E.IsPoly := isPoly_sub hP (isPoly_mul (isPoly_mul (isPoly_C p U _) hP)
        (isPoly_C p U _))
      have hEint : E * Phi p w U ψ = Phi p w U ψ' * E := by
        rw [hE, sub_mul, mul_sub, hint, hPc]
      have hE0 : E.coeff 0 = 0 := by
        rw [hE, coeff_sub, Pi.sub_apply, hPcc, sK_zero_apply, mul_comm (P.coeff 0), ← mul_assoc,
          inv_mul_cancel₀ ha0, one_mul, sub_self]
      have hEz : E = 0 := by
        by_contra h; exact coeff_zero_ne_of_intertwine p w U hw hEp hEint h hE0
      have h1 := congrArg (fun f : LL p U (Kb := Kb) => f.coeff k) hEz
      simp only [hE, coeff_sub, Pi.sub_apply, hPcc, coeff_zero, Pi.zero_apply, sub_eq_zero] at h1
      have hsa : (sK ^ k) a = a := by
        have h2 : P.coeff k * a = P.coeff k * (sK ^ k) a := by
          have h3 : a * P.coeff k = a * (a⁻¹ * (P.coeff k * (sK ^ k) a)) := by rw [← h1]
          rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at h3
          rw [mul_comm]; exact h3
        exact (mul_left_cancel₀ hk h2).symm
      rw [← Int.toNat_of_nonneg hk0, frobK_pow_nat, ha, ← map_pow] at hsa
      exact (gam U).injective hsa
  have := dvd_of_frob_fix p w hq k.toNat hfix
  rw [← Int.toNat_of_nonneg hk0]; exact_mod_cast this

/-- A nonzero intertwiner forces equal ranks. -/
theorem r_eq_of_intertwine (hw : 0 < w) {ψ ψ' : DrinfeldData Fq Kb} {P : LL p U (Kb := Kb)}
    (hP : P.IsPoly) (hint : P * Phi p w U ψ = Phi p w U ψ' * P) (hP0 : P ≠ 0) : ψ.r = ψ'.r := by
  obtain ⟨d, hd, hd0⟩ := exists_top hP hP0
  have hΦ := polyB_Phi p w U hw ψ
  have hΦ' := polyB_Phi p w U hw ψ'
  have hsne : ∀ (j : ℕ) (y : Kst (Kb := Kb) U), y ≠ 0 → (sK ^ (j : ℤ)) y ≠ 0 :=
    fun j y hy h => hy ((sK ^ (j : ℤ)).injective (by rw [h, map_zero]))
  have n1 : (P * Phi p w U ψ).coeff ((d + w * ψ.r : ℕ) : ℤ) ≠ 0 := by
    rw [coeff_mul_top hd hΦ]; exact mul_ne_zero hd0 (hsne _ _ (Phi_coeff_top p w U hw ψ))
  have n2 : (Phi p w U ψ' * P).coeff ((w * ψ'.r + d : ℕ) : ℤ) ≠ 0 := by
    rw [coeff_mul_top hΦ' hd]; exact mul_ne_zero (Phi_coeff_top p w U hw ψ') (hsne _ _ hd0)
  have b1 := polyB_mul hd hΦ
  have b2 := polyB_mul hΦ' hd
  rw [hint] at n1 b1
  suffices h : w * ψ.r = w * ψ'.r from Nat.eq_of_mul_eq_mul_left hw h
  generalize w * ψ.r = a at n1 b1 n2 b2 ⊢
  generalize w * ψ'.r = a' at n1 b1 n2 b2 ⊢
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact n2 (b1 _ (Or.inr (by push_cast; omega)))
  · exact n1 (b2 _ (Or.inr (by push_cast; omega)))

/-- **Łoś**: an element of `𝒦` algebraic over the diagonal `k̄` is diagonal. -/
theorem mem_range_of_aeval_eq_zero {f : Polynomial Kb} (hf : f ≠ 0) {y : Kst (Kb := Kb) U}
    (hy : Polynomial.aeval y f = 0) : y ∈ (algebraMap Kb (Kst (Kb := Kb) U)).range := by
  classical
  obtain ⟨a, rfl⟩ := Ultraproduct.mk_surjective (U := U) (K := fun _ : ℕ => Kb) y
  have h1 : Polynomial.aeval (Ultraproduct.mk U (fun _ : ℕ => Kb) a) f =
      Ultraproduct.mk U _ (Polynomial.aeval a f) := by
    rw [← Ultraproduct.mkₐ_apply (k₀ := Kb), ← Ultraproduct.mkₐ_apply (k₀ := Kb),
      Polynomial.aeval_algHom_apply]
  rw [h1, Ultraproduct.mk_eq_zero_iff] at hy
  have h2 : ∀ n, (Polynomial.aeval a f) n = f.eval (a n) := fun n => by
    have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom Kb (fun _ : ℕ => Kb) n) a f
    simp only [Pi.evalAlgHom_apply] at this
    rw [← this, Polynomial.coe_aeval_eq_eval]
  have h3 : (⋃ r ∈ (f.roots.toFinset : Set Kb), {n : ℕ | a n = r}) ∈ U := by
    filter_upwards [hy] with n hn
    rw [h2] at hn
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hf, Polynomial.IsRoot.def, exists_prop, exists_eq_right']
    exact hn
  obtain ⟨r, -, hr⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).1 h3
  refine ⟨r, ?_⟩
  rw [Ultraproduct.algebraMap_eq, Ultraproduct.mk_eq_mk_iff]
  filter_upwards [hr] with n hn
  rw [hn]; rfl

/-- The coefficients of an intertwiner are diagonal (the manuscript's Łoś step: each coefficient
satisfies a nonzero equation of degree `q^{r}` over the earlier ones). -/
theorem coeff_mem_range_of_intertwine (hw : 0 < w) {ψ ψ' : DrinfeldData Fq Kb}
    {P : LL p U (Kb := Kb)} (hP : P.IsPoly) (hint : P * Phi p w U ψ = Phi p w U ψ' * P) (k : ℤ) :
    P.coeff k ∈ (algebraMap Kb (Kst (Kb := Kb) U)).range := by
  classical
  set Dg := (algebraMap Kb (Kst (Kb := Kb) U)).range with hDg
  by_cases hP0 : P = 0
  · rw [hP0]; exact Dg.zero_mem
  have hr := r_eq_of_intertwine p w U hw hP hint hP0
  obtain ⟨d, hd, -⟩ := exists_top hP hP0
  have hΦ := polyB_Phi p w U hw ψ
  have hΦ' : PolyB (Phi p w U ψ') (w * ψ.r) := by rw [hr]; exact polyB_Phi p w U hw ψ'
  set n := w * ψ.r with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' ψ.r_pos.ne')
  have hsD : ∀ (i : ℕ) (y : Kst (Kb := Kb) U), y ∈ Dg → (sK ^ (i : ℤ)) y ∈ Dg := by
    rintro i _ ⟨c, rfl⟩; exact ⟨c ^ (p ^ i), (sK_pow_iota p U i c).symm⟩
  have key : ∀ k : ℕ, (∀ k' : ℕ, k < k' → P.coeff k' ∈ Dg) → P.coeff k ∈ Dg := by
    intro k hk
    have heq : (P * Phi p w U ψ).coeff ((k + n : ℕ) : ℤ) =
        (Phi p w U ψ' * P).coeff ((k + n : ℕ) : ℤ) := by rw [hint]
    rw [coeff_mul_box hd hΦ _ (L := ((d + k + n : ℕ) : ℤ)) (by push_cast; omega),
      coeff_mul_box hΦ' hd _ (L := (n : ℤ)) le_rfl] at heq
    have hkm : (k : ℤ) ∈ Icc (0 : ℤ) ((d + k + n : ℕ) : ℤ) :=
      Finset.mem_Icc.2 ⟨by positivity, by push_cast; omega⟩
    have hnm : (n : ℤ) ∈ Icc (0 : ℤ) (n : ℤ) := Finset.mem_Icc.2 ⟨by positivity, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hkm, ← Finset.add_sum_erase _ _ hnm] at heq
    have e1 : ((k + n : ℕ) : ℤ) - k = (n : ℤ) := by push_cast; ring
    have e2 : ((k + n : ℕ) : ℤ) - n = (k : ℤ) := by push_cast; ring
    rw [e1, e2] at heq
    have hX1 : ∑ i ∈ (Icc (0 : ℤ) ((d + k + n : ℕ) : ℤ)).erase (k : ℤ),
        P.coeff i * (sK ^ i) ((Phi p w U ψ).coeff (((k + n : ℕ) : ℤ) - i)) ∈ Dg := by
      refine Dg.sum_mem fun i hi => ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hi
      rcases lt_or_gt_of_ne hi.1 with h | h
      · rw [hΦ _ (Or.inr (by push_cast; omega)), map_zero, mul_zero]; exact Dg.zero_mem
      · have hi0 : i = ((i.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hi.2.1).symm
        rw [hi0]
        exact Dg.mul_mem (hk _ (by omega)) (hsD _ _ (Phi_coeff_mem p w U hw ψ _))
    have hX2 : ∑ i ∈ (Icc (0 : ℤ) (n : ℤ)).erase (n : ℤ),
        (Phi p w U ψ').coeff i * (sK ^ i) (P.coeff (((k + n : ℕ) : ℤ) - i)) ∈ Dg := by
      refine Dg.sum_mem fun i hi => ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hi
      have hi0 : i = ((i.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hi.2.1).symm
      have hj : ((k + n : ℕ) : ℤ) - i = (((k + n - i.toNat : ℕ)) : ℤ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; omega
      rw [hj, hi0]
      exact Dg.mul_mem (Phi_coeff_mem p w U hw ψ' _) (hsD _ _ (hk _ (by omega)))
    obtain ⟨x1, hx1⟩ := hX1
    obtain ⟨x2, hx2⟩ := hX2
    rw [← hx1, ← hx2] at heq
    have han := Phi_coeff_mul p w U hw ψ ψ.r
    have hbn := Phi_coeff_mul p w U hw ψ' ψ'.r
    rw [← hr] at hbn
    rw [← hn] at han hbn
    rw [han, hbn, sK_pow_iota, frobK_pow_nat] at heq
    set y := P.coeff (k : ℤ)
    set bn := ψ'.phiCoeffsG ψ.r
    set an := ψ.phiCoeffsG ψ.r
    have hbn0 : bn ≠ 0 := by show ψ'.phiCoeffsG ψ.r ≠ 0; rw [hr]; exact phiCoeffsG_top ψ'
    set f : Polynomial Kb := Polynomial.C bn * Polynomial.X ^ (p ^ n) -
      Polynomial.C (an ^ (p ^ k)) * Polynomial.X + Polynomial.C (x2 - x1) with hf
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp
    have hf0 : f ≠ 0 := by
      intro h
      have := congrArg (fun g : Polynomial Kb => g.coeff (p ^ n)) h
      simp only [hf, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero, if_pos] at this
      rw [if_neg hpn.ne', if_neg (by omega), sub_zero, add_zero] at this
      exact hbn0 this
    refine mem_range_of_aeval_eq_zero U hf0 ?_
    simp only [hf, map_add, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow]
    rw [map_pow] at heq
    linear_combination heq.symm
  have main : ∀ m : ℕ, ∀ k : ℕ, d + 1 ≤ k + m → P.coeff k ∈ Dg := by
    intro m
    induction m with
    | zero => intro k hk; rw [hd k (Or.inr (by omega))]; exact Dg.zero_mem
    | succ m ih =>
      intro k hk
      by_cases h : d + 1 ≤ k + m
      · exact ih k h
      · exact key k fun k' hk' => ih k' (by omega)
  by_cases hk0 : k < 0
  · rw [hP k hk0]; exact Dg.zero_mem
  · rw [← Int.toNat_of_nonneg (not_lt.1 hk0)]
    exact main (d + 1) k.toNat (by omega)

theorem sum_grid {M : Type*} [AddCommMonoid M] (hw : 0 < w) (g : ℤ → M) (n : ℕ)
    (hg : ∀ k, ¬ (w : ℤ) ∣ k → g k = 0) :
    ∑ k ∈ Icc (0 : ℤ) ((w * n : ℕ) : ℤ), g k = ∑ i ∈ range (n + 1), g ((w * i : ℕ) : ℤ) := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => ((w * i : ℕ) : ℤ)) (range (n + 1) : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hw (by exact_mod_cast h)
  rw [← Finset.sum_image hinj]
  symm
  apply Finset.sum_subset
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    exact ⟨by positivity, by exact_mod_cast Nat.mul_le_mul_left w (by omega)⟩
  · intro k hk hk'
    apply hg
    rintro ⟨m, rfl⟩
    apply hk'
    rw [Finset.mem_Icc] at hk
    have hw' : (0 : ℤ) < w := by exact_mod_cast hw
    have hm0 : 0 ≤ m := by
      by_contra h; push Not at h; nlinarith [hk.1]
    have hmn : m ≤ n := by
      by_contra h; push Not at h; push_cast at hk; nlinarith [hk.2]
    refine Finset.mem_image.2 ⟨m.toNat, Finset.mem_range.2 (by omega), ?_⟩
    push_cast; rw [Int.toNat_of_nonneg hm0]

/-- Product coefficients on the grid `wℤ`, when the left factor lives on the grid. -/
theorem coeff_mul_grid (hw : 0 < w) {f g : LL p U (Kb := Kb)} {Bf Bg : ℕ} (hf : PolyB f Bf)
    (hg : PolyB g Bg) (hfw : ∀ k, ¬ (w : ℤ) ∣ k → f.coeff k = 0) (n : ℕ) :
    (f * g).coeff ((w * n : ℕ) : ℤ) = ∑ i ∈ range (n + 1),
      f.coeff ((w * i : ℕ) : ℤ) * (sK ^ ((w * i : ℕ) : ℤ)) (g.coeff ((w * (n - i) : ℕ) : ℤ)) := by
  rw [coeff_mul_box hf hg _ (L := max (Bf : ℤ) ((w * n : ℕ) : ℤ)) (le_max_left _ _)]
  rw [← Finset.sum_subset (s₁ := Icc (0 : ℤ) ((w * n : ℕ) : ℤ))]
  · rw [sum_grid w hw _ n (fun k hk => by rw [hfw k hk, zero_mul])]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 3
    rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left w (by omega))]
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; exact ⟨hk.1, le_max_of_le_right hk.2⟩
  · intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    rw [hg _ (Or.inl (by omega)), map_zero, mul_zero]

/-- **Intertwiners descend.** An intertwiner `P Φ_ψ = Φ_{ψ'} P` in `𝒦{τ_0}` is the image of a
morphism `ψ → ψ'` of Drinfeld modules over `k̄`. -/
theorem descend (hw : 0 < w) (hq : Fintype.card Fq = p ^ w) {ψ ψ' : DrinfeldData Fq Kb}
    (hs : ψ.s = 1) (hs' : ψ'.s = 1) {P : LL p U (Kb := Kb)} (hP : P.IsPoly)
    (hint : P * Phi p w U ψ = Phi p w U ψ' * P) :
    ∃ P' : ℕ → Kb, IsMorphG ψ ψ' P' ∧ Emb p w U P' = P := by
  classical
  have hD := coeff_mem_range_of_intertwine p w U hw hP hint
  choose c hc using fun i : ℕ => hD ((w * i : ℕ) : ℤ)
  obtain ⟨d, hd⟩ := exists_polyB hP
  have hcs : ∀ i, d < i → c i = 0 := fun i hi => iota_injective U (by
    rw [hc i, map_zero]
    exact hd _ (Or.inr (by push_cast; nlinarith)))
  have hEmb : Emb p w U c = P := by
    ext n
    rw [coeff_Emb p w U hw c d hcs]
    split_ifs with h
    · obtain ⟨h0, m, rfl⟩ := h
      have hw' : (0 : ℤ) < w := by exact_mod_cast hw
      have hm0 : 0 ≤ m := by by_contra h; push Not at h; nlinarith
      rw [hc, Int.mul_ediv_cancel_left _ hw'.ne']
      push_cast; rw [Int.toNat_of_nonneg hm0]
    · by_cases h0 : n < 0
      · exact (hP n h0).symm
      · by_contra hne
        exact h ⟨not_lt.1 h0, dvd_of_intertwine p w U hw hq hP hint n (Ne.symm hne)⟩
  refine ⟨c, ⟨hs, hs', ⟨d, hcs⟩, ?_⟩, hEmb⟩
  have hPw : ∀ k, ¬ (w : ℤ) ∣ k → P.coeff k = 0 := fun k hk => by
    by_contra h; exact hk (dvd_of_intertwine p w U hw hq hP hint k h)
  have hqi : ∀ i : ℕ, p ^ (w * i) = Fintype.card Fq ^ i := fun i => by rw [pow_mul, hq]
  funext n
  apply iota_injective U
  have hL : ι (addCompG (Fintype.card Fq) c ψ.phiCoeffsG n) =
      (P * Phi p w U ψ).coeff ((w * n : ℕ) : ℤ) := by
    rw [coeff_mul_grid p w U hw hd (polyB_Phi p w U hw ψ) hPw, addCompG, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hc, Phi_coeff_mul p w U hw, frobK_pow_nat, ← map_pow, ← map_mul, hqi]
  have hR : ι (addCompG (Fintype.card Fq) ψ'.phiCoeffsG c n) =
      (Phi p w U ψ' * P).coeff ((w * n : ℕ) : ℤ) := by
    rw [coeff_mul_grid p w U hw (polyB_Phi p w U hw ψ') hd (Phi_coeff_not_dvd p w U hw ψ'),
      addCompG, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hc, Phi_coeff_mul p w U hw, frobK_pow_nat, ← map_pow, ← map_mul, hqi]
  rw [hL, hR, hint]

/-! ## The module of rows killing `[x]` (proof of `lem:row`) -/

section Core

variable {g : ℕ} (S0 : Subfield (Kst (Kb := Kb) U))

/-- `R ∈ ℛ`: a row in `F_0[τ_0]^g` with `R 𝐓^m [x] = 0` in `𝒦/F_0` for all `m ≥ 0`. -/
def InR (Φs : Fin g → LL p U (Kb := Kb)) (x : Fin g → Kst (Kb := Kb) U)
    (R : Fin g → LL p U (Kb := Kb)) : Prop :=
  (∀ j, (R j).IsPoly) ∧ (∀ j k, (R j).coeff k ∈ S0) ∧
    ∀ m : ℕ, ∑ j, act (R j) ((act (Φs j))^[m] (x j)) ∈ S0

/-- `F_0` is stable under `τ_0^{±1}`. -/
def FrobStable : Prop := ∀ (k : ℤ) (y : Kst (Kb := Kb) U), y ∈ S0 → (sK ^ k) y ∈ S0

variable {S0} (hsS0 : FrobStable p U S0)
include hsS0

theorem coeff_mem_mul {f h : LL p U (Kb := Kb)} (hf : f.IsPoly) (hh : h.IsPoly)
    (hfS : ∀ k, f.coeff k ∈ S0) (hhS : ∀ k, h.coeff k ∈ S0) (k : ℤ) : (f * h).coeff k ∈ S0 := by
  obtain ⟨B, hB⟩ := exists_polyB hf
  obtain ⟨B', hB'⟩ := exists_polyB hh
  rw [coeff_mul_box hB hB' k le_rfl]
  exact S0.sum_mem fun i _ => S0.mul_mem (hfS i) (hsS0 i _ (hhS _))

theorem act_mem {f : LL p U (Kb := Kb)} (hf : f.IsPoly) (hfS : ∀ k, f.coeff k ∈ S0)
    {y : Kst (Kb := Kb) U} (hy : y ∈ S0) : act f y ∈ S0 := by
  obtain ⟨B, hB⟩ := exists_polyB hf
  rw [act_eq_sum hB y le_rfl]
  exact S0.sum_mem fun i _ => S0.mul_mem (hfS i) (hsS0 i _ hy)

variable {Φs : Fin g → LL p U (Kb := Kb)} (hΦp : ∀ j, (Φs j).IsPoly)
  (hΦS : ∀ j k, (Φs j).coeff k ∈ S0) {x : Fin g → Kst (Kb := Kb) U}

theorem InR.sub {R R' : Fin g → LL p U (Kb := Kb)} (hR : InR p U S0 Φs x R)
    (hR' : InR p U S0 Φs x R') : InR p U S0 Φs x (fun j => R j - R' j) := by
  refine ⟨fun j => isPoly_sub (hR.1 j) (hR'.1 j), fun j k => ?_, fun m => ?_⟩
  · rw [coeff_sub, Pi.sub_apply]; exact S0.sub_mem (hR.2.1 j k) (hR'.2.1 j k)
  · simp only [act_sub (hR.1 _) (hR'.1 _), Finset.sum_sub_distrib]
    exact S0.sub_mem (hR.2.2 m) (hR'.2.2 m)

theorem InR.mul_left {R : Fin g → LL p U (Kb := Kb)} (hR : InR p U S0 Φs x R)
    {C' : LL p U (Kb := Kb)} (hC : C'.IsPoly) (hCS : ∀ k, C'.coeff k ∈ S0) :
    InR p U S0 Φs x (fun j => C' * R j) := by
  refine ⟨fun j => isPoly_mul hC (hR.1 j), fun j k => coeff_mem_mul p U hsS0 hC (hR.1 j) hCS
    (hR.2.1 j) k, fun m => ?_⟩
  simp only [act_mul hC (hR.1 _)]
  rw [← act_sum_right hC]
  exact act_mem p U hsS0 hC hCS (hR.2.2 m)

include hΦp hΦS in
theorem InR.mul_right {R : Fin g → LL p U (Kb := Kb)} (hR : InR p U S0 Φs x R) :
    InR p U S0 Φs x (fun j => R j * Φs j) := by
  refine ⟨fun j => isPoly_mul (hR.1 j) (hΦp j), fun j k => coeff_mem_mul p U hsS0 (hR.1 j)
    (hΦp j) (hR.2.1 j) (hΦS j) k, fun m => ?_⟩
  simp only [act_mul (hR.1 _) (hΦp _)]
  have := hR.2.2 (m + 1)
  simpa only [Function.iterate_succ_apply'] using this

include hΦp hΦS in
theorem coeff_mem_pow (j : Fin g) (m : ℕ) (k : ℤ) : ((Φs j) ^ m).coeff k ∈ S0 := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero, coeff_one]; simp only
    split_ifs; exacts [S0.one_mem, S0.zero_mem]
  | succ m ih =>
    rw [pow_succ]
    exact coeff_mem_mul p U hsS0 (isPoly_pow (hΦp j) m) (hΦp j) ih (hΦS j) k

include hΦp hΦS in
/-- **The core of `lem:row`.** From a nonzero row `Q ∈ ℛ`: an index `h`, distinct `i < j` and a
row `P = D' R` with `P_h = Φ_h^j - Φ_h^i` (that is `b(Φ_h)`, `b = X^j - X^i`),
`P_l Φ_l = Φ_h P_l`, and `P [x] = 0` in `𝒦/F_0`. -/
theorem row_core (hsinv : ∀ (k : ℕ) (y : Kst (Kb := Kb) U), (sK ^ (k : ℤ)) y ∈ S0 → y ∈ S0)
    (t : Kst (Kb := Kb) U) (ht : ∀ a b : ℕ, (sK ^ (a : ℤ)) t = (sK ^ (b : ℤ)) t → a = b)
    (hΦ0 : ∀ j, (Φs j).coeff 0 = t)
    {Q : Fin g → LL p U (Kb := Kb)} (hQ : InR p U S0 Φs x Q) (hQ0 : Q ≠ 0) :
    ∃ (h : Fin g) (P : Fin g → LL p U (Kb := Kb)) (i j : ℕ), i < j ∧ (∀ l, (P l).IsPoly) ∧
      P h = Φs h ^ j - Φs h ^ i ∧ (∀ l, P l * Φs l = Φs h * P l) ∧
      ∑ l, act (P l) (x l) ∈ S0 := by
  classical
  set supp : (Fin g → LL p U (Kb := Kb)) → Finset (Fin g) :=
    fun R => univ.filter (fun l => R l ≠ 0) with hsuppdef
  have hex1 : ∃ n, ∃ R, InR p U S0 Φs x R ∧ R ≠ 0 ∧ (supp R).card = n := ⟨_, Q, hQ, hQ0, rfl⟩
  obtain ⟨R0, hR0, hR00, hR0c⟩ := Nat.find_spec hex1
  have min1 : ∀ R, InR p U S0 Φs x R → R ≠ 0 → Nat.find hex1 ≤ (supp R).card :=
    fun R hR hR0' => Nat.find_min' hex1 ⟨R, hR, hR0', rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, R0 h ≠ 0 := by
    by_contra hc; push Not at hc; exact hR00 (funext hc)
  have hsub : ∀ R, InR p U S0 Φs x R → R ≠ 0 → (∀ l, R0 l = 0 → R l = 0) → supp R = supp R0 := by
    intro R hR hR0' hRs
    have h1 : supp R ⊆ supp R0 := by
      intro l hl
      simp only [hsuppdef, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact fun h0 => hl (hRs l h0)
    exact Finset.eq_of_subset_of_card_le h1 (by rw [hR0c]; exact min1 R hR hR0')
  have hex2 : ∃ B, ∃ R, InR p U S0 Φs x R ∧ (∀ l, R0 l = 0 → R l = 0) ∧ R h ≠ 0 ∧
      PolyB (R h) B := by
    obtain ⟨B, hB⟩ := exists_polyB (hR0.1 h)
    exact ⟨B, R0, hR0, fun _ h0 => h0, hh, hB⟩
  obtain ⟨R, hR, hRs, hRh, hRB⟩ := Nat.find_spec hex2
  have min2 : ∀ R'', InR p U S0 Φs x R'' → (∀ l, R0 l = 0 → R'' l = 0) → R'' h ≠ 0 →
      ∀ B, PolyB (R'' h) B → Nat.find hex2 ≤ B :=
    fun R'' a b c B hB => Nat.find_min' hex2 ⟨R'', a, b, c, hB⟩
  set dt := Nat.find hex2 with hdt
  have hRtop : (R h).coeff dt ≠ 0 := by
    obtain ⟨d', hd', hd'0⟩ := exists_top (hR.1 h) hRh
    have h1 : d' ≤ dt := by by_contra hc; exact hd'0 (hRB _ (Or.inr (by omega)))
    have h2 : dt ≤ d' := min2 R hR hRs hRh d' hd'
    rwa [show dt = d' by omega]
  -- right division of `R_h Φ_h` by `R_h`
  have hsS0' : ∀ (k : ℕ) (a : Kst (Kb := Kb) U), a ∈ S0 → (sK ^ (k : ℤ)) a ∈ S0 :=
    fun k a ha => hsS0 k a ha
  obtain ⟨N, hN⟩ := exists_polyB (isPoly_mul (hR.1 h) (hΦp h))
  obtain ⟨C', J, hC'p, hC'S, hJ, hJS, hdiv⟩ := exists_div S0 hsS0' hRB hRtop (hR.2.1 h) (N + 1)
    (R h * Φs h) hN.sB (coeff_mem_mul p U hsS0 (hR.1 h) (hΦp h) (hR.2.1 h) (hΦS h))
  set R1 : Fin g → LL p U (Kb := Kb) := fun l => R l * Φs l - C' * R l with hR1def
  have hR1 : InR p U S0 Φs x R1 :=
    (hR.mul_right p U hsS0 hΦp hΦS).sub p U hsS0 (hR.mul_left p U hsS0 hC'p hC'S)
  have hR1h : R1 h = J := by simp only [hR1def]; rw [hdiv]; abel
  have hR1s : ∀ l, R0 l = 0 → R1 l = 0 := fun l h0 => by
    simp only [hR1def]; rw [hRs l h0, zero_mul, mul_zero, sub_zero]
  have hJ0 : J = 0 := by
    by_contra hJne
    have hd0 : 0 < dt := by
      rcases Nat.eq_zero_or_pos dt with h0 | h0
      · exfalso; apply hJne; ext k; exact hJ k (by omega)
      · exact h0
    have := min2 R1 hR1 hR1s (by rw [hR1h]; exact hJne) (dt - 1)
      (by rw [hR1h]; exact fun k hk => hJ k (by omega))
    omega
  have hR1z : R1 = 0 := by
    by_contra hne
    have hs1 := hsub R1 hR1 hne hR1s
    have h1 : h ∉ supp R1 := by
      simp [hsuppdef, hR1h, hJ0]
    have h2 : h ∈ supp R0 := by simp [hsuppdef, hh]
    rw [hs1] at h1; exact h1 h2
  have hcomm : ∀ l, R l * Φs l = C' * R l := fun l => sub_eq_zero.1 (congrFun hR1z l)
  -- lowest terms
  have hC'0 : ∀ l, R l ≠ 0 → ∀ v : ℕ, (R l).coeff v ≠ 0 → (∀ k : ℤ, k < v → (R l).coeff k = 0) →
      C'.coeff 0 = (sK ^ (v : ℤ)) t := by
    intro l _ v hv hvlow
    obtain ⟨B, hB⟩ := exists_polyB (hR.1 l)
    obtain ⟨BC, hBC⟩ := exists_polyB hC'p
    obtain ⟨BΦ, hBΦ⟩ := exists_polyB (hΦp l)
    have e1 := coeff_mul_bot hB hBΦ hvlow (u := 0) (fun k hk => hΦp l k (by exact_mod_cast hk))
    have e2 := coeff_mul_bot hBC hB (v := 0) (u := v) (fun k hk => hC'p k (by exact_mod_cast hk))
      hvlow
    rw [hcomm l] at e1
    simp only [Nat.add_zero, Nat.zero_add, Nat.cast_zero] at e1 e2
    rw [e1, hΦ0, sK_zero_apply, mul_comm] at e2
    exact (mul_right_cancel₀ hv e2).symm
  obtain ⟨v, hv, hvlow⟩ := exists_bot (hR.1 h) hRh
  have hvdt : v ≤ dt := by by_contra hc; exact hv (hRB _ (Or.inr (by omega)))
  have hv0 : v = 0 := by
    by_contra hvne
    have hlow : ∀ l, ∀ k : ℤ, k < v → (R l).coeff k = 0 := by
      intro l k hk
      by_cases hl : R l = 0
      · rw [hl]; rfl
      obtain ⟨v', hv', hv'low⟩ := exists_bot (hR.1 l) hl
      have := ht v' v (by rw [← hC'0 l hl v' hv' hv'low, ← hC'0 h hRh v hv hvlow])
      subst this; exact hv'low k hk
    set R' : Fin g → LL p U (Kb := Kb) := fun l => single (-(v : ℤ)) 1 * R l with hR'def
    have hR'c : ∀ l m, (R' l).coeff m = (sK ^ (-(v : ℤ))) ((R l).coeff (m + v)) := fun l m => by
      simp only [hR'def]; rw [coeff_single_mul, one_mul, sub_neg_eq_add]
    have hR'p : ∀ l, (R' l).IsPoly := fun l m hm => by
      rw [hR'c, hlow l _ (by omega), map_zero]
    have hR'S : ∀ l k, (R' l).coeff k ∈ S0 := fun l k => by
      rw [hR'c]; exact hsS0 _ _ (hR.2.1 l _)
    have hone : (single (s := sK) 0 1) = 1 := by ext k; rw [coeff_single, coeff_one]
    have hback : ∀ l, single (v : ℤ) 1 * R' l = R l := fun l => by
      simp only [hR'def]
      rw [← mul_assoc, single_mul_single, add_neg_cancel, map_one, mul_one, hone, one_mul]
    have hR' : InR p U S0 Φs x R' := by
      refine ⟨hR'p, hR'S, fun m => hsinv v _ ?_⟩
      rw [map_sum]
      have := hR.2.2 m
      convert this using 2 with l
      rw [← hback l, act_mul (polyB_single (s := sK) v 1).isPoly (hR'p l), act_single, one_mul]
    have hR'h : R' h ≠ 0 := fun h0 => hRh (by rw [← hback h, h0, mul_zero])
    have hR's : ∀ l, R0 l = 0 → R' l = 0 := fun l h0 => by
      simp only [hR'def]; rw [hRs l h0, mul_zero]
    have hR'B : PolyB (R' h) (dt - v) := fun m hm => by
      rcases hm with hm | hm
      · exact hR'p h m hm
      · rw [hR'c, hRB _ (Or.inr (by push_cast [Nat.cast_sub hvdt] at hm; omega)), map_zero]
    have := min2 R' hR' hR's hR'h (dt - v) hR'B
    omega
  subst hv0
  -- the kernel of `R_h`
  obtain ⟨V, hVc, hV⟩ := exists_roots_finset p hRB hRtop (by simpa using hv)
  have hiter : ∀ (m : ℕ) (y : Kst (Kb := Kb) U), act (R h) y = 0 →
      act (R h) ((act (Φs h))^[m] y) = 0 := by
    intro m
    induction m with
    | zero => intro y hy; exact hy
    | succ m ih =>
      intro y hy
      rw [Function.iterate_succ_apply', ← act_mul (hR.1 h) (hΦp h), hcomm h,
        act_mul hC'p (hR.1 h), ih y hy, act_zero_right]
  let F : ℕ → (V → V) := fun m y => ⟨(act (Φs h))^[m] y, (hV _).2 (hiter m y ((hV y).1 y.2))⟩
  obtain ⟨a, b, hab, hFab⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hab' : ∀ y ∈ V, (act (Φs h))^[a] y = (act (Φs h))^[b] y := fun y hy =>
    congrArg Subtype.val (congrFun hFab ⟨y, hy⟩)
  obtain ⟨i, j, hlt, hij⟩ : ∃ i j, i < j ∧
      ∀ y ∈ V, (act (Φs h))^[j] y = (act (Φs h))^[i] y := by
    rcases lt_or_gt_of_ne hab with h1 | h1
    · exact ⟨a, b, h1, fun y hy => (hab' y hy).symm⟩
    · exact ⟨b, a, h1, hab'⟩
  set A := Φs h ^ j - Φs h ^ i with hA
  have hAp : A.IsPoly := isPoly_sub (isPoly_pow (hΦp h) j) (isPoly_pow (hΦp h) i)
  have hAS : ∀ k, A.coeff k ∈ S0 := fun k => by
    rw [hA, coeff_sub, Pi.sub_apply]
    exact S0.sub_mem (coeff_mem_pow p U hsS0 hΦp hΦS h j k) (coeff_mem_pow p U hsS0 hΦp hΦS h i k)
  obtain ⟨NA, hNA⟩ := exists_polyB hAp
  obtain ⟨D', J', hD'p, hD'S, hJ', -, hdiv2⟩ :=
    exists_div S0 hsS0' hRB hRtop (hR.2.1 h) (NA + 1) A hNA.sB hAS
  have hJ'0 : J' = 0 := by
    refine eq_zero_of_act_vanish_roots p hJ' V hVc fun y hy => ?_
    have e : J' = A - D' * R h := by rw [hdiv2]; abel
    rw [e, act_sub hAp (isPoly_mul hD'p (hR.1 h)), act_mul hD'p (hR.1 h), (hV y).1 hy,
      act_zero_right, hA, act_sub (isPoly_pow (hΦp h) j) (isPoly_pow (hΦp h) i),
      act_pow (hΦp h), act_pow (hΦp h), hij y hy]
    ring
  have hDR : D' * R h = A := by rw [hdiv2, hJ'0, add_zero]
  have hAcomm : A * Φs h = Φs h * A :=
    (Commute.sub_left (Commute.pow_left (Commute.refl _) j)
      (Commute.pow_left (Commute.refl _) i)).eq
  have hDC : D' * C' = Φs h * D' := by
    have h1 : (D' * C' - Φs h * D') * R h = 0 := by
      rw [sub_mul, mul_assoc, ← hcomm h, ← mul_assoc, hDR, mul_assoc, hDR, hAcomm, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_mul_eq_zero (isPoly_sub (isPoly_mul hD'p hC'p)
      (isPoly_mul (hΦp h) hD'p)) (hR.1 h) h1 hRh)
  refine ⟨h, fun l => D' * R l, i, j, hlt, fun l => isPoly_mul hD'p (hR.1 l), hDR, fun l => ?_, ?_⟩
  · rw [mul_assoc, hcomm l, ← mul_assoc, hDC, mul_assoc]
  · simp only [act_mul hD'p (hR.1 _)]
    rw [← act_sum_right hD'p]
    exact act_mem p U hsS0 hD'p hD'S (by simpa using hR.2.2 0)

end Core

end

/-! ## `lem:row` -/

theorem eq_zero_of_tendsto_eventually_const {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : Tendsto f atTop (nhds 0)) (hc : ∀ᶠ N in atTop, f N = c) : c = 0 :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm)) h

/-- **`lem:row`** for `w = [x]` (`Sec9Draft.row`, same type). -/
theorem row_proof {Fq : Type*} [Field Fq] [Fintype Fq] {Kb : Type*} [Field Kb]
    [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (G : ProdModule Fq Kb)
    (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (x : Fin G.n → Kst (Kb := Kb) U) (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Q : Fin G.n → LL p U (Kb := Kb)) (hQp : ∀ j, (Q j).IsPoly)
    (hQ0 : ∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) (hQ : Q ≠ 0)
    (hQT : ∀ m : ℕ, IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun j => Q j * embedL p w (Kst (Kb := Kb) U) (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X) ^ m)
      x) :
    ∃ (h : Fin G.n) (P : Fin G.n → ℕ → Kb) (b : Polynomial Fq),
      (∀ j, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls h)) (P j)) ∧ b ≠ 0 ∧
      P h = phiAG (G.cd.ψ (G.cd.cls h)) b ∧
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => embedL p w (Kst (Kb := Kb) U) (addSkew p w (P j))) x ∧
      ∀ j, G.cd.cls j ≠ G.cd.cls h → P j = 0 := by
  classical
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := Fintype.one_lt_card (α := Fq); rw [hq, pow_zero] at this; omega
    · exact hw
  obtain ⟨⟨_, S0, -, hS0, hdiag, -⟩, -, -, hfrob⟩ :=
    Sec9Proofs.ultra_fields_of_isAlgebraic (Fq := Fq) (Kb := Kb) p w U M hq hU
  have memS0 : ∀ y, y ∈ S0 ↔ hgt (Fq := Fq) U M y = 0 := fun y => by
    rw [← SetLike.mem_coe, hS0]; rfl
  have hsS0 : FrobStable p U S0 := by
    intro k y hy
    rw [memS0] at hy ⊢
    unfold hgt at hy ⊢
    rw [hfrob, hy, mul_zero]
  have hsinv : ∀ (k : ℕ) (y : Kst (Kb := Kb) U),
      ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _) ^ (k : ℤ)) y ∈ S0 → y ∈ S0 := by
    intro k y hy
    rw [memS0] at hy ⊢
    unfold hgt at hy ⊢
    rw [hfrob] at hy
    rcases mul_eq_zero.1 hy with h | h
    · exfalso
      rw [zpow_natCast] at h
      exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero) h
    · exact h
  have hiota : ∀ c : Kb, algebraMap Kb (Kst (Kb := Kb) U) c ∈ S0 := fun c => hdiag c
  set ψs : Fin G.n → DrinfeldData Fq Kb := fun j => G.cd.ψ (G.cd.cls j) with hψs
  set Φs : Fin G.n → LL p U (Kb := Kb) := fun j => Phi p w U (ψs j) with hΦs
  have hΦp : ∀ j, (Φs j).IsPoly := fun j => isPoly_Phi p w U hw _
  have hΦS : ∀ j k, (Φs j).coeff k ∈ S0 := fun j k => by
    obtain ⟨c, hc⟩ := Phi_coeff_mem p w U hw (ψs j) k
    simp only [hΦs]; rw [← hc]; exact hiota c
  have ht : ∀ a b : ℕ, ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _) ^ (a : ℤ))
      (algebraMap Kb (Kst (Kb := Kb) U) (theta Fq Kb)) =
      ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _) ^ (b : ℤ))
      (algebraMap Kb (Kst (Kb := Kb) U) (theta Fq Kb)) → a = b := by
    intro a b hab
    rw [sK_pow_iota, sK_pow_iota] at hab
    have hab' := iota_injective U hab
    have key : ∀ a b : ℕ, a ≤ b → theta Fq Kb ^ (p ^ a) = theta Fq Kb ^ (p ^ b) → a = b := by
      intro a b hle h
      have h1 : theta Fq Kb ^ (p ^ b) = (theta Fq Kb ^ (p ^ (b - a))) ^ (p ^ a) := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [h1] at h
      have h2 := pow_injective_of_charP p a h
      have := theta_pow_eq_self p h2.symm
      omega
    rcases le_total a b with h | h
    · exact key a b h hab'
    · exact (key b a h hab'.symm).symm
  have hΦ0 : ∀ j, (Φs j).coeff 0 = algebraMap Kb (Kst (Kb := Kb) U) (theta Fq Kb) :=
    fun j => Phi_coeff_zero p w U hw _
  -- `Q ∈ ℛ`
  have hQin : InR p U S0 Φs x Q := by
    refine ⟨hQp, fun j k => (memS0 _).2 (hQ0 j k), fun m => ?_⟩
    have hb : ∀ j, ∃ B, PolyB (Q j * Φs j ^ m) B := fun j =>
      exists_polyB (isPoly_mul (hQp j) (isPoly_pow (hΦp j) m))
    choose B hB using hb
    rw [memS0]
    refine eq_zero_of_tendsto_eventually_const (hQT m) (Filter.eventually_atTop.2
      ⟨univ.sup B, fun N hN => ?_⟩)
    unfold hgt
    congr 1
    unfold truncApplyRow
    refine Finset.sum_congr rfl fun j _ => ?_
    show truncApply (Q j * Φs j ^ m) N (x j) = _
    rw [truncApply_eq_act p U (hB j) N ((Finset.le_sup (mem_univ j)).trans hN),
      act_mul (hQp j) (isPoly_pow (hΦp j) m), act_pow (hΦp j)]
  obtain ⟨h, P, i, j, hlt, hPp, hPh, hPint, hPx⟩ :=
    row_core p U hsS0 hΦp hΦS hsinv _ ht hΦ0 hQin hQ
  choose P' hP'm hP'e using fun l => descend p w U hw hq (G.cd.ψ_s _) (G.cd.ψ_s _) (hPp l)
    (hPint l)
  set b : Polynomial Fq := Polynomial.X ^ j - Polynomial.X ^ i with hbdef
  have hb0 : b ≠ 0 := by
    intro h0
    rw [hbdef, sub_eq_zero] at h0
    have := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at this
    omega
  have hsupp : ∀ m, b.natDegree * (ψs h).r < m → phiAG (ψs h) b m = 0 :=
    fun m hm => WeakZilberPink.Invariant.phiAG_eq_zero_of_lt (ψs h) b hm
  have hactΦ : ∀ y, act (Φs h) y = evalAdd (Fintype.card Fq) (ψs h).phiCoeffsG y := fun y => by
    simp only [hΦs, Phi]
    rw [act_Emb p w U hw _ _ (phiX_supp (ψs h)), phiAG_X_eq, hq]
  have hsubE : ∀ (f g : AddMonoid.End (Kst (Kb := Kb) U)) (y : Kst (Kb := Kb) U),
      (f - g) y = f y - g y := fun _ _ _ => rfl
  have hEb : Emb p w U (phiAG (ψs h) b) = P h := by
    apply sub_eq_zero.1
    refine eq_zero_of_act_eq_zero p (isPoly_sub (polyB_Emb p w U hw _ _ hsupp).isPoly (hPp h))
      fun y => ?_
    rw [act_sub (polyB_Emb p w U hw _ _ hsupp).isPoly (hPp h), act_Emb p w U hw _ _ hsupp, hPh,
      act_sub (isPoly_pow (hΦp h) j) (isPoly_pow (hΦp h) i), act_pow (hΦp h), act_pow (hΦp h),
      ← hq, ← ZilberPink.Infra.phiEnd_apply, hbdef, map_sub, hsubE,
      ZilberPink.Infra.phiEnd_apply, ZilberPink.Infra.phiEnd_apply, ZL6.evalAdd_phiAG_X_pow,
      ZL6.evalAdd_phiAG_X_pow]
    have : act (Φs h) = fun z => evalAdd (Fintype.card Fq) (ψs h).phiCoeffsG z := funext hactΦ
    rw [this, sub_self]
  have hPh' : P' h = phiAG (ψs h) b := by
    obtain ⟨Nh, hNh⟩ := (hP'm h).2.2.1
    funext i'
    apply iota_injective U
    rw [← coeff_Emb_mul p w U hw _ _ hNh, ← coeff_Emb_mul p w U hw _ _ hsupp, hP'e, hEb]
  refine ⟨h, P', b, hP'm, hb0, hPh', ?_, fun l hl => G.cd.sep _ _ hl _ (hP'm l)⟩
  choose Nl hNl using fun l => (hP'm l).2.2.1
  have hzero : hgt (Fq := Fq) U M (∑ l, act (P l) (x l)) = 0 := (memS0 _).1 hPx
  unfold IsZeroInCompletion
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨w * univ.sup Nl, fun N hN => ?_⟩)
  unfold truncApplyRow
  rw [← hzero]
  unfold hgt
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hP'e l]
  exact (truncApply_eq_act p U (polyB_Emb p w U hw _ _ (hNl l)) N
    ((Nat.mul_le_mul_left w (Finset.le_sup (mem_univ l))).trans hN) (x l)).symm

end ZilberPinkLowDim.Sec9Row
