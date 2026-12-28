module

public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.HSExist
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.FieldTheory.KummerPolynomial
public import DrinfeldZilberPinkLowDim.Unified.CarlitzAxSchanuel.Field.Leaves
public import DrinfeldZilberPinkLowDim.Unified.FunctionFieldChebotarev.HasseWeil.PrimitiveSeparable
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The separating element and the Taylor Hasse-Schmidt structure (`sec:ML`, before `lem:hasse`)

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`: "Fix a separating transcendental `t_0 ∈ K`" and the Hasse
derivatives `D^{(ν)} = d^{(ν)}/dt_0^{(ν)}` on `K^sep`.

* `hasseStr_of_pBasis` (proved): a one-element `p`-basis `t` of a field `L` gives a rank-one
  Hasse-Schmidt structure on `L` over `ℤ` with `D(t) = t + U` (`WeakZilberPink.hsOfPBasis`,
  variables renamed `Fin 1 ≃ Unit`).
* `exists_isSeparating` (proved, from
  `FunctionFieldChebotarev.exists_separating_transcendental`): a field `K` finite over `𝔽_q(T)`
  has a separating transcendental element.
* `isPBasis_single` (proved): `L = L^p(t)` and `t ∉ L^p` make `t` a `p`-basis (minimal polynomial
  `X^p - t^p`, `CarlitzAxSchanuel.Field.span_monomials_of_field_generators`).
* `isPBasis_ksep` (proved): a separating `t_0` is a `p`-basis of `K^sep`: `ksep_adjoin_eq_top`
  (`K^sep = (K^sep)^p(t_0)`) and `not_mem_ksep_pow` (`t_0 ∉ (K^sep)^p`), both via
  `separableClosure_inf_perfectClosure` and, for the second, `RatFunc.intDegree`.
* `exists_separating_taylor_proof`: the statement `Sec9Algind.exists_separating_taylor`, from the
  three.

Author: `opus-zpl-s9h` (2026-12-26); sorried leaves proved by `opus-zpl-s9o` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Taylor

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim.Sec9Draft MvPowerSeries
open scoped IntermediateField

noncomputable section

/-- **The Taylor structure of a one-element `p`-basis.** -/
theorem hasseStr_of_pBasis {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] (t : L)
    (ht : WeakZilberPink.IsPBasis p (fun _ : Fin 1 => t)) :
    ∃ D : HasseStr ℤ L, D.IsTaylor t := by
  have hC : ∀ c : ℤ, ∃ c' : ℤ, algebraMap ℤ L c = algebraMap ℤ L c' ^ p := fun c =>
    ⟨c, by rw [eq_intCast, ← frobenius_def, map_intCast]⟩
  set D₁ := hsOfPBasis p ht ℤ hC
  set R : MvPowerSeries (Fin 1) L →+* MvPowerSeries Unit L :=
    (MvPowerSeries.rename (R := L) (fun _ : Fin 1 => ())).toRingHom
  have h1 : ∀ f : L, constantCoeff (R.comp D₁.toRingHom f) = f := by
    intro f
    change constantCoeff (MvPowerSeries.rename _ (D₁ f)) = f
    rw [constantCoeff_rename, HSStructure.constantCoeff_apply]
  have h2 : ∀ c : ℤ, R.comp D₁.toRingHom (algebraMap ℤ L c) = C (algebraMap ℤ L c) := by
    intro c
    change MvPowerSeries.rename _ (D₁ (algebraMap ℤ L c)) = _
    rw [HSStructure.map_algebraMap, rename_C]
  let D : HasseStr ℤ L := ⟨R.comp D₁.toRingHom, h1, h2⟩
  refine ⟨D, ?_⟩
  change MvPowerSeries.rename _ (D₁ t) = _
  have := hsOfPBasis_t ht ℤ hC 0
  rw [this, map_add, rename_C, rename_X]

/-- **A one-element `p`-basis.** If `L = L^p(t)` and `t ∉ L^p`, then `t` is a `p`-basis of `L`. -/
theorem isPBasis_single {L : Type*} [Field L] (p : ℕ) [hp : Fact p.Prime] [CharP L p] (t : L)
    (hgen : IntermediateField.adjoin (frobenius L p).fieldRange {t} = ⊤)
    (hnot : t ∉ (frobenius L p).fieldRange) :
    WeakZilberPink.IsPBasis p (fun _ : Fin 1 => t) := by
  classical
  set R := (frobenius L p).fieldRange
  have : CharP R p :=
    (RingHom.charP_iff (Subfield.subtype R) (Subfield.subtype_injective R) p).mpr inferInstance
  refine ⟨?_, ?_⟩
  · -- independence: the minimal polynomial of `t` over `L^p` is `X^p - t^p`
    set a : R := ⟨t ^ p, t, by rw [frobenius_def]⟩
    have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a) := by
      refine (irreducible_X_pow_sub_C_iff_of_prime hp.out).2 fun b hb => hnot ?_
      have hb' : ((b : L)) ^ p = t ^ p := by
        have := congrArg (fun z : R => (z : L)) hb
        simpa [a] using this
      obtain ⟨y, hy⟩ := b.2
      have hinj := (frobenius_inj L p)
      have : (b : L) = t := hinj (by rw [frobenius_def, frobenius_def, hb'])
      rw [← this]; exact b.2
    have hmin : Polynomial.X ^ p - Polynomial.C a = minpoly R t :=
      minpoly.eq_of_irreducible_of_monic hirr (by simp only [a, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _) (Polynomial.monic_X_pow_sub_C _
        hp.out.ne_zero)
    have hdeg : (minpoly R t).natDegree = p := by
      rw [← hmin, Polynomial.natDegree_X_pow_sub_C]
    have h1 := linearIndependent_pow (K := R) t
    have h2 : LinearIndependent R (fun i : Fin p => t ^ (i : ℕ)) := by
      have := (linearIndependent_equiv (finCongr hdeg).symm (f := fun i : Fin (minpoly R t).natDegree =>
        t ^ (i : ℕ))).2 h1
      convert this using 1
      funext i
      simp
    have h3 := (linearIndependent_equiv (Equiv.funUnique (Fin 1) (Fin p))
      (f := fun i : Fin p => t ^ (i : ℕ))).2 h2
    convert h3 using 1
    funext e
    simp [Equiv.funUnique]
  · have := CarlitzAxSchanuel.Field.span_monomials_of_field_generators (F := R) (K := L) p
      (fun _ : Fin 1 => t) (fun _ => ⟨⟨t ^ p, t, by rw [frobenius_def]⟩, rfl⟩)
      (by rw [Set.range_const]; exact hgen)
    exact this

/-- Separability transported forward along a compatible pair of ring maps. -/
theorem isSeparable_map_of_comp {A B C D : Type*} [Field A] [Field B] [Field C] [Field D]
    [Algebra A C] [Algebra B D] (ι : A →+* B) (g : C →+* D)
    (hcomp : ∀ a, algebraMap B D (ι a) = g (algebraMap A C a)) {x : C} (hx : IsSeparable A x) :
    IsSeparable B (g x) := by
  have hQ : Polynomial.aeval (g x) ((minpoly A x).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap B D).comp ι = g.comp (algebraMap A C) := RingHom.ext hcomp
    rw [this, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact (Polynomial.Separable.map (f := ι) hx).of_dvd (minpoly.dvd B (g x) hQ)

/-- Separability pulled back along a compatible pair of ring maps. -/
theorem isSeparable_of_comp {A B C D : Type*} [Field A] [Field B] [Field C] [Field D]
    [Algebra A C] [Algebra B D] (ι : A →+* B) (g : D →+* C)
    (hcomp : ∀ a, g (algebraMap B D (ι a)) = algebraMap A C a) {x : D} (hx : IsSeparable A (g x)) :
    IsSeparable B x := by
  have hQ : Polynomial.aeval x ((minpoly A (g x)).map ι) = 0 := by
    apply g.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    have : g.comp ((algebraMap B D).comp ι) = algebraMap A C := RingHom.ext hcomp
    rw [this, ← Polynomial.aeval_def, minpoly.aeval]
  exact (Polynomial.Separable.map (f := ι) hx).of_dvd (minpoly.dvd B x hQ)

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (Fq Kb) in
/-- The ring map `𝔽_q → k̄`. -/
abbrev fqMap : Fq →+* Kb := (algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))

theorem closure_range_fqMap :
    Subfield.closure (Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) = (fqMap Fq Kb).fieldRange := by
  change Subfield.closure (Set.range (fqMap Fq Kb)) = _
  rw [← RingHom.coe_fieldRange]
  exact Subfield.closure_eq _

/-- A separating element's field `𝔽_q(t_0)` lies in `K`. -/
theorem closure_le_of_isSeparating (K : IntermediateField (RatFunc Fq) Kb) (t₀ : Kb)
    (ht₀ : IsSeparating Fq K t₀) :
    Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀}) ≤ K.toSubfield := by
  rw [Subfield.closure_le]
  rintro y (⟨c, rfl⟩ | rfl)
  · exact K.algebraMap_mem _
  · exact ht₀.1

/-- Every element of `K^sep` is separable over `𝔽_q(t_0)`. -/
theorem isSeparable_ksep (K : IntermediateField (RatFunc Fq) Kb) (t₀ : Kb)
    (ht₀ : IsSeparating Fq K t₀) (z : Ksep K) :
    IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) (z : Kb) := by
  set T := Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})
  have hTK := closure_le_of_isSeparating K t₀ ht₀
  letI : Algebra T K := (T.subtype.codRestrict K (fun y => hTK y.2)).toAlgebra
  haveI : IsScalarTower T K Kb := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsSeparable T K := ⟨fun y => by
    have h := ht₀.2.2 y y.2
    unfold IsSeparable at h ⊢
    rwa [← minpoly.algebraMap_eq K.val.injective y]⟩
  have hz : IsSeparable K (z : Kb) := mem_separableClosure_iff.1 z.2
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable T hz

/-- **A separating transcendental element** of a field finite over `𝔽_q(T)`. -/
theorem exists_isSeparating (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K) : ∃ t₀ : Kb, IsSeparating Fq K t₀ := by
  classical
  letI : Algebra Fq K := ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hF : TauCeti.IsFunctionField Fq K := (TauCeti.isFunctionField_iff_functionField).2 hKf
  obtain ⟨x, hx, hsep⟩ := FunctionFieldChebotarev.exists_separating_transcendental hF
  refine ⟨(x : Kb), x.2, ?_, ?_⟩
  · rw [closure_range_fqMap]
    have h : (algebraMap (fqMap Fq Kb).fieldRange Kb).comp
        ((fqMap Fq Kb).rangeRestrictFieldEquiv : Fq →+* (fqMap Fq Kb).fieldRange) =
        (K.val : K →+* Kb).comp (algebraMap Fq K) := RingHom.ext fun _ => rfl
    exact (transcendental_ringHom_iff_of_comp_eq (fqMap Fq Kb).rangeRestrictFieldEquiv
      (K.val : K →+* Kb) K.val.injective h).2 hx
  · intro y hy
    set T := Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {(x : Kb)})
    have hle : Fq⟮x⟯ ≤ (T.comap (K.val : K →+* Kb)).toIntermediateField
        (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)) :=
      IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Or.inr rfl))
    let ι : Fq⟮x⟯ →+* T := ((K.val : K →+* Kb).comp (Fq⟮x⟯.val : Fq⟮x⟯ →+* K)).codRestrict T
      (fun a => hle a.2)
    have hcomp : ∀ a : Fq⟮x⟯, algebraMap T Kb (ι a) = (K.val : K →+* Kb) (algebraMap Fq⟮x⟯ K a) :=
      fun _ => rfl
    have hyK : IsSeparable Fq⟮x⟯ (⟨y, hy⟩ : K) := Algebra.IsSeparable.isSeparable Fq⟮x⟯ _
    have h := isSeparable_map_of_comp (A := Fq⟮x⟯) (B := T) (C := K) (D := Kb) ι
      (K.val : K →+* Kb) hcomp hyK
    exact h

/-- **`K^sep = (K^sep)^p(t_0)`** for a separating `t_0`: every `x ∈ K^sep` is separable over
`𝔽_q(t_0) ⊆ (K^sep)^p(t_0)` and purely inseparable over `(K^sep)^p(t_0)` (`x^p ∈ (K^sep)^p`). -/
theorem ksep_adjoin_eq_top (p : ℕ) [Fact p.Prime] [CharP Kb p]
    (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K) (t₀ : Kb)
    (ht₀ : IsSeparating Fq K t₀) [CharP (Ksep K) p] :
    IntermediateField.adjoin (frobenius (Ksep K) p).fieldRange
      {algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩} = ⊤ := by
  classical
  set L := Ksep K
  set R := (frobenius L p).fieldRange
  set t := algebraMap K L ⟨t₀, ht₀.1⟩
  set F0 := IntermediateField.adjoin R {t}
  set T := Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})
  haveI : CharP Fq p := (RingHom.charP_iff (fqMap Fq Kb) (fqMap Fq Kb).injective p).mpr
    inferInstance
  let j : F0 →+* Kb := (L.val : L →+* Kb).comp (algebraMap F0 L)
  have hTj : T ≤ j.fieldRange := by
    rw [Subfield.closure_le]
    rintro y (⟨c, rfl⟩ | rfl)
    · obtain ⟨c', hc'⟩ := surjective_frobenius Fq p c
      set w : L := algebraMap K L ⟨fqMap Fq Kb c', K.algebraMap_mem _⟩
      refine ⟨⟨w ^ p, F0.algebraMap_mem ⟨w ^ p, w, by rw [frobenius_def]⟩⟩, ?_⟩
      change (fqMap Fq Kb c' : Kb) ^ p = fqMap Fq Kb c
      rw [← map_pow, ← frobenius_def, hc']
    · exact ⟨⟨t, IntermediateField.mem_adjoin_simple_self R t⟩, rfl⟩
  let ι : T →+* F0 := j.rangeRestrictFieldEquiv.symm.toRingHom.comp (Subfield.inclusion hTj)
  have hι : ∀ y, j (ι y) = y := fun y =>
    j.rangeRestrictFieldEquiv_apply_symm_apply (Subfield.inclusion hTj y)
  haveI : CharP F0 p := (RingHom.charP_iff (algebraMap F0 L) (algebraMap F0 L).injective p).mpr
    inferInstance
  haveI : ExpChar F0 p := ExpChar.prime (Fact.out)
  rw [eq_top_iff]
  intro x _
  have h1 : IsSeparable F0 x :=
    isSeparable_of_comp (C := Kb) ι (L.val : L →+* Kb) hι (isSeparable_ksep K t₀ ht₀ x)
  have h2 : x ∈ perfectClosure F0 L :=
    (mem_perfectClosure_iff_pow_mem p).2 ⟨1, ⟨⟨x ^ p, F0.algebraMap_mem ⟨x ^ p, x,
      by rw [frobenius_def]⟩⟩, by rw [pow_one]; rfl⟩⟩
  have hx : x ∈ separableClosure F0 L ⊓ perfectClosure F0 L :=
    ⟨mem_separableClosure_iff.2 h1, h2⟩
  rw [separableClosure_inf_perfectClosure] at hx
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact y.2

/-- `intDegree (r ^ n) = n * intDegree r`. -/
theorem intDegree_pow' {k : Type*} [Field k] {r : RatFunc k} (hr : r ≠ 0) (n : ℕ) :
    (r ^ n).intDegree = n * r.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hr) hr, ih]
    push_cast; ring

/-- **`t_0 ∉ (K^sep)^p`** for a separating `t_0`: a `p`-th root of `t_0` in `K^sep` would be
separable and purely inseparable over `𝔽_q(t_0)`, hence in `𝔽_q(t_0)`, where the transcendental
`t_0` is not a `p`-th power. -/
theorem not_mem_ksep_pow (p : ℕ) [Fact p.Prime] [CharP Kb p]
    (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K) (t₀ : Kb)
    (ht₀ : IsSeparating Fq K t₀) [CharP (Ksep K) p] :
    algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩ ∉ (frobenius (Ksep K) p).fieldRange := by
  classical
  rintro ⟨s, hs⟩
  set T := Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})
  have hs' : (s : Kb) ^ p = t₀ := by
    have := congrArg (fun z : Ksep K => (z : Kb)) hs
    simpa [frobenius_def] using this
  haveI : CharP T p := (RingHom.charP_iff T.subtype T.subtype_injective p).mpr inferInstance
  haveI : ExpChar T p := ExpChar.prime (Fact.out)
  have hsT : (s : Kb) ∈ T := by
    have h1 : (s : Kb) ∈ separableClosure T Kb :=
      mem_separableClosure_iff.2 (isSeparable_ksep K t₀ ht₀ s)
    have h2 : (s : Kb) ∈ perfectClosure T Kb :=
      (mem_perfectClosure_iff_pow_mem p).2 ⟨1, ⟨⟨t₀, Subfield.subset_closure (Or.inr rfl)⟩,
        by rw [pow_one, hs']; rfl⟩⟩
    have hx : (s : Kb) ∈ separableClosure T Kb ⊓ perfectClosure T Kb := ⟨h1, h2⟩
    rw [separableClosure_inf_perfectClosure] at hx
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hx
    rw [← hy]; exact y.2
  -- `T = 𝔽_q(t_0) ≅ 𝔽_q(X)`
  letI : Algebra Fq Kb := (fqMap Fq Kb).toAlgebra
  have hT : T = (Fq⟮t₀⟯ : IntermediateField Fq Kb).toSubfield :=
    (IntermediateField.adjoin_toSubfield Fq {t₀}).symm
  have htr : Transcendental Fq t₀ := by
    have h0 := ht₀.2.1
    rw [closure_range_fqMap] at h0
    have h : (algebraMap (fqMap Fq Kb).fieldRange Kb).comp
        ((fqMap Fq Kb).rangeRestrictFieldEquiv : Fq →+* (fqMap Fq Kb).fieldRange) =
        (RingHom.id Kb).comp (algebraMap Fq Kb) := RingHom.ext fun _ => rfl
    exact (transcendental_ringHom_iff_of_comp_eq (fqMap Fq Kb).rangeRestrictFieldEquiv
      (RingHom.id Kb) Function.injective_id h).1 h0
  set e := RatFunc.algEquivOfTranscendental t₀ htr
  have hsF : (s : Kb) ∈ Fq⟮t₀⟯ := by rw [hT] at hsT; exact hsT
  set r := e.symm ⟨s, hsF⟩
  have hr : r ^ p = RatFunc.X := by
    apply e.injective
    rw [map_pow, AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [RatFunc.algEquivOfTranscendental_X]
    exact hs'
  have hr0 : r ≠ 0 := by
    rintro h0
    rw [h0, zero_pow (Fact.out : p.Prime).ne_zero] at hr
    exact RatFunc.X_ne_zero hr.symm
  have hdeg := intDegree_pow' hr0 p
  rw [hr, RatFunc.intDegree_X] at hdeg
  have hdvd : (p : ℤ) ∣ 1 := ⟨_, hdeg⟩
  exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 hdvd))

/-- **A separating element is a `p`-basis of `K^sep`.** -/
theorem isPBasis_ksep (p : ℕ) [Fact p.Prime] [CharP Kb p] (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K) (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀)
    [CharP (Ksep K) p] :
    WeakZilberPink.IsPBasis p (fun _ : Fin 1 => algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩) :=
  isPBasis_single p _ (ksep_adjoin_eq_top p K hKf t₀ ht₀) (not_mem_ksep_pow p K hKf t₀ ht₀)

theorem exists_separating_taylor_proof (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K) :
    ∃ (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K)),
      D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩) := by
  obtain ⟨t₀, ht₀⟩ := exists_isSeparating K hKf
  set p := ringChar Fq
  have : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have : CharP (RatFunc Fq) p :=
    (RingHom.charP_iff (algebraMap Fq (RatFunc Fq)) (algebraMap Fq (RatFunc Fq)).injective p).mp
      inferInstance
  have : CharP Kb p := (RingHom.charP_iff (algebraMap (RatFunc Fq) Kb)
    (algebraMap (RatFunc Fq) Kb).injective p).mp inferInstance
  have : CharP (Ksep K) p := (RingHom.charP_iff ((Ksep K).val : Ksep K →+* Kb)
    (Ksep K).val.injective p).mpr inferInstance
  obtain ⟨D, hD⟩ := hasseStr_of_pBasis p _ (isPBasis_ksep p K hKf t₀ ht₀)
  exact ⟨t₀, ht₀, D, hD⟩

end

end ZilberPinkLowDim.Sec9Taylor
