module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.SkewLaurent
public import DrinfeldZilberPinkLowDim.Infra.SkewInverse
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Spectrum.Maximal.Localization
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.OrzechProperty

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:frobnorm` (Section 9, Frobenius norms of Drinfeld modules over finite fields)

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1,
`lem:frobnorm` with the correction of AUDIT2 §3.2 (MANUSCRIPT_ISSUES M8). Frozen target:
`ZilberPinkLowDim.Sec9Draft.frobnorm` (`StatementSec9Draft.lean`), discharged by `frobnorm_proof`.

Proof (the manuscript's): `M = κ{τ}` is a finitely generated torsion-free `𝒪`-module through
left multiplication by `χ`, of rank `h n'` (`hrank` and the division algorithm). Left
multiplication `φ` by the central element `π = τ^h` is `𝒪`-linear, its cokernel `κ{τ}/τ^h κ{τ}`
has `#κ^h = #(𝒪/𝔭)^{fh}` elements and is killed by `𝔭^h`. Over `E`, `φ` is a root of the
irreducible `m`, so `det φ = ((-1)^D m(0))^k` with `kD = hn'`. The index-determinant principle
for Dedekind domains gives `(det φ) = 𝔭^{fh}`, so `(m(0))^k = 𝔭^{fh}` and, raising to the power
`D` and extracting `h`-th roots of ideals, `(m(0)^{n'}) = 𝔭^{fD}`.

Status: sorry-free. The index-determinant principle `span_det_eq_pow` and
`card_quot_smul_eq_pow_finrank` were proved by `opus-zpl-s9o`: `det φ_E ∈ 𝒪` because it lies in
every `𝒪_𝔮` (`exists_det_eq`, `det_loc`); away from `𝔭` the localized `φ` is surjective, so `d` is a
unit there (`surjective_loc`); at `𝔭` the cokernel does not change (`card_coker_loc`,
`bijective_smul_coker`) and the Smith normal form over the DVR `𝒪_𝔭`
(`card_coker_eq_card_quot_det`, `card_quot_maximalIdeal_pow_loc`) gives `(d)𝒪_𝔭 = 𝔪^ℓ`.
`card_quot_smul_eq_pow_finrank` carries the extra hypothesis that every `O/(a)`, `a ≠ 0`, is finite
(supplied by `hrank` in `frobnorm_proof`): a free sublattice `N ≤ M` of full rank with `a • M ≤ N`
(`exists_free_sublattice`), `#(M/bM) = #(N/bN)` (`card_quot_smul_eq_of_le`) and
`#(N/bN) = #(O/b)^{rank}` (`card_quot_smul_of_basis`).
General module-theoretic inputs (Section 1):
* `det_of_irreducible_root` (over a field: an endomorphism annihilated by a monic irreducible `m`
  of degree `D` has `dim = kD` and `det = ((-1)^D m(0))^k`);
* `span_det_eq_pow` (index-determinant principle over a Dedekind domain, for a cokernel supported
  at one maximal ideal);
* `card_quot_smul_eq_pow_finrank` (`#(M/bM) = #(𝒪/b)^{rank M}` for finitely generated
  torsion-free `M`).

Author: `opus-zpl-s9f` (2026-12-26).
-/

universe u

namespace ZilberPinkLowDim.Sec9FrobNorm

open SkewLaurent
open scoped Pointwise

noncomputable section

/-! ## 1. General inputs -/

section General

variable {O : Type u} [CommRing O] [IsDedekindDomain O]

/-- In a Dedekind domain, `I^h = J^h` with `h ≠ 0` forces `I = J`. -/
theorem ideal_eq_of_pow_eq {I J : Ideal O} {h : ℕ} (hh : h ≠ 0) (hIJ : I ^ h = J ^ h) : I = J := by
  have h1 : I ∣ J := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hh).1 (hIJ ▸ dvd_rfl)
  have h2 : J ∣ I := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hh).1 (hIJ ▸ dvd_rfl)
  exact associated_iff_eq.1 (associated_of_dvd_dvd h1 h2)

/-- Over a field: an endomorphism annihilated by a monic irreducible polynomial `m` of degree
`D` has `dim V = k D` and `det = ((-1)^D m(0))^k` (`V` is a vector space over `E[X]/(m)`). -/
theorem det_of_irreducible_root {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (φ : V →ₗ[E] V) (m : Polynomial E) (hm : m.Monic)
    (hirr : Irreducible m) (hφ : Polynomial.aeval φ m = 0) :
    ∃ k : ℕ, Module.finrank E V = k * m.natDegree ∧
      LinearMap.det φ = ((-1) ^ m.natDegree * m.coeff 0) ^ k := by
  classical
  haveI : Fact (Irreducible m) := ⟨hirr⟩
  have hm0 : m ≠ 0 := hm.ne_zero
  let ψ : AdjoinRoot m →ₐ[E] Module.End E V :=
    Ideal.Quotient.liftₐ (Ideal.span {m}) (Polynomial.aeval φ) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hφ, mul_zero])
  let _ : Module (AdjoinRoot m) V := Module.compHom V ψ.toRingHom
  have hsmul : ∀ (l : AdjoinRoot m) (v : V), l • v = ψ l v := fun _ _ => rfl
  haveI : IsScalarTower E (AdjoinRoot m) V := ⟨fun c l v => by
    rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  haveI : FiniteDimensional (AdjoinRoot m) V := Module.Finite.of_restrictScalars_finite E _ V
  set pb := AdjoinRoot.powerBasis hm0
  refine ⟨Module.finrank (AdjoinRoot m) V, ?_, ?_⟩
  · rw [← Module.finrank_mul_finrank E (AdjoinRoot m) V, pb.finrank, AdjoinRoot.powerBasis_dim,
      mul_comm]
  · have hφ' : φ = ((AdjoinRoot.root m) • (LinearMap.id : V →ₗ[AdjoinRoot m] V)).restrictScalars E := by
      ext v
      change φ v = (AdjoinRoot.root m) • v
      rw [hsmul]
      change φ v = (Polynomial.aeval φ Polynomial.X) v
      rw [Polynomial.aeval_X]
    rw [hφ', LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow]
    congr 1
    have hgen : pb.gen = AdjoinRoot.root m := AdjoinRoot.powerBasis_gen hm0
    rw [← hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hgen, AdjoinRoot.minpoly_root hm0,
      hm.leadingCoeff, inv_one, Polynomial.C_1, mul_one, AdjoinRoot.powerBasis_dim]

/-- **Index-determinant over a PID**: for an injective endomorphism `f` of a finite free module
over a principal ideal domain, `#(F/f F) = #(R/(det f))` (generalizes Mathlib's
`Submodule.natAbs_det_equiv` over `ℤ`). -/
theorem card_coker_eq_card_quot_det {R F : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Infinite R] [AddCommGroup F] [Module R F] [Module.Free R F]
    [Module.Finite R F] (f : F →ₗ[R] F) (hf : Function.Injective f) :
    Nat.card (F ⧸ LinearMap.range f) = Nat.card (R ⧸ Ideal.span {LinearMap.det f}) := by
  classical
  set N := LinearMap.range f
  let e : F ≃ₗ[R] N := LinearEquiv.ofInjective f hf
  let b := Module.Free.chooseBasis R F
  have h : Module.finrank R N = Module.finrank R F := e.finrank_eq.symm
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let ab := Submodule.smithNormalFormBotBasis b h
  have ab_eq := Submodule.smithNormalFormBotBasis_def b h
  let e' : F ≃ₗ[R] N := b'.equiv ab (Equiv.refl _)
  let g : F →ₗ[R] F := N.subtype ∘ₗ (e' : F →ₗ[R] N)
  have hfe : f = N.subtype ∘ₗ (e : F →ₗ[R] N) := by ext x; rfl
  have hassoc : Associated (LinearMap.det g) (LinearMap.det f) := by
    rw [hfe]; exact LinearMap.associated_det_comp_equiv _ _ _
  have hg : ∀ i, g (b' i) = a i • b' i := by
    intro i
    change ((b'.equiv ab (Equiv.refl _) (b' i) : N) : F) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact ab_eq i
  have hdet : LinearMap.det g = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, hg, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  have hspan : Ideal.span {LinearMap.det f} = ∏ i, Ideal.span {a i} := by
    rw [Ideal.prod_span_singleton, ← hdet]
    exact (Ideal.span_singleton_eq_span_singleton.2 hassoc).symm
  rw [Nat.card_congr (Submodule.quotientEquivPiSpan N b h).toEquiv, Nat.card_pi, hspan,
    ← Ideal.absNorm_eq_natCard, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Ideal.absNorm_eq_natCard]

/-- A torsion-free module over a Dedekind domain is flat. -/
theorem flat_of_isTorsionFree {M : Type*} [AddCommGroup M] [Module O M]
    [Module.IsTorsionFree O M] : Module.Flat O M := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero a.2)).1 ha

section Local

variable {M : Type*} [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.IsTorsionFree O M]
  (𝔮 : Ideal O) [𝔮.IsPrime]

theorem isLocalizedModule_loc :
    IsLocalizedModule 𝔮.primeCompl (TensorProduct.mk O (Localization.AtPrime 𝔮) M 1) :=
  (isLocalizedModule_iff_isBaseChange 𝔮.primeCompl (Localization.AtPrime 𝔮) _).2
    (TensorProduct.isBaseChange O M (Localization.AtPrime 𝔮))

theorem free_loc : Module.Free (Localization.AtPrime 𝔮) (TensorProduct O (Localization.AtPrime 𝔮) M) := by
  haveI : Module.Flat O M := flat_of_isTorsionFree
  exact Module.free_of_flat_of_isLocalRing (R := Localization.AtPrime 𝔮)
    (P := TensorProduct O (Localization.AtPrime 𝔮) M)

/-- The determinant over `E` is the image of the determinant over `𝒪_𝔮`. -/
theorem det_loc (φ : M →ₗ[O] M) :
    algebraMap (Localization.AtPrime 𝔮) (FractionRing O) (LinearMap.det (φ.baseChange (Localization.AtPrime 𝔮))) =
      LinearMap.det (φ.baseChange (FractionRing O)) := by
  haveI := free_loc (M := M) 𝔮
  rw [← LinearMap.det_baseChange]
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange O (Localization.AtPrime 𝔮) (FractionRing O)
    (FractionRing O) M
  rw [← LinearMap.det_conj _ e]
  congr 1
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [e, LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem range_baseChange_loc (φ : M →ₗ[O] M) :
    haveI := isLocalizedModule_loc (M := M) 𝔮
    LinearMap.range (φ.baseChange (Localization.AtPrime 𝔮)) =
      (LinearMap.range φ).localized' (Localization.AtPrime 𝔮) 𝔮.primeCompl
        (TensorProduct.mk O (Localization.AtPrime 𝔮) M 1) := by
  haveI := isLocalizedModule_loc (M := M) 𝔮
  rw [Submodule.localized'_eq_span]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul r m =>
      rw [LinearMap.baseChange_tmul]
      have : r ⊗ₜ[O] φ m = r • (TensorProduct.mk O (Localization.AtPrime 𝔮) M 1) (φ m) := by
        rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨φ m, ⟨m, rfl⟩, rfl⟩)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ m, by rw [LinearMap.baseChange_tmul]; rfl⟩

/-- The cokernel does not change under localization if `𝔮ᶜ` acts bijectively on it. -/
theorem card_coker_loc (φ : M →ₗ[O] M)
    (hinv : ∀ s ∈ 𝔮.primeCompl, Function.Bijective (fun c : M ⧸ LinearMap.range φ => s • c)) :
    Nat.card (TensorProduct O (Localization.AtPrime 𝔮) M ⧸ LinearMap.range (φ.baseChange (Localization.AtPrime 𝔮))) =
      Nat.card (M ⧸ LinearMap.range φ) := by
  haveI := isLocalizedModule_loc (M := M) 𝔮
  rw [range_baseChange_loc]
  set g := (LinearMap.range φ).toLocalizedQuotient' (Localization.AtPrime 𝔮) 𝔮.primeCompl
    (TensorProduct.mk O (Localization.AtPrime 𝔮) M 1)
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff 𝔮.primeCompl g).1 hc
    apply (hinv s s.2).1
    change (s : O) • c = (s : O) • 0
    rw [smul_zero]; exact hs
  · intro y
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective 𝔮.primeCompl g y
    obtain ⟨c', hc'⟩ := (hinv s s.2).2 c
    refine ⟨c', ?_⟩
    change g c' = IsLocalizedModule.mk' g c s
    rw [← hc']
    exact (IsLocalizedModule.mk'_cancel g c' s).symm

/-- If some `x ∉ 𝔮` maps `M` into the range of `φ`, then `φ` becomes surjective over `𝒪_𝔮`. -/
theorem surjective_loc (φ : M →ₗ[O] M) (x : O) (hx : x ∈ 𝔮.primeCompl)
    (hxφ : ∀ m : M, x • m ∈ LinearMap.range φ) :
    Function.Surjective (φ.baseChange (Localization.AtPrime 𝔮)) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro y -
  induction y using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add y z hy hz => exact add_mem hy hz
  | tmul r m =>
    obtain ⟨m', hm'⟩ := hxφ m
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime 𝔮) (⟨x, hx⟩ : 𝔮.primeCompl)
    refine ⟨(r * ↑u⁻¹) ⊗ₜ m', ?_⟩
    rw [LinearMap.baseChange_tmul, hm', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def]
    congr 1
    change algebraMap O (Localization.AtPrime 𝔮) x * (r * ↑u⁻¹) = r
    rw [← hu, mul_left_comm, Units.mul_inv, mul_one]

end Local

/-- `#(𝒪_𝔭/𝔪^n) = #(𝒪/𝔭)^n`. -/
theorem card_quot_maximalIdeal_pow_loc (𝔭 : Ideal O) [𝔭.IsMaximal] (h𝔭 : 𝔭 ≠ ⊥) (n : ℕ) :
    Nat.card (Localization.AtPrime 𝔭 ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ n) =
      Nat.card (O ⧸ 𝔭) ^ n := by
  rw [← Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdealPow 𝔭
    (Localization.AtPrime 𝔭) n).toEquiv, ← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply,
    cardQuot_pow_of_prime h𝔭]

/-- Every `s ∉ 𝔭` acts bijectively on `M ⧸ range φ` when `𝔭^e` kills it. -/
theorem bijective_smul_coker {M : Type*} [AddCommGroup M] [Module O M] (φ : M →ₗ[O] M)
    (𝔭 : Ideal O) [h𝔭 : 𝔭.IsMaximal] (e : ℕ)
    (hann : ∀ b ∈ 𝔭 ^ e, ∀ x : M, b • x ∈ LinearMap.range φ) (s : O) (hs : s ∈ 𝔭.primeCompl) :
    Function.Bijective (fun c : M ⧸ LinearMap.range φ => s • c) := by
  obtain ⟨y, i, hi, hyi⟩ := Ideal.IsMaximal.exists_inv h𝔭 hs
  have h1 : 𝔭 ⊔ Ideal.span {s} = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hyi, add_comm]
    exact Submodule.add_mem_sup hi (Ideal.mem_span_singleton'.2 ⟨y, rfl⟩)
  have h2 : IsCoprime (𝔭 ^ e) (Ideal.span {s}) := ((Ideal.isCoprime_iff_sup_eq).2 h1).pow_left
  have h3 : (1 : O) ∈ 𝔭 ^ e ⊔ Ideal.span {s} := by
    rw [Ideal.isCoprime_iff_sup_eq.1 h2]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h3
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have hkill : ∀ c : M ⧸ LinearMap.range φ, a • c = 0 := by
    intro c
    induction c using Submodule.Quotient.induction_on with
    | H x => rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hann a ha x
  have hid : ∀ c : M ⧸ LinearMap.range φ, z • s • c = c := fun c => by
    rw [smul_smul]
    conv_rhs => rw [← one_smul O c, ← hab, add_smul, hkill, zero_add]
  constructor
  · intro c c' h
    change s • c = s • c' at h
    rw [← hid c, ← hid c', h]
  · intro c
    exact ⟨z • c, by change s • z • c = c; rw [smul_comm]; exact hid c⟩

/-- The determinant over `E` lies in every `𝒪_𝔮`, hence in `𝒪`. -/
theorem exists_det_eq {M : Type*} [AddCommGroup M] [Module O M] [Module.Finite O M]
    [Module.IsTorsionFree O M] (φ : M →ₗ[O] M) :
    ∃ d : O, algebraMap O (FractionRing O) d = LinearMap.det (φ.baseChange (FractionRing O)) := by
  set E := FractionRing O
  have hmem : LinearMap.det (φ.baseChange E) ∈ (⊥ : Subalgebra O E) := by
    rw [← MaximalSpectrum.iInf_localization_eq_bot O E, Algebra.mem_iInf]
    intro v
    obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl
      (LinearMap.det (φ.baseChange (Localization.AtPrime v.asIdeal)))
    have hdet := det_loc (M := M) v.asIdeal φ
    rw [← hy] at hdet
    refine ⟨a, s, s.2, ?_⟩
    rw [← hdet]
    have hs0 : algebraMap O E s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (v.asIdeal.primeCompl_le_nonZeroDivisors s.2)
    rw [eq_mul_inv_iff_mul_eq₀ hs0, IsScalarTower.algebraMap_apply O (Localization.AtPrime v.asIdeal) E s,
      ← map_mul, IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
  obtain ⟨d, hd⟩ := Algebra.mem_bot.1 hmem
  exact ⟨d, hd⟩

/-- **Index-determinant principle** over a Dedekind domain, for a cokernel supported at one
maximal ideal: if `φ` is an injective endomorphism of a finitely generated torsion-free
`O`-module whose cokernel is killed by `𝔭^e` and has `#(O/𝔭)^ℓ` elements, then the determinant
of `φ` over `E = Frac O` lies in `O` and generates `𝔭^ℓ`. (Localize at each maximal ideal:
`M_𝔮` is free over the discrete valuation ring `O_𝔮`, and the length of the cokernel of `φ_𝔮` is
the valuation of `det φ`, by the Smith normal form.) -/
theorem span_det_eq_pow {M : Type*} [AddCommGroup M] [Module O M] [Module.Finite O M]
    [Module.IsTorsionFree O M] (φ : M →ₗ[O] M) (hφ : Function.Injective φ)
    (𝔭 : Ideal O) [𝔭.IsMaximal] [Finite (O ⧸ 𝔭)] (e ℓ : ℕ)
    (hann : ∀ b ∈ 𝔭 ^ e, ∀ x : M, b • x ∈ LinearMap.range φ)
    (hcard : Nat.card (M ⧸ LinearMap.range φ) = Nat.card (O ⧸ 𝔭) ^ ℓ) :
    ∃ d : O, algebraMap O (FractionRing O) d =
        LinearMap.det (φ.baseChange (FractionRing O)) ∧ Ideal.span {d} = 𝔭 ^ ℓ := by
  classical
  set E := FractionRing O
  obtain ⟨d, hd⟩ := exists_det_eq φ
  refine ⟨d, hd, ?_⟩
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  have hk1 : 1 < Nat.card (O ⧸ 𝔭) := by
    haveI : Nontrivial (O ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 h𝔭max.ne_top
    exact Finite.one_lt_card
  -- `φ` is a unit after base change whenever it is bijective
  have hunit_of_bij : Function.Bijective φ → IsUnit (LinearMap.det (φ.baseChange E)) := by
    intro hb
    have hu : IsUnit φ := (Module.End.isUnit_iff φ).2 hb
    exact LinearMap.isUnit_det _ (hu.map (Module.End.baseChangeHom O E M))
  by_cases hO : IsField O
  · letI := hO.toField
    have hsurj : Function.Surjective φ := LinearMap.injective_iff_surjective.1 hφ
    have hℓ : ℓ = 0 := by
      have h1 : Nat.card (M ⧸ LinearMap.range φ) = 1 := by
        rw [LinearMap.range_eq_top.2 hsurj]
        exact Nat.card_unique
      rw [h1] at hcard
      rcases (Nat.pow_eq_one.1 hcard.symm) with h | h
      · omega
      · exact h
    have hd0 : d ≠ 0 := by
      intro h0
      have := hunit_of_bij ⟨hφ, hsurj⟩
      rw [← hd, h0, map_zero] at this
      exact not_isUnit_zero this
    rw [hℓ, pow_zero, Ideal.one_eq_top, Ideal.span_singleton_eq_top]
    exact hd0.isUnit
  have h𝔭 : 𝔭 ≠ ⊥ := by
    rintro rfl
    exact hO (Ring.isField_iff_maximal_bot.2 h𝔭max)
  set R := Localization.AtPrime 𝔭
  haveI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O h𝔭 R
  haveI : Infinite R := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact IsDiscreteValuationRing.not_a_field R
      (IsLocalRing.isField_iff_maximalIdeal_eq.1 (Finite.isField_of_domain R))
  haveI := free_loc (M := M) 𝔭
  have hx : LinearMap.det (φ.baseChange R) = algebraMap O R d := by
    apply IsFractionRing.injective R E
    rw [det_loc 𝔭 φ, ← hd, ← IsScalarTower.algebraMap_apply]
  have hinjR : Function.Injective (φ.baseChange R) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := R) φ hφ
  have hcardR : Nat.card (R ⧸ Ideal.span {algebraMap O R d}) = Nat.card (O ⧸ 𝔭) ^ ℓ := by
    rw [← hx, ← card_coker_eq_card_quot_det _ hinjR,
      card_coker_loc 𝔭 φ (bijective_smul_coker φ 𝔭 e hann), hcard]
  have hd0 : algebraMap O R d ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.2 rfl, Nat.card_congr (RingEquiv.quotientBot R).toEquiv,
      Nat.card_eq_zero_of_infinite] at hcardR
    exact pow_ne_zero _ (by omega) hcardR.symm
  have hspanR : Ideal.span {algebraMap O R d} = IsLocalRing.maximalIdeal R ^ ℓ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (s := Ideal.span {algebraMap O R d}) (by rwa [Ne, Ideal.span_singleton_eq_bot]) hϖ
    have hn' : Ideal.span {algebraMap O R d} = IsLocalRing.maximalIdeal R ^ n := by
      rw [hn, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    rw [hn'] at hcardR ⊢
    rw [card_quot_maximalIdeal_pow_loc 𝔭 h𝔭] at hcardR
    rw [Nat.pow_right_injective hk1 hcardR]
  -- away from `𝔭`, `d` is a unit
  have hother : ∀ 𝔮 : Ideal O, 𝔮.IsMaximal → 𝔮 ≠ 𝔭 → d ∉ 𝔮 := by
    intro 𝔮 h𝔮 hne hd𝔮
    have hex : ∃ x ∈ 𝔭 ^ e, x ∉ 𝔮 := by
      by_contra hcon
      push_neg at hcon
      haveI := h𝔮.isPrime
      have hle : 𝔭 ≤ 𝔮 := Ideal.IsPrime.le_of_pow_le (n := e) hcon
      exact hne (h𝔭max.eq_of_le h𝔮.ne_top hle).symm
    obtain ⟨x, hxe, hx𝔮⟩ := hex
    haveI := h𝔮.isPrime
    haveI := free_loc (M := M) 𝔮
    have hsurj := surjective_loc 𝔮 φ x hx𝔮 (fun m => hann x hxe m)
    have hunit : IsUnit (LinearMap.det (φ.baseChange (Localization.AtPrime 𝔮))) :=
      LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
        (OrzechProperty.bijective_of_surjective_endomorphism _ hsurj))
    have hx' : LinearMap.det (φ.baseChange (Localization.AtPrime 𝔮)) =
        algebraMap O (Localization.AtPrime 𝔮) d := by
      apply IsFractionRing.injective (Localization.AtPrime 𝔮) E
      rw [det_loc 𝔮 φ, ← hd, ← IsScalarTower.algebraMap_apply]
    rw [hx'] at hunit
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔮) 𝔮 d).1 hunit) hd𝔮
  have hd0' : d ≠ 0 := fun h => hd0 (by rw [h, map_zero])
  have hprime : ∀ J : Ideal O, J.IsPrime → d ∈ J → J = 𝔭 := by
    intro J hJ hdJ
    have hJbot : J ≠ ⊥ := fun h => hd0' (by rw [h] at hdJ; exact (Submodule.mem_bot O).1 hdJ)
    by_contra hne
    exact hother J (hJ.isMaximal hJbot) hne hdJ
  obtain ⟨k, hk⟩ : ∃ k, Ideal.span {d} = 𝔭 ^ k := by
    have hrad : 𝔭 ≤ (Ideal.span {d}).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J hJ => ?_
      rw [hprime J hJ.2 (hJ.1 (Ideal.mem_span_singleton_self d))]
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian 𝔭)
    have hdvd : Ideal.span {d} ∣ 𝔭 ^ n := Ideal.dvd_iff_le.2 hn
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime h𝔭 h𝔭max.isPrime) n).1 hdvd
    exact ⟨i, associated_iff_eq.1 hi⟩
  rw [hk]
  have hmap : IsLocalRing.maximalIdeal R ^ k = IsLocalRing.maximalIdeal R ^ ℓ := by
    rw [← hspanR, ← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 R, ← Ideal.map_pow, ← hk,
      Ideal.map_span, Set.image_singleton]
  have hc : Nat.card (R ⧸ IsLocalRing.maximalIdeal R ^ k) =
      Nat.card (R ⧸ IsLocalRing.maximalIdeal R ^ ℓ) := by rw [hmap]
  rw [card_quot_maximalIdeal_pow_loc 𝔭 h𝔭, card_quot_maximalIdeal_pow_loc 𝔭 h𝔭] at hc
  rw [Nat.pow_right_injective hk1 hc]

/-- Membership in `(b) • P`. -/
theorem mem_span_singleton_smul_iff {M : Type*} [AddCommGroup M] [Module O M] (b : O) (x : M)
    (P : Submodule O M) : x ∈ (Ideal.span {b} • P : Submodule O M) ↔ ∃ y ∈ P, b • y = x := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

/-- `#(N/bN) = #(O/b)^n` for a free module `N` with a basis indexed by `ι`, `#ι = n`. -/
theorem card_quot_smul_of_basis {N : Type*} [AddCommGroup N] [Module O N] {ι : Type*} [Fintype ι]
    (v : Module.Basis ι O N) (b : O) :
    Nat.card (N ⧸ (Ideal.span {b} • ⊤ : Submodule O N)) =
      Nat.card (O ⧸ Ideal.span {b}) ^ Fintype.card ι := by
  classical
  set I : Ideal O := Ideal.span {b}
  set e := v.equivFun
  have hmap : (I • ⊤ : Submodule O N).map (e : N →ₗ[O] (ι → O)) =
      Submodule.pi Set.univ (fun _ : ι => (I : Submodule O O)) := by
    ext x
    rw [Submodule.mem_map, Submodule.mem_pi]
    change _ ↔ ∀ i ∈ Set.univ, x i ∈ I
    constructor
    · rintro ⟨y, hy, rfl⟩ i -
      obtain ⟨z, -, rfl⟩ := (mem_span_singleton_smul_iff b y ⊤).1 hy
      rw [LinearEquiv.coe_coe, map_smul, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b)
    · intro hx
      choose z hz using fun i => Ideal.mem_span_singleton'.1 (hx i (Set.mem_univ i))
      refine ⟨e.symm (b • z), (mem_span_singleton_smul_iff b _ ⊤).2
        ⟨e.symm z, Submodule.mem_top, (map_smul _ _ _).symm⟩, ?_⟩
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      funext i
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, hz]
  have e1 := Submodule.Quotient.equiv _ _ e hmap
  rw [Nat.card_congr e1.toEquiv, Nat.card_congr (Submodule.quotientPi _).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι)]

/-- The localization map `M → E ⊗ M` is injective for a torsion-free `M`. -/
theorem injective_tmul_one {M : Type*} [AddCommGroup M] [Module O M] [Module.IsTorsionFree O M] :
    Function.Injective (TensorProduct.mk O (FractionRing O) M 1) := by
  have hloc : IsLocalizedModule (nonZeroDivisors O) (TensorProduct.mk O (FractionRing O) M 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors O) (FractionRing O) _).2
      (TensorProduct.isBaseChange O M (FractionRing O))
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors O) _).1 hm
  exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero s.2)).1 hs

/-- **A full free sublattice**: a finitely generated torsion-free `M` contains a free submodule
`N` of rank `dim_E (E ⊗ M)` with `a • M ⊆ N` for some `a ≠ 0`. -/
theorem exists_free_sublattice {M : Type*} [AddCommGroup M] [Module O M] [Module.Finite O M]
    [Module.IsTorsionFree O M] :
    ∃ (N : Submodule O M)
      (_v : Module.Basis (Fin (Module.finrank (FractionRing O)
        (TensorProduct O (FractionRing O) M))) O N) (a : O), a ≠ 0 ∧ ∀ m : M, a • m ∈ N := by
  classical
  set E := FractionRing O
  set ME := TensorProduct O E M
  set f : M →ₗ[O] ME := TensorProduct.mk O E M 1
  have hf : Function.Injective f := injective_tmul_one
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := O) (M := M)
  have hspanE : Submodule.span E (f '' s) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul e m =>
      have hm : f m ∈ (Submodule.span E (f '' s)).restrictScalars O := by
        have h1 : m ∈ Submodule.span O (s : Set M) := hs ▸ Submodule.mem_top
        have h2 : f m ∈ Submodule.span O (f '' s) := by
          rw [Submodule.span_image]; exact Submodule.mem_map_of_mem h1
        exact Submodule.span_le_restrictScalars O E _ h2
      have : e ⊗ₜ[O] m = e • f m := by
        change e ⊗ₜ[O] m = e • ((1 : E) ⊗ₜ[O] m)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ e hm
  obtain ⟨t, hts, htspan, hli⟩ := exists_linearIndependent E (f '' s)
  have htfin : t.Finite := (s.finite_toSet.image f).subset hts
  haveI : Fintype t := htfin.fintype
  let B₀ : Module.Basis t E ME := Module.Basis.mk hli (by
    rw [Subtype.range_coe, htspan, hspanE])
  set r := Module.finrank E ME
  let eqv : t ≃ Fin r := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis B₀).symm
  let B : Module.Basis (Fin r) E ME := B₀.reindex eqv
  have hB : ∀ i, B i = (eqv.symm i : ME) := fun i => by
    simp [B, B₀]
  have hpre : ∀ i, ∃ m ∈ s, f m = (eqv.symm i : ME) := fun i => hts (eqv.symm i).2
  choose g hgs hg using hpre
  have hfg : ∀ i, f (g i) = B i := fun i => by rw [hg, hB]
  have hliO : LinearIndependent O g := by
    have h1 : LinearIndependent E (f ∘ g) := by
      have : f ∘ g = B := funext hfg
      rw [this]; exact B.linearIndependent
    exact LinearIndependent.of_comp f (h1.restrict_scalars' O)
  refine ⟨Submodule.span O (Set.range g), Module.Basis.span hliO, ?_⟩
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples (R := O) (M := nonZeroDivisors O)
    (s ×ˢ (Finset.univ : Finset (Fin r))) (fun x => B.repr (f x.1) x.2)
  refine ⟨a, nonZeroDivisors.ne_zero a.2, ?_⟩
  have hgen : ∀ m ∈ s, (a : O) • m ∈ Submodule.span O (Set.range g) := by
    intro m hm
    choose n hn using fun i : Fin r => ha (m, i) (Finset.mem_product.2 ⟨hm, Finset.mem_univ _⟩)
    have hfa : f ((a : O) • m) = f (∑ i, n i • g i) := by
      rw [map_smul, map_sum, ← B.sum_repr (f m), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hn' : algebraMap O E (n i) = (a : O) • B.repr (f m) i := hn i
      rw [map_smul, hfg, ← smul_assoc, ← hn', algebraMap_smul]
    rw [hf hfa]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  intro m
  have hm : m ∈ Submodule.span O (s : Set M) := hs ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

/-- **Index comparison.** If `N ≤ M` has finite index and `M` is torsion-free, then
`#(M/bM) = #(N/bN)` for `b ≠ 0`. -/
theorem card_quot_smul_eq_of_le {M : Type*} [AddCommGroup M] [Module O M]
    [Module.IsTorsionFree O M] (N : Submodule O M) (hN : Nat.card (M ⧸ N) ≠ 0) (b : O)
    (hb : b ≠ 0) :
    Nat.card (M ⧸ (Ideal.span {b} • ⊤ : Submodule O M)) =
      Nat.card (N ⧸ (Ideal.span {b} • ⊤ : Submodule O N)) := by
  classical
  let μ : M →+ M := { toFun := fun x => b • x, map_zero' := smul_zero b, map_add' := smul_add b }
  have hμ : Function.Injective μ := fun x y h => smul_right_injective M hb h
  set bM : AddSubgroup M := (Ideal.span {b} • ⊤ : Submodule O M).toAddSubgroup
  set bN : AddSubgroup M := (Ideal.span {b} • N : Submodule O M).toAddSubgroup
  have hbM : bM = (⊤ : AddSubgroup M).map μ := by
    ext x
    change x ∈ (Ideal.span {b} • ⊤ : Submodule O M) ↔ _
    rw [mem_span_singleton_smul_iff, AddSubgroup.mem_map]
    exact ⟨fun ⟨y, _, hy⟩ => ⟨y, trivial, hy⟩, fun ⟨y, _, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩
  have hbN : bN = N.toAddSubgroup.map μ := by
    ext x
    change x ∈ (Ideal.span {b} • N : Submodule O M) ↔ _
    rw [mem_span_singleton_smul_iff, AddSubgroup.mem_map]
    rfl
  have h1 : bN ≤ bM := by rw [hbM, hbN]; exact AddSubgroup.map_mono le_top
  have h2 : bN ≤ N.toAddSubgroup := fun x hx => by
    change x ∈ (Ideal.span {b} • N : Submodule O M) at hx
    obtain ⟨y, hy, rfl⟩ := (mem_span_singleton_smul_iff b x N).1 hx
    exact N.smul_mem b hy
  have e1 := AddSubgroup.relIndex_mul_index h1
  have e2 := AddSubgroup.relIndex_mul_index h2
  have e3 : bN.relIndex bM = N.toAddSubgroup.index := by
    rw [hbM, hbN, AddSubgroup.relIndex_map_map_of_injective _ _ hμ, AddSubgroup.relIndex_top_right]
  have hNi : N.toAddSubgroup.index = Nat.card (M ⧸ N) := rfl
  have hMi : bM.index = Nat.card (M ⧸ (Ideal.span {b} • ⊤ : Submodule O M)) := rfl
  have hrel : bN.relIndex N.toAddSubgroup =
      Nat.card (N ⧸ (Ideal.span {b} • ⊤ : Submodule O N)) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    apply Nat.card_congr
    apply QuotientAddGroup.quotientAddEquivOfEq ?_ |>.toEquiv
    ext ⟨x, hx⟩
    change x ∈ (Ideal.span {b} • N : Submodule O M) ↔ (⟨x, hx⟩ : N) ∈ (Ideal.span {b} • ⊤ : Submodule O N)
    rw [mem_span_singleton_smul_iff, mem_span_singleton_smul_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, Submodule.mem_top, rfl⟩
    · rintro ⟨y, -, hy⟩; exact ⟨y, y.2, congrArg Subtype.val hy⟩
  rw [← hMi, ← hrel]
  rw [e3, hNi] at e1
  rw [hNi] at e2
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN) ((mul_comm _ _).trans (e1.trans e2.symm))

/-- A finitely generated `M` with `a • M ⊆ N` and `O/(a)` finite has `M/N` finite. -/
theorem finite_quot_of_smul_le {M : Type*} [AddCommGroup M] [Module O M] [Module.Finite O M]
    (N : Submodule O M) (a : O) (haN : ∀ m : M, a • m ∈ N) [Finite (O ⧸ Ideal.span {a})] :
    Finite (M ⧸ N) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := O) (M := M)
  let F : (s → O ⧸ Ideal.span {a}) → M ⧸ N := fun c =>
    Submodule.Quotient.mk (∑ x : s, (c x).out • (x : M))
  refine Finite.of_surjective F ?_
  intro y
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N y
  have hm : m ∈ Submodule.span O (s : Set M) := hs ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_finset (s := s)).1 hm
  refine ⟨fun x => Ideal.Quotient.mk _ (c x), ?_⟩
  rw [← hc.2, ← Finset.sum_coe_sort s]
  apply (Submodule.Quotient.eq N).2
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [← sub_smul]
  have hx : (Ideal.Quotient.mk (Ideal.span {a}) (c x)).out - c x ∈ Ideal.span {a} :=
    Ideal.Quotient.eq.1 (Quotient.out_eq _)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hx
  rw [← hz, mul_smul]
  exact N.smul_mem z (haN _)

/-- `#(M/bM) = #(O/b)^{rank M}` for a finitely generated torsion-free module over a Dedekind
domain (`M ≅ O^{r-1} ⊕ I` and `I/bI ≅ O/b`). -/
theorem card_quot_smul_eq_pow_finrank {M : Type*} [AddCommGroup M] [Module O M]
    [Module.Finite O M] [Module.IsTorsionFree O M] (b : O) (hb : b ≠ 0)
    (hfin : ∀ a : O, a ≠ 0 → Finite (O ⧸ Ideal.span {a})) :
    Nat.card (M ⧸ (Ideal.span {b} • ⊤ : Submodule O M)) =
      Nat.card (O ⧸ Ideal.span {b}) ^
        Module.finrank (FractionRing O) (TensorProduct O (FractionRing O) M) := by
  obtain ⟨N, v, a, ha, haN⟩ := exists_free_sublattice (O := O) (M := M)
  haveI := hfin a ha
  haveI := finite_quot_of_smul_le N a haN
  have hN : Nat.card (M ⧸ N) ≠ 0 := Nat.card_pos.ne'
  rw [card_quot_smul_eq_of_le N hN b hb, card_quot_smul_of_basis v b, Fintype.card_fin]

end General

/-! ## 2. The module `κ{τ}` over `𝒪` -/

section Setting

variable (p : ℕ) [Fact p.Prime] (w : ℕ)
variable (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p]

/-- `κ((τ^{-1}))`, `τ` the `q`-Frobenius, `q = p^w`. -/
abbrev Lκ : Type u := SkewLaurent (qFrob (Kb := κ) p w)

variable {O : Type u} [CommRing O]

/-- `κ((τ^{-1}))` with `𝒪` acting by left multiplication through `χ`. -/
def ChiL (_χ : O →+* Lκ p w κ) : Type u := Lκ p w κ

variable {p w κ}

instance (χ : O →+* Lκ p w κ) : AddCommGroup (ChiL p w κ χ) :=
  inferInstanceAs (AddCommGroup (Lκ p w κ))

/-- The underlying series. -/
def toL {χ : O →+* Lκ p w κ} (f : ChiL p w κ χ) : Lκ p w κ := f

/-- A series as an element of `ChiL`. -/
def ofL (χ : O →+* Lκ p w κ) (f : Lκ p w κ) : ChiL p w κ χ := f

@[simp] theorem toL_ofL (χ : O →+* Lκ p w κ) (f : Lκ p w κ) : toL (ofL χ f) = f := rfl
@[simp] theorem toL_add {χ : O →+* Lκ p w κ} (f g : ChiL p w κ χ) : toL (f + g) = toL f + toL g :=
  rfl
@[simp] theorem toL_zero {χ : O →+* Lκ p w κ} : toL (0 : ChiL p w κ χ) = 0 := rfl
theorem toL_injective {χ : O →+* Lκ p w κ} : Function.Injective (toL (χ := χ)) := fun _ _ h => h

instance (χ : O →+* Lκ p w κ) : Module O (ChiL p w κ χ) where
  smul b f := ofL χ (χ b * toL f)
  one_smul f := toL_injective (show χ 1 * toL f = toL f by rw [map_one, one_mul])
  mul_smul a b f := toL_injective
    (show χ (a * b) * toL f = χ a * (χ b * toL f) by rw [map_mul, mul_assoc])
  smul_zero b := toL_injective (show χ b * 0 = 0 by rw [mul_zero])
  smul_add b f g := toL_injective
    (show χ b * (toL f + toL g) = χ b * toL f + χ b * toL g by rw [mul_add])
  add_smul a b f := toL_injective
    (show χ (a + b) * toL f = χ a * toL f + χ b * toL f by rw [map_add, add_mul])
  zero_smul f := toL_injective (show χ 0 * toL f = 0 by rw [map_zero, zero_mul])

@[simp] theorem toL_smul (χ : O →+* Lκ p w κ) (b : O) (f : ChiL p w κ χ) :
    toL (b • f) = χ b * toL f := rfl

/-- Polynomials in `τ` are closed under products. -/
theorem isPoly_mul {f g : Lκ p w κ} (hf : f.IsPoly) (hg : g.IsPoly) : (f * g).IsPoly := by
  intro k hk
  obtain ⟨Bf, hBf⟩ := f.bdd
  obtain ⟨Bg, hBg⟩ := g.bdd
  rw [coeff_mul_eq_sum f g hBf hBg k (a := k - Bg) (b := Bf) le_rfl le_rfl]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < 0
  · rw [hf j hj, zero_mul]
  · rw [hg (k - j) (by omega), map_zero, mul_zero]

/-- `κ{τ} ⊆ κ((τ^{-1}))` as an `𝒪`-submodule. -/
def polyMod (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) : Submodule O (ChiL p w κ χ) where
  carrier := {f | SkewLaurent.IsPoly (toL f)}
  add_mem' {f g} hf hg k hk := by
    rw [toL_add, coeff_add, Pi.add_apply, hf k hk, hg k hk, add_zero]
  zero_mem' k _ := rfl
  smul_mem' b f hf := isPoly_mul (hpoly b) hf

variable [Fintype κ]

/-- `τ^h` is central when `#κ = q^h`. -/
theorem single_central {q h : ℕ} (hqw : q = p ^ w) (hh : Fintype.card κ = q ^ h) (g : Lκ p w κ) :
    single (h : ℤ) 1 * g = g * single (h : ℤ) 1 := by
  ext m
  rw [coeff_single_mul, coeff_mul_single, one_mul, map_one, mul_one, zpow_natCast,
    qFrob_pow_apply, pow_mul, ← hqw, ← hh, FiniteField.pow_card]

end Setting

/-! ## 3. The Frobenius endomorphism and the specific inputs -/

section Frob

variable {p : ℕ} [Fact p.Prime] {w : ℕ}
variable {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p] [Fintype κ]
variable {O : Type u} [CommRing O]

omit [Fintype κ] in
/-- The underlying series of an element of `κ{τ}`, additively. -/
def polyVal (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) : polyMod χ hpoly →+ Lκ p w κ where
  toFun x := toL (x : ChiL p w κ χ)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype κ] in
theorem polyVal_injective (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) :
    Function.Injective (polyVal χ hpoly) := fun _ _ h => Subtype.ext (toL_injective h)

omit [Fintype κ] in
@[simp] theorem polyVal_smul (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) (b : O)
    (x : polyMod χ hpoly) : polyVal χ hpoly (b • x) = χ b * polyVal χ hpoly x := rfl

theorem isPoly_single (h : ℕ) : (single (s := qFrob (Kb := κ) p w) (h : ℤ) 1).IsPoly := by
  intro k hk
  rw [coeff_single, if_neg (show k ≠ (h : ℤ) by omega)]

/-- Left multiplication by `π = τ^h` on `κ{τ}`, an `𝒪`-linear map since `π` is central. -/
def piMap (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) {q h : ℕ} (hqw : q = p ^ w)
    (hh : Fintype.card κ = q ^ h) : polyMod χ hpoly →ₗ[O] polyMod χ hpoly where
  toFun x := ⟨ofL χ (single (h : ℤ) 1 * toL (x : ChiL p w κ χ)), isPoly_mul (isPoly_single h) x.2⟩
  map_add' x y := Subtype.ext (toL_injective (by
    show single (h : ℤ) 1 * (toL (x : ChiL p w κ χ) + toL (y : ChiL p w κ χ)) = _
    rw [mul_add]; rfl))
  map_smul' b x := Subtype.ext (toL_injective (by
    show single (h : ℤ) 1 * (χ b * toL (x : ChiL p w κ χ)) =
      χ b * (single (h : ℤ) 1 * toL (x : ChiL p w κ χ))
    rw [← mul_assoc, single_central hqw hh, mul_assoc]))

theorem piMap_apply (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) {q h : ℕ} (hqw : q = p ^ w)
    (hh : Fintype.card κ = q ^ h) (x : polyMod χ hpoly) :
    toL ((piMap χ hpoly hqw hh x : polyMod χ hpoly) : ChiL p w κ χ) =
      single (h : ℤ) 1 * toL (x : ChiL p w κ χ) := rfl

/-- `π` is injective on `κ{τ}`. -/
theorem piMap_injective (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) {q h : ℕ}
    (hqw : q = p ^ w) (hh : Fintype.card κ = q ^ h) :
    Function.Injective (piMap χ hpoly hqw hh) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  apply toL_injective
  ext m
  have := congrArg (fun y : polyMod χ hpoly => (toL (y : ChiL p w κ χ)).coeff (m + h)) hx
  simp only [piMap_apply, coeff_single_mul, one_mul, add_sub_cancel_right] at this
  have h0 : ((qFrob (Kb := κ) p w) ^ (h : ℤ)) ((toL (x : ChiL p w κ χ)).coeff m) =
      ((qFrob (Kb := κ) p w) ^ (h : ℤ)) 0 := by
    rw [this, map_zero]; rfl
  exact ((qFrob (Kb := κ) p w) ^ (h : ℤ)).injective h0

omit [Fintype κ] in
/-- **Left division by `F` of degree `dg`** (`κ` perfect): every polynomial `f` of degree `< N`
is `F g + r` with `deg r < dg` and `deg g < N - dg`. -/
theorem left_div (F : Lκ p w κ) (hFp : F.IsPoly) (dg : ℕ) (hdg : F.coeff dg ≠ 0)
    (hdg' : ∀ k : ℤ, (dg : ℤ) < k → F.coeff k = 0) (N : ℕ) :
    ∀ f : Lκ p w κ, f.IsPoly → (∀ k : ℤ, (N : ℤ) ≤ k → f.coeff k = 0) →
      ∃ g : Lκ p w κ, g.IsPoly ∧ (∀ k : ℤ, (N : ℤ) - dg ≤ k → g.coeff k = 0) ∧
        (f - F * g).IsPoly ∧ ∀ k : ℤ, (dg : ℤ) ≤ k → (f - F * g).coeff k = 0 := by
  induction N with
  | zero =>
    intro f hf hN
    refine ⟨0, fun _ _ => rfl, fun _ _ => rfl, by simpa using hf, fun k hk => ?_⟩
    simpa using hN k (by omega)
  | succ N ih =>
    intro f hf hN
    by_cases hNd : N < dg
    · refine ⟨0, fun _ _ => rfl, fun _ _ => rfl, by simpa using hf, fun k hk => ?_⟩
      simpa using hN k (by push_cast; omega)
    · push_neg at hNd
      set a : κ := ((qFrob (Kb := κ) p w) ^ (dg : ℤ)).symm (f.coeff N / F.coeff dg)
      set m : Lκ p w κ := single ((N : ℤ) - dg) a
      have hm : m.IsPoly := fun k hk => by
        rw [coeff_single, if_neg (show k ≠ (N : ℤ) - dg by omega)]
      have hFm : ∀ k : ℤ, (F * m).coeff k = F.coeff (k - (N - dg)) * ((qFrob p w) ^ (k - (N - dg))) a :=
        fun k => coeff_mul_single _ _ _ _
      set f' := f - F * m
      have hf' : f'.IsPoly := fun k hk => by
        rw [coeff_sub, Pi.sub_apply, hf k hk, isPoly_mul hFp hm k hk, sub_zero]
      have hf'N : ∀ k : ℤ, (N : ℤ) ≤ k → f'.coeff k = 0 := by
        intro k hk
        rw [coeff_sub, Pi.sub_apply, hFm]
        rcases eq_or_lt_of_le hk with rfl | hk
        · rw [show (N : ℤ) - (N - dg) = dg by ring, zpow_natCast, ← zpow_natCast]
          simp only [a, RingEquiv.apply_symm_apply]
          rw [mul_div_cancel₀ _ hdg, sub_self]
        · rw [hN k (by push_cast; omega), hdg' _ (by omega), zero_mul, sub_zero]
      obtain ⟨g', hg'p, hg'N, hr, hrd⟩ := ih f' hf' hf'N
      refine ⟨m + g', fun k hk => ?_, fun k hk => ?_, ?_, ?_⟩
      · rw [coeff_add, Pi.add_apply, hm k hk, hg'p k hk, add_zero]
      · rw [coeff_add, Pi.add_apply, coeff_single, if_neg (by push_cast at hk; omega),
          hg'N k (by push_cast at hk; omega), add_zero]
      · have : f - F * (m + g') = f' - F * g' := by rw [mul_add, sub_add_eq_sub_sub]
        rw [this]; exact hr
      · have : f - F * (m + g') = f' - F * g' := by rw [mul_add, sub_add_eq_sub_sub]
        rw [this]; exact hrd

omit [Fintype κ] in
/-- A polynomial of degree `< dg` is a sum of monomials. -/
theorem eq_sum_single {r : Lκ p w κ} (hr : r.IsPoly) {dg : ℕ}
    (hrd : ∀ k : ℤ, (dg : ℤ) ≤ k → r.coeff k = 0) :
    r = ∑ i ∈ Finset.range dg, single (i : ℤ) (r.coeff i) := by
  ext k
  rw [coeff_sum]
  simp only [coeff_single]
  by_cases hk : 0 ≤ k ∧ k < dg
  · rw [Finset.sum_eq_single k.toNat]
    · rw [if_pos (by omega), show ((k.toNat : ℕ) : ℤ) = k by omega]
    · intro i _ hi; rw [if_neg (by omega)]
    · intro hi; exact absurd (Finset.mem_range.2 (by omega)) hi
  · rw [Finset.sum_eq_zero (fun i hi => by rw [if_neg (by have := Finset.mem_range.1 hi; omega)])]
    rcases not_and_or.1 hk with h | h
    · exact hr k (by omega)
    · exact hrd k (by omega)

/-- **Specific input 1.** `κ{τ}` is a finitely generated `𝒪`-module (division algorithm by
some `χ_b` of positive degree). -/
theorem polyMod_finite [IsDedekindDomain O]
    (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) (q : ℕ) (n' : ℕ) (hn' : 0 < n')
    (hrank : ∀ b : O, b ≠ 0 → ∃ dg : ℕ, (χ b).coeff dg ≠ 0 ∧
      (∀ k : ℤ, (dg : ℤ) < k → (χ b).coeff k = 0) ∧
      q ^ dg = Nat.card (O ⧸ Ideal.span {b}) ^ n')
    (b₀ : O) (hb₀ : b₀ ≠ 0) (hb₀1 : ¬ IsUnit b₀) :
    Module.Finite O (polyMod χ hpoly) := by
  classical
  obtain ⟨dg, hdg, hdg', hqd⟩ := hrank b₀ hb₀
  have hdg0 : dg ≠ 0 := by
    rintro rfl
    rw [pow_zero, eq_comm, pow_eq_one_iff, or_iff_left hn'.ne'] at hqd
    have : Subsingleton (O ⧸ Ideal.span {b₀}) := (Nat.card_eq_one_iff_unique.1 hqd).1
    exact hb₀1 (Ideal.span_singleton_eq_top.1 (Ideal.Quotient.subsingleton_iff.1 this))
  let e : ℕ × κ → polyMod χ hpoly := fun ia =>
    ⟨ofL χ (single (ia.1 : ℤ) ia.2), fun k hk => by
      change (single (s := qFrob (Kb := κ) p w) (ia.1 : ℤ) ia.2).coeff k = 0
      rw [coeff_single, if_neg (by omega)]⟩
  let S : Finset (polyMod χ hpoly) := (Finset.range dg ×ˢ (Finset.univ : Finset κ)).image e
  have hall : ∀ N : ℕ, ∀ x : polyMod χ hpoly,
      (∀ k : ℤ, (N : ℤ) ≤ k → (polyVal χ hpoly x).coeff k = 0) → x ∈ Submodule.span O (S : Set _) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro x hxN
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have hx0 : x = 0 := polyVal_injective χ hpoly (by
          rw [map_zero]; ext k
          by_cases hk : k < 0
          · exact x.2 k hk
          · exact hxN k (by push_cast; omega))
        rw [hx0]; exact Submodule.zero_mem _
      obtain ⟨g, hg, hgN, hr, hrd⟩ := left_div (χ b₀) (hpoly b₀) dg hdg hdg' N
        (polyVal χ hpoly x) x.2 hxN
      let g' : polyMod χ hpoly := ⟨ofL χ g, hg⟩
      let r' : polyMod χ hpoly := ⟨ofL χ (polyVal χ hpoly x - χ b₀ * g), hr⟩
      have hx : x = b₀ • g' + r' := polyVal_injective χ hpoly (by
        rw [map_add, polyVal_smul]
        change polyVal χ hpoly x = χ b₀ * g + (polyVal χ hpoly x - χ b₀ * g)
        abel)
      rw [hx]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (ih (N - dg) (by omega) g' ?_)) ?_
      · intro k hk
        exact hgN k (by omega)
      · have hr' : r' = ∑ i ∈ Finset.range dg,
            e (i, (polyVal χ hpoly x - χ b₀ * g).coeff i) := polyVal_injective χ hpoly (by
          rw [map_sum]
          exact eq_sum_single hr hrd)
        rw [hr']
        refine Submodule.sum_mem _ fun i hi => Submodule.subset_span ?_
        exact Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩, rfl⟩
  refine ⟨⟨S, eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨B, hB0, hB⟩ := (polyVal χ hpoly x).bdd_nonneg
  exact hall (B + 1).toNat x fun k hk => hB k (by omega)

omit [Fintype κ] in
/-- A nonzero series has a top coefficient. -/
theorem exists_top {f : Lκ p w κ} (hf : f ≠ 0) :
    ∃ a : ℤ, f.coeff a ≠ 0 ∧ ∀ k, a < k → f.coeff k = 0 := by
  obtain ⟨B, hB⟩ := f.bdd
  have hinh : ∃ z : ℤ, f.coeff z ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hf (SkewLaurent.ext (funext hc))
  obtain ⟨a, ha, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => f.coeff z ≠ 0)
    ⟨B, fun z hz => by by_contra hlt; exact hz (hB z (by omega))⟩ hinh
  exact ⟨a, ha, fun k hk => by by_contra hne; exact absurd (hmax k hne) (by omega)⟩

omit [Fintype κ] in
/-- `κ((τ^{-1}))` has no zero divisors. -/
theorem mul_ne_zero' {f g : Lκ p w κ} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  obtain ⟨a, ha, hta⟩ := exists_top hf
  obtain ⟨b, hb, htb⟩ := exists_top hg
  intro h0
  have := congrArg (fun y : Lκ p w κ => y.coeff (a + b)) h0
  change (f * g).coeff (a + b) = (0 : Lκ p w κ).coeff (a + b) at this
  rw [coeff_mul_eq_sum f g hta htb (a + b) (a := a) (b := a) (by omega) le_rfl,
    Finset.Icc_self, Finset.sum_singleton, add_sub_cancel_left, coeff_zero, Pi.zero_apply] at this
  exact mul_ne_zero ha (fun h => hb (((qFrob (Kb := κ) p w) ^ a).injective (by rw [h, map_zero])))
    this

/-- **Specific input 2.** `κ{τ}` is a torsion-free `𝒪`-module (`χ_b ≠ 0` for `b ≠ 0`, and
`κ((τ^{-1}))` has no zero divisors). -/
theorem polyMod_torsionFree [IsDomain O] (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly)
    (hχ : ∀ b : O, b ≠ 0 → χ b ≠ 0) :
    Module.IsTorsionFree O (polyMod χ hpoly) where
  isSMulRegular r hr x y hxy := by
    have hr0 : r ≠ 0 := (isRegular_iff_ne_zero.1 hr)
    apply polyVal_injective χ hpoly
    have h1 : polyVal χ hpoly (r • x) = polyVal χ hpoly (r • y) := congrArg _ hxy
    rw [polyVal_smul, polyVal_smul] at h1
    by_contra hne
    exact mul_ne_zero' (hχ r hr0) (sub_ne_zero.2 hne) (by rw [mul_sub, h1, sub_self])

omit [Fintype κ] in
/-- `τ`-adic order: products add orders. -/
theorem lowOrd_mul {f g : Lκ p w κ} {a b : ℤ} (hf : ∀ k, k < a → f.coeff k = 0)
    (hg : ∀ k, k < b → g.coeff k = 0) : ∀ k, k < a + b → (f * g).coeff k = 0 := by
  intro k hk
  obtain ⟨Bf, hBf⟩ := f.bdd
  obtain ⟨Bg, hBg⟩ := g.bdd
  rw [coeff_mul_eq_sum f g hBf hBg k (a := k - Bg) (b := Bf) le_rfl le_rfl]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < a
  · rw [hf j hj, zero_mul]
  · rw [hg (k - j) (by omega), map_zero, mul_zero]

/-- The ideal `{b : ord_τ χ_b ≥ n}`. -/
def lowIdeal (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) (n : ℕ) : Ideal O where
  carrier := {b | ∀ k : ℤ, k < n → (χ b).coeff k = 0}
  add_mem' {a b} ha hb k hk := by
    simp only [Set.mem_setOf_eq] at ha hb
    rw [map_add, coeff_add, Pi.add_apply, ha k hk, hb k hk, add_zero]
  zero_mem' k _ := by rw [map_zero]; rfl
  smul_mem' c b hb k hk := by
    rw [smul_eq_mul, map_mul]
    exact lowOrd_mul (a := 0) (b := n) (hpoly c) hb k (by omega)

theorem pow_le_lowIdeal (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly)
    (𝔭 : Ideal O) (h𝔭 : ∀ b, b ∈ 𝔭 ↔ (χ b).coeff 0 = 0) (n : ℕ) :
    𝔭 ^ n ≤ lowIdeal χ hpoly n := by
  induction n with
  | zero =>
    intro b _ k hk
    exact hpoly b k (by exact_mod_cast hk)
  | succ n ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun a ha b hb k hk => ?_
    have hb' : ∀ k : ℤ, k < 1 → (χ b).coeff k = 0 := fun k hk => by
      rcases lt_or_eq_of_le (show k ≤ 0 by omega) with hk | rfl
      · exact hpoly b k hk
      · exact (h𝔭 b).1 hb
    rw [map_mul]
    exact lowOrd_mul (ih ha) hb' k (by push_cast at hk ⊢; omega)

theorem mem_range_piMap (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) {q h : ℕ}
    (hqw : q = p ^ w) (hh : Fintype.card κ = q ^ h) (x : polyMod χ hpoly) :
    x ∈ LinearMap.range (piMap χ hpoly hqw hh) ↔
      ∀ k : ℤ, k < h → (polyVal χ hpoly x).coeff k = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ k hk
    change (single (h : ℤ) 1 * polyVal χ hpoly g).coeff k = 0
    rw [coeff_single_mul]
    rw [show (polyVal χ hpoly g).coeff (k - h) = 0 from g.2 (k - h) (by omega), map_zero, mul_zero]
  · intro hx
    have hg : (single (-(h : ℤ)) 1 * polyVal χ hpoly x).IsPoly := by
      intro k hk
      rw [coeff_single_mul, sub_neg_eq_add, hx _ (by omega), map_zero, mul_zero]
    refine ⟨⟨ofL χ (single (-(h : ℤ)) 1 * polyVal χ hpoly x), hg⟩, ?_⟩
    apply polyVal_injective χ hpoly
    change single (h : ℤ) 1 * (single (-(h : ℤ)) 1 * polyVal χ hpoly x) = polyVal χ hpoly x
    rw [← mul_assoc, single_mul_single, map_one, mul_one, add_neg_cancel]
    exact one_mul _

/-- **Specific input 3.** The cokernel of `π` is `κ{τ}/τ^h κ{τ} ≅ ⊕_{i<h} κ τ^i`: it has `#κ^h`
elements and is killed by `𝔭^h`, `𝔭 = ker (b ↦ (χ_b)_0)`. -/
theorem coker_piMap (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) {q h : ℕ}
    (hqw : q = p ^ w) (hh : Fintype.card κ = q ^ h)
    (𝔭 : Ideal O) (h𝔭 : ∀ b, b ∈ 𝔭 ↔ (χ b).coeff 0 = 0) :
    Nat.card (polyMod χ hpoly ⧸ LinearMap.range (piMap χ hpoly hqw hh)) =
        Fintype.card κ ^ h ∧
      ∀ b ∈ 𝔭 ^ h, ∀ x : polyMod χ hpoly, b • x ∈ LinearMap.range (piMap χ hpoly hqw hh) := by
  refine ⟨?_, fun b hb x => ?_⟩
  · let F : polyMod χ hpoly →+ (Fin h → κ) :=
      { toFun := fun x i => (polyVal χ hpoly x).coeff i
        map_zero' := by ext i; simp
        map_add' := fun x y => by ext i; simp }
    have hF : Function.Surjective F := by
      intro v
      let g : Lκ p w κ := ⟨fun k => if hk : 0 ≤ k ∧ k < h then v ⟨k.toNat, by omega⟩ else 0,
        ⟨h, fun k hk => by rw [dif_neg (by omega)]⟩⟩
      have hg : g.IsPoly := fun k hk => by
        change (if hk : 0 ≤ k ∧ k < h then v ⟨k.toNat, by omega⟩ else 0) = 0
        rw [dif_neg (by omega)]
      refine ⟨⟨ofL χ g, hg⟩, ?_⟩
      ext i
      change (if hk : 0 ≤ (i : ℤ) ∧ (i : ℤ) < h then v ⟨(i : ℤ).toNat, by omega⟩ else 0) = v i
      rw [dif_pos ⟨by omega, by exact_mod_cast i.2⟩]
      simp
    have hker : (LinearMap.range (piMap χ hpoly hqw hh)).toAddSubgroup = F.ker := by
      ext x
      rw [Submodule.mem_toAddSubgroup, mem_range_piMap, AddMonoidHom.mem_ker]
      constructor
      · intro hx; ext i; exact hx i (by exact_mod_cast i.2)
      · intro hx k hk
        by_cases hk0 : k < 0
        · exact x.2 k hk0
        · have := congrFun hx ⟨k.toNat, by omega⟩
          simpa [F, show ((k.toNat : ℕ) : ℤ) = k by omega] using this
    rw [← Nat.card_eq_fintype_card, show Nat.card κ ^ h = Nat.card (Fin h → κ) by simp]
    exact Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective F hF)).toEquiv
  · rw [mem_range_piMap]
    intro k hk
    change (χ b * polyVal χ hpoly x).coeff k = 0
    exact lowOrd_mul (b := 0) (pow_le_lowIdeal χ hpoly 𝔭 h𝔭 h hb) x.2 k (by omega)

omit [Fintype κ] in
/-- The coefficients `(v_k)_{k<dg}` as a polynomial. -/
def ofCoeffs {dg : ℕ} (v : Fin dg → κ) : Lκ p w κ :=
  ⟨fun k => if hk : 0 ≤ k ∧ k < dg then v ⟨k.toNat, by omega⟩ else 0,
    ⟨dg, fun k hk => by rw [dif_neg (by omega)]⟩⟩

omit [Fintype κ] in
theorem ofCoeffs_coeff {dg : ℕ} (v : Fin dg → κ) (k : ℤ) :
    (ofCoeffs (p := p) (w := w) v).coeff k =
      if hk : 0 ≤ k ∧ k < dg then v ⟨k.toNat, by omega⟩ else 0 := rfl

/-- **Specific input 4.** `#(κ{τ}/χ_b κ{τ}) = #κ^{deg χ_b}` (left division by `χ_b`, possible
since `κ` is perfect). -/
theorem card_quot_chi (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) {q h : ℕ}
    (hqw : q = p ^ w) (hh : Fintype.card κ = q ^ h) (b : O) (dg : ℕ) (hdg : (χ b).coeff dg ≠ 0)
    (hdg' : ∀ k : ℤ, (dg : ℤ) < k → (χ b).coeff k = 0) :
    Nat.card (polyMod χ hpoly ⧸ (Ideal.span {b} • ⊤ : Submodule O (polyMod χ hpoly))) =
      q ^ (h * dg) := by
  classical
  set N : Submodule O (polyMod χ hpoly) := Ideal.span {b} • ⊤
  have hmemN : ∀ x : polyMod χ hpoly, x ∈ N ↔ ∃ y, b • y = x := by
    intro x
    change x ∈ (Ideal.span {b} • ⊤ : Submodule O (polyMod χ hpoly)) ↔ _
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp
  have hpolyC : ∀ v : Fin dg → κ, (ofCoeffs (p := p) (w := w) v).IsPoly := fun v k hk => by
    rw [ofCoeffs_coeff, dif_neg (by omega)]
  let Φ : (Fin dg → κ) →+ polyMod χ hpoly ⧸ N :=
    { toFun := fun v => N.mkQ ⟨ofL χ (ofCoeffs v), hpolyC v⟩
      map_zero' := by
        rw [← map_zero N.mkQ]; congr 1
        apply polyVal_injective χ hpoly; ext k
        change (ofCoeffs (p := p) (w := w) (0 : Fin dg → κ)).coeff k = 0
        rw [ofCoeffs_coeff]; split_ifs <;> rfl
      map_add' := fun u v => by
        rw [← map_add N.mkQ]; congr 1
        apply polyVal_injective χ hpoly; ext k
        change (ofCoeffs (p := p) (w := w) (u + v)).coeff k =
          (ofCoeffs (p := p) (w := w) u).coeff k + (ofCoeffs (p := p) (w := w) v).coeff k
        rw [ofCoeffs_coeff, ofCoeffs_coeff, ofCoeffs_coeff]; split_ifs <;> simp }
  have hΦ : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro v hv
      change N.mkQ _ = 0 at hv
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmemN] at hv
      obtain ⟨y, hy⟩ := hv
      have hyv := congrArg (polyVal χ hpoly) hy
      rw [polyVal_smul] at hyv
      change χ b * polyVal χ hpoly y = ofCoeffs v at hyv
      have hy0 : polyVal χ hpoly y = 0 := by
        by_contra hne
        obtain ⟨a, ha, hta⟩ := exists_top hne
        have ha0 : 0 ≤ a := by by_contra hlt; exact ha (y.2 a (by omega))
        have := congrArg (fun z : Lκ p w κ => z.coeff (dg + a)) hyv
        change (χ b * polyVal χ hpoly y).coeff (dg + a) = (ofCoeffs (p := p) (w := w) v).coeff (dg + a)
          at this
        rw [coeff_mul_eq_sum _ _ hdg' hta (dg + a) (a := dg) (b := dg) (by omega) le_rfl,
          Finset.Icc_self, Finset.sum_singleton, add_sub_cancel_left, ofCoeffs_coeff,
          dif_neg (by omega)] at this
        exact mul_ne_zero hdg (fun h0 => ha (((qFrob (Kb := κ) p w) ^ (dg : ℤ)).injective
          (by rw [h0, map_zero]))) this
      rw [hy0, mul_zero] at hyv
      funext i
      have := congrArg (fun z : Lκ p w κ => z.coeff i) hyv
      simp only [ofCoeffs_coeff] at this
      rw [dif_pos ⟨by omega, by exact_mod_cast i.2⟩] at this
      simpa using this.symm
    · intro z
      obtain ⟨x, rfl⟩ := N.mkQ_surjective z
      obtain ⟨B, hB0, hB⟩ := (polyVal χ hpoly x).bdd_nonneg
      obtain ⟨g, hg, -, hr, hrd⟩ := left_div (χ b) (hpoly b) dg hdg hdg' (B + 1).toNat
        (polyVal χ hpoly x) x.2 (fun k hk => hB k (by omega))
      refine ⟨fun i => (polyVal χ hpoly x - χ b * g).coeff i, ?_⟩
      change N.mkQ _ = N.mkQ x
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hmemN]
      refine ⟨⟨ofL χ (-g), fun k hk => by
        change (-g).coeff k = 0; rw [coeff_neg, Pi.neg_apply, hg k hk, neg_zero]⟩, ?_⟩
      apply polyVal_injective χ hpoly
      rw [polyVal_smul, map_sub]
      show χ b * -g = ofCoeffs (p := p) (w := w)
        (fun i : Fin dg => (polyVal χ hpoly x - χ b * g).coeff i) - polyVal χ hpoly x
      have hrr : ofCoeffs (p := p) (w := w) (fun i : Fin dg => (polyVal χ hpoly x - χ b * g).coeff i) =
          polyVal χ hpoly x - χ b * g := by
        ext k
        rw [ofCoeffs_coeff]
        split_ifs with hk
        · simp only
          rw [show (((k.toNat : ℕ) : ℤ)) = k by omega]
        · rcases not_and_or.1 hk with h1 | h1
          · exact (hr k (by omega)).symm
          · exact (hrd k (by omega)).symm
      rw [hrr, mul_neg]; abel
  rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_fun, Nat.card_eq_fintype_card, hh,
    Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]

end Frob

/-! ## 4. Small facts and the assembly -/

section Main

variable {p : ℕ} [Fact p.Prime] {w : ℕ}
variable {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p] [Fintype κ]
variable {O : Type u} [CommRing O]

omit [Fintype κ] in
theorem single_one_pow (n : ℤ) (i : ℕ) :
    (single (s := qFrob (Kb := κ) p w) n 1) ^ i = single (n * i) 1 := by
  induction i with
  | zero => ext k; simp [coeff_single, coeff_one]
  | succ i ih =>
    rw [pow_succ, ih, single_mul_single, map_one, mul_one]
    congr 1; push_cast; ring

omit [Fintype κ] in
/-- `m(π)` as a finite sum. -/
theorem eval₂_single_eq_sum (χ : O →+* Lκ p w κ) (h : ℕ) (m : Polynomial O) :
    Polynomial.eval₂ χ (single (h : ℤ) 1) m =
      ∑ i ∈ Finset.range (m.natDegree + 1), χ (m.coeff i) * single ((h : ℤ) * i) 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_one_pow]

theorem polyVal_pow (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) {q h : ℕ}
    (hqw : q = p ^ w) (hh : Fintype.card κ = q ^ h) (i : ℕ) (x : polyMod χ hpoly) :
    polyVal χ hpoly ((piMap χ hpoly hqw hh ^ i) x) =
      single ((h : ℤ) * i) 1 * polyVal χ hpoly x := by
  induction i with
  | zero =>
    rw [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero]
    change polyVal χ hpoly x = single 0 1 * polyVal χ hpoly x
    rw [← C_apply, map_one, one_mul]
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    change single (h : ℤ) 1 * polyVal χ hpoly ((piMap χ hpoly hqw hh ^ i) x) = _
    rw [ih, ← mul_assoc, single_mul_single, map_one, mul_one]
    congr 2; push_cast; ring

/-- `m(π) = 0` on `κ{τ}`. -/
theorem aeval_piMap (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) {q h : ℕ}
    (hqw : q = p ^ w) (hh : Fintype.card κ = q ^ h) (m : Polynomial O)
    (hmπ : Polynomial.eval₂ χ (SkewLaurent.single (h : ℤ) 1) m = 0) :
    Polynomial.aeval (piMap χ hpoly hqw hh) m = 0 := by
  refine LinearMap.ext fun x => ?_
  apply polyVal_injective χ hpoly
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero]
  simp_rw [LinearMap.smul_apply, polyVal_smul, polyVal_pow, ← mul_assoc]
  rw [← Finset.sum_mul, ← eval₂_single_eq_sum, hmπ, zero_mul]

omit [Fintype κ] in
/-- The constant coefficient of `m` lies in `𝔭`. -/
theorem coeff_zero_mem (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) {h : ℕ} (hh0 : h ≠ 0)
    (𝔭 : Ideal O) (h𝔭 : ∀ b, b ∈ 𝔭 ↔ (χ b).coeff 0 = 0)
    (m : Polynomial O) (hmπ : Polynomial.eval₂ χ (SkewLaurent.single (h : ℤ) 1) m = 0) :
    m.coeff 0 ∈ 𝔭 := by
  rw [h𝔭]
  have := congrArg (fun y : Lκ p w κ => y.coeff 0) hmπ
  simp only [eval₂_single_eq_sum, coeff_sum] at this
  rw [Finset.sum_eq_single 0] at this
  · simpa [coeff_mul_single] using this
  · intro i _ hi
    rw [coeff_mul_single, hpoly _ _ (by
      have : (1 : ℤ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hh0
      have : (1 : ℤ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
      nlinarith), zero_mul]
  · intro h0; simp at h0

theorem coeff_zero_ne_zero [IsDomain O] (χ : O →+* Lκ p w κ) {h : ℕ}
    (m : Polynomial O) (hm : m.Monic)
    (hmπ : Polynomial.eval₂ χ (SkewLaurent.single (h : ℤ) 1) m = 0)
    (hirr : Irreducible (m.map (algebraMap O (FractionRing O)))) :
    m.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.2 h0
  have hirr' := hirr
  rw [hg, Polynomial.map_mul, Polynomial.map_X] at hirr'
  rcases hirr'.isUnit_or_isUnit rfl with hX | hgu
  · exact Polynomial.not_isUnit_X hX
  · have hgm : g.Monic := Polynomial.monic_X.of_mul_monic_left (hg ▸ hm)
    have hg1 : g = 1 := by
      apply Polynomial.map_injective _ (IsFractionRing.injective O (FractionRing O))
      rw [Polynomial.map_one]
      exact ((hgm.map _).isUnit_iff).1 hgu
    rw [hg, hg1, mul_one, Polynomial.eval₂_X] at hmπ
    have := congrArg (fun y : Lκ p w κ => y.coeff h) hmπ
    simp [coeff_single] at this

omit [Fintype κ] in
/-- The constant coefficient is multiplicative on `κ{τ}`. -/
theorem coeff_zero_mul {f g : Lκ p w κ} (hf : f.IsPoly) (hg : g.IsPoly) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  obtain ⟨Bf, hBf0, hBf⟩ := f.bdd_nonneg
  obtain ⟨Bg, hBg0, hBg⟩ := g.bdd_nonneg
  rw [coeff_mul_eq_sum f g hBf hBg 0 (a := 0 - Bg) (b := Bf) le_rfl le_rfl,
    Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [hf j hj, zero_mul]
    · rw [hg (0 - j) (by omega), map_zero, mul_zero]
  · intro h0
    exact absurd (Finset.mem_Icc.2 ⟨by omega, hBf0⟩) h0

omit [Fintype κ] in
/-- `b ↦ (χ_b)_0`, the structure map `𝒪 → κ`. -/
def gammaHom (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) : O →+* κ where
  toFun b := (χ b).coeff 0
  map_one' := by rw [map_one, coeff_one]; simp
  map_mul' a b := by rw [map_mul, coeff_zero_mul (hpoly a) (hpoly b)]
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

/-- `𝔭` is maximal with finite residue field (kernel of a ring map to the finite field `κ`). -/
theorem ideal_maximal_finite (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly)
    (𝔭 : Ideal O) (h𝔭 : ∀ b, b ∈ 𝔭 ↔ (χ b).coeff 0 = 0) :
    𝔭.IsMaximal ∧ Finite (O ⧸ 𝔭) := by
  have hker : 𝔭 = RingHom.ker (gammaHom χ hpoly) := Ideal.ext fun b => by
    rw [h𝔭, RingHom.mem_ker]; rfl
  subst hker
  have hfin : Finite (O ⧸ RingHom.ker (gammaHom χ hpoly)) :=
    Finite.of_equiv _ (RingHom.quotientKerEquivRange (gammaHom χ hpoly)).symm.toEquiv
  have : (RingHom.ker (gammaHom χ hpoly)).IsPrime := RingHom.ker_isPrime _
  refine ⟨Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _), hfin⟩

end Main

/-- **`lem:frobnorm`** (corrected, AUDIT2 §3.2), the frozen `Sec9Draft.frobnorm`. -/
theorem frobnorm_proof {Fq : Type*} [Field Fq] [Fintype Fq] (p : ℕ) [Fact p.Prime] (w : ℕ)
    (q : ℕ) (hq : Fintype.card Fq = q) (hqw : q = p ^ w)
    (O : Type u) [CommRing O] [IsDedekindDomain O] [Algebra Fq O]
    (κ : Type u) [Field κ] [Fintype κ] [CharP κ p] [Algebra Fq κ]
    (χ : O →+* SkewLaurent (qFrob (Kb := κ) p w))
    (hpoly : ∀ b, (χ b).IsPoly)
    (hlin : ∀ c : Fq, χ (algebraMap Fq O c) = SkewLaurent.C _ (algebraMap Fq κ c))
    (n' : ℕ) (hn' : 0 < n')
    (hrank : ∀ b : O, b ≠ 0 → ∃ dg : ℕ, (χ b).coeff dg ≠ 0 ∧ (∀ k : ℤ, (dg : ℤ) < k → (χ b).coeff k = 0) ∧
      q ^ dg = Nat.card (O ⧸ Ideal.span {b}) ^ n')
    (h : ℕ) (hh : Fintype.card κ = q ^ h)
    (𝔭 : Ideal O) (h𝔭 : ∀ b, b ∈ 𝔭 ↔ (χ b).coeff 0 = 0)
    (m : Polynomial O) (hm : m.Monic)
    (hmπ : Polynomial.eval₂ χ (SkewLaurent.single (h : ℤ) 1) m = 0)
    (hirr : Irreducible (m.map (algebraMap O (FractionRing O))))
    (f : ℕ) (hf : Fintype.card κ = Nat.card (O ⧸ 𝔭) ^ f) :
    Ideal.span {(m.coeff 0) ^ n'} = 𝔭 ^ (f * m.natDegree) := by
  classical
  set E := FractionRing O
  set c := m.coeff 0 with hc
  set D := m.natDegree with hD
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : Fintype.card κ = 1 := by rw [hh, pow_zero]
    exact absurd this (Fintype.one_lt_card).ne'
  -- the module and the Frobenius
  have hχ : ∀ b : O, b ≠ 0 → χ b ≠ 0 := fun b hb hχb => by
    obtain ⟨dg, hdg, -⟩ := hrank b hb
    exact hdg (by rw [hχb]; rfl)
  obtain ⟨h𝔭max, h𝔭fin⟩ := ideal_maximal_finite χ hpoly 𝔭 h𝔭
  have hc𝔭 : c ∈ 𝔭 := coeff_zero_mem χ hpoly hh0 𝔭 h𝔭 m hmπ
  have hc0 : c ≠ 0 := coeff_zero_ne_zero χ m hm hmπ hirr
  have hcu : ¬ IsUnit c := fun hu => h𝔭max.ne_top (Ideal.eq_top_of_isUnit_mem _ hc𝔭 hu)
  have := polyMod_finite χ hpoly q n' hn' hrank c hc0 hcu
  have := polyMod_torsionFree χ hpoly hχ
  set M := polyMod χ hpoly
  set φ := piMap χ hpoly hqw hh
  obtain ⟨hcard, hann⟩ := coker_piMap χ hpoly hqw hh 𝔭 h𝔭
  -- index-determinant principle
  obtain ⟨d, hdE, hd𝔭⟩ := span_det_eq_pow φ (piMap_injective χ hpoly hqw hh) 𝔭 h (f * h) hann
    (by rw [hcard, hf, pow_mul])
  -- the determinant over `E`
  have hmE : (m.map (algebraMap O E)).Monic := hm.map _
  have haevE : Polynomial.aeval (φ.baseChange E) (m.map (algebraMap O E)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply (Module.End.baseChangeHom O E M) φ m
    erw [this, aeval_piMap χ hpoly hqw hh m hmπ, map_zero]
  obtain ⟨k, hkdim, hkdet⟩ := det_of_irreducible_root (φ.baseChange E) _ hmE hirr haevE
  rw [hm.natDegree_map] at hkdim hkdet
  rw [Polynomial.coeff_map] at hkdet
  have hdd : d = ((-1) ^ D * c) ^ k := by
    apply IsFractionRing.injective O E
    rw [hdE, hkdet]; simp only [map_pow, map_mul, map_neg, map_one]; rfl
  -- the rank
  obtain ⟨dg, hdg, hdg', hdgc⟩ := hrank c hc0
  have hquot := card_quot_chi χ hpoly hqw hh c dg hdg hdg'
  have hfinq : ∀ a : O, a ≠ 0 → Finite (O ⧸ Ideal.span {a}) := fun a ha => by
    obtain ⟨dga, -, -, hdga⟩ := hrank a ha
    refine Nat.finite_of_card_ne_zero fun h0 => ?_
    rw [h0, zero_pow hn'.ne'] at hdga
    exact pow_ne_zero _ (by rintro rfl; exact Fintype.card_ne_zero hq) hdga
  rw [card_quot_smul_eq_pow_finrank c hc0 hfinq, hkdim, mul_comm h dg, pow_mul q dg h, hdgc,
    ← pow_mul] at hquot
  have hcard1 : 1 < Nat.card (O ⧸ Ideal.span {c}) := by
    have hne : Nat.card (O ⧸ Ideal.span {c}) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn'.ne'] at hdgc
      exact absurd hdgc (pow_ne_zero _ (by
        rintro rfl; rw [hq.symm] at hqw; exact Fintype.card_ne_zero hq))
    haveI : Finite (O ⧸ Ideal.span {c}) := Nat.finite_of_card_ne_zero hne
    haveI : Nontrivial (O ⧸ Ideal.span {c}) := Ideal.Quotient.nontrivial_iff.2 (by
      rw [Ne, Ideal.span_singleton_eq_top]; exact hcu)
    exact Finite.one_lt_card
  have hkD : k * D = n' * h := Nat.pow_right_injective hcard1 hquot
  -- ideal arithmetic
  have hspan : Ideal.span {c} ^ k = 𝔭 ^ (f * h) := by
    rw [← hd𝔭, hdd, mul_pow, Ideal.span_singleton_mul_left_unit (((isUnit_neg_one (α := O)).pow _).pow _),
      Ideal.span_singleton_pow]
  apply ideal_eq_of_pow_eq hh0
  rw [← Ideal.span_singleton_pow, ← pow_mul, ← pow_mul, ← hkD, pow_mul,
    hspan, ← pow_mul]
  congr 1
  ring


end

end ZilberPinkLowDim.Sec9FrobNorm
