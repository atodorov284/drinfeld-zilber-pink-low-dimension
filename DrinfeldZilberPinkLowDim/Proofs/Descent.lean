module

public import DrinfeldZilberPinkLowDim.Proofs.Projection
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialGeneric

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Task ZL-12: `prop:descent` (descent from `Ω` to `k̄`)

Goal document `goals/zilber-pink-low-dim/README.md`, `STATEMENTS.md` §4 (ZL-12). Manuscript
`~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`, `prop:descent` (§4).
Statement `ZilberPinkLowDim.descent`.

## Structure (statement-first split)

* `kbClosure V` (`𝒱` of the manuscript): the zero set in `k̄^n` of the polynomials over `k̄`
  vanishing on `V ⊆ Ω^n`, the smallest closed set over `k̄` whose base change contains `V`.
* `isIrred_kbClosure`, `subset_bc_kbClosure`, `kbClosure_subset` (proved): `𝒱` is irreducible,
  `V ⊆ 𝒱_Ω`, and `𝒱` is the smallest closed set over `k̄` with this property (`bc C A = A_Ω`).
* `transl_specialSet_eq_bc` (proved): `y + H_R(Ω)` is the base change of `y + H_R(k̄)` for
  `y ∈ k̄^n` (`WeakZilberPink.specialIdeal_baseChange_proof` and the Nullstellensatz over `k̄`).
* `specialDim_kbClosure_eq` (proved): `dim ⟨𝒱⟩ = dim ⟨V⟩` ("special subvarieties are defined
  over `k̄`": torsion points lie in `G(k̄)`, `ZilberPink.Infra.isTorsion_mem_range`, and
  `transl_specialSet_eq_bc`).
* `exists_model` (proved, `Model`): the parameter point `c` lists the coefficients of relations
  `P_j(x_j, x_T) ∈ I_Ω(V)`, `|T| = dim V`; with `K_0 = k̄[c]` one has
  `k̄[x, y]/evc⁻¹(I_Ω(W)) ≅ K_0[x]/J_W` and `trdeg = trdeg_{k̄} K_0 + trdeg_{K_0}`.
* `exceptional_family` (proved from `exists_model`, spreading out over a finitely generated `K_0` and EGA IV
  13.1.3): finitely many proper irreducible `E ⊊ V` such that every irreducible `W ⊆ V` outside
  them has `dim W + dim 𝒱 ≤ dim Z_W + dim V`.
* `descent_step` (proved, the second paragraph of the manuscript's
  proof): `X ⊇ Z_W` a component of `𝒱 ∩ ⟨Z_W⟩`, `δ(X) < δ(𝒱)`, `W^* ⊇ X` maximal with
  `δ(W^*) ≤ δ(X)` is optimal in `𝒱` and `≠ 𝒱`, and `W` lies in a component of `V ∩ W^*_Ω`.
* `descent_proof` (proved): induction on `dim V`, heredity, and monotonicity of `dim ⟨·⟩`, the last
  paragraph of the manuscript's proof.
-/

universe u v w

namespace ZilberPinkLowDim

namespace Proofs.Descent

open MvPolynomial ZilberPink
open WeakZilberPink (IsIrred IsZarClosed varDim IsComponentOf transl ProdModule)
open Proofs.Projection (optimal_hered specialDim_mono)

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The `k̄`-closure `𝒱` of `V ⊆ Ω^n`: the common zeros in `k̄^n` of the polynomials over `k̄`
that vanish on `V`. -/
def kbClosure {n : ℕ} {C : Type u} [Field C] [Algebra Kb C] (V : Set (Fin n → C)) :
    Set (Fin n → Kb) :=
  zeroLocus Kb (vanishingIdeal Kb V)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The polynomials over `k̄` vanishing on an irreducible `V ⊆ Ω^n` form a prime ideal. -/
theorem vanishingIdeal_kb_isPrime {n : ℕ} {C : Type u} [Field C] [Algebra Kb C]
    {V : Set (Fin n → C)} (hV : IsIrred V) : (vanishingIdeal Kb V).IsPrime := by
  have hVp := hV.2
  have heq : vanishingIdeal Kb V =
      (vanishingIdeal C V).comap (MvPolynomial.map (algebraMap Kb C)) := by
    ext p
    simp only [mem_vanishingIdeal_iff, Ideal.mem_comap]
    refine forall₂_congr fun x _ => ?_
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [heq]
  exact Ideal.comap_isPrime _ _

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The `k̄`-closure of an irreducible set is irreducible. -/
theorem isIrred_kbClosure {n : ℕ} {C : Type u} [Field C] [Algebra Kb C]
    {V : Set (Fin n → C)} (hV : IsIrred V) : IsIrred (kbClosure (Kb := Kb) V) := by
  have := vanishingIdeal_kb_isPrime (Kb := Kb) hV
  exact WeakZilberPink.DimCoset.isIrred_zeroLocus_prime (vanishingIdeal Kb V)

/-- The base change `A_Ω ⊆ Ω^n` of `A ⊆ k̄^n`: the zeros of the polynomials over `k̄` vanishing on
`A`. -/
def bc {n : ℕ} (C : Type u) [Field C] [Algebra Kb C] (A : Set (Fin n → Kb)) : Set (Fin n → C) :=
  zeroLocus C (vanishingIdeal Kb A)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem bc_mono {n : ℕ} (C : Type u) [Field C] [Algebra Kb C] {A B : Set (Fin n → Kb)}
    (h : A ⊆ B) : bc C A ⊆ bc C B :=
  zeroLocus_anti_mono (vanishingIdeal_anti_mono h)

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `V ⊆ 𝒱_Ω`. -/
theorem subset_bc_kbClosure {n : ℕ} {C : Type u} [Field C] [Algebra Kb C]
    {V : Set (Fin n → C)} (hV : IsIrred V) : V ⊆ bc C (kbClosure (Kb := Kb) V) := by
  have := vanishingIdeal_kb_isPrime (Kb := Kb) hV
  intro z hz
  rw [bc, kbClosure, IsPrime.vanishingIdeal_zeroLocus, mem_zeroLocus_iff]
  exact fun g hg => (mem_vanishingIdeal_iff.1 hg) z hz

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `𝒱` is the smallest closed set over `k̄` whose base change contains `V`. -/
theorem kbClosure_subset {n : ℕ} {C : Type u} [Field C] [Algebra Kb C]
    {V : Set (Fin n → C)} {B : Set (Fin n → Kb)} (hB : IsZarClosed B) (h : V ⊆ bc C B) :
    kbClosure (Kb := Kb) V ⊆ B := by
  rw [← WeakZilberPink.Intrinsic.zeroLocus_vanishingIdeal_of_closed hB, kbClosure]
  refine zeroLocus_anti_mono fun g hg => mem_vanishingIdeal_iff.2 fun z hz => ?_
  exact (Infra.GeomIrred.mem_zeroLocus_vanishingIdeal_iff z).1 (h hz) g hg


/-- The translation `g(x) ↦ g(x + s)` of `k̄[x]`. -/
def shiftPoly {n : ℕ} (s : Fin n → Kb) (g : MvPolynomial (Fin n) Kb) : MvPolynomial (Fin n) Kb :=
  aeval (fun i => X i + MvPolynomial.C (s i)) g

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem aeval_shiftPoly {n : ℕ} {C : Type u} [Field C] [Algebra Kb C] (s : Fin n → Kb)
    (z : Fin n → C) (g : MvPolynomial (Fin n) Kb) :
    aeval z (shiftPoly s g) = aeval (fun i => z i + algebraMap Kb C (s i)) g := by
  rw [shiftPoly, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f g) (funext fun i => ?_)
  simp

/-- **Special subvarieties are defined over `k̄`.** For `y ∈ k̄^n`, the translate
`y + H_R(Ω)` is the base change of `y + H_R(k̄)` (by `specialIdeal_baseChange_proof` and the
Nullstellensatz over `k̄`). -/
theorem transl_specialSet_eq_bc (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (y : Fin G.n → Kb) (R : G.RelSys) :
    transl (fun i => algebraMap Kb C (y i)) (R.specialSet C) =
      bc C (transl y (R.specialSet Kb)) := by
  ext z
  rw [WeakZilberPink.DimCoset.mem_transl_iff', bc, mem_zeroLocus_iff,
    ProdModule.RelSys.specialSet, WeakZilberPink.specialIdeal_baseChange_proof G R]
  constructor
  · intro hz g hg
    -- `g(· + y)` vanishes on `H_R(k̄)`, hence lies in the radical of the special ideal
    have hsh : shiftPoly y g ∈ vanishingIdeal Kb (R.specialSet Kb) := by
      refine mem_vanishingIdeal_iff.2 fun h hh => ?_
      rw [aeval_shiftPoly]
      refine (mem_vanishingIdeal_iff.1 hg) _ ⟨h, hh, ?_⟩
      funext i
      simp [add_comm]
    rw [ProdModule.RelSys.specialSet, vanishingIdeal_zeroLocus_eq_radical] at hsh
    obtain ⟨k, hk⟩ := hsh
    have h0 := (mem_zeroLocus_iff.1 hz) _ (Ideal.mem_map_of_mem _ hk)
    rw [map_pow, map_pow, MvPolynomial.aeval_map_algebraMap, aeval_shiftPoly] at h0
    have h1 := IsNilpotent.eq_zero ⟨k, h0⟩
    convert h1 using 3
    funext i
    simp
  · intro hz
    have hle : Ideal.map (MvPolynomial.map (algebraMap Kb C)) (R.specialIdeal Kb) ≤
        vanishingIdeal C {z - fun i => algebraMap Kb C (y i)} := by
      refine Ideal.map_le_iff_le_comap.2 fun g hg => ?_
      rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_map_algebraMap]
      have hsh : shiftPoly (-y) g ∈ vanishingIdeal Kb (transl y (R.specialSet Kb)) := by
        refine mem_vanishingIdeal_iff.2 fun x hx => ?_
        obtain ⟨h, hh, rfl⟩ := hx
        rw [aeval_shiftPoly]
        have := (mem_zeroLocus_iff.1 hh) g hg
        convert this using 3
        funext i
        simp
      have := hz _ hsh
      rw [aeval_shiftPoly] at this
      convert this using 3
      funext i
      simp [sub_eq_add_neg]
    rw [mem_zeroLocus_iff]
    intro f hf
    exact (mem_vanishingIdeal_singleton_iff _ _).1 (hle hf)

section Helpers

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **Special subvarieties are defined over `k̄`.** `dim ⟨𝒱⟩ = dim ⟨V⟩` for the
`k̄`-closure `𝒱` of an irreducible `V ⊆ Ω^n` (manuscript: "`⟨𝒱⟩ = ⟨V⟩`, because special subvarieties
are defined over `k̄`"). If `V ⊆ t + H_R` with `t` torsion, then `t ∈ G(k̄)` (torsion points are
roots of the nonzero polynomials `Φ_a` over `k̄`) and `t + H_R(Ω)` is the base change of
`t + H_R(k̄)` (the base-change property `WeakZilberPink.WeakCIT.BaseChangeConcl` of special
ideals), so `𝒱 ⊆ t + H_R(k̄)`. Conversely `V ⊆ 𝒱_Ω ⊆ (t + H_R(k̄))_Ω = t + H_R(Ω)`. -/
theorem specialDim_kbClosure_eq (hP : DenisAxSchanuel.H_Pink.{u} Fq)
    (hT : DenisAxSchanuel.H_Tate.{u} Fq) (hPv : DenisAxSchanuel.H_Pink.{v} Fq)
    (hTv : DenisAxSchanuel.H_Tate.{v} Fq) (V : Set (Fin G.n → C)) (hV : IsIrred V) :
    specialDim G Kb (kbClosure (Kb := Kb) V) = specialDim G C V := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, R, ht, hR, hVt⟩ := OptimalProofs.specialDim_spec G V
    obtain ⟨y, hy, rfl⟩ := Infra.isTorsion_mem_range ht
    rw [← hR]
    refine OptimalProofs.specialDim_le G hy (kbClosure_subset
      (Infra.isZarClosed_transl y ⟨R.specialIdeal Kb, rfl⟩) ?_)
    rw [← transl_specialSet_eq_bc]
    exact hVt
  · obtain ⟨y, R, hy, hR, hKV⟩ := OptimalProofs.specialDim_spec G (kbClosure (Kb := Kb) V)
    rw [← hR]
    refine OptimalProofs.specialDim_le G ((Infra.isTorsion_algebraMap_iff y).2 hy) ?_
    rw [transl_specialSet_eq_bc]
    exact (subset_bc_kbClosure hV).trans (bc_mono C hKV)

/-- The specialisation `k̄[x, y] → Ω[x]`, `x ↦ x`, `y ↦ c`, used to spread `V ⊆ Ω^n` out over
the `k̄`-closure of the parameter point `c ∈ Ω^N`. -/
def evc {n N : ℕ} (c : Fin N → C) : MvPolynomial (Fin n ⊕ Fin N) Kb →ₐ[Kb] MvPolynomial (Fin n) C :=
  aeval (Sum.elim X fun i => MvPolynomial.C (c i))

omit [IsAlgClosed C] in
theorem evc_rename_inl {n N : ℕ} (c : Fin N → C) (g : MvPolynomial (Fin n) Kb) :
    evc (Kb := Kb) c (rename Sum.inl g) = MvPolynomial.map (algebraMap Kb C) g := by
  rw [evc, aeval_rename]
  have hX : (Sum.elim X fun i => MvPolynomial.C (c i)) ∘ Sum.inl =
      (X : Fin n → MvPolynomial (Fin n) C) := by
    funext i; simp
  rw [hX]
  induction g using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [IsAlgClosed C] in
/-- `I_{k̄}(X)` is the pullback of `I_Ω(X)` under `k̄[x] → k̄[x, y] → Ω[x]`. -/
theorem comap_evc_rename {n N : ℕ} (c : Fin N → C) (X' : Set (Fin n → C)) :
    ((vanishingIdeal C X').comap (evc (Kb := Kb) c)).comap (rename (R := Kb) (Sum.inl (β := Fin N))) =
      vanishingIdeal Kb X' := by
  ext g
  rw [Ideal.mem_comap, Ideal.mem_comap]
  change evc (Kb := Kb) c (rename Sum.inl g) ∈ _ ↔ _
  rw [evc_rename_inl, mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
  refine forall₂_congr fun x _ => ?_
  rw [MvPolynomial.aeval_map_algebraMap]

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem exists_nat_ringKrullDim {σ : Type*} [Finite σ] (P : Ideal (MvPolynomial σ Kb))
    [P.IsPrime] : ∃ d : ℕ, ringKrullDim (MvPolynomial σ Kb ⧸ P) = d := by
  obtain ⟨d, hd⟩ := Infra.varDim_irred_nat (WeakZilberPink.DimCoset.isIrred_zeroLocus_prime (C := Kb) P)
  refine ⟨d, ?_⟩
  rw [← hd]
  change _ = ringKrullDim (_ ⧸ vanishingIdeal Kb (zeroLocus Kb P))
  rw [IsPrime.vanishingIdeal_zeroLocus]

/-! ### Spreading out: the model `k̄[c][x]/J_W` (proof of `exists_model`) -/

namespace Model

theorem aeval_mk_X {σ R : Type*} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (q : MvPolynomial σ R) :
    aeval (fun i => Ideal.Quotient.mk J (X i)) q = Ideal.Quotient.mk J q := by
  have : (aeval fun i => Ideal.Quotient.mk J (X i) : MvPolynomial σ R →ₐ[R] _) =
      Ideal.Quotient.mkₐ R J :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [this]
  rfl


/-- In `C[V]`, `d = dim V` coordinates together with one more are algebraically dependent. -/
theorem exists_relation {n d : ℕ} {V : Set (Fin n → C)} (hV : IsIrred V)
    (hd : varDim V = d) (T : Fin d → Fin n) (j : Fin n) :
    ∃ P : MvPolynomial (Option (Fin d)) C, P ≠ 0 ∧
      rename (fun o => Option.elim o j T) P ∈ vanishingIdeal C V := by
  have := hV.2
  have htr : Algebra.trdeg C (MvPolynomial (Fin n) C ⧸ vanishingIdeal C V) = d :=
    (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := C)
      (A := MvPolynomial (Fin n) C ⧸ vanishingIdeal C V) d).1 hd
  let f : Option (Fin d) → MvPolynomial (Fin n) C ⧸ vanishingIdeal C V :=
    fun o => Ideal.Quotient.mk _ (X (Option.elim o j T))
  have hnot : ¬ AlgebraicIndependent C f := by
    intro h
    have := h.lift_cardinalMk_le_trdeg
    rw [htr] at this
    simp at this
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨P, hP0, hP⟩ := hnot
  refine ⟨P, hP, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← aeval_mk_X, aeval_rename]
  exact hP0

/-- The subalgebra `k̄[c] ⊆ Ω`. -/
abbrev K0 {N : ℕ} (c : Fin N → C) : Subalgebra Kb C := Algebra.adjoin Kb (Set.range c)

/-- `k̄[x, y] → k̄[c][x]`. -/
def phi {n N : ℕ} (c : Fin N → C) :
    MvPolynomial (Fin n ⊕ Fin N) Kb →ₐ[Kb] MvPolynomial (Fin n) (K0 (Kb := Kb) c) :=
  aeval (Sum.elim X fun i => MvPolynomial.C ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

omit [IsAlgClosed Kb] [IsAlgClosed C] in
theorem phi_surjective {n N : ℕ} (c : Fin N → C) :
    Function.Surjective (phi (Kb := Kb) (n := n) c) := by
  intro p
  suffices h : p ∈ (phi (Kb := Kb) (n := n) c).range from h
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨a, ha⟩ := a
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨X (Sum.inr i), by simp [phi]⟩
    | algebraMap r =>
      refine ⟨MvPolynomial.C r, ?_⟩
      change aeval _ (MvPolynomial.C r) = _
      rw [aeval_C, MvPolynomial.algebraMap_apply]
      rfl
    | add x y hx hy ihx ihy =>
      have := Subalgebra.add_mem _ ihx ihy
      rwa [← map_add] at this
    | mul x y hx hy ihx ihy =>
      have := Subalgebra.mul_mem _ ihx ihy
      rwa [← map_mul] at this
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp => exact Subalgebra.mul_mem _ hp ⟨X (Sum.inl i), by simp [phi]⟩

omit [IsAlgClosed Kb] [IsAlgClosed C] in
theorem map_phi {n N : ℕ} (c : Fin N → C) (p : MvPolynomial (Fin n ⊕ Fin N) Kb) :
    MvPolynomial.map (algebraMap (K0 (Kb := Kb) c) C) (phi c p) = evc (Kb := Kb) c p := by
  have h : (MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom Kb (K0 (Kb := Kb) c) C)).comp
      (phi (n := n) c) = evc (Kb := Kb) c := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rcases i with i | i <;> simp [phi, evc]
  have := congrArg (fun g => g p) h
  simpa using this

/-- The ideal `J_W ⊆ k̄[c][x]`. -/
abbrev Jc {n N : ℕ} (c : Fin N → C) (I : Ideal (MvPolynomial (Fin n) C)) :
    Ideal (MvPolynomial (Fin n) (K0 (Kb := Kb) c)) :=
  I.comap (MvPolynomial.map (algebraMap (K0 (Kb := Kb) c) C))

omit [IsAlgClosed Kb] [IsAlgClosed C] in
theorem ringKrullDim_eq_Jc {n N : ℕ} (c : Fin N → C) (I : Ideal (MvPolynomial (Fin n) C)) :
    ringKrullDim (MvPolynomial (Fin n ⊕ Fin N) Kb ⧸ I.comap (evc (Kb := Kb) c)) =
      ringKrullDim (MvPolynomial (Fin n) (K0 (Kb := Kb) c) ⧸ Jc c I) := by
  let ψ : MvPolynomial (Fin n ⊕ Fin N) Kb →+* MvPolynomial (Fin n) (K0 (Kb := Kb) c) ⧸ Jc c I :=
    (Ideal.Quotient.mk _).comp (phi (Kb := Kb) c).toRingHom
  have hψ : Function.Surjective ψ :=
    Ideal.Quotient.mk_surjective.comp (phi_surjective c)
  have hker : RingHom.ker ψ = I.comap (evc (Kb := Kb) c) := by
    ext p
    simp only [ψ, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_comap]
    change MvPolynomial.map _ (phi c p) ∈ I ↔ _
    rw [map_phi]
  exact ringKrullDim_eq_of_ringEquiv
    ((Ideal.quotEquivOfEq hker).symm.trans (RingHom.quotientKerEquivOfSurjective hψ))

section General

variable {R : Type u} [CommRing R] [Algebra R C]

omit [IsAlgClosed C] in
theorem algebraMap_quot_injective {n : ℕ} (hR : Function.Injective (algebraMap R C))
    (I : Ideal (MvPolynomial (Fin n) C)) [hI : I.IsPrime] :
    Function.Injective (algebraMap R
      (MvPolynomial (Fin n) R ⧸ I.comap (MvPolynomial.map (algebraMap R C)))) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h0
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_comap, MvPolynomial.algebraMap_eq, MvPolynomial.map_C] at ha
  have ha0 : algebraMap R C a ≠ 0 := fun h => h0 (hR (h.trans (map_zero _).symm))
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ ha ((isUnit_iff_ne_zero.2 ha0).map _))

omit [IsAlgClosed Kb] in
theorem dim_eq_gen {n : ℕ} [IsDomain R] [Algebra Kb R] [Algebra.FiniteType Kb R]
    (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime]
    (hJ : Function.Injective (algebraMap R (MvPolynomial (Fin n) R ⧸ J))) :
    ∃ t : ℕ, Algebra.trdeg R (MvPolynomial (Fin n) R ⧸ J) = t ∧
      ringKrullDim (MvPolynomial (Fin n) R ⧸ J) =
        (((Algebra.trdeg Kb R).toNat + t : ℕ) : WithBot ℕ∞) := by
  have : FaithfulSMul R (MvPolynomial (Fin n) R ⧸ J) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hJ
  have : FaithfulSMul Kb R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap Kb R).injective
  have : Algebra.FiniteType Kb (MvPolynomial (Fin n) R ⧸ J) :=
    Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hadd := trdeg_add_eq Kb R (A := MvPolynomial (Fin n) R ⧸ J)
  have h1 : Algebra.trdeg Kb R < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have h2 : Algebra.trdeg R (MvPolynomial (Fin n) R ⧸ J) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.1 h1
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 h2
  refine ⟨t, ht, ?_⟩
  rw [he, Cardinal.toNat_natCast]
  refine (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Kb) (e + t)).2 ?_
  rw [← hadd, he, ht]
  push_cast
  rfl

omit [IsAlgClosed C] in
theorem indep {n k : ℕ} (hR : Function.Injective (algebraMap R C)) (Z : Set (Fin n → C))
    (T : Fin k → Fin n)
    (hT : ∀ p : MvPolynomial (Fin k) C, rename T p ∈ vanishingIdeal C Z → p = 0) :
    AlgebraicIndependent R
      (fun i => Ideal.Quotient.mk ((vanishingIdeal C Z).comap
        (MvPolynomial.map (algebraMap R C))) (X (T i))) := by
  rw [algebraicIndependent_iff]
  intro p hp
  have hp' : aeval (fun i => Ideal.Quotient.mk ((vanishingIdeal C Z).comap
        (MvPolynomial.map (algebraMap R C))) (X i)) (rename T p) = 0 := by
    rw [aeval_rename]; exact hp
  rw [aeval_mk_X, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, map_rename] at hp'
  have := hT _ hp'
  exact MvPolynomial.map_injective _ hR (this.trans (map_zero _).symm)

omit [IsAlgClosed C] in
theorem le_trdeg {n k : ℕ} [IsDomain R] (hR : Function.Injective (algebraMap R C)) (Z : Set (Fin n → C))
    (hZ : IsIrred Z) (T : Fin k → Fin n)
    (hT : ∀ p : MvPolynomial (Fin k) C, rename T p ∈ vanishingIdeal C Z → p = 0) :
    (k : Cardinal) ≤ Algebra.trdeg R
      (MvPolynomial (Fin n) R ⧸ (vanishingIdeal C Z).comap (MvPolynomial.map (algebraMap R C))) := by
  have := hZ.2
  have : ((vanishingIdeal C Z).comap (MvPolynomial.map (algebraMap R C))).IsPrime :=
    Ideal.comap_isPrime _ _
  have h := (indep hR Z T hT).lift_cardinalMk_le_trdeg
  simpa using h

omit [IsAlgClosed C] in
theorem trdeg_le {n d : ℕ} [IsDomain R] (hR : Function.Injective (algebraMap R C)) (V : Set (Fin n → C))
    (hV : IsIrred V) (T : Fin d → Fin n)
    (hT : ∀ p : MvPolynomial (Fin d) C, rename T p ∈ vanishingIdeal C V → p = 0)
    (P : Fin n → MvPolynomial (Option (Fin d)) R) (hP0 : ∀ j, P j ≠ 0)
    (hP : ∀ j, rename (fun o => Option.elim o j T) (P j) ∈
      (vanishingIdeal C V).comap (MvPolynomial.map (algebraMap R C))) :
    Algebra.trdeg R
      (MvPolynomial (Fin n) R ⧸ (vanishingIdeal C V).comap (MvPolynomial.map (algebraMap R C)))
        ≤ d := by
  have := hV.2
  set J := (vanishingIdeal C V).comap (MvPolynomial.map (algebraMap R C))
  have : J.IsPrime := Ideal.comap_isPrime _ _
  let xb : Fin n → MvPolynomial (Fin n) R ⧸ J := fun i => Ideal.Quotient.mk J (X i)
  have hind : AlgebraicIndependent R (xb ∘ T) := indep hR V T hT
  have halg : ∀ j, IsAlgebraic (Algebra.adjoin R (Set.range (xb ∘ T))) (xb j) := by
    intro j
    have hdep : ¬ AlgebraicIndependent R (fun o : Option (Fin d) => o.elim (xb j) (xb ∘ T)) := by
      intro h
      rw [algebraicIndependent_iff] at h
      refine hP0 j (h _ ?_)
      have hfun : (fun o : Option (Fin d) => o.elim (xb j) (xb ∘ T)) =
          xb ∘ (fun o => Option.elim o j T) := by
        funext o; cases o <;> rfl
      rw [hfun, ← aeval_rename, aeval_mk_X, Ideal.Quotient.eq_zero_iff_mem]
      exact hP j
    rw [AlgebraicIndependent.option_iff] at hdep
    exact of_not_not (not_and.1 hdep hind)
  have htop : Algebra.adjoin R (Set.range xb) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
    rintro a -
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨q, aeval_mk_X J q⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin R (Set.range (xb ∘ T)))
      (MvPolynomial (Fin n) R ⧸ J) := by
    refine ⟨fun a => IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range xb) ?_ ?_⟩
    · rintro x ⟨⟨j, rfl⟩, -⟩
      exact halg j
    · have ha : a ∈ Algebra.adjoin R (Set.range xb) := by rw [htop]; trivial
      exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin R (Set.range xb))
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk R (Set.range (xb ∘ T))).trans ?_
  have := Cardinal.mk_range_le_lift (f := xb ∘ T)
  simpa using this

end General

end Model

/-- **Spreading out (transcendence degrees).** For irreducible `V ⊆ Ω^n` there is a
parameter point `c ∈ Ω^N` (the coefficients of finitely many polynomials of `I_Ω(V)` exhibiting the
coordinates of the generic point of `V` as algebraic over a transcendence basis of `Ω(V)` among
them) and `e = trdeg_{k̄} k̄(c)` such that, for `S = k̄[x, y] / evc⁻¹(I_Ω(V))`,
`dim S ≤ e + dim V`, and every irreducible `W ⊆ V` has `e + dim W ≤ dim k̄[x, y]/evc⁻¹(I_Ω(W))`.
Proof: `k̄[x,y]/evc⁻¹(I_Ω(W)) = k̄[c][x̄_W] ⊆ Ω[W]`, so its transcendence degree is
`trdeg k̄[c] + trdeg_{k̄[c]} k̄[c][x̄_W]`, and coordinates of `x̄_W` algebraically independent over `Ω`
are so over `k̄[c]` (lower bound); for `W = V` the chosen relations make every `x̄_j` algebraic over
`k̄[c][x̄_I]`, `|I| = dim V` (upper bound); `ringKrullDim = trdeg` for finitely generated domains
(`DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg`). -/
theorem exists_model {n : ℕ} (V : Set (Fin n → C)) (hV : IsIrred V) :
    ∃ (N : ℕ) (c : Fin N → C) (e : ℕ),
      ringKrullDim (MvPolynomial (Fin n ⊕ Fin N) Kb ⧸ (vanishingIdeal C V).comap (evc (Kb := Kb) c))
        ≤ e + varDim V ∧
      ∀ W : Set (Fin n → C), IsIrred W → W ⊆ V →
        (e : WithBot ℕ∞) + varDim W ≤
          ringKrullDim (MvPolynomial (Fin n ⊕ Fin N) Kb ⧸
            (vanishingIdeal C W).comap (evc (Kb := Kb) c)) := by
  classical
  obtain ⟨d, hd⟩ := ZilberPink.Infra.varDim_irred_nat hV
  obtain ⟨T, hT⟩ := WeakZilberPink.FibreDim.exists_indep_coords (Z := V) (k := d) hd.ge
  choose P hP0 hP using fun j => Model.exists_relation hV hd T j
  let S : Finset C := Finset.univ.biUnion fun j => (P j).coeffs
  let c : Fin S.card → C := fun i => (S.equivFin.symm i : C)
  have hR : Function.Injective (algebraMap (Model.K0 (Kb := Kb) c) C) := Subtype.val_injective
  have hcS : ∀ j, ((P j).coeffs : Set C) ⊆ Set.range (algebraMap (Model.K0 (Kb := Kb) c) C) := by
    intro j a ha
    have haS : a ∈ S := Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩
    exact ⟨⟨a, Algebra.subset_adjoin ⟨S.equivFin ⟨a, haS⟩, by simp [c]⟩⟩, rfl⟩
  choose P' hP' using fun j => MvPolynomial.mem_range_map_iff_coeffs_subset.2 (hcS j)
  have := hV.2
  have hJV := Model.algebraMap_quot_injective hR (vanishingIdeal C V)
  have : ((vanishingIdeal C V).comap
      (MvPolynomial.map (algebraMap (Model.K0 (Kb := Kb) c) C))).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨tV, htV, hdimV⟩ := Model.dim_eq_gen (Kb := Kb) _ hJV
  refine ⟨S.card, c, (Algebra.trdeg Kb (Model.K0 (Kb := Kb) c)).toNat, ?_, ?_⟩
  · rw [Model.ringKrullDim_eq_Jc, hdimV, hd]
    have hle := Model.trdeg_le hR V hV T hT P' (fun j h => hP0 j (by rw [← hP' j, h, map_zero]))
      (fun j => by rw [Ideal.mem_comap, map_rename, hP' j]; exact hP j)
    rw [htV] at hle
    have : tV ≤ d := by exact_mod_cast hle
    exact_mod_cast Nat.add_le_add_left this _
  · intro W hW _
    have := hW.2
    obtain ⟨dW, hdW⟩ := ZilberPink.Infra.varDim_irred_nat hW
    obtain ⟨TW, hTW⟩ := WeakZilberPink.FibreDim.exists_indep_coords (Z := W) (k := dW) hdW.ge
    have hJW := Model.algebraMap_quot_injective hR (vanishingIdeal C W)
    have : ((vanishingIdeal C W).comap
        (MvPolynomial.map (algebraMap (Model.K0 (Kb := Kb) c) C))).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨tW, htW, hdimW⟩ := Model.dim_eq_gen (Kb := Kb) _ hJW
    have hge := Model.le_trdeg hR W hW TW hTW
    rw [htW] at hge
    have : dW ≤ tW := by exact_mod_cast hge
    rw [Model.ringKrullDim_eq_Jc, hdimW, hdW]
    exact_mod_cast Nat.add_le_add_left this _

/-- **Spreading out and upper semicontinuity of fibre dimension (proved from `exists_model`).** For irreducible
`V ⊆ Ω^n` there are finitely many proper irreducible `E ⊊ V` (the components of `(E_η)_Ω`) such
that every irreducible `W ⊆ V` not contained in any of them satisfies
`dim W + dim 𝒱 ≤ dim Z_W + dim V`, `Z_W` the `k̄`-closure of `W` (the manuscript's
`ρ ≥ e_V + w` for `ξ ∈ U`). Route: `K_0 ⊆ Ω` finitely generated over `k̄` with `V` defined over
`K_0`, `S` over `k̄` with function field `K_0`, `𝒳 ⊆ G × S` the closure of `V_0`, `f : 𝒳 → G`;
the locus `U` of local fibre dimension `≤ e + d - v` is open (EGA IV 13.1.3) and contains the
generic point, and for `W` with generic point `ξ ∈ U` one has `e + w - ρ ≤ dim_ξ f^{-1}(f(ξ)) ≤
e + d - v` (transcendence degrees: `dim {ξ}^- ≥ e + w`). The manuscript uses `lem:isolation` to
define `W_0`; the transcendence-degree form makes this unnecessary.

As formalized: the exceptional family is the set of components of `V ∩ {h = 0}`, `h` the
element of `Infra.GenericFibre.exists_generic_height` (generic freeness and going down, which
replace EGA IV 13.1.3) for `k̄[x] → k̄[x, y]/evc⁻¹(I_Ω(V))`, and the dimension bounds of
`exists_model`. -/
theorem exceptional_family {n : ℕ} (V : Set (Fin n → C)) (hV : IsIrred V) :
    ∃ 𝓔 : Set (Set (Fin n → C)), 𝓔.Finite ∧ (∀ E ∈ 𝓔, IsIrred E ∧ E ⊆ V ∧ E ≠ V) ∧
      ∀ W : Set (Fin n → C), IsIrred W → W ⊆ V → (∀ E ∈ 𝓔, ¬ W ⊆ E) →
        varDim W + varDim (kbClosure (Kb := Kb) V) ≤
          varDim (kbClosure (Kb := Kb) W) + varDim V := by
  classical
  obtain ⟨N, c, e, hV1, hW1⟩ := exists_model (Kb := Kb) V hV
  have hVp := hV.2
  set IY := (vanishingIdeal C V).comap (evc (Kb := Kb) c) with hIY
  have hIYp : IY.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨a, ha, H⟩ := Infra.GenericFibre.exists_generic_height
    (rename (R := Kb) (Sum.inl (β := Fin N))) IY
  rw [hIY, comap_evc_rename] at ha
  set h : MvPolynomial (Fin n) C := MvPolynomial.map (algebraMap Kb C) a with hh
  have hmemh : ∀ X' : Set (Fin n → C), h ∈ vanishingIdeal C X' ↔ a ∈ vanishingIdeal Kb X' := by
    intro X'
    rw [← comap_evc_rename (Kb := Kb) c X', Ideal.mem_comap, Ideal.mem_comap]
    change _ ↔ evc (Kb := Kb) c (rename Sum.inl a) ∈ _
    rw [evc_rename_inl]
  have hcl : IsZarClosed (V ∩ zeroLocus C (Ideal.span {h})) := Infra.isZarClosed_inter hV.1 ⟨_, rfl⟩
  refine ⟨{E | IsComponentOf E (V ∩ zeroLocus C (Ideal.span {h}))},
    Infra.setOf_isComponentOf_finite hcl, ?_, ?_⟩
  · intro E hE
    refine ⟨hE.1, hE.2.1.trans Set.inter_subset_left, fun hEV => ha ?_⟩
    rw [← hmemh, mem_vanishingIdeal_iff]
    intro x hx
    have := (hE.2.1 (hEV ▸ hx)).2
    rw [zeroLocus_span] at this
    exact this h rfl
  intro W hW hWV hWE
  have hWp := hW.2
  have hha : a ∉ vanishingIdeal Kb W := by
    rw [← hmemh]
    intro hmem
    have hsub : W ⊆ V ∩ zeroLocus C (Ideal.span {h}) := by
      refine fun x hx => ⟨hWV hx, ?_⟩
      rw [zeroLocus_span]
      intro p hp
      rw [Set.mem_singleton_iff.1 hp]
      exact (mem_vanishingIdeal_iff.1 hmem) x hx
    obtain ⟨E, hE, hWE'⟩ := WeakZilberPink.Optimal.exists_component_superset hcl hW hsub
    exact hWE E hE hWE'
  set PW := (vanishingIdeal C W).comap (evc (Kb := Kb) c) with hPW
  have hPWp : PW.IsPrime := Ideal.comap_isPrime _ _
  have hYW : IY ≤ PW := Ideal.comap_mono (vanishingIdeal_anti_mono hWV)
  have hcomp := H PW hYW (by rw [hPW, comap_evc_rename]; exact hha)
  rw [hIY, comap_evc_rename, hPW, comap_evc_rename] at hcomp
  rw [← hIY, ← hPW] at hcomp
  have hW2 := hW1 W hW hWV
  rw [← hPW] at hW2
  have hKV : varDim (kbClosure (Kb := Kb) V) =
      ringKrullDim (MvPolynomial (Fin n) Kb ⧸ vanishingIdeal Kb V) := by
    have := vanishingIdeal_kb_isPrime (Kb := Kb) hV
    change ringKrullDim (_ ⧸ vanishingIdeal Kb (zeroLocus Kb (vanishingIdeal Kb V))) = _
    rw [IsPrime.vanishingIdeal_zeroLocus]
  have hKW : varDim (kbClosure (Kb := Kb) W) =
      ringKrullDim (MvPolynomial (Fin n) Kb ⧸ vanishingIdeal Kb W) := by
    have := vanishingIdeal_kb_isPrime (Kb := Kb) hW
    change ringKrullDim (_ ⧸ vanishingIdeal Kb (zeroLocus Kb (vanishingIdeal Kb W))) = _
    rw [IsPrime.vanishingIdeal_zeroLocus]
  have := vanishingIdeal_kb_isPrime (Kb := Kb) hV
  have := vanishingIdeal_kb_isPrime (Kb := Kb) hW
  obtain ⟨dV, hdV⟩ := Infra.varDim_irred_nat hV
  obtain ⟨dW, hdW⟩ := Infra.varDim_irred_nat hW
  obtain ⟨dKV, hdKV⟩ := exists_nat_ringKrullDim (vanishingIdeal Kb V)
  obtain ⟨dKW, hdKW⟩ := exists_nat_ringKrullDim (vanishingIdeal Kb W)
  obtain ⟨dY, hdY⟩ := exists_nat_ringKrullDim IY
  obtain ⟨dP, hdP⟩ := exists_nat_ringKrullDim PW
  rw [hKV, hKW, hdV, hdW, hdKV, hdKW]
  rw [hdV, hdY] at hV1
  rw [hdW, hdP] at hW2
  rw [hdP, hdKV, hdY, hdKW] at hcomp
  have h1 : dY ≤ e + dV := by exact_mod_cast hV1
  have h2 : e + dW ≤ dP := by exact_mod_cast hW2
  have h3 : dP + dKV ≤ dY + dKW := by exact_mod_cast hcomp
  exact_mod_cast (show dW + dKV ≤ dKW + dV by omega)

/-- `𝒱 ≠ W^*` and `W^* ⊆ 𝒱` closed: `V ⊄ W^*_Ω`. -/
theorem not_subset_bc {V : Set (Fin G.n → C)} {B : Set (Fin G.n → Kb)} (hB : IsZarClosed B)
    (hBV : B ⊆ kbClosure (Kb := Kb) V) (hne : B ≠ kbClosure (Kb := Kb) V) : ¬ V ⊆ bc C B :=
  fun h => hne (hBV.antisymm (kbClosure_subset hB h))

/-- **Main step of `prop:descent`.** If `Opt(𝒱)` is finite for the `k̄`-closure `𝒱` of `V`, then
every `W ∈ Opt(V)` with `W ≠ V` lies in one of finitely many proper irreducible subvarieties
`V_i ⊊ V`: the members of `exceptional_family` and the components of the `V ∩ W^*_Ω`,
`W^* ∈ Opt(𝒱) ∖ {𝒱}`. -/
theorem descent_step (hP : DenisAxSchanuel.H_Pink.{u} Fq) (hT : DenisAxSchanuel.H_Tate.{u} Fq)
    (hPv : DenisAxSchanuel.H_Pink.{v} Fq) (hTv : DenisAxSchanuel.H_Tate.{v} Fq)
    (V : Set (Fin G.n → C)) (hV : IsIrred V)
    (hfin : (optimalSet G Kb (kbClosure (Kb := Kb) V)).Finite) :
    ∃ 𝒱 : Set (Set (Fin G.n → C)), 𝒱.Finite ∧ (∀ V' ∈ 𝒱, IsIrred V' ∧ V' ⊆ V ∧ V' ≠ V) ∧
      ∀ W ∈ optimalSet G C V, W ≠ V → ∃ V' ∈ 𝒱, W ⊆ V' := by
  classical
  obtain ⟨𝓔, h𝓔fin, h𝓔, hdim⟩ := exceptional_family (Kb := Kb) V hV
  set KV := kbClosure (Kb := Kb) V with hKV
  have hKVirr : IsIrred KV := isIrred_kbClosure hV
  -- the components of `V ∩ W^*_Ω` for `W^* ∈ Opt(𝒱)`, `W^* ≠ 𝒱`
  let comps : Set (Fin G.n → Kb) → Set (Set (Fin G.n → C)) := fun B =>
    {V' | IsComponentOf V' (V ∩ bc C B)}
  refine ⟨𝓔 ∪ ⋃ B ∈ {B | B ∈ optimalSet G Kb KV ∧ B ≠ KV}, comps B, ?_, ?_, ?_⟩
  · refine h𝓔fin.union ((hfin.subset fun B (hB : B ∈ {B | B ∈ optimalSet G Kb KV ∧ B ≠ KV}) =>
      hB.1).biUnion fun B _ => ?_)
    exact Infra.setOf_isComponentOf_finite (Infra.isZarClosed_inter hV.1
      (Infra.GeomIrred.isZarClosed_zeroLocus_vanishingIdeal_ext B))
  · rintro V' (hV' | hV')
    · exact h𝓔 V' hV'
    · obtain ⟨B, ⟨hBopt, hBne⟩, hV'B⟩ := Set.mem_iUnion₂.1 hV'
      refine ⟨hV'B.1, hV'B.2.1.trans Set.inter_subset_left, fun h => ?_⟩
      have hsub : V ⊆ bc C B := fun z hz => (hV'B.2.1 (h ▸ hz)).2
      exact not_subset_bc G hBopt.1.1 hBopt.2.1 hBne hsub
  intro W hWopt hWV
  by_cases hE : ∃ E ∈ 𝓔, W ⊆ E
  · obtain ⟨E, hE, hWE⟩ := hE
    exact ⟨E, Or.inl hE, hWE⟩
  push Not at hE
  have hWirr : IsIrred W := hWopt.1
  have hWsub : W ⊆ V := hWopt.2.1
  have hd := hdim W hWirr hWsub hE
  set ZW := kbClosure (Kb := Kb) W with hZW
  have hZWirr : IsIrred ZW := isIrred_kbClosure hWirr
  have hZWKV : ZW ⊆ KV := kbClosure_subset hKVirr.1 (hWsub.trans (subset_bc_kbClosure hV))
  -- `⟨Z_W⟩`: a special subvariety of dimension `dim ⟨Z_W⟩` containing `Z_W`
  have hne : {d | ∃ (t : Fin G.n → Kb) (R : G.RelSys), IsTorsion G Kb t ∧ R.dim = d ∧
      ZW ⊆ transl t (R.specialSet Kb)}.Nonempty := by
    refine ⟨_, 0, ProdModule.RelSys.lieAll, Infra.isTorsion_zero, rfl, ?_⟩
    rw [WeakZilberPink.WeakCIT.specialSet_lieAll G]
    intro x _
    exact ⟨x, Set.mem_univ _, zero_add x⟩
  obtain ⟨t, R, ht, hR, hZWS⟩ := Nat.sInf_mem hne
  obtain ⟨X, hXc, hZWX⟩ := WeakZilberPink.Optimal.exists_component_superset
    (Infra.isZarClosed_inter_transl_specialSet G Kb hKVirr.1 t R) hZWirr
    (Set.subset_inter hZWKV hZWS)
  have hXirr : IsIrred X := hXc.1
  have hXKV : X ⊆ KV := hXc.2.1.trans Set.inter_subset_left
  have hsX : specialDim G Kb X ≤ specialDim G Kb ZW :=
    Nat.sInf_le ⟨t, R, ht, hR, hXc.2.1.trans Set.inter_subset_right⟩
  -- dimensions as natural numbers
  obtain ⟨dV, hdV⟩ := Infra.varDim_irred_nat hV
  obtain ⟨dW, hdW⟩ := Infra.varDim_irred_nat hWirr
  obtain ⟨dKV, hdKV⟩ := Infra.varDim_irred_nat hKVirr
  obtain ⟨dZ, hdZ⟩ := Infra.varDim_irred_nat hZWirr
  obtain ⟨dX, hdX⟩ := Infra.varDim_irred_nat hXirr
  have hsW : specialDim G Kb ZW = specialDim G C W := specialDim_kbClosure_eq G hP hT hPv hTv W hWirr
  have hsV : specialDim G Kb KV = specialDim G C V := specialDim_kbClosure_eq G hP hT hPv hTv V hV
  rw [hdW, hdKV, hdZ, hdV] at hd
  have hd' : dW + dKV ≤ dZ + dV := by exact_mod_cast hd
  have hZX : dZ ≤ dX := by
    have := WeakZilberPink.varDim_mono hZWX
    rw [hdZ, hdX] at this
    exact_mod_cast this
  have hopt := hWopt.2.2 V hV hWsub subset_rfl (Ne.symm hWV)
  rw [hdW, hdV] at hopt
  have hopt' : specialDim G C W + dV < specialDim G C V + dW := by exact_mod_cast hopt
  -- `δ(X) < δ(𝒱)`
  have hXlt : specialDim G Kb X + dKV < specialDim G Kb KV + dX := by omega
  -- `W^*`: maximal with `X ⊆ W^* ⊆ 𝒱` and `δ(W^*) ≤ δ(X)`
  let P : Set (Fin G.n → Kb) → Prop := fun W' => IsIrred W' ∧ X ⊆ W' ∧ W' ⊆ KV ∧
    (specialDim G Kb W' : WithBot ℕ∞) + dX ≤ (specialDim G Kb X : WithBot ℕ∞) + varDim W'
  obtain ⟨Ws, hXWs, hPWs, hmax⟩ := Infra.exists_maximal_superset P (fun _ h => h.1)
    (show P X from ⟨hXirr, subset_rfl, hXKV, by rw [hdX]⟩)
  obtain ⟨hWsirr, -, hWsKV, hWsδ⟩ := hPWs
  obtain ⟨dWs, hdWs⟩ := Infra.varDim_irred_nat hWsirr
  rw [hdWs] at hWsδ
  have hWsδ' : specialDim G Kb Ws + dX ≤ specialDim G Kb X + dWs := by exact_mod_cast hWsδ
  have hWsopt : Ws ∈ optimalSet G Kb KV := by
    refine ⟨hWsirr, hWsKV, fun W'' hW''irr hWsW'' hW''KV hne'' => ?_⟩
    by_contra hcon
    obtain ⟨d'', hd''⟩ := Infra.varDim_irred_nat hW''irr
    rw [hd'', hdWs] at hcon
    have hcon' : specialDim G Kb W'' + dWs ≤ specialDim G Kb Ws + d'' := by
      have := not_lt.1 hcon
      exact_mod_cast this
    have hP'' : P W'' := ⟨hW''irr, hXWs.trans hWsW'', hW''KV, by
      rw [hd'']; exact_mod_cast (show specialDim G Kb W'' + dX ≤ specialDim G Kb X + d'' by omega)⟩
    exact hne'' (hmax W'' hP'' hWsW'')
  have hWsne : Ws ≠ KV := by
    rintro rfl
    rw [hdKV] at hdWs
    have : dWs = dKV := by exact_mod_cast hdWs.symm
    omega
  -- `W ⊆ V ∩ W^*_Ω`
  have hWWs : W ⊆ V ∩ bc C Ws :=
    Set.subset_inter hWsub ((subset_bc_kbClosure hWirr).trans (bc_mono C (hZWX.trans hXWs)))
  obtain ⟨V', hV'c, hWV'⟩ := WeakZilberPink.Optimal.exists_component_superset
    (Infra.isZarClosed_inter hV.1 (Infra.GeomIrred.isZarClosed_zeroLocus_vanishingIdeal_ext Ws))
    hWirr hWWs
  exact ⟨V', Or.inr (Set.mem_biUnion (x := Ws) ⟨hWsopt, hWsne⟩ hV'c), hWV'⟩

end Helpers

section Main

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- Induction on `dim V ≤ d`. -/
theorem descent_aux (hP : DenisAxSchanuel.H_Pink.{u} Fq) (hT : DenisAxSchanuel.H_Tate.{u} Fq)
    (hPv : DenisAxSchanuel.H_Pink.{v} Fq) (hTv : DenisAxSchanuel.H_Tate.{v} Fq) (t : ℕ)
    (h : ∀ Y : Set (Fin G.n → Kb), IsIrred Y → specialDim G Kb Y ≤ t → (optimalSet G Kb Y).Finite)
    (d : ℕ) :
    ∀ V : Set (Fin G.n → C), IsIrred V → specialDim G C V ≤ t → varDim V ≤ d →
      (optimalSet G C V).Finite := by
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro V hV hVt hVd
  have hfin := h _ (isIrred_kbClosure hV)
    ((specialDim_kbClosure_eq G hP hT hPv hTv V hV).le.trans hVt)
  obtain ⟨𝒱, h𝒱fin, h𝒱, hcov⟩ := descent_step G hP hT hPv hTv V hV hfin
  obtain ⟨k, hk⟩ := Infra.varDim_irred_nat hV
  have hkd : k ≤ d := by rw [hk] at hVd; exact_mod_cast hVd
  refine ((Set.finite_singleton V).union
    (h𝒱fin.biUnion (t := fun V' => optimalSet G C V') fun V' hV' => ?_)).subset ?_
  · obtain ⟨hV'irr, hV'V, hV'ne⟩ := h𝒱 V' hV'
    have hlt := Infra.varDim_lt_of_ssubset hV'irr hV (ssubset_of_subset_of_ne hV'V hV'ne)
    obtain ⟨k', hk'⟩ := Infra.varDim_irred_nat hV'irr
    rw [hk, hk'] at hlt
    have hk'k : k' < k := by exact_mod_cast hlt
    exact IH k' (by omega) V' hV'irr ((specialDim_mono G hV'V).trans hVt) (by rw [hk'])
  · intro W hW
    by_cases hWV : W = V
    · exact Or.inl hWV
    · obtain ⟨V', hV', hWV'⟩ := hcov W hW hWV
      exact Or.inr (Set.mem_biUnion hV' (optimal_hered G hW (h𝒱 V' hV').1 hWV' (h𝒱 V' hV').2.1))

theorem descent_proof (hP : DenisAxSchanuel.H_Pink.{u} Fq) (hT : DenisAxSchanuel.H_Tate.{u} Fq)
    (hPv : DenisAxSchanuel.H_Pink.{v} Fq) (hTv : DenisAxSchanuel.H_Tate.{v} Fq) (t : ℕ)
    (h : ∀ Y : Set (Fin G.n → Kb), IsIrred Y → specialDim G Kb Y ≤ t → (optimalSet G Kb Y).Finite)
    (V : Set (Fin G.n → C)) (hV : IsIrred V) (hVt : specialDim G C V ≤ t) :
    (optimalSet G C V).Finite := by
  obtain ⟨k, hk⟩ := Infra.varDim_irred_nat hV
  exact descent_aux G hP hT hPv hTv t h k V hV hVt (le_of_eq hk)

end Main

end

end Proofs.Descent

end ZilberPinkLowDim
