module

public import DrinfeldZilberPinkLowDim.Infra.ConvNoether
public import DrinfeldZilberPinkLowDim.Infra.ConvSubst
public import DrinfeldZilberPinkLowDim.Infra.RigidEquidim
public import DrinfeldZilberPinkLowDim.Infra.RigidGermNull
public import DrinfeldZilberPinkLowDim.Infra.RigidSmoothLocus
public import DrinfeldZilberPinkLowDim.Infra.RigidJacobian
public import DrinfeldZilberPinkLowDim.Infra.RigidComponents

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Section 7 infrastructure: rigid-analytic inputs of the strata before `lem:dominance`

The construction of the strata `𝒮_0 ⊇ 𝒮_1 ⊇ ⋯` before `lem:dominance` (manuscript, `sec:count`,
"Strata, branches and leaf fibres") uses four results of rigid geometry. They are stated here with
exact hypotheses:

1. `exists_smooth_dense` (**proved** from the two leaves `exists_geomComponents` and
   `exists_jacobian_minor` (both proved), with the Jacobian-criterion glue of `Infra/RigidSmoothLocus`): the smooth locus of an analytic set defined over a finite
   extension of `k_∞` is the complement of an analytic set defined over a finite extension of
   `k_∞` (the Jacobian criterion after a finite purely inseparable extension making the set
   geometrically reduced, Conrad, *Irreducible components of rigid spaces*, Lemma 3.3.1(2)), and
   it is dense (a proper Zariski closed subset of an irreducible reduced affinoid is nowhere dense).
2. `germIdeal_zeroSet_eq_radical` (**proved**, `Infra/RigidGermNull`): Rückert's analytic Nullstellensatz for germs, the germ
   ideal of the zero set of `f_1, …, f_k` at `p` is the radical of `(f_1, …, f_k)` in `K{x - p}`.
3. `finite_of_regular` (**proved**): Weierstrass finiteness, if an ideal `I` of `K{y, z_1, …, z_n}`
   contains for every `k` a series in `(y, z_k)` alone that is regular in `z_k`, then
   `K{y, z}/I` is a finite `K{y}`-module (iterated Weierstrass division,
   `Rigid.exists_division`), with `exists_isRegularY_of_monic` (a monic polynomial in `z_k` over
   convergent series in `y` is regular in `z_k`) to feed it.
4. `germDim_eq_of_minimal_prime` (**proved**, `Infra/RigidGermNull`): equidimensionality of the analytic local rings of an
   irreducible affinoid, every irreducible germ at a point of `V(𝔔)`, `𝔔` prime, has dimension
   `dim K⟨x/ρ⟩/𝔔` (excellence, Conrad, Theorem 1.1.3; this strengthens
   `Rigid.exists_germ_component`, which gives one such germ).
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open _root_.MvPowerSeries TauCeti.MvPowerSeries DenisAxSchanuel WeakZilberPink

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! ## Renaming along embeddings -/

section RenameEmb

/-- Renaming twice is renaming along the composite. -/
theorem renameConv_renameConv {σ τ υ : Type*} (e₁ : σ ↪ τ) (e₂ : τ ↪ υ) (f : convPS K σ) :
    renameConv (K := K) e₂ (renameConv e₁ f) = renameConv (e₁.trans e₂) f := by
  apply Subtype.ext
  simp only [renameConv, RingHom.codRestrict_apply, RingHom.comp_apply, Subring.coe_subtype,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [MvPowerSeries.rename_rename]
  rfl

theorem renameConv_comp {σ τ υ : Type*} (e₁ : σ ↪ τ) (e₂ : τ ↪ υ) :
    (renameConv (K := K) e₂).comp (renameConv e₁) = renameConv (e₁.trans e₂) :=
  RingHom.ext fun f => renameConv_renameConv e₁ e₂ f

theorem renameConv_congr {σ τ : Type*} {e₁ e₂ : σ ↪ τ} (h : ∀ a, e₁ a = e₂ a) :
    renameConv (K := K) e₁ = renameConv e₂ := by
  have : e₁ = e₂ := Function.Embedding.ext h
  rw [this]

theorem renameConv_refl {σ : Type*} (f : convPS K σ) :
    renameConv (K := K) (Function.Embedding.refl σ) f = f := by
  apply Subtype.ext
  simp only [renameConv, RingHom.codRestrict_apply, RingHom.comp_apply, Subring.coe_subtype,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact MvPowerSeries.rename_id_apply _

/-- Renaming along an equivalence is surjective. -/
theorem renameConv_equiv_surjective {σ τ : Type*} (e : σ ≃ τ) :
    Function.Surjective (renameConv (K := K) e.toEmbedding) := fun f => by
  refine ⟨renameConv e.symm.toEmbedding f, ?_⟩
  rw [renameConv_renameConv, renameConv_congr (e₂ := Function.Embedding.refl τ)
    (fun a => by simp), renameConv_refl]

/-- Regularity in `Y` survives renaming the other variables. -/
theorem isRegularY_rename_optionMap {σ τ : Type*} (e : σ ↪ τ) (f : MvPowerSeries (Option σ) K)
    (s : ℕ) (hf : IsRegularY f s) :
    IsRegularY (rename (Function.Embedding.optionMap e) f) s := by
  classical
  have key : ∀ k : ℕ, coeff (Finsupp.single none k)
      (rename (Function.Embedding.optionMap e) f) = coeff (Finsupp.single none k) f := by
    intro k
    have h := coeff_embDomain_rename (R := K) (Function.Embedding.optionMap e) f
      (Finsupp.single none k)
    rw [Finsupp.embDomain_single] at h
    exact h
  exact ⟨fun k hk => by rw [key]; exact hf.1 k hk, by rw [key]; exact hf.2⟩

end RenameEmb

/-! ## 3. Weierstrass finiteness -/

section Finite

variable [CompleteSpace K]

/-- `K{X, Y}/(g)` is a finite `K{X}`-module when `g` is regular in `Y` (ring-hom form; the
argument of `fg_of_regular_mem`). -/
theorem finite_mk_comp_of_regular {σ : Type*} [Finite σ] {g : convPS K (Option σ)} {s : ℕ}
    (hg : IsRegularY (g : MvPowerSeries (Option σ) K) s) :
    ((Ideal.Quotient.mk (Ideal.span {g})).comp
      (renameConv (K := K) (Function.Embedding.some (α := σ)))).Finite := by
  let A := convPS K σ
  let B := convPS K (Option σ)
  let _ : Algebra A B := (renameConv (K := K) (Function.Embedding.some (α := σ))).toAlgebra
  let J : Ideal B := Ideal.span {g}
  let φ : (Fin s → A) →ₗ[A] B ⧸ J :=
    { toFun := fun a => Ideal.Quotient.mk J (∑ k : Fin s, algebraMap A B (a k) * cX none ^ (k : ℕ))
      map_add' := fun a b => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
          mul_assoc]
        rw [← Finset.mul_sum, map_mul]
        rfl }
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := exists_division g s hg f
    refine ⟨fun k => slice k (f - q * g), ?_⟩
    show Ideal.Quotient.mk J _ = Ideal.Quotient.mk J f
    rw [Ideal.Quotient.eq]
    have h := eq_sum_slice s (f - q * g) hq
    rw [Finset.sum_range (fun k => renameConv (K := K) (Function.Embedding.some (α := σ))
      (slice k (f - q * g)) * cX none ^ k)] at h
    have : (∑ k : Fin s, algebraMap A B (slice k (f - q * g)) * cX none ^ (k : ℕ)) - f =
        -(q * g) := by
      rw [show (∑ k : Fin s, algebraMap A B (slice k (f - q * g)) * cX none ^ (k : ℕ)) =
        f - q * g from h.symm]
      ring
    rw [this]
    exact J.neg_mem_iff.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have : Module.Finite A (B ⧸ J) := Module.Finite.of_surjective φ hφ
  have h := RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A (B ⧸ J))
  rwa [IsScalarTower.algebraMap_eq A B (B ⧸ J), Ideal.Quotient.algebraMap_eq] at h

/-- The same for any ideal containing a regular `g`. -/
theorem finite_mk_comp_of_regular_mem {σ : Type*} [Finite σ] {I : Ideal (convPS K (Option σ))}
    {g : convPS K (Option σ)} (hgI : g ∈ I) {s : ℕ}
    (hg : IsRegularY (g : MvPowerSeries (Option σ) K) s) :
    ((Ideal.Quotient.mk I).comp
      (renameConv (K := K) (Function.Embedding.some (α := σ)))).Finite := by
  have hle : Ideal.span {g} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgI)
  have h1 := finite_mk_comp_of_regular (K := K) hg
  have h2 : (Ideal.Quotient.factor hle).Finite :=
    RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)
  have := h2.comp h1
  rwa [← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk] at this

/-- The embedding `Option σ ↪ σ ⊕ τ`, `none ↦ z_k`, `some a ↦ y_a`: the variables `(y, z_k)`. -/
def optEmb {σ τ : Type*} (k : τ) : Option σ ↪ σ ⊕ τ :=
  ⟨fun o => o.elim (Sum.inr k) Sum.inl, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

/-- The embedding `σ ⊕ Fin n ↪ σ ⊕ Fin (n + 1)`. -/
def castSuccEmb (σ : Type*) (n : ℕ) : σ ⊕ Fin n ↪ σ ⊕ Fin (n + 1) :=
  ⟨Sum.map id Fin.castSucc, Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective n⟩⟩

/-- `Option (σ ⊕ Fin n) ≃ σ ⊕ Fin (n + 1)`, `none ↦ z_n`. -/
def lastEquiv (σ : Type*) (n : ℕ) : Option (σ ⊕ Fin n) ≃ σ ⊕ Fin (n + 1) where
  toFun o := o.elim (Sum.inr (Fin.last n)) (Sum.map id Fin.castSucc)
  invFun x := x.elim (fun a => some (Sum.inl a))
    (fun i => Fin.lastCases none (fun j => some (Sum.inr j)) i)
  left_inv o := by
    rcases o with _ | a | j
    · simp
    · simp
    · simp
  right_inv x := by
    rcases x with a | i
    · simp
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp

/-- **Weierstrass finiteness (3).** Let `I` be an ideal of `K{y, z_0, …, z_{n-1}}` containing, for
each `k`, a series `g_k(y, z_k)` in the variables `y` and `z_k` only that is regular in `z_k`.
Then `K{y, z}/I` is a finite `K{y}`-module. Proof: induction on `n`; Weierstrass division by the
image of `g_{n-1}` makes `K{y, z}/I` finite over `K{y, z_0, …, z_{n-2}}/I'` (`I'` the contraction),
which contains the remaining `g_k`. -/
theorem finite_of_regular {σ : Type*} [Finite σ] (n : ℕ) (I : Ideal (convPS K (σ ⊕ Fin n)))
    (g : Fin n → convPS K (Option σ)) (s : Fin n → ℕ)
    (hg : ∀ k, IsRegularY (g k : MvPowerSeries (Option σ) K) (s k))
    (hgI : ∀ k, renameConv (K := K) (optEmb k) (g k) ∈ I) :
    ((Ideal.Quotient.mk I).comp
      (renameConv (K := K) (Function.Embedding.inl (α := σ) (β := Fin n)))).Finite := by
  induction n with
  | zero =>
    refine RingHom.Finite.of_surjective _ ((Ideal.Quotient.mk_surjective).comp ?_)
    have : (Function.Embedding.inl (α := σ) (β := Fin 0)) =
        (Equiv.sumEmpty σ (Fin 0)).symm.toEmbedding := by
      ext a; rfl
    rw [this]
    exact renameConv_equiv_surjective _
  | succ n ih =>
    set ιB := renameConv (K := K) (castSuccEmb σ n) with hιB
    set I' := I.comap ιB with hI'
    -- the remaining series lie in `I'`
    have hgI' : ∀ k : Fin n, renameConv (K := K) (optEmb k) (g (Fin.castSucc k)) ∈ I' := by
      intro k
      show ιB _ ∈ I
      rw [hιB, renameConv_renameConv]
      convert hgI (Fin.castSucc k) using 2
      exact renameConv_congr (fun o => by cases o <;> rfl)
    have h2 := ih I' (fun k => g (Fin.castSucc k)) (fun k => s (Fin.castSucc k))
      (fun k => hg _) hgI'
    -- step 1: `K{y, z}/I` is finite over `K{y, z_0, …, z_{n-1}}`
    set e := lastEquiv σ n with he
    set Io := I.comap (renameConv (K := K) e.toEmbedding) with hIo
    set go := renameConv (K := K) (Function.Embedding.optionMap
      (Function.Embedding.inl (α := σ) (β := Fin n))) (g (Fin.last n)) with hgo
    have hgoI : go ∈ Io := by
      show renameConv _ (renameConv _ _) ∈ I
      rw [renameConv_renameConv]
      convert hgI (Fin.last n) using 2
      exact renameConv_congr (fun o => by cases o <;> rfl)
    have hreg : IsRegularY (go : MvPowerSeries (Option (σ ⊕ Fin n)) K) (s (Fin.last n)) :=
      isRegularY_rename_optionMap _ _ _ (hg _)
    have h1 := finite_mk_comp_of_regular_mem hgoI hreg
    have hq : (Ideal.quotientMap I (renameConv (K := K) e.toEmbedding) le_rfl).Finite :=
      RingHom.Finite.of_surjective _ (Ideal.quotientMap_surjective
        (renameConv_equiv_surjective e))
    have h3 : ((Ideal.Quotient.mk I).comp ιB).Finite := by
      have := hq.comp h1
      rw [← RingHom.comp_assoc, Ideal.quotientMap_comp_mk, RingHom.comp_assoc,
        renameConv_comp] at this
      convert this using 2
      exact renameConv_congr (fun o => by rcases o with a | j <;> rfl)
    -- step 3: compose
    have h4 : (Ideal.quotientMap I ιB le_rfl).Finite := by
      apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk I')
      rw [Ideal.quotientMap_comp_mk]
      exact h3
    have := h4.comp h2
    rw [← RingHom.comp_assoc, Ideal.quotientMap_comp_mk, RingHom.comp_assoc, hιB,
      renameConv_comp] at this
    convert this using 2
    exact renameConv_congr (fun a => rfl)

/-- The coefficient of `Y^m` in `f(0, Y)`. -/
theorem coeff_single_none_eq {σ : Type*} (f : MvPowerSeries (Option σ) K) (m : ℕ) :
    coeff (Finsupp.single none m) f = PowerSeries.coeff m
      (PowerSeries.map (constantCoeff (σ := σ) (R := K)) (optionEquivLeft σ K f)) := by
  classical
  rw [PowerSeries.coeff_map, ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_optionEquivLeft]
  congr 1

/-- **A monic polynomial in `z_k` over convergent series is regular.** If
`b_0, …, b_d` are series in `y` with `b_d(0) = 1`, then
`∑_{j ≤ d} b_j(y) (x_k + Y)^j` is regular in `Y` (its value at `y = 0` is the nonzero polynomial
`∑ b_j(0) (x_k + Y)^j`, which becomes `∑ b_j(0) Y^j` after `Y ↦ Y - x_k`). -/
theorem exists_isRegularY_of_monic {σ : Type*} (b : ℕ → MvPowerSeries σ K) (xk : K) (d : ℕ)
    (hbd : constantCoeff (b d) = 1) :
    ∃ s, IsRegularY (∑ j ∈ Finset.range (d + 1),
      rename (Function.Embedding.some (α := σ)) (b j) * (C xk + X none) ^ j) s := by
  classical
  set f : MvPowerSeries (Option σ) K := ∑ j ∈ Finset.range (d + 1),
    rename (Function.Embedding.some (α := σ)) (b j) * (C xk + X none) ^ j with hf
  set Q : Polynomial K := ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (constantCoeff (b j)) * (Polynomial.C xk + Polynomial.X) ^ j with hQ
  have hπ : PowerSeries.map (constantCoeff (σ := σ) (R := K)) (optionEquivLeft σ K f) =
      (Q : PowerSeries K) := by
    simp only [hf, hQ, map_sum, map_mul, map_pow, map_add, optionEquivLeft_rename_some,
      optionEquivLeft_C, optionEquivLeft_X_none, PowerSeries.map_C, PowerSeries.map_X,
      constantCoeff_C]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
  have hcomp : Q.comp (Polynomial.X - Polynomial.C xk) = ∑ j ∈ Finset.range (d + 1),
      Polynomial.C (constantCoeff (b j)) * Polynomial.X ^ j := by
    simp only [hQ, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, add_sub_cancel]
  have hQ0 : Q ≠ 0 := by
    intro h0
    have h1 := congrArg (fun P : Polynomial K => P.coeff d) hcomp
    simp only [h0, Polynomial.zero_comp, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow] at h1
    rw [Finset.sum_ite_eq, if_pos (Finset.self_mem_range_succ d), hbd] at h1
    exact zero_ne_one h1
  have hc : ∀ m, coeff (Finsupp.single none m) f = Q.coeff m := fun m => by
    rw [coeff_single_none_eq, hπ, Polynomial.coeff_coe]
  have hex : ∃ m, Q.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ0 (Polynomial.ext fun m => by simp [h m])
  refine ⟨Nat.find hex, fun m hm => ?_, ?_⟩
  · rw [hc]
    by_contra h
    exact Nat.find_min hex hm h
  · rw [hc]
    exact Nat.find_spec hex

end Finite

/-! ## 2. Rückert's Nullstellensatz for germs, 4. equidimensionality of germs -/

section Germs

variable [CompleteSpace K] [IsAlgClosed K]

/-- **Analytic Nullstellensatz for germs (2)** (proved via `mem_radical_span_of_vanish`: on a small
polydisc the affinoid Nullstellensatz applies; classically Rückert, see Grauert-Remmert, *Coherent
analytic sheaves*, §3.2, and BGR §5.2.6 / §7.1.2 for the non-archimedean case over an algebraically
closed complete field). For convergent series `f_1, …, f_k` centred at `p`, restricted at radius
`r`, the germ ideal at `p` of their common zero set in `B(p, r)` is the radical of the ideal they
generate in `K{x - p}`.

`⊇`: each `f_i` vanishes on the zero set, and germ ideals are radical (a series whose power
vanishes near `p` vanishes near `p`). `⊆` is Rückert's Nullstellensatz: `K{x - p}` is a
Noetherian local ring (`convPS_isNoetherianRing_of_finite`, `convPS_isLocalRing`), Noether
normalisation by Weierstrass preparation (`Rigid.exists_weights_regular`, `Rigid.exists_division`)
reduces to a prime `𝔭 ⊇ (f)` finite over `K{x_1, …, x_d}`, and a series not in `𝔭` has a
nonvanishing norm on the finite branched cover, hence does not vanish identically near `p` on
`V(𝔭)`. Edge cases: `k = 0` (both sides `⊥`, identity theorem; this needs `hK`), `σ` empty (`K{x} =
K`). -/
theorem germIdeal_zeroSet_eq_radical (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1) {σ : Type*} [Fintype σ]
    (p : σ → K) {k : ℕ} (f : Fin k → convPS K σ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ i, IsRestricted (fun _ => r) (f i : MvPowerSeries σ K)) :
    germIdeal p {x | x ∈ polydisc p (fun _ => r) ∧
        ∀ i, evalPS (f i : MvPowerSeries σ K) (x - p) = 0} =
      (Ideal.span (Set.range f)).radical := by
  apply le_antisymm
  · rw [germIdeal, Ideal.span_le]
    rintro g ⟨s, hs, hgs, hv⟩
    exact mem_radical_span_of_vanish hK p f hr hf g hs hgs fun x hx hxf =>
      hv x ⟨fun i => (hx i).trans (min_le_left _ _), hxf⟩
        (fun i => (hx i).trans (min_le_right _ _))
  · rw [(germIdeal_isRadical p _).radical_le_iff, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_germIdeal_of_vanish p _ (f i) r hr (hf i) fun x hx _ => hx.2 i

/-- **Equidimensionality of the germs of an irreducible affinoid (4)** (proved by an elementary
argument in `germDim_eq_of_minimal_centred`, avoiding excellence; classically Conrad,
*Irreducible components of rigid spaces*, Theorem 1.1.3 (affinoid algebras and their analytic
local rings are excellent) and §2.1; Matsumura, *Commutative ring theory*, Theorem 31.7 (Ratliff):
a universally catenary local domain is formally equidimensional). Let `𝔔` be a prime of the Tate
algebra `K⟨(x - c)/ρ⟩` and `p ∈ V(𝔔)`. Every irreducible germ of `V(𝔔)` at `p` (a minimal prime of
its germ ideal) has dimension `dim K⟨(x - c)/ρ⟩/𝔔`.

Proof sketch: the analytic local ring `O = K{x - p}/𝔔 K{x - p}` has completion the completion of
the local ring of the domain `A = K⟨(x - c)/ρ⟩/𝔔` at the maximal ideal of `p`; `A` is excellent,
so this completion is equidimensional of dimension `dim A` (Ratliff, `A` universally catenary),
and `O → Ô` is faithfully flat, so `dim O/𝔭 = dim A` for every minimal prime `𝔭` of `O`. By the
Nullstellensatz (2) the germ ideal of `V(𝔔)` at `p` is the radical of `𝔔 K{x - p}` (`O` is
reduced, being excellent and reduced), with the same minimal primes. `Rigid.exists_germ_component`
is the existence of one such germ; the statement is about all of them. -/
theorem germDim_eq_of_minimal_prime (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1) {m : ℕ} (c : Fin m → K)
    (ρ : Fin m → ℝ) (hρ : IsRadius K ρ) (𝔔 : Ideal (polydiscRing K ρ)) (h𝔔 : 𝔔.IsPrime)
    (p : Fin m → K) (hp : p ∈ anZeroAt c ρ 𝔔) :
    ∀ 𝔭 ∈ (germIdeal p (anZeroAt c ρ 𝔔)).minimalPrimes,
      germDim 𝔭 = ringKrullDim (polydiscRing K ρ ⧸ 𝔔) := by
  intro 𝔭 h𝔭
  obtain ⟨𝔔', h𝔔', hV, hdim⟩ := exists_translate c p hρ 𝔔 h𝔔 hp.1
  rw [hV] at hp h𝔭
  rw [← hdim]
  exact germDim_eq_of_minimal_centred hK p hρ 𝔔' h𝔔' hp 𝔭 h𝔭

end Germs

/-! ## 1. The smooth locus over a finite extension of `k_∞` -/

section Smooth

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki]

/-- Coefficients of a product of power series with coefficients in a subfield `F` lie in `F`. -/
theorem coeff_mul_mem {σ : Type*} (F : Subfield Ki) {f g : MvPowerSeries σ Ki}
    (hf : ∀ e, MvPowerSeries.coeff e f ∈ F) (hg : ∀ e, MvPowerSeries.coeff e g ∈ F) :
    ∀ e, MvPowerSeries.coeff e (f * g) ∈ F := fun e => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact F.sum_mem fun p _ => F.mul_mem (hf _) (hg _)

theorem coeff_prod_mem {σ ι : Type*} (F : Subfield Ki) (s : Finset ι) (f : ι → MvPowerSeries σ Ki)
    (hf : ∀ i ∈ s, ∀ e, MvPowerSeries.coeff e (f i) ∈ F) :
    ∀ e, MvPowerSeries.coeff e (∏ i ∈ s, f i) ∈ F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro e
    rw [Finset.prod_empty, MvPowerSeries.coeff_one]
    split_ifs
    · exact F.one_mem
    · exact F.zero_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_mem F (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Geometrically integral components with generators over a finite extension** (derived from
the shared leaf `exists_geomComponents_radii`, `Infra/RigidComponents.lean`, opus-zpl-f7j; Conrad, *Irreducible components of rigid spaces*, Lemma 3.3.1(2) and Theorem 3.4.2,
with Kiehl's excellence of affinoid algebras). Let `S = V(H) ⊆ B(c, η)` be cut out by restricted
series with coefficients in a finite extension `L` of `k_∞`. Then `S = T_1 ∪ ⋯ ∪ T_n` with
`T_j = V(G_j)`, where each `G_j` is a finite set of restricted series with coefficients in a
finite extension of `k_∞`, and
* `T_j` is nonempty and not contained in `T_k` for `k ≠ j` (irredundance);
* `G_j` generates the ideal of all restricted series over `Ki` vanishing on `T_j`;
* `T_j` is geometrically irreducible: if finitely many restricted series over `Ki` have no common
  nonvanishing point on `T_j`, one of them vanishes on `T_j`;
* the identity theorem holds on `T_j`: a restricted series vanishing on `T_j` near one of its
  points vanishes on `T_j`;
* every irreducible germ of `T_j` at each of its points has dimension `d_j`.

Proof (literature). Let `A = L⟨(y - c)/η⟩/(H)`. `L` has a finite `p`-basis (`k_∞ = 𝔽_q((1/θ))`),
so by Conrad, Lemma 3.3.1(2), there is a finite purely inseparable `L'/L` with `(A ⊗ L')_red`
geometrically reduced, and by Conrad, Theorem 3.4.2 (with Lemma 3.4.1), after a further finite
separable extension the irreducible components `Sp(A_j)` of `(A ⊗ L')_red` are geometrically
irreducible; so `A_j ⊗̂ Ki = Ki⟨(y - c)/η⟩/𝔓_j` with `𝔓_j` prime, generated by `L'`-rational
series `G_j` (Noetherian). `I(T_j) = 𝔓_j` (affinoid Nullstellensatz, BGR 7.1.2/3), giving the
generation and irreducibility clauses and irredundance (irredundance of minimal primes). The
identity theorem: `Ki⟨(y - c)/η⟩/𝔓_j` is a domain, injecting into its analytic local ring at a
point `y` (Krull's intersection theorem) whose kernel-free image contains the germ of `f`; the
germ of `f` lies in `rad(𝔓_j K{x - y})` by `germIdeal_zeroSet_eq_radical` (2), and
`𝔓_j K{x - y}` is radical (excellence). The dimension clause is `germDim_eq_of_minimal_prime` (4)
with `d_j = dim Ki⟨(y - c)/η⟩/𝔓_j`. -/
theorem exists_geomComponents {σ : Type} [Fintype σ] (c : σ → RatFunc Fq) (η : ℝ)
    (hη : ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = η)
    (H : Finset (MvPowerSeries σ Ki)) (hHr : ∀ h ∈ H, IsRestricted (fun _ => η) h)
    (hHL : IsOverFiniteKinf Fq Ki (coeffSet (H : Set (MvPowerSeries σ Ki)))) :
    ∃ (n : ℕ) (G : Fin n → Finset (MvPowerSeries σ Ki)) (d : Fin n → ℕ),
      anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (H : Set _) =
        ⋃ j, anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (G j : Set (MvPowerSeries σ Ki)) ∧
      ∀ j, (∀ g ∈ G j, IsRestricted (fun _ => η) g) ∧
        IsOverFiniteKinf Fq Ki (coeffSet (G j : Set (MvPowerSeries σ Ki))) ∧
        (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (G j : Set (MvPowerSeries σ Ki))).Nonempty ∧
        (∀ k, k ≠ j → ¬ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
            (G j : Set (MvPowerSeries σ Ki)) ⊆
          anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
            (G k : Set (MvPowerSeries σ Ki))) ∧
        (∀ f : MvPowerSeries σ Ki, IsRestricted (fun _ => η) f →
          (∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
              (G j : Set (MvPowerSeries σ Ki)),
            evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) →
          ∃ t ∈ Ideal.span {t : IsRestricted.subring (R := Ki) (fun _ : σ => η) |
              (t : MvPowerSeries σ Ki) ∈ G j}, (t : MvPowerSeries σ Ki) = f) ∧
        (∀ F : Finset (MvPowerSeries σ Ki), (∀ f ∈ F, IsRestricted (fun _ => η) f) →
          (∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
              (G j : Set (MvPowerSeries σ Ki)),
            ∃ f ∈ F, evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) →
          ∃ f ∈ F, ∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
              (G j : Set (MvPowerSeries σ Ki)),
            evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) ∧
        (∀ f : MvPowerSeries σ Ki, IsRestricted (fun _ => η) f →
          ∀ y ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
              (G j : Set (MvPowerSeries σ Ki)), ∀ r : ℝ, 0 < r →
          (∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
              (G j : Set (MvPowerSeries σ Ki)), z ∈ polydisc y (fun _ => r) →
            evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) →
          ∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
              (G j : Set (MvPowerSeries σ Ki)),
            evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) ∧
        (∀ y ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
              (G j : Set (MvPowerSeries σ Ki)),
          ∀ 𝔮 ∈ (germIdeal y (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
              (G j : Set (MvPowerSeries σ Ki)))).minimalPrimes, germDim 𝔮 = d j) := by
  exact exists_geomComponents_radii c (fun _ => η) (fun _ => hη) H hHr hHL

/-- **A Jacobian minor of a geometrically integral component** (proved from the leaf
`exists_frobenius_generators` (proved) of `Infra/RigidJacobian`,
via `exists_jacobian_minor_generic` (generic part) and `jacobian_rows_of_minor` (pointwise part,
proved); the
Jacobian criterion for affinoid algebras, BGR §7.3 / Kiehl, with generic regularity of the
excellent domain `Ki⟨(y - c)/η⟩/𝔓`, Conrad, Theorem 1.1.3 and §2.2). Let `T = V(G) ⊆ B(c, η)` be
nonempty, `G` finitely many restricted series over a finite extension of `k_∞` generating the
ideal of restricted series vanishing on `T`, `T` geometrically irreducible, with all irreducible
germs of dimension `d`. Then there is a restricted series `m` over a finite extension of `k_∞`, not
vanishing identically on `T`, such that at every `y ∈ T` with `m(y) ≠ 0` the germ ideal of `T`
at `y` contains `k = card σ - d` series vanishing at `y` with linearly independent differentials.

Proof (literature). `𝔓 = (G)` is prime (irreducibility) and `A = Ki⟨(y - c)/η⟩/𝔓` is a domain of
dimension `d` (`germDim_eq_of_minimal_prime` (4)). `A` is excellent over the perfect field `Ki`,
so its regular locus is a nonempty Zariski open subset, and at a regular point `y` the rank of the
Jacobian matrix `(∂g/∂y_i)(y)`, `g ∈ G`, is `card σ - d` (Jacobian criterion, via the completed
local ring `Ki⟦x - y⟧/𝔓`). Let `m` be a `(card σ - d)`-minor not in `𝔓`: its coefficients lie in
the field generated by those of `G` (partial derivatives of restricted series are restricted).
At `y ∈ T` with `m(y) ≠ 0` the corresponding `g ∈ G`, recentred at `y` (Taylor expansion), lie in
the germ ideal, vanish at `y` and have the rows of the minor as differentials. -/
theorem exists_jacobian_minor {σ : Type} [Fintype σ] (c : σ → RatFunc Fq) (η : ℝ)
    (hη : ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = η)
    (G : Finset (MvPowerSeries σ Ki)) (d : ℕ) (hGr : ∀ g ∈ G, IsRestricted (fun _ => η) g)
    (hGL : IsOverFiniteKinf Fq Ki (coeffSet (G : Set (MvPowerSeries σ Ki))))
    (hne : (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
      (G : Set (MvPowerSeries σ Ki))).Nonempty)
    (hgen : ∀ f : MvPowerSeries σ Ki, IsRestricted (fun _ => η) f →
      (∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (G : Set (MvPowerSeries σ Ki)),
        evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) →
      ∃ t ∈ Ideal.span {t : IsRestricted.subring (R := Ki) (fun _ : σ => η) |
          (t : MvPowerSeries σ Ki) ∈ G}, (t : MvPowerSeries σ Ki) = f)
    (hirr : ∀ F : Finset (MvPowerSeries σ Ki), (∀ f ∈ F, IsRestricted (fun _ => η) f) →
      (∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (G : Set (MvPowerSeries σ Ki)),
        ∃ f ∈ F, evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) →
      ∃ f ∈ F, ∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (G : Set (MvPowerSeries σ Ki)),
        evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0)
    (hdim : ∀ y ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (G : Set (MvPowerSeries σ Ki)),
      ∀ 𝔮 ∈ (germIdeal y (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (G : Set (MvPowerSeries σ Ki)))).minimalPrimes, germDim 𝔮 = d) :
    ∃ m : MvPowerSeries σ Ki, IsRestricted (fun _ => η) m ∧
      IsOverFiniteKinf Fq Ki (coeffSet ({m} : Set (MvPowerSeries σ Ki))) ∧
      (∃ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (G : Set (MvPowerSeries σ Ki)),
        evalPS m (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) ≠ 0) ∧
      ∀ y ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (G : Set (MvPowerSeries σ Ki)),
        evalPS m (y - fun a => algebraMap (RatFunc Fq) Ki (c a)) ≠ 0 →
        ∃ (k : ℕ) (g : Fin k → convPS Ki σ), k + d = Fintype.card σ ∧
          (∀ i, g i ∈ germIdeal y (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a))
            (fun _ => η) (G : Set (MvPowerSeries σ Ki)))) ∧
          (∀ i, MvPowerSeries.constantCoeff (g i : MvPowerSeries σ Ki) = 0) ∧
          LinearIndependent Ki (fun i => fun j : σ =>
            MvPowerSeries.coeff (Finsupp.single j 1) (g i : MvPowerSeries σ Ki)) := by
  classical
  have hηpos : 0 < η := by
    obtain ⟨a, ha, hna⟩ := hη
    rw [← hna]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr ha)
  obtain ⟨k, r, s, hkd, hrG, z, hz, hmz⟩ :=
    exists_jacobian_minor_generic c η hη G d hGr hne hgen hirr hdim
  refine ⟨jacMinor r s, isRestricted_jacMinor hηpos r s fun i => hGr _ (hrG i), ?_,
    ⟨z, hz, hmz⟩, ?_⟩
  · obtain ⟨t, ht, hsub⟩ := hGL
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨m', hm', e, rfl⟩
    rw [Set.mem_singleton_iff] at hm'
    subst hm'
    exact coeff_jacMinor_mem (Subfield.closure _).toSubring r s
      (fun i e' => hsub ⟨r i, hrG i, e', rfl⟩) e
  · intro y hy hmy
    have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
    obtain ⟨g, hg1, hg2, hg3⟩ := jacobian_rows_of_minor
      (fun a => algebraMap (RatFunc Fq) Ki (c a)) hηpos
      (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
        (G : Set (MvPowerSeries σ Ki))) r s
      (fun i => hGr _ (hrG i)) (fun i z hz => hz.2 _ (hrG i)) y hy hy.1 hmy
    exact ⟨k, g, hkd, hg1, hg2, hg3⟩

/-- **The smooth locus (1)** (proved from `exists_geomComponents` and `exists_jacobian_minor`,
both proved with exact statements; the Jacobian criterion for affinoids, BGR §7.3 and Conrad,
*Irreducible components of rigid spaces*, Lemma 3.3.1(2) and §3.4). Let `S = V(H)` be the zero set
in the `k`-rational polydisc `B(c, η)`, `η ∈ |k^×|`, of finitely many restricted series whose
coefficients lie in a finite extension of `k_∞`. There are finitely many restricted series `H₁`,
again with coefficients in a finite extension of `k_∞`, such that every point of `S ∖ V(H ∪ H₁)`
is a smooth point of `S` (`IsSmoothAt`, of some dimension) and `S ∖ V(H ∪ H₁)` is dense in `S`.

Proof sketch: let `L ⊆ Ki` be a finite extension of `k_∞` containing the coefficients and
`A = L⟨(y - c)/η⟩/(H)`. After a finite purely inseparable extension `L'/L` the reduced quotient
`A_red ⊗ L'` is geometrically reduced (Conrad, Lemma 3.3.1(2); `k_∞` is a local field, so `L` has
a finite `p`-basis), so `A_red ⊗̂ Ki` is the reduced quotient of `A ⊗̂ Ki`, with ideal generated
by `L'`-rational series `P_1, …, P_t`. On the irreducible component of dimension `s'` through a
point `y` the Jacobian criterion says `y` is smooth iff the `(N - s')`-minors of `(∂P_i/∂y_j)` do
not all vanish at `y` modulo the ideals of the other components; `H₁` is the finite set of these
minors multiplied by equations of the other components (all over a finite extension of `L'`, the
components being defined over a finite separable extension, Conrad, Lemma 3.4.1 and Theorem
3.4.2). At such `y`, the analytic implicit function theorem (`Infra/RigidIFT.lean`) and the
Nullstellensatz (2) give `IsSmoothAt S y s'`. Density: the non-smooth locus contains no
irreducible component (the smooth locus of a reduced affinoid over an algebraically closed field
is Zariski dense), and a proper Zariski closed subset of an irreducible affinoid has empty interior
in the canonical topology (identity theorem). Edge cases: `H = ∅` (`S` is the polydisc, smooth of
dimension `card σ` everywhere; `H₁ = {1}`), `S = ∅`.

Lean proof (opus-zpl-f7i). Components `T_j = V(G_j)` from `exists_geomComponents`, a Jacobian
minor `m_j` for each from `exists_jacobian_minor`, and separators `g_{j,k} ∈ G_k` not vanishing
identically on `T_j` (`k ≠ j`, irredundance). `H₁ = {h_j}`, `h_j = m_j ∏_{k ≠ j} g_{j,k}`.
Smoothness: at `y ∈ S` with `h_j(y) ≠ 0`, `y` lies on `T_j` only, so the germ of `S` at `y` is that
of `T_j`, and `SmoothLocus.isSmoothAt_of_jacobian` applies. Density: if `h_j` vanished on `S` near
`y ∈ T_j`, it would vanish on `T_j` (identity theorem), so one factor would vanish on `T_j`
(geometric irreducibility), contradicting the choice of `m_j` and the separators. -/
theorem exists_smooth_dense {σ : Type} [Fintype σ] (c : σ → RatFunc Fq) (η : ℝ)
    (hη : ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = η)
    (H : Finset (MvPowerSeries σ Ki)) (hHr : ∀ h ∈ H, IsRestricted (fun _ => η) h)
    (hHL : IsOverFiniteKinf Fq Ki (coeffSet (H : Set (MvPowerSeries σ Ki)))) :
    ∃ H₁ : Finset (MvPowerSeries σ Ki), (∀ h ∈ H₁, IsRestricted (fun _ => η) h) ∧
      IsOverFiniteKinf Fq Ki (coeffSet (H₁ : Set (MvPowerSeries σ Ki))) ∧
      anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (H : Set _) ⊆
        closure (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (H : Set _) \
          anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) ((H : Set (MvPowerSeries σ Ki)) ∪ H₁)) ∧
      ∀ y ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (H : Set _) \
          anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) ((H : Set (MvPowerSeries σ Ki)) ∪ H₁),
        ∃ s' : ℕ, IsSmoothAt
          (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (H : Set _)) y s' := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  obtain ⟨n, G, d, hSG, hG⟩ := exists_geomComponents c η hη H hHr hHL
  set c' : σ → Ki := fun a => algebraMap (RatFunc Fq) Ki (c a) with hc'
  set S := anSetAt c' (fun _ => η) (H : Set (MvPowerSeries σ Ki)) with hS
  set T : Fin n → Set (σ → Ki) := fun j => anSetAt c' (fun _ => η) (G j : Set _) with hT
  have hm : ∀ j, ∃ m : MvPowerSeries σ Ki, IsRestricted (fun _ => η) m ∧
      IsOverFiniteKinf Fq Ki (coeffSet ({m} : Set (MvPowerSeries σ Ki))) ∧
      (∃ z ∈ T j, evalPS m (z - c') ≠ 0) ∧
      ∀ y ∈ T j, evalPS m (y - c') ≠ 0 →
        ∃ (k : ℕ) (g : Fin k → convPS Ki σ), k + d j = Fintype.card σ ∧
          (∀ i, g i ∈ germIdeal y (T j)) ∧
          (∀ i, MvPowerSeries.constantCoeff (g i : MvPowerSeries σ Ki) = 0) ∧
          LinearIndependent Ki (fun i => fun j : σ =>
            MvPowerSeries.coeff (Finsupp.single j 1) (g i : MvPowerSeries σ Ki)) := fun j =>
    exists_jacobian_minor c η hη (G j) (d j) (hG j).1 (hG j).2.1 (hG j).2.2.1 (hG j).2.2.2.2.1
      (hG j).2.2.2.2.2.1 (hG j).2.2.2.2.2.2.2
  choose m hmr hmL hmne hmjac using hm
  -- separators: `gs j k ∈ G k` does not vanish identically on `T j` (`k ≠ j`), `gs j j = 1`
  have hsep : ∀ j k : Fin n, ∃ g : MvPowerSeries σ Ki, (k = j → g = 1) ∧
      (k ≠ j → g ∈ G k ∧ ∃ z ∈ T j, evalPS g (z - c') ≠ 0) := by
    intro j k
    by_cases hkj : k = j
    · exact ⟨1, fun _ => rfl, fun h => absurd hkj h⟩
    · obtain ⟨z, hzj, hzk⟩ := Set.not_subset.mp ((hG j).2.2.2.1 k hkj)
      have : ∃ g ∈ G k, evalPS g (z - c') ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hzk ⟨hzj.1, hcon⟩
      obtain ⟨g, hgk, hgz⟩ := this
      exact ⟨g, fun h => absurd h hkj, fun _ => ⟨hgk, z, hzj, hgz⟩⟩
  choose gs hgs1 hgs2 using hsep
  have hgsr : ∀ j k, IsRestricted (fun _ => η) (gs j k) := fun j k => by
    by_cases hkj : k = j
    · rw [hgs1 j k hkj]; exact isRestricted_one _
    · exact (hG k).1 _ (hgs2 j k hkj).1
  set h : Fin n → MvPowerSeries σ Ki := fun j => m j * ∏ k, gs j k with hh
  have hhr : ∀ j, IsRestricted (fun _ => η) (h j) := fun j =>
    IsRestricted.mul (hmr j) (SmoothLocus.evalPS_prod_of_isRestricted Finset.univ (gs j)
      (fun k _ => hgsr j k) 0 (fun i => by
        obtain ⟨a, ha, hna⟩ := hη; rw [Pi.zero_apply, norm_zero, ← hna]; exact norm_nonneg _)).1
  have hev : ∀ j, ∀ z ∈ polydisc c' (fun _ => η),
      evalPS (h j) (z - c') = evalPS (m j) (z - c') * ∏ k, evalPS (gs j k) (z - c') := by
    intro j z hz
    have hz' : ∀ i, ‖(z - c') i‖ ≤ η := fun i => hz i
    obtain ⟨h1, h2⟩ := SmoothLocus.evalPS_prod_of_isRestricted Finset.univ (gs j)
      (fun k _ => hgsr j k) (z - c') hz'
    rw [hh, evalPS_mul_of_isRestricted (hmr j) h1 _ hz', h2]
  have hTS : ∀ j, T j ⊆ S := fun j z hz => by
    rw [hSG]; exact Set.mem_iUnion.mpr ⟨j, hz⟩
  refine ⟨Finset.univ.image h, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg
    exact hhr j
  · -- coefficients over one finite extension of `k_∞`
    have hG' := fun j => (hG j).2.1
    choose s hs hsub using hG'
    choose t ht htsub using hmL
    refine ⟨Finset.univ.biUnion fun j => s j ∪ t j, fun x hx => ?_, ?_⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp hj with h' | h'
      · exact hs j x h'
      · exact ht j x h'
    · set F := Subfield.closure ((kinf Fq Ki : Set Ki) ∪
        ((Finset.univ.biUnion fun j => s j ∪ t j : Finset Ki) : Set Ki)) with hF
      have hmono : ∀ j, Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (s j : Set Ki)) ≤ F ∧
          Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (t j : Set Ki)) ≤ F := fun j =>
        ⟨Subfield.closure_mono (Set.union_subset_union_right _ (fun x hx => by
          simp only [Finset.coe_biUnion, Finset.coe_union, Set.mem_iUnion, Finset.mem_coe]
          exact ⟨j, Finset.mem_univ _, Set.mem_union_left _ hx⟩)),
        Subfield.closure_mono (Set.union_subset_union_right _ (fun x hx => by
          simp only [Finset.coe_biUnion, Finset.coe_union, Set.mem_iUnion, Finset.mem_coe]
          exact ⟨j, Finset.mem_univ _, Set.mem_union_right _ hx⟩))⟩
      have hmc : ∀ j e, MvPowerSeries.coeff e (m j) ∈ F := fun j e =>
        (hmono j).2 (htsub j ⟨m j, rfl, e, rfl⟩)
      have hgc : ∀ j k e, MvPowerSeries.coeff e (gs j k) ∈ F := fun j k e => by
        by_cases hkj : k = j
        · rw [hgs1 j k hkj, MvPowerSeries.coeff_one]
          split_ifs
          · exact F.one_mem
          · exact F.zero_mem
        · exact (hmono k).1 (hsub k ⟨gs j k, (hgs2 j k hkj).1, e, rfl⟩)
      rintro x ⟨g, hg, e, rfl⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg
      exact coeff_mul_mem F (hmc j) (coeff_prod_mem F Finset.univ (gs j)
        (fun k _ => hgc j k)) e
  · -- density
    intro y hy
    have hy' := hy
    rw [hSG] at hy'
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy'
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hvan : ∀ z ∈ T j, z ∈ polydisc y (fun _ => ε / 2) → evalPS (h j) (z - c') = 0 := by
      intro z hz hzy
      by_contra hne
      have hzn : z ∈ S \ anSetAt c' (fun _ => η)
          ((H : Set (MvPowerSeries σ Ki)) ∪ ((Finset.univ.image h : Finset _) : Set _)) :=
        ⟨hTS j hz, fun hz' => hne (hz'.2 (h j) (Or.inr (by simp)))⟩
      have h1 := hcon z hzn
      have h2 : dist y z ≤ ε / 2 := (dist_pi_le_iff (half_pos hε).le).mpr fun i => by
        rw [dist_eq_norm, norm_sub_rev]; exact hzy i
      linarith
    have hall := (hG j).2.2.2.2.2.2.1 (h j) (hhr j) y hyj (ε / 2) (half_pos hε) hvan
    obtain ⟨f, hfF, hf⟩ := (hG j).2.2.2.2.2.1 (insert (m j) (Finset.univ.image (gs j)))
      (fun f hf => by
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact hmr j
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hf; exact hgsr j k)
      (fun z hz => by
        have := hall z hz
        rw [hev j z hz.1, mul_eq_zero, Finset.prod_eq_zero_iff] at this
        rcases this with h0 | ⟨k, -, hk⟩
        · exact ⟨m j, Finset.mem_insert_self _ _, h0⟩
        · exact ⟨gs j k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            hk⟩)
    rcases Finset.mem_insert.mp hfF with rfl | hfF
    · obtain ⟨z, hz, hz0⟩ := hmne j
      exact hz0 (hf z hz)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hfF
      by_cases hkj : k = j
      · obtain ⟨z, hz⟩ := (hG j).2.2.1
        have := hf z hz
        rw [hgs1 j k hkj, evalPS_one_series] at this
        exact one_ne_zero this
      · obtain ⟨-, z, hz, hz0⟩ := hgs2 j k hkj
        exact hz0 (hf z hz)
  · -- smoothness
    rintro y ⟨hyS, hyn⟩
    have hex : ∃ j, evalPS (h j) (y - c') ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hyn ⟨hyS.1, fun g hg => ?_⟩
      rcases hg with hg | hg
      · exact hyS.2 g hg
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg
        exact hcon j
    obtain ⟨j, hj⟩ := hex
    rw [hev j y hyS.1, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hj
    obtain ⟨hmy, hgy⟩ := hj
    have hyk : ∀ k, k ≠ j → y ∉ T k := fun k hkj hyk =>
      hgy k (Finset.mem_univ _) (hyk.2 _ (hgs2 j k hkj).1)
    have hyj : y ∈ T j := by
      have hy' := hyS
      rw [hSG] at hy'
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy'
      by_cases hkj : k = j
      · exact hkj ▸ hk
      · exact absurd hk (hyk k hkj)
    set O : Set (σ → Ki) := (⋃ k : {k // k ≠ j}, T k)ᶜ with hO
    have hOo : IsOpen O := (isClosed_iUnion_of_finite fun k : {k // k ≠ j} =>
      SmoothLocus.isClosed_anSetAt c' η _ fun g hg => (hG k.1).1 g hg).isOpen_compl
    have hyO : y ∈ O := fun h' => by
      obtain ⟨⟨k, hk⟩, hy'⟩ := Set.mem_iUnion.mp h'
      exact hyk k hk hy'
    obtain ⟨r₀, hr₀, hsub⟩ := SmoothLocus.exists_polydisc_subset hOo hyO
    have hSO : S ∩ O ⊆ T j := fun z hz => by
      have hz' := hz.1
      rw [hSG] at hz'
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz'
      by_cases hkj : k = j
      · exact hkj ▸ hk
      · exact absurd (Set.mem_iUnion.mpr ⟨⟨k, hkj⟩, hk⟩) hz.2
    have hgerm : germIdeal y S = germIdeal y (T j) := by
      apply le_antisymm
      · rw [← SmoothLocus.germIdeal_inter_eq y S O hr₀ hsub,
          ← SmoothLocus.germIdeal_inter_eq y (T j) O hr₀ hsub]
        exact germIdeal_antitone y (Set.inter_subset_inter_left _ (hTS j))
      · rw [← SmoothLocus.germIdeal_inter_eq y S O hr₀ hsub]
        exact germIdeal_antitone y hSO
    obtain ⟨k, g, hkd, hgI, h0, hlin⟩ := hmjac j y hyj hmy
    refine ⟨d j, SmoothLocus.isSmoothAt_of_jacobian (exists_norm_pos_lt_one_of_cinfField Fq Ki)
      S y (d j) k hkd g (fun i => hgerm ▸ hgI i) h0 hlin (germIdeal_ne_top y S hyS) ?_⟩
    rw [hgerm]
    exact (hG j).2.2.2.2.2.2.2 y hyj

end Smooth

end

end ZilberPinkLowDim.Rigid
