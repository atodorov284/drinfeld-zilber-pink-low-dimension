module

public import DrinfeldZilberPinkLowDim.Infra.RigidChart

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Section 7: conjugation by `Aut(k̄/K)` preserves the data of `lem:parameters`

For a good field `K` (`IsGoodField`: the coefficients of the `ψ_λ` and of their endomorphisms lie in
`K`) and a normalized product (`φ_i = ψ_{cls i}`), every `τ ∈ Aut(k̄/K)` commutes with the maps
`f_b` of rows and with `Φ_a`, preserves torsion, `R_{y,λ}`, `ker f_N` and its identity component.
Hence the conjugates of `x` share `N`, `a` and the chart (last clause of
`StatementSec7Draft.parameters`, "All conjugates of `x` share `H`, the chart and `M'_0`"):
`conj_isTorsRelBasis`, `conj_mem_transl_idComp`, and `parameters_conj_proof`.
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Conj

variable {K : IntermediateField (RatFunc Fq) Kb} (τ : Kb ≃ₐ[K] Kb)

theorem conj_evalAdd (Q : ℕ) (b : ℕ → Kb) (hb : ∀ i, b i ∈ K) (y : Kb) :
    evalAdd Q b (τ y) = τ (evalAdd Q b y) := by
  unfold evalAdd
  rw [AddEquivClass.map_finsum]
  congr 1
  funext i
  rw [map_mul, map_pow]
  congr 1
  change b i = τ (b i)
  exact (τ.commutes ⟨b i, hb i⟩).symm

theorem addCompPowG_mem (Q : ℕ) (c : ℕ → Kb) (hc : ∀ j, c j ∈ K) :
    ∀ k m, addCompPowG Q c k m ∈ K
  | 0, m => by
    simp only [addCompPowG, addIdG]
    split_ifs
    · exact one_mem K
    · exact zero_mem K
  | k + 1, m => by
    simp only [addCompPowG, addCompG]
    exact sum_mem fun i _ => mul_mem (hc i) (pow_mem (addCompPowG_mem Q c hc k _) _)

theorem phiAG_mem (ψ : DrinfeldData Fq Kb) (hκ : ∀ j, ψ.κ j ∈ K) (a : Polynomial Fq) (m : ℕ) :
    phiAG ψ a m ∈ K := by
  unfold phiAG
  refine sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem K _)
    (addCompPowG_mem _ _ (fun j => ?_) k m)
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · exact IntermediateField.algebraMap_mem K _
  · exact hκ j

theorem conj_isTorsionPt (ψ : DrinfeldData Fq Kb) (hκ : ∀ j, ψ.κ j ∈ K) (y : Kb) :
    IsTorsionPt (C := Kb) ψ (τ y) ↔ IsTorsionPt (C := Kb) ψ y := by
  unfold IsTorsionPt
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have h := conj_evalAdd τ (Fintype.card Fq) (phiAG ψ a) (phiAG_mem ψ hκ a) y
  -- `evalAdd` over `Kb → Kb` uses `algebraMap Kb Kb = id`
  change evalAdd (Fintype.card Fq) (phiAG ψ a) (τ y) = 0 ↔
    evalAdd (Fintype.card Fq) (phiAG ψ a) y = 0
  rw [h, AddEquivClass.map_eq_zero_iff]

variable (G : ProdModule Fq Kb)

theorem conj_rowMap (hK : IsGoodField G K) {lam : Fin G.cd.ℓ} (b : G.Idx lam → ℕ → Kb)
    (hb : IsRow G lam b) (y : Fin G.n → Kb) :
    rowMap G b (fun i => τ (y i)) = τ (rowMap G b y) := by
  unfold rowMap
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact conj_evalAdd τ _ (b j) (fun e => hK.2.2 lam (b j) (hb j) e) (y j.1)

theorem conj_torsRel (hK : IsGoodField G K) (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) :
    torsRel G Kb lam (fun i => τ (y i)) = torsRel G Kb lam y := by
  ext c
  constructor
  · rintro ⟨b, hb, hc, ht⟩
    refine ⟨b, hb, hc, ?_⟩
    rw [conj_rowMap τ G hK b hb y] at ht
    exact (conj_isTorsionPt τ _ (hK.2.1 lam) _).mp ht
  · rintro ⟨b, hb, hc, ht⟩
    refine ⟨b, hb, hc, ?_⟩
    rw [conj_rowMap τ G hK b hb y]
    exact (conj_isTorsionPt τ _ (hK.2.1 lam) _).mpr ht

theorem conj_isTorsRelBasis (hK : IsGoodField G K) (x : Fin G.n → Kb) (k : Fin G.cd.ℓ → ℕ)
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (hN : IsTorsRelBasis G Kb x k N) :
    IsTorsRelBasis G Kb (fun i => τ (x i)) k N := by
  intro lam
  obtain ⟨hrow, htor, hli, hspan⟩ := hN lam
  refine ⟨hrow, fun i => ?_, hli, ?_⟩
  · rw [conj_rowMap τ G hK _ (hrow i) x]
    exact (conj_isTorsionPt τ _ (hK.2.1 lam) _).mpr (htor i)
  · rw [conj_torsRel τ G hK lam x]
    exact hspan

theorem conj_Phi (hG : IsNormalized G) (hK : IsGoodField G K) (a : Polynomial Fq)
    (t : Fin G.n → Kb) : G.Phi Kb a (fun i => τ (t i)) = fun i => τ (G.Phi Kb a t i) := by
  funext i
  unfold ProdModule.Phi
  have hκ : ∀ j, (G.φ i).κ j ∈ K := fun j => by rw [hG.2 i]; exact hK.2.1 _ j
  exact conj_evalAdd τ _ _ (phiAG_mem (G.φ i) hκ a) (t i)

theorem conj_mem_kerRows (hK : IsGoodField G K) {k : Fin G.cd.ℓ → ℕ}
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (hrow : ∀ lam i, IsRow G lam (N lam i))
    (y : Fin G.n → Kb) (hy : y ∈ kerRows G Kb N) : (fun i => τ (y i)) ∈ kerRows G Kb N := by
  intro lam i
  rw [conj_rowMap τ G hK _ (hrow lam i) y, hy lam i, map_zero]

/-- `τ (eval z p) = eval (τ z) (τ p)`. -/
theorem conj_eval {n : ℕ} (σ : Kb →+* Kb) (z : Fin n → Kb) (p : MvPolynomial (Fin n) Kb) :
    σ (MvPolynomial.eval z p) = MvPolynomial.eval (fun i => σ (z i)) (MvPolynomial.map σ p) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

theorem conj_isIrred {n : ℕ} (Y : Set (Fin n → Kb)) (hY : IsIrred Y) :
    IsIrred ((fun y i => τ (y i)) '' Y) := by
  obtain ⟨⟨I, hI⟩, hprime⟩ := hY
  let σ : Kb →+* Kb := (τ : Kb ≃+* Kb).toRingHom
  let σ' : Kb →+* Kb := (τ.symm : Kb ≃+* Kb).toRingHom
  have hσσ' : ∀ c, σ (σ' c) = c := fun c => τ.apply_symm_apply c
  have hσ'σ : ∀ c, σ' (σ c) = c := fun c => τ.symm_apply_apply c
  have hmapσσ' : ∀ q : MvPolynomial (Fin n) Kb, MvPolynomial.map σ (MvPolynomial.map σ' q) = q := fun q => by
    rw [MvPolynomial.map_map, show σ.comp σ' = RingHom.id Kb from RingHom.ext hσσ',
      MvPolynomial.map_id]
  have hmapσ'σ : ∀ q : MvPolynomial (Fin n) Kb, MvPolynomial.map σ' (MvPolynomial.map σ q) = q := fun q => by
    rw [MvPolynomial.map_map, show σ'.comp σ = RingHom.id Kb from RingHom.ext hσ'σ,
      MvPolynomial.map_id]
  have hmem : ∀ z, z ∈ (fun y i => τ (y i)) '' Y ↔ (fun i => σ' (z i)) ∈ Y := fun z => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      convert hy using 1
      funext i
      exact hσ'σ (y i)
    · intro h
      exact ⟨_, h, funext fun i => hσσ' (z i)⟩
  refine ⟨⟨I.comap (MvPolynomial.map σ'), ?_⟩, ?_⟩
  · ext z
    rw [hmem, hI]
    simp only [MvPolynomial.mem_zeroLocus_iff, Ideal.mem_comap]
    constructor
    · intro h q hq
      have := h _ hq
      change MvPolynomial.eval (fun i => σ' (z i)) (MvPolynomial.map σ' q) = 0 at this
      change MvPolynomial.eval z q = 0
      rw [← conj_eval σ' z q, map_eq_zero_iff σ' σ'.injective] at this
      exact this
    · intro h p hp
      change MvPolynomial.eval (fun i => σ' (z i)) p = 0
      have := h (MvPolynomial.map σ p) (by rw [hmapσ'σ]; exact hp)
      change MvPolynomial.eval z (MvPolynomial.map σ p) = 0 at this
      rw [← hmapσ'σ p, ← conj_eval σ' z, this, map_zero]
  · have heq : MvPolynomial.vanishingIdeal Kb ((fun y i => τ (y i)) '' Y) =
        (MvPolynomial.vanishingIdeal Kb Y).comap (MvPolynomial.map σ') := by
      ext q
      rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
      constructor
      · intro h y hy
        have := h _ ⟨y, hy, rfl⟩
        have e := conj_eval σ y (MvPolynomial.map σ' q)
        rw [hmapσσ'] at e
        change MvPolynomial.eval (fun i => σ (y i)) q = 0 at this
        rw [← e, map_eq_zero_iff σ σ.injective] at this
        exact this
      · rintro h _ ⟨y, hy, rfl⟩
        have e := conj_eval σ y (MvPolynomial.map σ' q)
        rw [hmapσσ'] at e
        have h2 : MvPolynomial.eval y (MvPolynomial.map σ' q) = 0 := h y hy
        rw [h2, map_zero] at e
        exact e.symm
    rw [heq]
    exact Ideal.comap_isPrime _ _

theorem conj_mem_transl_idComp (hK : IsGoodField G K) {k : Fin G.cd.ℓ → ℕ}
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (hrow : ∀ lam i, IsRow G lam (N lam i))
    (x t : Fin G.n → Kb) (hx : x ∈ transl t (idComp (kerRows G Kb N))) :
    (fun i => τ (x i)) ∈ transl (fun i => τ (t i)) (idComp (kerRows G Kb N)) := by
  obtain ⟨h, ⟨Y, ⟨hYi, hY0, hYM⟩, hhY⟩, rfl⟩ := hx
  refine ⟨fun i => τ (h i), ⟨(fun y i => τ (y i)) '' Y, ⟨conj_isIrred τ Y hYi,
    ⟨0, hY0, funext fun i => map_zero τ⟩, ?_⟩, ⟨h, hhY, rfl⟩⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact conj_mem_kerRows τ G hK N hrow y (hYM hy)
  · funext i
    simp [map_add]

end Conj

/-- **Conjugates share the data of `lem:parameters`** (last clause of the draft statement). -/
theorem parameters_conj_proof [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (x : Fin G.n → Kb) (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (a : Polynomial Fq) (t : Fin G.n → Kb) (hN : IsTorsRelBasis G Kb x k N)
    (ht : G.Phi Kb a t = 0) (hx : x ∈ transl t (idComp (kerRows G Kb N))) :
    ∀ x' ∈ conjSet K x, ∃ t' : Fin G.n → Kb, IsTorsRelBasis G Kb x' k N ∧
      G.Phi Kb a t' = 0 ∧ x' ∈ transl t' (idComp (kerRows G Kb N)) := by
  rintro _ ⟨τ, rfl⟩
  refine ⟨fun i => τ (t i), conj_isTorsRelBasis τ G hK x k N hN, ?_,
    conj_mem_transl_idComp τ G hK N (fun lam i => (hN lam).1 i) x t hx⟩
  rw [conj_Phi τ G hG hK a t, ht]
  funext i
  exact map_zero τ

end

end ZilberPinkLowDim.Rigid
