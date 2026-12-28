module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7Leaf
public import DrinfeldZilberPinkLowDim.Proofs.Sec7Dominance
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Universe
public import DrinfeldZilberPinkLowDim.Infra.Sec7Conj
public import DrinfeldZilberPinkLowDim.Proofs.Sec7Strata
public import DrinfeldZilberPinkLowDim.Proofs.Sec7BKBall
public import DrinfeldZilberPinkLowDim.Proofs.Sec7FibreCard

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The geometric core of `thm:rigid`: `count_incid` (AUDIT1 §2.5)

Proves `ZilberPinkLowDim.Sec7Proofs.count_incid` (`Proofs/Sec7Rigid.lean`) as `count_incid_proof`,
following the manuscript's proof of `thm:rigid` (Section 7, *The count*) in the form of AUDIT1 §2.5.
`countedIncid` is defined in `Sec7Rigid.lean`, which imports this file; it is restated here
verbatim as `countedIncid'` (definitionally equal).

Fix a chart with `m ≥ s`, the bound `c_M` on `M'_0` and `ε > 0`.

1. **Fibres** (`fibre_card`, proved in `Proofs/Sec7FibreCard.lean` from the sorried helpers
   `param_bound` and `laurent_mixed` there): the fibres of the Laurent pieces
   `Ŵ ∩ {|g_j(e(z))| ≥ δ₀}` over the `k`-points `(M'_0, u)` have at most `c₁` points
   (`lem:truncation`(a) makes all fibres finite, `thm:finitepres`(3) bounds them on each of the
   finitely many balls covering `Π(k_∞)`). "Each `y_σ` comes from at most `c₁` embeddings."
2. **Strata** (`strata`, sorried, exact statement): for each piece `j`, finitely many strata
   `𝒮_{j,i}` (over the finitely many balls `U` of `thm:finitepres`), each the analytic subset of a
   ball with `k`-rational centre and radius in `|k^×|` cut out by finitely many restricted series
   over a finite extension of `k_∞`, with pieces `X_{j,i} = X_U ∩ p^{-1}(𝒮_{j,i})` of the Laurent
   piece, such that every point `(y, z)` of the Laurent piece over a `k`-point `y = (M'_0, u)` lies
   in some `X_{j,i}` with `y ∈ 𝒮_{j,i} ∖ 𝒮_{j,i+1}`, given through the hypotheses of
   `lem:dominance` (deviation E5): `𝒮_{j,i}` is smooth at `y`, and the germ components of
   `X_{j,i}` at `(y, z)` have the dimension of `𝒮_{j,i}` and are finite over its germ.
   `lem:dominance` (`dominance_proof`) then gives `HasBranches`.
3. **Binyamini-Kato on a ball** (`bk_ball`, proved in `Proofs/Sec7BKBall.lean`): `H_BinyaminiKato` applied to
   such an analytic set, after the `k`-rational affine rescaling of the ball to the unit polydisc
   (BK §5.2.2), with base the `M'`-coordinates, base point `α = M'_0` and fibre coordinates `u`:
   the `k`-points `u` of height `≤ Ht` of the fibre over `M'_0` lie in `≤ C Ht^ε` pieces, each with
   `≤ c₀` points or carrying `N_l` Zariski closed sets of dimension `b ≥ 1` as in `prop:leaf`.
4. **Galois** (`conj_optimal`, proved): conjugates of optimal points are optimal ("`V` and the
   special structure being stable under Galois": `conj_mem_of_definedOver`, `varDim_conj`,
   `specialDim_conj`, from `Infra/Sec7Conj.lean` and the pivot package of `Proofs/Quotient.lean`).
   **Lie algebra** (`counted_closure`, proved, `lem:normalized`(e)): the special closure
   `t + H_{Rel}` of a point with a pair `(N, a)` has `Lie H_{Rel} = ker ι(N)` (`Rel = R_x`).
5. **The count** (`count_incid_chart`, proved from 1-4, `dominance_proof` and `leaf_proof` through
   `leaf_card_fin`): every counted point lies in one of the sets `T_{j,i,P}` (piece `j`, stratum
   `i`, Binyamini-Kato piece `P`); a zero-dimensional `P` has `≤ c₀` points `u`, a positive-
   dimensional one `≤ N_l` (`prop:leaf`), and each `u` carries `≤ c₁` points `z`. So
   `#countedIncid ≤ ∑_{j,i} C_{j,i} Ht^ε · c₁ max(c₀, N_l)`.
6. **Uniformity in the chart** (`count_incid_proof`): there are finitely many charts
   (`finite_chart`, proved).
-/

universe u v w

namespace ZilberPinkLowDim.Sec7Proofs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid

noncomputable section

/-! ## Counting lemmas -/

section Counting

/-- A finite union of finite sets, with bounds. -/
theorem ncard_biUnion_le_sum {α ι : Type*} (t : Finset ι) (A : ι → Set α) (b : ι → ℝ)
    (hA : ∀ i ∈ t, (A i).Finite ∧ ((A i).ncard : ℝ) ≤ b i) :
    (⋃ i ∈ t, A i).Finite ∧ ((⋃ i ∈ t, A i).ncard : ℝ) ≤ ∑ i ∈ t, b i := by
  refine ⟨t.finite_toSet.biUnion fun i hi => (hA i hi).1, ?_⟩
  calc ((⋃ i ∈ t, A i).ncard : ℝ) ≤ ((∑ i ∈ t, (A i).ncard : ℕ) : ℝ) := by
        exact_mod_cast t.set_ncard_biUnion_le A
    _ = ∑ i ∈ t, ((A i).ncard : ℝ) := by push_cast; rfl
    _ ≤ ∑ i ∈ t, b i := Finset.sum_le_sum fun i hi => (hA i hi).2

/-- Pairs `(u, z)` with `u` in a finite set and `z` in finite fibres. -/
theorem ncard_le_of_subset_sigma {α β : Type*} (T : Set (α × β)) (U : Set α) (F : α → Set β)
    (c : ℕ) (hT : ∀ w ∈ T, w.1 ∈ U ∧ w.2 ∈ F w.1) (hU : U.Finite)
    (hF : ∀ a ∈ U, (F a).Finite ∧ (F a).ncard ≤ c) :
    T.Finite ∧ T.ncard ≤ U.ncard * c := by
  classical
  have hsub : T ⊆ ⋃ a ∈ hU.toFinset, (fun z => (a, z)) '' F a := by
    intro w hw
    obtain ⟨h1, h2⟩ := hT w hw
    simp only [Set.mem_iUnion, Set.mem_image, Set.Finite.mem_toFinset]
    exact ⟨w.1, h1, w.2, h2, rfl⟩
  have hfin : (⋃ a ∈ hU.toFinset, (fun z => (a, z)) '' F a).Finite :=
    hU.toFinset.finite_toSet.biUnion fun a ha =>
      ((hF a ((Set.Finite.mem_toFinset hU).1 ha)).1.image _)
  refine ⟨hfin.subset hsub, ?_⟩
  calc T.ncard ≤ (⋃ a ∈ hU.toFinset, (fun z => (a, z)) '' F a).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ ∑ a ∈ hU.toFinset, ((fun z => (a, z)) '' F a).ncard :=
        hU.toFinset.set_ncard_biUnion_le _
    _ ≤ ∑ _a ∈ hU.toFinset, c := Finset.sum_le_sum fun a ha => by
        rw [Set.ncard_image_of_injective _ (fun z z' h => (Prod.mk.inj h).2)]
        exact (hF a ((Set.Finite.mem_toFinset hU).1 ha)).2
    _ = U.ncard * c := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card U hU]

end Counting

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- Verbatim copy of `ZilberPinkLowDim.Sec7Proofs.countedIncid` (`Proofs/Sec7Rigid.lean`). -/
def countedIncid' (K : IntermediateField (RatFunc Fq) Kb) (V : Set (Fin G.n → Kb))
    (P : PeriodData G Ki) (ch : Chart G) (R : ℝ) {l : ℕ} (g : Fin l → MvPolynomial (Fin G.n) Kb)
    (δ₀ : ℝ) (M₀ : ch.MIdx → RatFunc Fq) (Ht : ℝ) :
    Set ((ch.UIdx → RatFunc Fq) × (Fin G.n → Ki)) :=
  {w | multHeightT Fq (Sum.elim M₀ w.1) ≤ Ht ∧ (∀ i, ‖w.2 i‖ ≤ R) ∧
    ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M₀ 0))) w.2 =
      ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (w.1 b)) ∧
    (∃ j, δ₀ ≤ ‖evalKb (g j) (G.expPt Ki w.2)‖) ∧
    ∃ x ∈ optimalPoints G Kb V, ∃ x' ∈ conjSet K x, G.expPt Ki w.2 = embPt x' ∧
      ∃ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a : Polynomial Fq)
        (t' : Fin G.n → Kb), (∀ lam, ch.s lam = k lam) ∧ IsTorsRelBasis G Kb x' k N ∧ a ≠ 0 ∧
        G.Phi Kb a t' = 0 ∧ x' ∈ transl t' (idComp (kerRows G Kb N)) ∧
        ∀ z : Fin G.n → Ki,
          (∀ lam (i : Fin (k lam)), ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i j 0) * z j.1 = 0) ↔
            ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M₀ 0))) z = 0}

/-! ## Charts -/

/-- **There are finitely many charts**: `s_λ ≤ |I_λ|` because the pivots are injective. -/
theorem finite_chart : Finite (Chart G) := by
  classical
  let f : Chart G → ∀ lam : Fin G.cd.ℓ,
      Σ s : Fin (Fintype.card (G.Idx lam) + 1), (Fin s ↪ G.Idx lam) := fun ch lam =>
    ⟨⟨ch.s lam, Nat.lt_succ_of_le (by
      simpa using Fintype.card_le_of_embedding (ch.piv lam))⟩, ch.piv lam⟩
  refine Finite.of_injective f ?_
  rintro ⟨s₁, p₁⟩ ⟨s₂, p₂⟩ h
  have hs : s₁ = s₂ := funext fun lam => by
    have := congrArg (fun x => ((x.1 : Fin _) : ℕ)) (congrFun h lam)
    simpa [f] using this
  subst hs
  have hp : p₁ = p₂ := funext fun lam => by
    have := congrFun h lam
    simp only [f, Sigma.mk.inj_iff] at this
    exact eq_of_heq this.2
  subst hp
  rfl

/-! ## Small facts -/

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] [IsScalarTower (RatFunc Fq) Kb Ki] in
theorem ptK_elim (ch : Chart G) (M₀ : ch.MIdx → RatFunc Fq) (u : ch.UIdx → RatFunc Fq) :
    ch.ptK (Ki := Ki) (Sum.elim M₀ u) =
      Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a))
        (fun a => algebraMap (RatFunc Fq) Ki (u a)) := by
  funext a
  cases a <;> rfl

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
  [CinfField Fq Ki] in
/-- A point of `V` is a point of `V(C_∞)`. -/
theorem embPt_mem_baseExt [IsAlgClosed Ki] {σ : Type*} [Fintype σ] (V : Set (σ → Kb))
    (x : σ → Kb) (hx : x ∈ V) :
    (embPt (Ki := Ki) x) ∈ (baseExt V : Set (σ → Ki)) := by
  refine (RigidBaseChange.mem_baseExt_iff V _).2 fun f hf => ?_
  have h := (MvPolynomial.mem_vanishingIdeal_iff.mp hf) x hx
  have : (embPt (Ki := Ki) x) = algebraMap Kb Ki ∘ x := rfl
  rw [this, MvPolynomial.aeval_algebraMap_apply]
  simp [h]

/-! ## Sorried helpers (exact statements) -/

/-! ### Galois conjugation (for `conj_optimal`) -/

section ConjOpt

variable {K : IntermediateField (RatFunc Fq) Kb}

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- A variety defined over `K` is stable under `Aut(k̄/K)`. -/
theorem conj_mem_of_definedOver (τ : Kb ≃ₐ[K] Kb) {n : ℕ} (V : Set (Fin n → Kb))
    (hVK : IsDefinedOver K V) (y : Fin n → Kb) (hy : y ∈ V) : (fun i => τ (y i)) ∈ V := by
  obtain ⟨S, hS, rfl⟩ := hVK
  have hfix : ∀ f ∈ S, MvPolynomial.map (τ : Kb →+* Kb) f = f := fun f hf => by
    ext m
    rw [MvPolynomial.coeff_map]
    exact τ.commutes ⟨_, hS f hf m⟩
  rw [MvPolynomial.mem_zeroLocus_iff] at hy ⊢
  have hle : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval (fun i => τ (y i))) := by
    rw [Ideal.span_le]
    intro f hf
    have e1 := Rigid.conj_eval (τ : Kb →+* Kb) y f
    rw [hfix f hf] at e1
    have h0 : MvPolynomial.eval y f = 0 := hy f (Ideal.subset_span hf)
    rw [h0, map_zero] at e1
    exact e1.symm
  exact fun f hf => hle hf

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Conjugation preserves dimensions. -/
theorem varDim_conj (τ : Kb ≃ₐ[K] Kb) {n : ℕ} (W : Set (Fin n → Kb)) :
    varDim ((fun y i => τ (y i)) '' W) = varDim W := by
  let e : MvPolynomial (Fin n) Kb ≃+* MvPolynomial (Fin n) Kb :=
    MvPolynomial.mapEquiv (Fin n) (τ : Kb ≃+* Kb)
  have hI : MvPolynomial.vanishingIdeal Kb ((fun y i => τ (y i)) '' W) =
      (MvPolynomial.vanishingIdeal Kb W).map (e : MvPolynomial (Fin n) Kb →+* _) := by
    rw [Ideal.map_comap_of_equiv]
    ext q
    rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff,
      MvPolynomial.mem_vanishingIdeal_iff]
    have key : ∀ y : Fin n → Kb,
        MvPolynomial.eval y (MvPolynomial.map ((τ.symm : Kb ≃ₐ[K] Kb) : Kb →+* Kb) q) =
          τ.symm (MvPolynomial.eval (fun i => τ (y i)) q) := by
      intro y
      have e1 := Rigid.conj_eval ((τ.symm : Kb ≃ₐ[K] Kb) : Kb →+* Kb) (fun i => τ (y i)) q
      have hy' : (fun i => ((τ.symm : Kb ≃ₐ[K] Kb) : Kb →+* Kb) (τ (y i))) = y :=
        funext fun i => τ.symm_apply_apply (y i)
      rw [hy'] at e1
      exact e1.symm
    constructor
    · intro h y hy
      change MvPolynomial.eval y (MvPolynomial.map ((τ.symm : Kb ≃ₐ[K] Kb) : Kb →+* Kb) q) = 0
      rw [key]
      have : MvPolynomial.eval (fun i => τ (y i)) q = 0 := h _ ⟨y, hy, rfl⟩
      rw [this, map_zero]
    · rintro h _ ⟨y, hy, rfl⟩
      have : MvPolynomial.eval y
          (MvPolynomial.map ((τ.symm : Kb ≃ₐ[K] Kb) : Kb →+* Kb) q) = 0 := h y hy
      rw [key] at this
      exact (AddEquivClass.map_eq_zero_iff (f := τ.symm)).1 this
  unfold varDim
  rw [hI]
  exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e rfl)).symm

/-- Conjugation maps special subvarieties containing `W` to special subvarieties (of the same
dimension) containing `τ W`. -/
theorem specialDimSet_conj (hG : IsNormalized G) (hK : IsGoodField G K) (τ : Kb ≃ₐ[K] Kb)
    (W : Set (Fin G.n → Kb)) :
    {d | ∃ (t : Fin G.n → Kb) (R : G.RelSys), IsTorsion G Kb t ∧ R.dim = d ∧
        W ⊆ transl t (R.specialSet Kb)} ⊆
      {d | ∃ (t : Fin G.n → Kb) (R : G.RelSys), IsTorsion G Kb t ∧ R.dim = d ∧
        (fun y i => τ (y i)) '' W ⊆ transl t (R.specialSet Kb)} := by
  rintro d ⟨t, R, ht, rfl, hW⟩
  obtain ⟨s, N, pc, hpc, hrow, -, -, -, -, -, -, hid⟩ :=
    QuotientProof.exists_pivot_package G (C := Kb) hG R
  refine ⟨fun i => τ (t i), R, ?_, rfl, ?_⟩
  · obtain ⟨a, ha, hat⟩ := ht
    refine ⟨a, ha, ?_⟩
    rw [Rigid.conj_Phi τ G hG hK, hat]
    funext i
    simp
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hid] at hW ⊢
    exact Rigid.conj_mem_transl_idComp τ G hK N hrow y t (hW hy)

theorem specialDim_conj (hG : IsNormalized G) (hK : IsGoodField G K) (τ : Kb ≃ₐ[K] Kb)
    (W : Set (Fin G.n → Kb)) :
    specialDim G Kb ((fun y i => τ (y i)) '' W) = specialDim G Kb W := by
  have hback : (fun y i => τ.symm (y i)) '' ((fun y i => τ (y i)) '' W) = W := by
    rw [Set.image_image]
    simp
  unfold specialDim
  congr 1
  refine Set.Subset.antisymm ?_ (specialDimSet_conj G hG hK τ W)
  have := specialDimSet_conj G hG hK τ.symm ((fun y i => τ (y i)) '' W)
  rwa [hback] at this

end ConjOpt

/-- **Conjugates of optimal points are optimal** (proved; the proof of `thm:rigid`:
"conjugates of optimal points are optimal, `V` and the special structure being stable under
Galois"). An automorphism `τ ∈ Aut(k̄/K)` maps `V` (defined over `K`) to itself, irreducible
subvarieties to irreducible subvarieties of the same dimension, and special subvarieties to special
subvarieties (the `ψ_λ` and their endomorphisms are defined over the good field `K`). -/
theorem conj_optimal (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hVK : IsDefinedOver K V)
    (x : Fin G.n → Kb) (hx : x ∈ optimalPoints G Kb V) (x' : Fin G.n → Kb)
    (hx' : x' ∈ conjSet K x) : x' ∈ optimalPoints G Kb V := by
  classical
  obtain ⟨τ, rfl⟩ := hx'
  obtain ⟨hirr, hsub, hopt⟩ := hx
  have hsing : (fun y i => τ (y i)) '' ({x} : Set (Fin G.n → Kb)) = {fun i => τ (x i)} :=
    Set.image_singleton
  refine ⟨?_, ?_, ?_⟩
  · have := Rigid.conj_isIrred τ {x} hirr
    rwa [hsing] at this
  · rintro _ rfl
    exact conj_mem_of_definedOver τ V hVK x (hsub rfl)
  · intro W' hW'irr hxW' hW'V hne
    set W := (fun y i => τ.symm (y i)) '' W' with hWdef
    have hWW' : (fun y i => τ (y i)) '' W = W' := by
      rw [hWdef, Set.image_image]
      simp
    have hxW : {x} ⊆ W :=
      Set.singleton_subset_iff.2 ⟨fun i => τ (x i), hxW' rfl, by simp⟩
    have hWV : W ⊆ V := by
      rintro _ ⟨y, hy, rfl⟩
      exact conj_mem_of_definedOver τ.symm V hVK y (hW'V hy)
    have hWne : W ≠ {x} := by
      intro h
      apply hne
      rw [← hWW', h, hsing]
    have h1 := hopt W (Rigid.conj_isIrred τ.symm W' hW'irr) hxW hWV hWne
    rw [← specialDim_conj G hG hK τ {x}, ← varDim_conj τ {x}, hsing,
      ← specialDim_conj G hG hK τ W, ← varDim_conj τ W, hWW'] at h1
    exact h1

/-- **`Lie ⟨x⟩ = ker ι(N)`** (proved; `lem:normalized`(e), the left side of the second conjunct
of `lem:parameters`(a)): for a pair `(N, a)` of `x` the special closure of `x` is `t + H_{Rel}`
with `Lie H_{Rel} = ker ι(N)` (`ZilberPinkLowDim.PointClosureProof.normalized_point_closure_proof`
gives `⟨x⟩ = t + (ker f_N)^0`; `Rel` is the relation system `R_x` of `x`, whose rows are the
`N_{λ,i}` up to the `β_j`). -/
theorem counted_closure (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (x : Fin G.n → Kb) (k : Fin G.cd.ℓ → ℕ)
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a : Polynomial Fq) (t' : Fin G.n → Kb)
    (hN : IsTorsRelBasis G Kb x k N) (ha : a ≠ 0) (hat : G.Phi Kb a t' = 0)
    (hxt : x ∈ transl t' (idComp (kerRows G Kb N))) :
    ∃ (t : Fin G.n → Kb) (Rel : G.RelSys),
      IsSpecialClosure G Kb (transl t (Rel.specialSet Kb)) {x} ∧
      ∀ z : Fin G.n → Ki, z ∈ Rel.lieSet Ki ↔
        ∀ lam (i : Fin (k lam)), ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i j 0) * z j.1 = 0 := by
  classical
  have hPv : H_Pink.{v} Fq := ZilberPink.Infra.H_Pink_univ hP
  have hTv : H_Tate.{v} Fq := ZilberPink.Infra.H_Tate_univ hT
  obtain ⟨-, -, hcl⟩ :=
    PointClosureProof.normalized_point_closure_proof G (C := Kb) hPv hTv hG hmax x
  obtain ⟨t, -, hspec⟩ := hcl k N hN
  rw [PointClosureProof.idComp_kerRows_eq G hG x hN] at hspec
  refine ⟨t, PointClosureProof.Ry G Kb x, hspec, fun z => ?_⟩
  set Q : ∀ lam, (G.Idx lam → Kb) → Ki :=
    fun lam v => ∑ j : G.Idx lam, algebraMap Kb Ki (v j) * z j.1 with hQ
  have hQadd : ∀ lam (v w : G.Idx lam → Kb), Q lam (v + w) = Q lam v + Q lam w := by
    intro lam v w
    simp only [hQ, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hQsmul : ∀ lam (e : G.E lam) (v : G.Idx lam → Kb),
      Q lam (e • v) = algebraMap Kb Ki (e : Kb) * Q lam v := by
    intro lam e v
    simp only [hQ, Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show e • v j = (e : Kb) * v j from rfl, map_mul, mul_assoc]
  have hform : ∀ lam (c : G.Idx lam → G.E lam),
      G.form Ki lam c (G.nu z) = Q lam (PointClosureProof.betaMap G lam c) := by
    intro lam c
    simp only [ProdModule.form, ProdModule.nu, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, hQ, PointClosureProof.betaMap,
      LinearMap.coe_mk, AddHom.coe_mk, hG.1, pow_one, map_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsat : z ∈ (PointClosureProof.Ry G Kb x).lieSet Ki ↔ ∀ lam,
      ∀ c ∈ (PointClosureProof.Ry G Kb x).R lam, Q lam (PointClosureProof.betaMap G lam c) = 0 := by
    simp only [RelSys.lieSet, RelSys.Sat, RelSys.subspace, Submodule.mem_iInf, LinearMap.mem_ker,
      Set.mem_setOf_eq, hform]
  rw [hsat]
  constructor
  · intro h lam i
    have hE : ∀ j, N lam i j 0 ∈ G.E lam := fun j =>
      IntermediateField.subset_adjoin _ _ ⟨N lam i j, (hN lam).1 i j, rfl⟩
    let c : G.Idx lam → G.E lam := fun j =>
      ⟨N lam i j 0 * (G.β j.1)⁻¹, mul_mem (hE j) (inv_mem (PointClosureProof.beta_mem_E hG j))⟩
    have hc : PointClosureProof.betaMap G lam c = fun j => N lam i j 0 := by
      funext j
      show N lam i j 0 * (G.β j.1)⁻¹ * G.β j.1 = N lam i j 0
      rw [mul_assoc, inv_mul_cancel₀ (G.β_ne_zero j.1), mul_one]
    have hcR : c ∈ (PointClosureProof.Ry G Kb x).R lam := by
      refine Submodule.subset_span ?_
      show PointClosureProof.betaMap G lam c ∈ torsRel G Kb lam x
      exact ⟨N lam i, (hN lam).1 i, hc.symm, (hN lam).2.1 i⟩
    have := h lam c hcR
    rw [hc] at this
    exact this
  · intro h lam c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      have hmem : PointClosureProof.betaMap G lam c ∈
          Submodule.span (G.E lam) (Set.range fun i => rowDiff G (N lam i)) := by
        rw [(hN lam).2.2.2]
        exact Submodule.subset_span hc
      have key : ∀ v ∈ Submodule.span (G.E lam) (Set.range fun i => rowDiff G (N lam i)),
          Q lam v = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨i, rfl⟩ := hv
          exact h lam i
        | zero => simp [hQ]
        | add v w _ _ hv hw => rw [hQadd, hv, hw, add_zero]
        | smul e v _ hv => rw [hQsmul, hv, mul_zero]
      exact key _ hmem
    | zero => simp [hQ, PointClosureProof.betaMap]
    | add c c' _ _ hc hc' => rw [map_add, hQadd, hc, hc', add_zero]
    | smul e c _ hc => rw [map_smul, hQsmul, hc, mul_zero]

/-- **Bounded fibres** (sorried, exact statement): for a chart with `m ≥ s` there is `c₁` such that
every fibre of every Laurent piece `Ŵ ∩ {|g_j(e(z))| ≥ δ₀}` over a `k`-point `(M'_0, u)` with
`|M'_0| ≤ c_M` has at most `c₁` points. Proof: `|u| ≤ c R` on nonempty fibres (the periods are
`k_∞`-independent), so the base points lie in a polydisc `Π` over `k_∞` with radii in `|k^×|`;
`lem:truncation`(a) (`truncation_a_proof`, for a radius `R' ≥ R` in `|k^×|`) makes all fibres over
`Π` finite, and `thm:finitepres`(3) (`finitepres_proof`, applied to the piece made Zariski closed
with the auxiliary coordinate `w`, `w g_j(e(z)) = 1`) bounds them by `c₁` on each of the finitely
many balls covering `Π(k_∞)`. -/
theorem fibre_card (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) (d : ℕ)
    (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (cM : ℝ) (ch : Chart G) (hch : s ≤ ch.m) :
    ∃ c₁ : ℕ, ∀ M₀ : ch.MIdx → RatFunc Fq, (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ (u : ch.UIdx → RatFunc Fq) (j : Fin l),
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.Finite ∧
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.ncard ≤ c₁ := by
  exact Sec7FibreCard.fibre_card_proof G hP hT hG hmax K hK V hV hVK d hd hd1 s hs A hAV hAne hanA g hgK hgA
    P R hR δ₀ hδ₀ cM ch hch

/-- **The strata** (sorried, exact statement; the construction before `lem:dominance`). For a chart
with `m ≥ s` and a Laurent piece `X = Ŵ ∩ {|g_j(e(z))| ≥ δ₀}`: apply `thm:finitepres` to `X` (made
Zariski closed with `w`) over `D_0 = Π`, and for each of its balls `U` form the strata
`𝒮_0 = p(X_U) ⊇ 𝒮_1 ⊇ ⋯` (`𝒮_{i+1} = Sing(𝒮_i) ∪ ⋃ p(C)`, `C` a component of
`X^{(i)} = X_U ∩ p^{-1}(𝒮_i)` with `p(C)` not a component of `𝒮_i`), which terminate by
Noetherianity. Listed over all balls, they are finitely many analytic sets
`𝒮_i = anSetAt (cy i) η_i (Hs i)` (ball with `k`-rational centre, radius in `|k^×|`, restricted
equations over a finite extension of `k_∞`), with pieces `X_i = X^{(i)} ⊆ X` lying over `𝒮_i`. Every
point `(y, z)` of `X` over a `k`-point `y = (M'_0, u)`, `|M'_0| ≤ c_M`, lies over exactly one
`𝒮_i ∖ 𝒮_{i+1}`; there `𝒮_i` is smooth of some dimension `s'` at `y`, and every germ component of
`X_i` at `(y, z)` has dimension `s'` and is finite over the germ of `𝒮_i` at `y` (the hypotheses of
`lem:dominance`, deviation E5: equidimensionality by excellence, Conrad Theorem 1.1.3, finiteness
of `C → 𝒯`). -/
theorem strata (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) (d : ℕ)
    (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) (cM : ℝ)
    (ch : Chart G) (hch : s ≤ ch.m) (j : Fin l) :
    ∃ (J : ℕ) (cy : Fin J → ch.PIdx → RatFunc Fq) (η : Fin J → ℝ)
      (Hs : Fin J → Finset (MvPowerSeries ch.PIdx Ki))
      (X : Fin J → Set (ch.PIdx ⊕ Fin G.n → Ki)),
      (∀ i, (∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = η i) ∧
        (∀ h ∈ Hs i, MvPowerSeries.IsRestricted (fun _ => η i) h) ∧
        IsOverFiniteKinf Fq Ki (coeffSet (Hs i : Set (MvPowerSeries ch.PIdx Ki)))) ∧
      (∀ i, X i ⊆ laurentPiece ch P V R (g j) δ₀ ∧
        ∀ w ∈ X i, (fun a => w (Sum.inl a)) ∈
          anSetAt (ch.ptK (cy i)) (fun _ => η i) (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ∧
      ∀ M₀ : ch.MIdx → RatFunc Fq, (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
        ∀ (u : ch.UIdx → RatFunc Fq) (z : Fin G.n → Ki),
          pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ laurentPiece ch P V R (g j) δ₀ →
          ∃ i, pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ X i ∧ ∃ s' : ℕ,
            IsSmoothAt (anSetAt (ch.ptK (cy i)) (fun _ => η i)
              (Hs i : Set (MvPowerSeries ch.PIdx Ki))) (ch.ptK (Sum.elim M₀ u)) s' ∧
            germIdeal (pairPt ch (ch.ptK (Sum.elim M₀ u)) z) (X i) ≠ ⊤ ∧
            ∀ 𝔮 ∈ (germIdeal (pairPt ch (ch.ptK (Sum.elim M₀ u)) z) (X i)).minimalPrimes,
              germDim 𝔮 = s' ∧
              ∃ h : germIdeal (ch.ptK (Sum.elim M₀ u)) (anSetAt (ch.ptK (cy i)) (fun _ => η i)
                  (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ≤
                  𝔮.comap (renameConv (K := Ki)
                    (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))),
                (Ideal.quotientMap 𝔮 (renameConv (K := Ki)
                  (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))) h).Finite := by
  exact strata_assembled G hP hT hG hmax K hK V hV hVK d hd hd1 s hs A hAV hAne hanA g hgK hgA P R hR δ₀
    hδ₀ hδ₀k cM ch hch j

/-- **`H_BinyaminiKato` on a ball, in the chart coordinates** (sorried, exact statement; the
application in the proof of `thm:rigid`). Let `𝒮 = anSetAt cy η Hs` be the analytic subset of the
ball with `k`-rational centre `cy` and radius `η ∈ |k^×|` cut out by finitely many restricted
series over a finite extension of `k_∞`. Rescale by the `k`-rational affine map
`y = cy + e f` (`|e| = η`) to the unit polydisc (BK §5.2.2; the rescaled series are restricted with
coefficients over the same field), with base the `M'`-coordinates and fibre the `u`-coordinates
(reindexed along `Fintype.equivFin`), and apply `H_BinyaminiKato` with `ε` halved: the base point
`α = (M'_0 - cy_M)/e` is a `k`-point (if `|α| > 1` the fibre is empty), heights of `f = (u - cy_u)/e`
are `≤ c Ht^2`, and the pieces, their algebraic sets `Zs a` (Zariski closed of dimension `b`) and
the analytic sets `V(𝔔)` (prime of dimension `b`) are transported back along the affine
isomorphism (`V(𝔔)` becomes `anSetAt c ρ 𝔔'` with `ρ = η`). -/
theorem bk_ball (hBK : H_BinyaminiKato Fq Ki) (ch : Chart G) (cy : ch.PIdx → RatFunc Fq) (η : ℝ)
    (hη : ∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = η)
    (Hs : Finset (MvPowerSeries ch.PIdx Ki))
    (hHs : ∀ h ∈ Hs, MvPowerSeries.IsRestricted (fun _ => η) h)
    (hHsK : IsOverFiniteKinf Fq Ki (coeffSet (Hs : Set (MvPowerSeries ch.PIdx Ki)))) :
    ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (c₀ Nl : ℕ), 0 ≤ C ∧
      ∀ (M₀ : ch.MIdx → RatFunc Fq) (Ht : ℝ), 1 ≤ Ht →
      ∃ pieces : Finset (Set (ch.UIdx → Ki)), (pieces.card : ℝ) ≤ C * Ht ^ ε ∧
        {u' : ch.UIdx → Ki | (∃ u : ch.UIdx → RatFunc Fq,
            u' = (fun a => algebraMap (RatFunc Fq) Ki (u a)) ∧
            multHeightT Fq (Sum.elim M₀ u) ≤ Ht) ∧
          Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a)) u' ∈
            anSetAt (ch.ptK cy) (fun _ => η) (Hs : Set (MvPowerSeries ch.PIdx Ki))} ⊆
          ⋃₀ (pieces : Set (Set (ch.UIdx → Ki))) ∧
        ∀ Pc ∈ pieces, (Pc.Finite ∧ Pc.ncard ≤ c₀) ∨
          ∃ (b : ℕ) (Zs : Fin Nl → Set (ch.UIdx → Ki)), 1 ≤ b ∧
            (∀ a, IsZarClosed (Zs a) ∧ varDim (Zs a) = (b : WithBot ℕ∞)) ∧
            ∀ p ∈ Pc, ∃ (a : Fin Nl) (c : ch.UIdx → Ki) (ρ : ch.UIdx → ℝ)
              (𝔔 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)),
              IsRadius Ki ρ ∧ 𝔔.IsPrime ∧
              ringKrullDim (MvPowerSeries.IsRestricted.subring (R := Ki) ρ ⧸ 𝔔) = b ∧
              p ∈ anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))) ∧
              anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))) ⊆
                {u' | Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a)) u' ∈
                  anSetAt (ch.ptK cy) (fun _ => η) (Hs : Set (MvPowerSeries ch.PIdx Ki))} ∧
              MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Ki
                (anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))))) =
                Zs a := by
  exact Sec7BKBall.bk_ball_proof G hBK ch cy η hη Hs hHs hHsK

/-! ## `prop:leaf`, counting form with finiteness -/

/-- `leaf_card` (`prop:leaf`, `N_leaf = N_l`) with finiteness: proved from `leaf_proof`. -/
theorem leaf_card_fin (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V)
    (P : PeriodData G Ki) (ch : Chart G) (R : ℝ) (M₀ : ch.MIdx → RatFunc Fq)
    (S : Set (ch.PIdx → Ki)) (X : Set (ch.PIdx ⊕ Fin G.n → Ki)) (hX : X ⊆ incid ch P V R)
    (hXS : ∀ w ∈ X, (fun a => w (Sum.inl a)) ∈ S) (b : ℕ) (hb : 1 ≤ b) {Nl : ℕ}
    (Zs : Fin Nl → Set (ch.UIdx → Ki)) (hZs : ∀ a, IsZarClosed (Zs a) ∧ varDim (Zs a) = b)
    (T : Set (ch.UIdx → RatFunc Fq))
    (hTc : ∀ u ∈ T, ∃ a, IsCountedOn' G V P ch R M₀ S X b (Zs a) u) :
    T.Finite ∧ T.ncard ≤ Nl := by
  classical
  rcases isEmpty_or_nonempty (Fin Nl) with hE | hN
  · have hT0 : T = ∅ := Set.eq_empty_of_forall_notMem fun u hu => by
      obtain ⟨a, _⟩ := hTc u hu
      exact hE.elim a
    simp [hT0]
  let f : (ch.UIdx → RatFunc Fq) → Fin Nl := fun u =>
    if h : ∃ a, IsCountedOn' G V P ch R M₀ S X b (Zs a) u then h.choose
    else Classical.arbitrary (Fin Nl)
  have hf : ∀ u ∈ T, IsCountedOn' G V P ch R M₀ S X b (Zs (f u)) u := by
    intro u hu
    have h := hTc u hu
    simp only [f, dif_pos h]
    exact h.choose_spec
  have hinj : Set.InjOn f T := fun u hu u' hu' huu' =>
    leaf_proof G hP hT hG hmax K hK V hV hVK P ch R M₀ S X hX hXS b hb (Zs (f u)) (hZs _).1
      (hZs _).2 (hf u hu) (huu' ▸ hf u' hu')
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  calc T.ncard ≤ (Set.univ : Set (Fin Nl)).ncard :=
        Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hinj
    _ = Nl := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]


/-! ## The count -/

/-- **The count for one chart** (proved from the helpers): see the module docstring, step 5. -/
theorem count_incid_chart (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V)
    (d : ℕ) (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) (cM : ℝ)
    (ch : Chart G) (hch : s ≤ ch.m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M₀ : ch.MIdx → RatFunc Fq,
      (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ Ht : ℝ, 1 ≤ Ht → (countedIncid' G K V P ch R g δ₀ M₀ Ht).Finite ∧
        ((countedIncid' G K V P ch R g δ₀ M₀ Ht).ncard : ℝ) ≤ C * Ht ^ ε := by
  classical
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  obtain ⟨c₁, hc₁⟩ := fibre_card G hP hT hG hmax K hK V hV hVK d hd hd1 s hs A hAV hAne hanA g
    hgK hgA P R hR δ₀ hδ₀ cM ch hch
  choose J cy η Hs X hball hX hcov using fun j : Fin l =>
    strata G hP hT hG hmax K hK V hV hVK d hd hd1 s hs A hAV hAne hanA g hgK hgA P R hR δ₀ hδ₀
      hδ₀k cM ch hch j
  choose Cb c₀ Nl hCb hbk using fun (j : Fin l) (i : Fin (J j)) =>
    bk_ball G hBK ch (cy j i) (η j i) (hball j i).1 (Hs j i) (hball j i).2.1 (hball j i).2.2 ε hε
  set B : ∀ j, Fin (J j) → ℕ := fun j i => max (c₀ j i) (Nl j i) with hB
  refine ⟨∑ j, ∑ i, Cb j i * ((c₁ : ℝ) * (B j i : ℝ)), ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hCb j i) (by positivity)
  intro M₀ hM₀ Ht hHt
  choose pcs hpcard hpcov hpkind using fun (j : Fin l) (i : Fin (J j)) => hbk j i M₀ Ht hHt
  set S : ∀ j, Fin (J j) → Set (ch.PIdx → Ki) := fun j i =>
    anSetAt (ch.ptK (cy j i)) (fun _ => η j i) (Hs j i : Set (MvPowerSeries ch.PIdx Ki)) with hS
  set CI := countedIncid' G K V P ch R g δ₀ M₀ Ht with hCI
  let T : ∀ j, Fin (J j) → Set (ch.UIdx → Ki) → Set ((ch.UIdx → RatFunc Fq) × (Fin G.n → Ki)) :=
    fun j i Pc => {w | w ∈ CI ∧ pairPt ch (ch.ptK (Sum.elim M₀ w.1)) w.2 ∈ X j i ∧
      HasBranches (S j i) (X j i) (pairPt ch (ch.ptK (Sum.elim M₀ w.1)) w.2) ∧
      (fun a => algebraMap (RatFunc Fq) Ki (w.1 a)) ∈ Pc}
  -- every counted point lies in some `T j i Pc`
  have hsub : CI ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin l)),
      ⋃ i ∈ (Finset.univ : Finset (Fin (J j))), ⋃ Pc ∈ pcs j i, T j i Pc := by
    rintro ⟨u, z⟩ hw
    obtain ⟨hht, hzR, hrow, ⟨j, hj⟩, x, hxo, x', hx', hz, -⟩ := id hw
    have hx'V : x' ∈ V := (conj_optimal G hG K hK V hVK x hxo x' hx').2.1 rfl
    have hpair : pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ laurentPiece ch P V R (g j) δ₀ := by
      refine ⟨⟨⟨hzR, ?_⟩, hrow⟩, hj⟩
      change G.expPt Ki z ∈ baseExt V
      rw [hz]
      exact embPt_mem_baseExt V x' hx'V
    obtain ⟨i, hXi, s', hsm, hne, hmin⟩ := hcov j M₀ hM₀ u z hpair
    have hbr : HasBranches (S j i) (X j i) (pairPt ch (ch.ptK (Sum.elim M₀ u)) z) :=
      dominance_proof (Fq := Fq) (S j i) (X j i) _ s' hsm hne hmin
    have hyS : Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a))
        (fun a => algebraMap (RatFunc Fq) Ki (u a)) ∈ S j i := by
      rw [← ptK_elim]
      exact (hX j i).2 _ hXi
    obtain ⟨Pc, hPc, hu⟩ := hpcov j i ⟨⟨u, rfl, hht⟩, hyS⟩
    simp only [Set.mem_iUnion]
    exact ⟨j, Finset.mem_univ _, i, Finset.mem_univ _, Pc, hPc, hw, hXi, hbr, hu⟩
  -- each `T j i Pc` is finite with at most `c₁ max(c₀, N_l)` points
  have hTb : ∀ j i, ∀ Pc ∈ pcs j i, (T j i Pc).Finite ∧
      ((T j i Pc).ncard : ℝ) ≤ (c₁ : ℝ) * (B j i : ℝ) := by
    intro j i Pc hPc
    set Uset := Prod.fst '' T j i Pc with hUset
    have hU : Uset.Finite ∧ Uset.ncard ≤ B j i := by
      rcases hpkind j i Pc hPc with ⟨hPfin, hPcard⟩ | ⟨b, Zs, hb, hZs, hpts⟩
      · have hinj : Set.InjOn (fun u : ch.UIdx → RatFunc Fq =>
            fun a => algebraMap (RatFunc Fq) Ki (u a)) Uset := fun u _ u' _ h =>
          funext fun a => (algebraMap (RatFunc Fq) Ki).injective (congrFun h a)
        have hmaps : Set.MapsTo (fun u : ch.UIdx → RatFunc Fq =>
            fun a => algebraMap (RatFunc Fq) Ki (u a)) Uset Pc := by
          rintro _ ⟨w, hw, rfl⟩
          exact hw.2.2.2
        refine ⟨Set.Finite.of_finite_image (hPfin.subset (Set.image_subset_iff.2 hmaps)) hinj, ?_⟩
        exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hPfin).trans
          (hPcard.trans (le_max_left _ _))
      · have hL := leaf_card_fin G hP hT hG hmax K hK V hV hVK P ch R M₀ (S j i) (X j i)
          (fun w hw => ((hX j i).1 hw).1) (hX j i).2 b hb Zs hZs Uset (by
            rintro _ ⟨⟨u, z⟩, ⟨hw, hXi, hbr, hu⟩, rfl⟩
            obtain ⟨a', c, ρ, 𝔔, hρ, h𝔔, hdim, hmem, hsubS, hzar⟩ := hpts _ hu
            obtain ⟨-, -, -, -, x, hxo, x', hx', hz, k, N, a, t', -, hN, ha, hat, hxt, hker⟩ := hw
            obtain ⟨t, Rel, hcl, hlie⟩ :=
              counted_closure G (Ki := Ki) hP hT hG hmax x' k N a t' hN ha hat hxt
            exact ⟨a', x', t, Rel, z, conj_optimal G hG K hK V hVK x hxo x' hx', hcl,
              fun z' => (hlie z').trans (hker z'), hz, hXi, hbr, c, ρ, 𝔔, hρ, h𝔔, hdim, hmem,
              hsubS, hzar⟩)
        exact ⟨hL.1, hL.2.trans (le_max_right _ _)⟩
    have hF := ncard_le_of_subset_sigma (T j i Pc) Uset
      (fun u => {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
        laurentPiece ch P V R (g j) δ₀}) c₁
      (fun w hw => ⟨⟨w, hw, rfl⟩, (hX j i).1 hw.2.1⟩) hU.1 (fun u _ => hc₁ M₀ hM₀ u j)
    refine ⟨hF.1, ?_⟩
    have : (T j i Pc).ncard ≤ c₁ * B j i :=
      hF.2.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hU.2)
    exact_mod_cast this
  -- sum up
  have hji : ∀ j i, (⋃ Pc ∈ pcs j i, T j i Pc).Finite ∧
      ((⋃ Pc ∈ pcs j i, T j i Pc).ncard : ℝ) ≤ Cb j i * ((c₁ : ℝ) * (B j i : ℝ)) * Ht ^ ε := by
    intro j i
    obtain ⟨h1, h2⟩ := ncard_biUnion_le_sum (pcs j i) (T j i) (fun _ => (c₁ : ℝ) * (B j i : ℝ))
      (hTb j i)
    refine ⟨h1, h2.trans ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((pcs j i).card : ℝ) * ((c₁ : ℝ) * (B j i : ℝ)) ≤
        (Cb j i * Ht ^ ε) * ((c₁ : ℝ) * (B j i : ℝ)) :=
          mul_le_mul_of_nonneg_right (hpcard j i) (by positivity)
      _ = Cb j i * ((c₁ : ℝ) * (B j i : ℝ)) * Ht ^ ε := by ring
  have hj : ∀ j, (⋃ i ∈ (Finset.univ : Finset (Fin (J j))), ⋃ Pc ∈ pcs j i, T j i Pc).Finite ∧
      ((⋃ i ∈ (Finset.univ : Finset (Fin (J j))), ⋃ Pc ∈ pcs j i, T j i Pc).ncard : ℝ) ≤
        ∑ i, Cb j i * ((c₁ : ℝ) * (B j i : ℝ)) * Ht ^ ε := fun j =>
    ncard_biUnion_le_sum _ _ _ fun i _ => hji j i
  obtain ⟨hfin, hcard⟩ := ncard_biUnion_le_sum _ _ _ fun j (_ : j ∈ Finset.univ) => hj j
  refine ⟨hfin.subset hsub, ?_⟩
  calc (CI.ncard : ℝ) ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ _ := hcard
    _ = (∑ j, ∑ i, Cb j i * ((c₁ : ℝ) * (B j i : ℝ))) * Ht ^ ε := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

/-- **`count_incid`** (exact type of `ZilberPinkLowDim.Sec7Proofs.count_incid`, with
`countedIncid'` for `countedIncid`): uniform in the chart because there are finitely many charts. -/
theorem count_incid_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V)
    (d : ℕ) (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) (cM : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ch : Chart G), s ≤ ch.m →
      ∀ M₀ : ch.MIdx → RatFunc Fq, (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ Ht : ℝ, 1 ≤ Ht → (countedIncid' G K V P ch R g δ₀ M₀ Ht).Finite ∧
        ((countedIncid' G K V P ch R g δ₀ M₀ Ht).ncard : ℝ) ≤ C * Ht ^ ε := by
  classical
  intro ε hε
  have : Finite (Chart G) := finite_chart G
  have : Fintype (Chart G) := Fintype.ofFinite _
  have hex : ∀ ch : Chart G, ∃ C : ℝ, 0 ≤ C ∧ (s ≤ ch.m → ∀ M₀ : ch.MIdx → RatFunc Fq,
      (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ Ht : ℝ, 1 ≤ Ht → (countedIncid' G K V P ch R g δ₀ M₀ Ht).Finite ∧
        ((countedIncid' G K V P ch R g δ₀ M₀ Ht).ncard : ℝ) ≤ C * Ht ^ ε) := by
    intro ch
    by_cases hch : s ≤ ch.m
    · obtain ⟨C, hC, h⟩ := count_incid_chart G hP hT hBK hG hmax K hK V hV hVK d hd hd1 s hs A
        hAV hAne hanA g hgK hgA P R hR δ₀ hδ₀ hδ₀k cM ch hch ε hε
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hch⟩
  choose Cf hCf hcount using hex
  refine ⟨∑ ch, Cf ch, Finset.sum_nonneg fun ch _ => hCf ch, fun ch hch M₀ hM₀ Ht hHt => ?_⟩
  obtain ⟨h1, h2⟩ := hcount ch hch M₀ hM₀ Ht hHt
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  exact Finset.single_le_sum (fun ch _ => hCf ch) (Finset.mem_univ ch)

end

end ZilberPinkLowDim.Sec7Proofs
