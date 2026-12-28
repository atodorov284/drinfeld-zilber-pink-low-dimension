module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7SmallLog
public import DrinfeldZilberPinkLowDim.Proofs.Sec7TruncationB
public import DrinfeldZilberPinkLowDim.Infra.Sec7GoodField
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Universe
public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Proofs.ZL2Final
public import DrinfeldZilberPinkLowDim.Proofs.Admissible
public import DrinfeldZilberPinkLowDim.Proofs.Sec7Parameters
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.WeakCIT
public import DrinfeldZilberPinkLowDim.Proofs.Sec7CountIncid
public import DrinfeldZilberPinkLowDim.Infra.Sec7PeriodData

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `thm:rigid` from the Section 7 drafts (`rigid_of_drafts`, statement-first)

The frozen `ZilberPinkLowDim.rigid` (`thm:rigid`), wired as in the manuscript's proof:

* `exists_goodField_gens` (proved, `Rigid.exists_goodField_gens_proof`): "Enlarge `K` so that `𝒜` is defined
  over `K`, which changes `c`": a good field `K' ⊇ K` containing the coefficients of generators
  `g_j` of the ideal of `𝒜` (Hilbert basis theorem), with `[K'(x):K']_sep ≤ [K(x):K]_sep ≤
  e [K'(x):K']_sep`.
* `counted_quarter` (proved, from `smalllog_half_proof` and `truncation_b_proof`): at least `D/4`
  of the conjugates are counted (`|z_σ| ≤ R` and `max_j |g_j(σx)|_v ≥ δ₀`).
* `rigid_count` (proved from the helpers below): the counted conjugates number at most
  `C_ε D^{c'' ε}`. A pair `(N, a)` with `max(|N|, |a|) ≤ 2 cx(x)` (`exists_cx_pair_le`, from
  `exists_cx_pair`, proved from `lem:normalized`(e)) and `parameters_proof` give a chart with
  `m = codim ⟨x⟩ ≥ s` and, for each counted conjugate, a point `(u_σ, z_σ)` of `countedIncid` of
  height `≤ Ht ≤ max(1, K₀) D^{κ c}`; `z_σ` determines `σx`, so the count is at most
  `#countedIncid ≤ C Ht^ε` by `count_incid`.
* `count_incid` (proved in `Proofs/Sec7CountIncid.lean` as `count_incid_proof`, from the sorried
  helpers `fibre_card`, `strata`, `bk_ball`, `conj_optimal`, `counted_closure` there): the
  geometric core of AUDIT1 §2.5, `H_BinyaminiKato` applied to the strata of the incidence pieces
  (`lem:truncation`(a), `thm:finitepres`, BK §5.2.2 rescaling, `lem:dominance`, `prop:leaf`).
* `exists_periodData` (proved, `Infra/Sec7PeriodData.lean`): period bases exist (uniformization).
* `degree_bound` (proved): `D ≤ 4 C D^{1/2}` gives `D ≤ 16 C²`.
* `finite_of_degree_bound` (proved): bounded `D` bounds `cx`, so finitely many special closures
  `⟨x⟩` occur (`finite_closures_of_cx_le`, proved from `finite_endDiffs_absE_le`, proved in
  `Infra/Sec7PeriodData.lean`: a ball of `B_λ` is finite, and from the finiteness of `G'[a]`), and each `x` is a
  component of `V ∩ ⟨x⟩` (`lem:isolation`, `isolation_proof`).
* `rigid_proof` (proved): the exact frozen type of `ZilberPinkLowDim.rigid`.

**Universes.** The drafts that use the companion paper (`posfibres`, `truncation_a`, `AL`, `leaf`)
take `H_Pink.{u}`, `H_Tate.{u}` at the universe `u` of `Ki`, while the frozen `rigid` assumes
`H_Pink.{v}`, `H_Tate.{v}`. `rigid_proof` derives the former from the latter with
`ZilberPink.Infra.H_Pink_univ`, `H_Tate_univ`, and then applies `rigid_of_drafts`.
-/

universe u v w

namespace ZilberPinkLowDim.Sec7Proofs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **Enlarging `K`** (proved in `Infra/Sec7GoodField.lean`). -/
theorem exists_goodField_gens (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hVK : IsDefinedOver K V) (A : Set (Fin G.n → Kb))
    (hA : IsZarClosed A) :
    ∃ (K' : IntermediateField (RatFunc Fq) Kb) (l : ℕ) (g : Fin l → MvPolynomial (Fin G.n) Kb)
      (e : ℕ), IsGoodField G K' ∧ IsDefinedOver K' V ∧ (∀ j m, (g j).coeff m ∈ K') ∧
      A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g)) ∧ 1 ≤ e ∧
      ∀ x : Fin G.n → Kb, sepDeg K' x ≤ sepDeg K x ∧ sepDeg K x ≤ e * sepDeg K' x :=
  exists_goodField_gens_proof G K hK V hVK A hA

/-- **At least `D/4` counted conjugates** (`lem:smalllog` and `lem:truncation`(b)). -/
theorem counted_quarter (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (A : Set (Fin G.n → Kb)) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (h₀ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      (∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) ∧
      ∀ x : Fin G.n → Kb, x ∉ A → hhat G x ≤ h₀ →
        sepDeg K x ≤ 4 * {x' | x' ∈ conjSet K x ∧
          (∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R) ∧
          ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}.ncard := by
  obtain ⟨R, hR, hsl⟩ := smalllog_half_proof (Ki := Ki) G hG K hK h₀
  obtain ⟨δ₀, hδ₀, hc, htb⟩ := truncation_b_proof (Ki := Ki) G hG K hK A g hgK hgA h₀
  refine ⟨R, hR, δ₀, hδ₀, hc, fun x hxA hx => ?_⟩
  by_cases hfin : (conjSet K x).Finite
  swap
  · rw [← ncard_conjSet K x, Set.Infinite.ncard hfin]
    exact Nat.zero_le _
  set SL := {x' | x' ∈ conjSet K x ∧
    ∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R}
  set TB := {x' | x' ∈ conjSet K x ∧ ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}
  have h1 : sepDeg K x ≤ 2 * SL.ncard := hsl x hx
  have h2 : 3 * sepDeg K x ≤ 4 * TB.ncard := htb x hxA hx
  have hSL : SL.Finite := hfin.subset fun _ h => h.1
  have hTB : TB.Finite := hfin.subset fun _ h => h.1
  have hU : (SL ∪ TB).ncard ≤ sepDeg K x := by
    rw [← ncard_conjSet K x]
    exact Set.ncard_le_ncard (Set.union_subset (fun _ h => h.1) (fun _ h => h.1)) hfin
  have hIU := Set.ncard_inter_add_ncard_union SL TB hSL hTB
  have hinter : SL ∩ TB = {x' | x' ∈ conjSet K x ∧
      (∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R) ∧
      ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖} := by
    ext x'
    simp only [SL, TB, Set.mem_inter_iff, Set.mem_setOf_eq]
    tauto
  rw [← hinter]
  omega

omit [Fintype Fq] [IsAlgClosed Kb] in
/-- `[K(x):K]_sep ≥ 1`. -/
theorem one_le_sepDeg (K : IntermediateField (RatFunc Fq) Kb) {m : ℕ} (x : Fin m → Kb) :
    1 ≤ sepDeg K x := by
  have : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin (fun y _ =>
      (Algebra.IsIntegral.isIntegral (R := RatFunc Fq) y).tower_top)
  exact Nat.one_le_iff_ne_zero.mpr (Field.instNeZeroFinSepDegree (F := K) (E := IntermediateField.adjoin K (Set.range x))).out

/-- **Period data exist** (proved in `Infra/Sec7PeriodData.lean`): every `ψ_λ` has an `A`-basis of its period
lattice `Λ_λ` of rank `r_λ` in `C_∞` (Drinfeld's analytic uniformization), and `E_λ` has a
`k`-basis inside `B_λ` (`B_λ` is an order of `E_λ`). -/
theorem exists_periodData (hG : IsNormalized G) : Nonempty (PeriodData G Ki) :=
  exists_periodData_proof G

/-- An `E_λ`-basis of `R_{x,λ} ⊗ E_λ` by rows in `R_{x,λ}` (block `λ`). -/
theorem exists_torsRelBasis_block (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (x : Fin G.n → Kb) :
    ∃ (k : ℕ) (N : Fin k → G.Idx lam → ℕ → Kb), (∀ i, IsRow G lam (N i)) ∧
      (∀ i, IsTorsionPt (G.cd.ψ lam) (rowMap G (N i) x)) ∧
      LinearIndependent (G.E lam) (fun i => rowDiff G (N i)) ∧
      Submodule.span (G.E lam) (Set.range fun i => rowDiff G (N i)) =
        Submodule.span (G.E lam) (torsRel G Kb lam x) := by
  classical
  set s := torsRel G Kb lam x
  set W := Submodule.span (G.E lam) s
  have hW : FiniteDimensional (G.E lam) W := by
    rw [show W = _ from PointClosureProof.span_torsRel_eq hG lam x]
    infer_instance
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent (G.E lam) s
  have hbW : ∀ c ∈ b, c ∈ W := fun c hc => Submodule.subset_span (hbs hc)
  have hli' : LinearIndependent (G.E lam) (fun c : b => (⟨c, hbW c c.2⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hli
  have hfin : Finite b := hli'.finite
  let e := (Finite.equivFin b).symm
  have hrow : ∀ c : b, ∃ r : G.Idx lam → ℕ → Kb, IsRow G lam r ∧ rowDiff G r = c ∧
      IsTorsionPt (G.cd.ψ lam) (rowMap G r x) := fun c => hbs c.2
  choose r hr using hrow
  refine ⟨Nat.card b, fun i => r (e i), fun i => (hr (e i)).1, fun i => (hr (e i)).2.2, ?_, ?_⟩
  · have : (fun i => rowDiff G (r (e i))) = (fun c : b => (c : G.Idx lam → Kb)) ∘ e := by
      funext i; exact (hr (e i)).2.1
    rw [this]
    exact hli.comp e e.injective
  · have : Set.range (fun i => rowDiff G (r (e i))) = b := by
      ext c; constructor
      · rintro ⟨i, rfl⟩
        show rowDiff G (r (e i)) ∈ b
        rw [(hr (e i)).2.1]; exact (e i).2
      · intro hc
        refine ⟨e.symm ⟨c, hc⟩, ?_⟩
        show rowDiff G (r (e (e.symm ⟨c, hc⟩))) = c
        rw [(hr _).2.1, Equiv.apply_symm_apply]
    rw [this, hspan]
/-- **A pair `(N, a)` exists for every point** (`lem:normalized`(e) and the definition of `cx`
in `sec:galois`: "By Lemma `lem:normalized`(e) such pairs exist"). -/
theorem exists_cx_pair (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (x : Fin G.n → Kb) :
    ∃ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a : Polynomial Fq)
      (t : Fin G.n → Kb), IsTorsRelBasis G Kb x k N ∧ a ≠ 0 ∧ G.Phi Kb a t = 0 ∧
        x ∈ transl t (idComp (kerRows G Kb N)) := by
  choose k N hN using fun lam => exists_torsRelBasis_block G hG lam x
  have hB : IsTorsRelBasis G Kb x k N := fun lam => hN lam
  obtain ⟨-, -, hcl⟩ := PointClosureProof.normalized_point_closure_proof G (C := Kb) hP hT hG
    hmax x
  obtain ⟨t, ⟨a, ha, hat⟩, hS⟩ := hcl k N hB
  exact ⟨k, N, a, t, hB, ha, hat, hS.2.1 rfl⟩

/-- The counted incidence points of a chart `ch` with fixed `M'_0 = M₀`: pairs `(u, z)` with
`u ∈ k^{UIdx}`, `H(M₀, u) ≤ Ht`, `|z| ≤ R`, `[I | M'_0] z = Ω_Λ u`, `|g_j(e(z))| ≥ δ₀` for some `j`,
and `e(z)` a conjugate `x'` (over `K`) of an optimal point `x` of `V`, with a pair `(N, a)` for `x'`
whose kernel `ker ι(N)` is `ker [I | M'_0]`. (These are the points `(y_σ, z_σ)` of the counted
embeddings in the proof of `thm:rigid`.) -/
def countedIncid (K : IntermediateField (RatFunc Fq) Kb) (V : Set (Fin G.n → Kb))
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

/-- **The Binyamini-Kato count on the incidence pieces** (sorried helper, exact statement): the
geometric core of the proof of `thm:rigid` (AUDIT1 §2.5). For charts with `m ≥ s`, the Laurent
pieces have finite fibres (`lem:truncation`(a)), `thm:finitepres` gives finitely many balls `U` and
fibres of size `≤ c₁` (item (3)), the strata `𝒮_j` of `p(X_U)`, rescaled to unit polydiscs on
`q^{N_1}` discs of radius `|t|` (BK §5.2.2), are families with base `M'` and fibre `u`, and
`H_BinyaminiKato` covers their `k`-points of height `≤ Ht` over `α = M'_0` by `C Ht^ε` pieces. A
zero-dimensional piece has `≤ c₀` points, a positive-dimensional one `≤ N_l` counted points outside
`𝒮_{j+1}` (`lem:dominance`, `prop:leaf` in the form `leaf_card`). Uniform in the chart, in `M₀` with
`|M₀| ≤ c_M`, and in `Ht ≥ 1`. -/
theorem count_incid (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hBK : H_BinyaminiKato Fq Ki)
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
      ∀ Ht : ℝ, 1 ≤ Ht → (countedIncid G K V P ch R g δ₀ M₀ Ht).Finite ∧
        ((countedIncid G K V P ch R g δ₀ M₀ Ht).ncard : ℝ) ≤ C * Ht ^ ε :=
  count_incid_proof G hP hT hBK hG hmax K hK V hV hVK d hd hd1 s hs A hAV hAne hanA g hgK hgA P R
    hR δ₀ hδ₀ hδ₀k cM

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The value of a pair is at least `1`. -/
theorem one_le_cxVal {k : Fin G.cd.ℓ → ℕ} (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (a : Polynomial Fq) : 1 ≤ max (rowsNorm G N) ((Fintype.card Fq : ℝ) ^ a.natDegree) :=
  le_max_of_le_right (one_le_pow₀ (ZilberPink.Infra.FFHeight.one_lt_card Fq).le)

/-- A pair with `max(|N|, |a|) ≤ 2 cx(x)`. -/
theorem exists_cx_pair_le (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (x : Fin G.n → Kb) :
    ∃ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a : Polynomial Fq)
      (t : Fin G.n → Kb), IsTorsRelBasis G Kb x k N ∧ a ≠ 0 ∧ G.Phi Kb a t = 0 ∧
        x ∈ transl t (idComp (kerRows G Kb N)) ∧
        max (rowsNorm G N) ((Fintype.card Fq : ℝ) ^ a.natDegree) ≤ 2 * cx G Kb x := by
  obtain ⟨k₀, N₀, a₀, t₀, h₀⟩ := exists_cx_pair G hP hT hG hmax x
  set S : Set ℝ := {c : ℝ | ∃ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (a : Polynomial Fq) (t : Fin G.n → Kb), IsTorsRelBasis G Kb x k N ∧ a ≠ 0 ∧
    G.Phi Kb a t = 0 ∧ x ∈ transl t (idComp (kerRows G Kb N)) ∧
    c = max (rowsNorm G N) ((Fintype.card Fq : ℝ) ^ a.natDegree)} with hS
  have hne : S.Nonempty := ⟨_, k₀, N₀, a₀, t₀, h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2, rfl⟩
  have hbdd : BddBelow S := ⟨1, by
    rintro c ⟨k, N, a, t, -, -, -, -, rfl⟩
    exact one_le_cxVal G N a⟩
  have hcx : cx G Kb x = sInf S := rfl
  have h1 : 1 ≤ cx G Kb x := by
    rw [hcx]
    refine le_csInf hne ?_
    rintro c ⟨k, N, a, t, -, -, -, -, rfl⟩
    exact one_le_cxVal G N a
  obtain ⟨c, ⟨k, N, a, t, hN, ha, hat, hxt, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (show sInf S < cx G Kb x + 1 by rw [← hcx]; linarith)
  exact ⟨k, N, a, t, hN, ha, hat, hxt, by linarith⟩

/-- **The count** (sorried helper, exact statement; see the module docstring). -/
theorem rigid_count (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V)
    (d : ℕ) (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g)))
    (h₀ c κ : ℝ) (hh₀ : 0 < h₀) (hc : 0 < c) (hκ : 0 < κ) (R : ℝ) (hR : 0 < R) (δ₀ : ℝ)
    (hδ₀ : 0 < δ₀) (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) :
    ∃ c'' : ℝ, 0 < c'' ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin G.n → Kb,
      x ∈ optimalPoints G Kb V → x ∉ A → specialDim G Kb {x} + s ≤ G.n → hhat G x ≤ h₀ →
      cx G Kb x ≤ c * (sepDeg K x : ℝ) ^ κ →
      ({x' | x' ∈ conjSet K x ∧
          (∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R) ∧
          ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}.ncard : ℝ) ≤
        C * (sepDeg K x : ℝ) ^ (c'' * ε) := by
  classical
  obtain ⟨P⟩ := exists_periodData (Ki := Ki) G hG
  have hPv : H_Pink.{v} Fq := ZilberPink.Infra.H_Pink_univ hP
  have hTv : H_Tate.{v} Fq := ZilberPink.Infra.H_Tate_univ hT
  obtain ⟨cp, hcp, hpar⟩ := parameters_proof (Ki := Ki) G hG hmax K hK P
  set K0 : ℝ := cp * (1 + R) ^ cp * (2 * c) ^ cp with hK0
  refine ⟨κ * cp, by positivity, fun ε hε => ?_⟩
  obtain ⟨C, hC, hcount⟩ := count_incid G hP hT hBK hG hmax K hK V hV hVK d hd hd1 s hs A hAV
    hAne hanA g hgK hgA P R hR δ₀ hδ₀ hδ₀k cp ε hε
  refine ⟨C * (max 1 K0) ^ ε, by positivity, fun x hxo hxA hxs hxh hxc => ?_⟩
  obtain ⟨k, N, a, t, hN, ha, hat, hxt, hle⟩ := exists_cx_pair_le G hPv hTv hG hmax x
  obtain ⟨ch, M, hsk, hnorm, hrow, hMb, hMh, ⟨δ, hδ, hδh, hlog⟩, hconj⟩ :=
    hpar x k N a t hN ha hat hxt
  -- the chart has `m = codim ⟨x⟩ ≥ s`
  have hm : s ≤ ch.m := by
    obtain ⟨-, hdim, -⟩ := PointClosureProof.normalized_point_closure_proof G (C := Kb) hPv hTv
      hG hmax x
    have hk : ∀ lam, sDeg G Kb lam x = k lam := by
      intro lam
      rw [sDeg, ← (hN lam).2.2.2, finrank_span_eq_card (hN lam).2.2.1, Fintype.card_fin]
    have : sTot G Kb x = ch.m := by
      rw [sTot, Chart.m]
      exact Finset.sum_congr rfl fun lam _ => by rw [hk, hsk]
    omega
  set X : ℝ := cxPair' G N a with hX
  have hX1 : 1 ≤ X := one_le_cxPair' G N a
  set Ht : ℝ := max 1 (cp * (1 + R) ^ cp * X ^ cp) with hHt
  obtain ⟨hTfin, hTcard⟩ := hcount ch hm M hMb Ht (le_max_left _ _)
  set T := countedIncid G K V P ch R g δ₀ M Ht with hTdef
  set Cnt := {x' | x' ∈ conjSet K x ∧
    (∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R) ∧
    ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖} with hCnt
  -- every counted conjugate comes from a point of `T`
  set φ : (ch.UIdx → RatFunc Fq) × (Fin G.n → Ki) → Fin G.n → Kb := fun w =>
    if h : ∃ x' : Fin G.n → Kb, embPt (Ki := Ki) x' = G.expPt Ki w.2 then h.choose else 0
  have hsub : Cnt ⊆ φ '' T := by
    rintro x' ⟨hx', ⟨z, hz, hzR⟩, j, hj⟩
    obtain ⟨hex, hall⟩ := hlog R x' z hR.le hx' hz hzR
    obtain ⟨uσ, huσ, -⟩ := hex
    obtain ⟨-, -, hht⟩ := hall uσ huσ
    obtain ⟨t', hN', ht', hx''⟩ := hconj x' hx'
    refine ⟨(uσ, z), ⟨hht.trans (le_max_right _ _), hzR, huσ, ⟨j, by rw [hz]; exact hj⟩, x, hxo,
      x', hx', hz, k, N, a, t', hsk, hN', ha, ht', hx'', hrow⟩, ?_⟩
    have h : ∃ x'' : Fin G.n → Kb, embPt (Ki := Ki) x'' = G.expPt Ki z := ⟨x', hz.symm⟩
    simp only [φ, dif_pos h]
    funext i
    have := congrFun (h.choose_spec.trans hz) i
    exact (algebraMap Kb Ki).injective this
  have hcard : (Cnt.ncard : ℝ) ≤ T.ncard := by
    exact_mod_cast (Set.ncard_le_ncard hsub (hTfin.image φ)).trans (Set.ncard_image_le hTfin)
  -- `Ht ≤ max(1, K0) D^{κ cp}`
  set D : ℝ := (sepDeg K x : ℝ) with hD
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast one_le_sepDeg K x
  have hXc : X ≤ 2 * c * D ^ κ := by
    have : X ≤ 2 * cx G Kb x := hle
    nlinarith
  have hDk : 1 ≤ D ^ κ := Real.one_le_rpow hD1 hκ.le
  have hDkc : 1 ≤ D ^ (κ * cp) := Real.one_le_rpow hD1 (by positivity)
  have hHt : Ht ≤ max 1 K0 * D ^ (κ * cp) := by
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hDkc
    · have h1 : X ^ cp ≤ (2 * c * D ^ κ) ^ cp :=
        Real.rpow_le_rpow (by linarith) hXc hcp.le
      have h2 : (2 * c * D ^ κ) ^ cp = (2 * c) ^ cp * D ^ (κ * cp) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith)]
      calc cp * (1 + R) ^ cp * X ^ cp ≤ cp * (1 + R) ^ cp * ((2 * c) ^ cp * D ^ (κ * cp)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2.le) (by positivity)
        _ = K0 * D ^ (κ * cp) := by rw [hK0]; ring
        _ ≤ max 1 K0 * D ^ (κ * cp) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hHtε : Ht ^ ε ≤ (max 1 K0) ^ ε * D ^ (κ * cp * ε) := by
    calc Ht ^ ε ≤ (max 1 K0 * D ^ (κ * cp)) ^ ε :=
          Real.rpow_le_rpow (by positivity) hHt hε.le
      _ = (max 1 K0) ^ ε * D ^ (κ * cp * ε) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith)]
  calc (Cnt.ncard : ℝ) ≤ T.ncard := hcard
    _ ≤ C * Ht ^ ε := hTcard
    _ ≤ C * ((max 1 K0) ^ ε * D ^ (κ * cp * ε)) := mul_le_mul_of_nonneg_left hHtε hC
    _ = C * (max 1 K0) ^ ε * D ^ (κ * cp * ε) := by ring

/-- **Bounded degree from the count**: `D ≤ 4 C D^{1/2}` gives `D ≤ 16 C²`. -/
theorem degree_bound {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (h : D ≤ 4 * (C * D ^ (1 / 2 : ℝ))) :
    D ≤ 16 * C ^ 2 := by
  rcases hD.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have hs : D ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) = D := by
    rw [← Real.rpow_add hpos]; norm_num
  have hspos : 0 < D ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
  have h' : D ^ (1 / 2 : ℝ) ≤ 4 * C := by
    have : D ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) ≤ (4 * C) * D ^ (1 / 2 : ℝ) := by
      rw [hs]; linarith
    exact le_of_mul_le_mul_right this hspos
  calc D = D ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) := hs.symm
    _ ≤ (4 * C) * (4 * C) := mul_le_mul h' h' hspos.le (by positivity)
    _ = 16 * C ^ 2 := by ring

/-- **Differentials of endomorphisms of bounded absolute value** (proved in `Infra/Sec7PeriodData.lean`): `B_λ`
is an order of `E_λ`, and `E_λ ⊗_k k_∞` is a field (one place of `E_λ` above `∞`), so `B_λ` is
discrete in it and a ball of `B_λ` is finite ("Matrices over the `B_λ` with entries of bounded
absolute value form a finite set", `sec:galois`). -/
theorem finite_endDiffs_absE_le (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (X : ℝ) :
    {d : Kb | d ∈ endDiffs (G.cd.ψ lam) ∧ absE (G.E lam) d ≤ X}.Finite :=
  finite_endDiffs_absE_le_proof G lam X

/-- The common kernel of a family of sets of rows. -/
def kerRowSets (Fs : ∀ lam : Fin G.cd.ℓ, Set (G.Idx lam → ℕ → Kb)) : Set (Fin G.n → Kb) :=
  {y | ∀ lam, ∀ r ∈ Fs lam, rowMap G r y = 0}

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem absE_le_rowsNorm {k : Fin G.cd.ℓ → ℕ} (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (lam : Fin G.cd.ℓ) (i : Fin (k lam)) (j : G.Idx lam) :
    absE (G.E lam) (N lam i j 0) ≤ rowsNorm G N := by
  unfold rowsNorm
  refine le_trans ?_ (le_ciSup (f := fun lam : Fin G.cd.ℓ => ⨆ (i : Fin (k lam)) (j : G.Idx lam),
    absE (G.E lam) (N lam i j 0)) (Set.finite_range _).bddAbove lam)
  refine le_trans ?_ (le_ciSup (f := fun i : Fin (k lam) => ⨆ (j : G.Idx lam),
    absE (G.E lam) (N lam i j 0)) (Set.finite_range _).bddAbove i)
  exact le_ciSup (f := fun j : G.Idx lam => absE (G.E lam) (N lam i j 0))
    (Set.finite_range _).bddAbove j

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem finite_natDegree_le (m : ℕ) : {a : Polynomial Fq | a.natDegree ≤ m}.Finite := by
  refine Set.Finite.subset ((Set.finite_univ (α := Fin (m + 1) → Fq)).image
    (fun c => ∑ i : Fin (m + 1), Polynomial.monomial i (c i))) ?_
  intro a ha
  refine ⟨fun i => a.coeff i, Set.mem_univ _, ?_⟩
  conv_rhs => rw [a.as_sum_range' (m + 1) (Nat.lt_succ_of_le ha)]
  rw [Finset.sum_range]

/-- **Bounded complexity gives finitely many special closures** (`sec:galois`, after the
definition of `cx`): "Matrices over the `B_λ` with entries of bounded absolute value form a finite
set, and `G'[a]` is finite. So points of bounded complexity have only finitely many special
closures." A pair `(N, a, t)` with `max(|N|, |a|) ≤ 2B` exists (`exists_cx_pair_le`), and
`⟨x⟩ = t + (ker f_N)^0` depends only on the sets of rows of `N` and on `t`. -/
theorem finite_closures_of_cx_le (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (B : ℝ) :
    {S : Set (Fin G.n → Kb) | ∃ x : Fin G.n → Kb, cx G Kb x ≤ B ∧
      IsSpecialClosure G Kb S {x}}.Finite := by
  classical
  set X : ℝ := 2 * B
  -- rows of bounded size
  set Rw : ∀ lam : Fin G.cd.ℓ, Set (G.Idx lam → ℕ → Kb) := fun lam =>
    {r | IsRow G lam r ∧ ∀ j, absE (G.E lam) (r j 0) ≤ X}
  have hRw : ∀ lam, (Rw lam).Finite := by
    intro lam
    have hD := finite_endDiffs_absE_le G hG lam X
    refine Set.Finite.of_finite_image (f := fun r j => r j 0) ((Set.Finite.pi
      (t := fun _ : G.Idx lam => {d : Kb | d ∈ endDiffs (G.cd.ψ lam) ∧
      absE (G.E lam) d ≤ X}) fun _ => hD).subset ?_) ?_
    · rintro _ ⟨r, hr, rfl⟩ j _
      exact ⟨⟨r j, hr.1 j, rfl⟩, hr.2 j⟩
    · intro r hr r' hr' h
      funext j
      exact PointClosureProof.endo_eq_of_diff (hr.1 j) (hr'.1 j) (congrFun h j)
  set Fam : Set (∀ lam : Fin G.cd.ℓ, Set (G.Idx lam → ℕ → Kb)) :=
    Set.pi Set.univ fun lam => {F | F ⊆ Rw lam}
  have hFam : Fam.Finite := Set.Finite.pi fun lam => (hRw lam).finite_subsets
  -- torsion points of bounded order
  set Tset : Set (Fin G.n → Kb) := ⋃ a ∈ {a : Polynomial Fq | a.natDegree ≤ ⌊Real.logb
    (Fintype.card Fq) (max X 1)⌋₊}, {t | a ≠ 0 ∧ G.Phi Kb a t = 0}
  have hTset : Tset.Finite := by
    refine (finite_natDegree_le _).biUnion fun a _ => ?_
    by_cases ha : a = 0
    · exact Set.finite_empty.subset fun t ht => (ht.1 ha).elim
    · have hc := ZilberPink.Infra.card_ker_Phi (G := G) (C := Kb) ha
      have hne : Nat.card {x : Fin G.n → Kb // G.Phi Kb a x = 0} ≠ 0 := by
        rw [hc]
        exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ Fintype.card_ne_zero
      exact ((Set.finite_coe_iff (s := {x : Fin G.n → Kb | G.Phi Kb a x = 0})).1
        (Nat.finite_of_card_ne_zero hne)).subset fun t ht => ht.2
  refine ((hFam.prod hTset).image fun p => transl p.2 (idComp (kerRowSets G p.1))).subset ?_
  rintro S ⟨x, hxB, hS⟩
  obtain ⟨k, N, a, t, hN, ha, hat, hxt, hle⟩ := exists_cx_pair_le G hP hT hG hmax x
  have hval : max (rowsNorm G N) ((Fintype.card Fq : ℝ) ^ a.natDegree) ≤ X := by
    have := hle.trans (mul_le_mul_of_nonneg_left hxB (by norm_num))
    exact this
  obtain ⟨-, -, hcl⟩ := PointClosureProof.normalized_point_closure_proof G (C := Kb) hP hT hG
    hmax x
  obtain ⟨t₁, -, hS₁⟩ := hcl k N hN
  have hSeq : S = transl t₁ (idComp (kerRows G Kb N)) :=
    le_antisymm (hS.2.2 _ hS₁.1 hS₁.2.1) (hS₁.2.2 _ hS.1 hS.2.1)
  have hH : IsAlgSubgroup (idComp (kerRows G Kb N)) := by
    rw [PointClosureProof.idComp_kerRows_eq G hG x hN]
    exact (SpecialGeneric.special_isConnAlgSubgroup_aux Kb _).1.1
  have hx₁ : x ∈ transl t₁ (idComp (kerRows G Kb N)) := hS₁.2.1 rfl
  have hker : kerRows G Kb N = kerRowSets G (fun lam => Set.range (N lam)) := by
    ext y
    simp only [kerRows, kerRowSets, Set.mem_setOf_eq, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
  refine ⟨(fun lam => Set.range (N lam), t), ⟨?_, ?_⟩, ?_⟩
  · intro lam _
    rintro _ ⟨i, rfl⟩
    exact ⟨(hN lam).1 i, fun j => (absE_le_rowsNorm G N lam i j).trans
      ((le_max_left _ _).trans hval)⟩
  · refine Set.mem_biUnion (x := a) ?_ ⟨ha, hat⟩
    show a.natDegree ≤ _
    have hq : (1 : ℝ) < Fintype.card Fq := ZilberPink.Infra.FFHeight.one_lt_card Fq
    have h1 : (Fintype.card Fq : ℝ) ^ a.natDegree ≤ max X 1 :=
      ((le_max_right _ _).trans hval).trans (le_max_left _ _)
    have h2 : (a.natDegree : ℝ) ≤ Real.logb (Fintype.card Fq) (max X 1) := by
      rw [Real.le_logb_iff_rpow_le hq (lt_of_lt_of_le one_pos (le_max_right _ _)),
        Real.rpow_natCast]
      exact h1
    exact Nat.le_floor h2
  · show transl t (idComp (kerRowSets G fun lam => Set.range (N lam))) = S
    rw [← hker, hSeq, ← WeakCIT.transl_eq_of_mem hH hxt, WeakCIT.transl_eq_of_mem hH hx₁]

/-- `D^κ ≤ max(D₀^κ, 1)` for `1 ≤ D ≤ D₀` and any real `κ`. -/
theorem rpow_le_max_of_le {D D₀ κ : ℝ} (hD : 1 ≤ D) (hDD₀ : D ≤ D₀) :
    D ^ κ ≤ max (D₀ ^ κ) 1 := by
  rcases le_total 0 κ with hκ | hκ
  · exact (Real.rpow_le_rpow (by linarith) hDD₀ hκ).trans (le_max_left _ _)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hD hκ).trans (le_max_right _ _)

/-- **Finiteness from bounded degree**: bounded `D` bounds `cx`, so finitely many special closures
`⟨x⟩` occur (`finite_closures_of_cx_le`), and each `x` is an isolated point of `V ∩ ⟨x⟩`
(`lem:isolation`), hence an irreducible component of it, and a closed set has finitely many
components. -/
theorem finite_of_degree_bound (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (A : Set (Fin G.n → Kb)) (s : ℕ)
    (h₀ c κ : ℝ) (D₀ : ℕ) :
    {x | x ∈ optimalPoints G Kb V ∧ x ∉ A ∧ specialDim G Kb {x} + s ≤ G.n ∧ hhat G x ≤ h₀ ∧
      cx G Kb x ≤ c * (sepDeg K x : ℝ) ^ κ ∧ sepDeg K x ≤ D₀}.Finite := by
  classical
  set B : ℝ := |c| * max ((D₀ : ℝ) ^ κ) 1
  have hfinS := finite_closures_of_cx_le G hP hT hG hmax B
  have hiso := (isolation_proof G (C := Kb) hP hT V hV).1
  set F : Set (Fin G.n → Kb) → Set (Fin G.n → Kb) := fun S =>
    {x | IsSpecialVar G Kb S ∧ IsComponentOf {x} (V ∩ S)} with hF
  have hFfin : ∀ S, (F S).Finite := by
    intro S
    by_cases hS : IsSpecialVar G Kb S
    · have hc := Infra.setOf_isComponentOf_finite
        (Infra.isZarClosed_inter hV.1 (AdmissibleProof.isZarClosed_specialVar hS))
      refine (hc.preimage (f := fun x : Fin G.n → Kb => ({x} : Set (Fin G.n → Kb)))
        (fun x _ y _ h => Set.singleton_injective h)).subset ?_
      intro x hx
      exact hx.2
    · refine Set.finite_empty.subset ?_
      intro x hx
      exact absurd hx.1 hS
  refine (hfinS.biUnion fun S _ => hFfin S).subset ?_
  rintro x ⟨hxo, -, -, -, hxc, hxD⟩
  obtain ⟨S, hS⟩ := special_closure_exists_proof G (C := Kb) hP hT {x}
    (Anomalous.isIrred_singleton x)
  have hcxB : cx G Kb x ≤ B := by
    refine hxc.trans ?_
    have h1 : (1 : ℝ) ≤ sepDeg K x := by exact_mod_cast one_le_sepDeg K x
    have h2 : (sepDeg K x : ℝ) ≤ D₀ := by exact_mod_cast hxD
    have h3 := rpow_le_max_of_le (κ := κ) h1 h2
    have h0 : 0 ≤ (sepDeg K x : ℝ) ^ κ := Real.rpow_nonneg (by linarith) _
    calc c * (sepDeg K x : ℝ) ^ κ ≤ |c| * (sepDeg K x : ℝ) ^ κ :=
          mul_le_mul_of_nonneg_right (le_abs_self c) h0
      _ ≤ B := mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
  refine Set.mem_biUnion (x := S) ⟨x, hcxB, hS⟩ ?_
  have hI := hiso x hxo S hS
  refine ⟨hS.1, Anomalous.isIrred_singleton x, Set.singleton_subset_iff.mpr hI.1, ?_⟩
  intro X' hX' hxX' hX'S
  exact hI.2 X' hX' (hxX' rfl) hX'S

/-- **`thm:rigid` from the drafts** (with `H_Pink`, `H_Tate` also at the universe of `Ki`; see the
module docstring). -/
theorem rigid_of_drafts (hPu : H_Pink.{u} Fq) (hTu : H_Tate.{u} Fq)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V)
    (d : ℕ) (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hA : IsZarClosed A) (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A)
    (h₀ c κ : ℝ) (hh₀ : 0 < h₀) (hc : 0 < c) (hκ : 0 < κ) :
    {x | x ∈ optimalPoints G Kb V ∧ x ∉ A ∧ specialDim G Kb {x} + s ≤ G.n ∧ hhat G x ≤ h₀ ∧
      cx G Kb x ≤ c * (sepDeg K x : ℝ) ^ κ}.Finite := by
  obtain ⟨K', l, g, e, hK', hVK', hgK, hgA, he, hdeg⟩ :=
    exists_goodField_gens G K hK V hVK A hA
  obtain ⟨R, hR, δ₀, hδ₀, hδ₀k, hq⟩ := counted_quarter (Ki := Ki) G hG K' hK' A g hgK hgA h₀
  set c' : ℝ := c * (e : ℝ) ^ κ
  have hc' : 0 < c' := mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast he) κ)
  obtain ⟨c'', hc'', hcount⟩ := rigid_count (Ki := Ki) G hPu hTu hBK hG hmax K' hK' V hV hVK' d hd
    hd1 s hs A hAV hAne hanA g hgK hgA h₀ c' κ hh₀ hc' hκ R hR δ₀ hδ₀ hδ₀k
  obtain ⟨C, hC, hcountC⟩ := hcount (1 / (2 * c'')) (by positivity)
  -- every point of `𝒫` has `[K(x):K]_sep ≤ e ⌊16 C²⌋₊ + e`
  set D₀ : ℕ := e * (⌊16 * C ^ 2⌋₊ + 1)
  refine (finite_of_degree_bound G hP hT hG hmax K hK V hV A s h₀ c κ D₀).subset ?_
  rintro x ⟨hxo, hxA, hxs, hxh, hxc⟩
  refine ⟨hxo, hxA, hxs, hxh, hxc, ?_⟩
  obtain ⟨hle1, hle2⟩ := hdeg x
  have hcx' : cx G Kb x ≤ c' * (sepDeg K' x : ℝ) ^ κ := by
    refine hxc.trans ?_
    have h1 : (sepDeg K x : ℝ) ≤ e * sepDeg K' x := by exact_mod_cast hle2
    calc c * (sepDeg K x : ℝ) ^ κ ≤ c * ((e : ℝ) * sepDeg K' x) ^ κ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hκ.le) hc.le
      _ = c' * (sepDeg K' x : ℝ) ^ κ := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
  have hA' := hcountC x hxo hxA hxs hxh hcx'
  have hq' := hq x hxA hxh
  have hexp : c'' * (1 / (2 * c'')) = 1 / 2 := by field_simp
  rw [hexp] at hA'
  have hD : (sepDeg K' x : ℝ) ≤ 16 * C ^ 2 := by
    refine degree_bound (Nat.cast_nonneg _) hC ?_
    have : (sepDeg K' x : ℝ) ≤ 4 * ({x' | x' ∈ conjSet K' x ∧
        (∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R) ∧
        ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}.ncard : ℝ) := by exact_mod_cast hq'
    linarith
  have hD' : sepDeg K' x ≤ ⌊16 * C ^ 2⌋₊ + 1 := by
    have := Nat.lt_floor_add_one (16 * C ^ 2)
    have : (sepDeg K' x : ℝ) < ⌊16 * C ^ 2⌋₊ + 1 := lt_of_le_of_lt hD this
    exact_mod_cast this.le
  exact hle2.trans (Nat.mul_le_mul_left e hD')


/-- **`thm:rigid`** (`ZilberPinkLowDim.rigid`, exact frozen type). The hypotheses `H_Pink.{u}`,
`H_Tate.{u}` at the universe of `Ki` needed by the drafts come from `H_Pink.{v}`, `H_Tate.{v}` by
`ZilberPink.Infra.H_Pink_univ`, `H_Tate_univ` (finitely generated fields are countable). -/
theorem rigid_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V)
    (d : ℕ) (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hA : IsZarClosed A) (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A)
    (h₀ c κ : ℝ) (hh₀ : 0 < h₀) (hc : 0 < c) (hκ : 0 < κ) :
    {x | x ∈ optimalPoints G Kb V ∧ x ∉ A ∧ specialDim G Kb {x} + s ≤ G.n ∧ hhat G x ≤ h₀ ∧
      cx G Kb x ≤ c * (sepDeg K x : ℝ) ^ κ}.Finite :=
  rigid_of_drafts G (ZilberPink.Infra.H_Pink_univ hP : H_Pink.{u} Fq)
    (ZilberPink.Infra.H_Tate_univ hT : H_Tate.{u} Fq) hP hT hBK hG hmax K hK V hV hVK d hd hd1 s
    hs A hA hAV hAne hanA h₀ c κ hh₀ hc hκ

end

end ZilberPinkLowDim.Sec7Proofs
