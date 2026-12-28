module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosN1
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Dirichlet
public import DrinfeldZilberPinkLowDim.Proofs.Polar
public import DrinfeldZilberPinkLowDim.Proofs.Admissible
public import DrinfeldZilberPinkLowDim.Infra.KerComponents
public import DrinfeldZilberPinkLowDim.Infra.EndoHeight
import all Mathlib.Basic.Real.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `thm:bhpos` (task ZL-19, `opus-zpl-s5d`)

Statement: `ZilberPinkLowDim.Sec5Draft.bhpos` (`StatementSec5Draft.lean`, under audit AUDIT2).
Discharged by `bhpos_of_deps`, which takes the draft statements `prop:onetuple` and
`prop:continuity` as hypotheses with their exact draft types (specialised to `G`, `hG hmax`).

Manuscript proof (preprint v1, `0363a53`): induction on `dim X`.

* `dim X = 0`: `X` is a point (`eq_singleton_of_vdim_zero`).
* `X` satisfies `(i)_s`: then `X^{oa,[s]} = ∅` (`mem_anLocus_of_altIWith`). This covers `s < d`
  with `H = G'` (`altIWith_lieAll`).
* `s ≥ n`: the points with `s(y) ≥ s` are torsion (`torsion_of_sTot`), of canonical height `0`
  (`hhat_eq_zero_of_torsion`, from the canonical height infrastructure
  `ZilberPink.Infra.FFHeight`).
* `d ≤ s ≤ n - 1` and `(i)_s` fails: `Pos(X, s)` gives `δ^{(S)}_X > 0` on every `Reg_S`, hence
  `c_3(X, s) > 0` (`c3_pos`, proved: `Reg_S` compact by `einf_properSpace`, `δ^{(S)}_X` continuous
  by `prop:continuity`, finitely many splits), and `bhpos_height` (**sorried helper**, exact
  statement) gives a proper closed `Z` with `ĥ` bounded on the points of `X ∖ Z` with
  `s(y) ≥ s` (`lem:approxrel`, `prop:onetuple`, `ĥ = h + O(1)`). The points of `X ∩ Z` lie on the
  finitely many components `Y_k` of `X ∩ Z`, of smaller dimension, and are not on an
  `s`-anomalous subvariety of `Y_k`; induction applies (`bhpos_of_deps`).
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

namespace Sec5BHPos

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)

/-! ## 1. Alternative `(i)_s` -/

/-- Under `(i)_s`, every point of `X` lies on an `s`-anomalous subvariety of `X`. -/
theorem mem_anLocus_of_altIWith {X : Set (Fin G.n → Kb)} {s : ℕ} {R : G.RelSys}
    (h : AltIWith G X s R) {p : Fin G.n → Kb} (hp : p ∈ X) : p ∈ anLocus G Kb s X := by
  obtain ⟨W, hW, hpW, hWsub, hW1, hWineq⟩ := h p hp
  exact ⟨W, ⟨hW, p, R, fun w hw => (hWsub hw).2, hW1, hWineq⟩, fun w hw => (hWsub hw).1, hpW⟩

/-- `(i)_s` with `H = G'` holds when `s < dim X`. -/
theorem altIWith_lieAll {X : Set (Fin G.n → Kb)} (hX : IsIrred X) {s : ℕ}
    (hs : s + 1 ≤ vdim X) : AltIWith G X s RelSys.lieAll := by
  intro p hp
  refine ⟨X, hX, hp, fun z hz => ⟨hz, ?_⟩, ?_, ?_⟩
  · rw [SpecialGeneric.specialSet_lieAll Kb]
    exact ⟨-p + z, trivial, add_neg_cancel_left p z⟩
  · rw [Sec5BH.varDim_eq_vdim hX]; exact_mod_cast (show 1 ≤ vdim X by omega)
  · rw [WeakCIT.lieAll_dim, Sec5BH.varDim_eq_vdim hX]
    exact_mod_cast (show s + G.n + 1 ≤ vdim X + G.n by omega)

/-! ## 2. Torsion points -/

/-- `s(y) ≥ n` forces `y` to be torsion (`dim ⟨y⟩ = 0`). -/
theorem torsion_of_sTot (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) {y : Fin G.n → Kb} (hy : G.n ≤ sTot G Kb y) : IsTorsion G Kb y := by
  have hsum := (PointClosureProof.normalized_point_closure_proof G hP hT hG hmax y).2.1
  have h0 : specialDim G Kb {y} = 0 := by omega
  obtain ⟨t, R, ht, hR, hsub⟩ := OptimalProofs.specialDim_spec G ({y} : Set (Fin G.n → Kb))
  rw [h0] at hR
  have hyt := hsub (Set.mem_singleton y)
  rw [OptimalProofs.specialSet_eq_zero_of_dim G hR] at hyt
  obtain ⟨z, hz, hzy⟩ := hyt
  rw [Set.mem_singleton_iff] at hz
  subst hz
  have hty : t = y := by simpa using hzy
  exact hty ▸ ht

/-- Torsion points have canonical height `0` (from `ZilberPink.Infra.FFHeight`). -/
theorem hhat_eq_zero_of_torsion {y : Fin G.n → Kb} (hy : IsTorsion G Kb y) : hhat G y = 0 := by
  obtain ⟨a, ha, hay⟩ := hy
  have h1 := Infra.FFHeight.canHeightProd_Phi G ha y
  rw [hay] at h1
  have h0 : Infra.FFHeight.canHeightProd G.φ (0 : Fin G.n → Kb) = 0 := by
    simp [Infra.FFHeight.canHeightProd]
  rw [h0] at h1
  have hterm : ∀ i, Infra.FFHeight.canHeight (G.φ i) (y i) = 0 := by
    intro i
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (Fintype.card Fq : ℝ) ^ ((G.φ j).r * a.natDegree) *
        Infra.FFHeight.canHeight (G.φ j) (y j) := fun j _ =>
      mul_nonneg (by positivity) (Infra.FFHeight.canHeight_nonneg _ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h1.symm i (Finset.mem_univ i)
    rcases mul_eq_zero.mp this with h | h
    · exfalso
      have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
      exact absurd h (pow_pos this _).ne'
    · exact h
  simp [hhat, Infra.FFHeight.canHeightProd, hterm]

/-! ## 3. Dimension zero and components -/

theorem eq_singleton_of_vdim_zero {X : Set (Fin G.n → Kb)} (hX : IsIrred X) (h0 : vdim X = 0)
    {x : Fin G.n → Kb} (hx : x ∈ X) : X = {x} :=
  (Sec5BH.eq_of_subset_of_varDim_le (Anomalous.isIrred_singleton x) hX
    (Set.singleton_subset_iff.2 hx) (by
      rw [Sec5BH.varDim_eq_vdim hX, h0, OptimalProofs.varDim_singleton]; rfl)).symm

/-- A point of a closed set lies on one of its irreducible components. -/
theorem exists_component {Y : Set (Fin G.n → Kb)} {y : Fin G.n → Kb} (hy : y ∈ Y) :
    ∃ W, IsComponentOf W Y ∧ y ∈ W := by
  obtain ⟨W, hyW, ⟨hW, hWY⟩, hmax⟩ := Infra.exists_maximal_superset
    (fun W => IsIrred W ∧ W ⊆ Y) (fun W h => h.1)
    (W₀ := {y}) ⟨Anomalous.isIrred_singleton y, Set.singleton_subset_iff.2 hy⟩
  exact ⟨W, ⟨hW, hWY, fun W' hW' hWW' hW'Y => hmax W' ⟨hW', hW'Y⟩ hWW'⟩,
    hyW (Set.mem_singleton y)⟩

/-- An irreducible proper closed subset of an irreducible `X` has smaller dimension. -/
theorem vdim_lt_of_component {X Z W : Set (Fin G.n → Kb)} (hX : IsIrred X) (hXZ : ¬ X ⊆ Z)
    (hW : IsIrred W) (hWsub : W ⊆ X ∩ Z) : vdim W < vdim X := by
  have hne : W ≠ X := fun h => hXZ (h ▸ fun w hw => (hWsub hw).2)
  have := Infra.varDim_lt_of_ssubset hW hX
    (ssubset_of_subset_of_ne (fun w hw => (hWsub hw).1) hne)
  rw [Sec5BH.varDim_eq_vdim hW, Sec5BH.varDim_eq_vdim hX] at this
  exact_mod_cast this

/-- Anomalous loci are monotone: an `s`-anomalous subvariety of `Y ⊆ X` is one of `X`. -/
theorem anLocus_mono {Y X : Set (Fin G.n → Kb)} (h : Y ⊆ X) (s : ℕ) :
    anLocus G Kb s Y ⊆ anLocus G Kb s X := by
  rintro y ⟨Z, hZ, hZY, hyZ⟩
  exact ⟨Z, hZ, hZY.trans h, hyZ⟩

/-! ## 4. The height inequality -/

/-- The draft statement `prop:onetuple`, specialised to `G` and `hG hmax`. -/
abbrev OnetupleHyp : Prop :=
  ∀ (X : Set (Fin G.n → Kb)), IsIrred X → 1 ≤ vdim X → ∀ (blk : Fin (vdim X) → Fin G.cd.ℓ)
    (m : ∀ j, G.Idx (blk j) → Kb), (∀ j i, m j i ∈ endDiffs (G.cd.ψ (blk j))) →
    0 < normDeg G G.cd.cls X blk m →
    ∃ Z : Set (Fin G.n → Kb), IsZarClosed Z ∧ ¬ X ⊆ Z ∧ ∃ c : ℝ, ∀ y ∈ X \ Z,
      (normDeg G G.cd.cls X blk m : ℝ) /
          (2 * ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) *
            ∑ j, ∏ i ∈ Finset.univ.erase j, (rowW G G.cd.cls (m i) : ℝ)) *
          projHeight Fq y - c ≤
        ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (rowEvalB G G.cd.cls (m j) y)

/-- `δ^{(S)}_X` is continuous on blockwise matrices of type `S` (given `prop:continuity`). -/
theorem deltaSX_continuous (hcont : Sec5PosN1.ContinuityHyp G) (X : Set (Fin G.n → Kb))
    (hX : IsIrred X) (hd : 1 ≤ vdim X) {S : Fin G.cd.ℓ → ℕ}
    [Nonempty {J : Finset (Σ lam, Fin (S lam)) // J.card = vdim X}] :
    Continuous fun Ψ : BMat G G.cd.cls S => deltaSX G G.cd.cls X Ψ := by
  classical
  have hJ : ∀ J : {J : Finset (Σ lam, Fin (S lam)) // J.card = vdim X},
      Continuous fun Ψ : BMat G G.cd.cls S =>
        deltaExt G G.cd.cls X (ι := J.1) (fun j => j.1.1) (fun j => Ψ j.1.1 j.1.2) := by
    intro J
    have hcard : Fintype.card J.1 = vdim X := by simp [J.2]
    obtain ⟨-, hc, -, -⟩ := hcont X hX hd hcard (fun j : J.1 => j.1.1)
    exact hc.comp (continuous_pi fun j => (continuous_apply j.1.2).comp
      (continuous_apply (A := fun lam => Fin (S lam) → BIdx G G.cd.cls lam → Einf G lam) j.1.1))
  refine (Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
    fun J _ => hJ J).congr fun Ψ => ?_
  exact Finset.sup'_univ_eq_ciSup _

/-- `Reg_S` is compact (`E_{λ,∞}` is locally compact, `einf_properSpace`). -/
theorem isCompact_reg (S : Fin G.cd.ℓ → ℕ) : IsCompact {Ψ : BMat G G.cd.cls S | IsReg G Ψ} := by
  classical
  have hp : ∀ lam, ProperSpace (Einf G lam) := fun lam => by
    have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
      endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
    exact Sec5.einf_properSpace G lam
  have hK : IsCompact (Set.pi Set.univ fun lam => Set.pi Set.univ fun (_ : Fin (S lam)) =>
      Set.pi Set.univ fun (_ : BIdx G G.cd.cls lam) => Metric.closedBall (0 : Einf G lam) 1) :=
    isCompact_univ_pi fun lam => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _
  refine hK.of_isClosed_subset ?_ ?_
  · have heq : {Ψ : BMat G G.cd.cls S | IsReg G Ψ} = ⋂ lam,
        ((⋂ a, ⋂ i, {Ψ : BMat G G.cd.cls S | ‖Ψ lam a i‖ ≤ 1}) ∩
          ⋃ e : Fin (S lam) ↪ BIdx G G.cd.cls lam,
            {Ψ : BMat G G.cd.cls S | ‖(Matrix.of fun a b => Ψ lam a (e b)).det‖ = 1}) := by
      ext Ψ
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion, IsReg,
        IsRegMat]
    rw [heq]
    refine isClosed_iInter fun lam => IsClosed.inter
      (isClosed_iInter fun a => isClosed_iInter fun i => isClosed_le ?_ continuous_const)
      (isClosed_iUnion_of_finite fun e => isClosed_eq ?_ continuous_const)
    · exact continuous_norm.comp ((continuous_apply i).comp ((continuous_apply a).comp
        (continuous_apply (A := fun lam => Fin (S lam) → BIdx G G.cd.cls lam → Einf G lam) lam)))
    · refine continuous_norm.comp (Continuous.matrix_det (continuous_matrix fun a b => ?_))
      exact (continuous_apply (e b)).comp ((continuous_apply a).comp
        (continuous_apply (A := fun lam => Fin (S lam) → BIdx G G.cd.cls lam → Einf G lam) lam))
  · intro Ψ hΨ
    simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_const]
    exact fun lam a i => (hΨ lam).1 a i

/-- **`c_3(X, s) > 0`** (`sec:height`, after the definition of `Pos`): by compactness of `Reg_S`,
continuity of `δ^{(S)}_X` and finiteness of the set of splits. -/
theorem c3_pos (hcont : Sec5PosN1.ContinuityHyp G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X)
    (hd : 1 ≤ vdim X) (s : ℕ) (hds : vdim X ≤ s)
    (hpos : ∀ S : Fin G.cd.ℓ → ℕ, IsSplit G G.cd.cls s S →
      ∀ Ψ : BMat G G.cd.cls S, IsReg G Ψ → 0 < deltaSX G G.cd.cls X Ψ) :
    ∃ c3 : ℝ, 0 < c3 ∧ ∀ S : Fin G.cd.ℓ → ℕ, IsSplit G G.cd.cls s S →
      ∀ Ψ : BMat G G.cd.cls S, IsReg G Ψ → c3 ≤ deltaSX G G.cd.cls X Ψ := by
  classical
  have hS : ∀ S : Fin G.cd.ℓ → ℕ, IsSplit G G.cd.cls s S → ∃ c : ℝ, 0 < c ∧
      ∀ Ψ : BMat G G.cd.cls S, IsReg G Ψ → c ≤ deltaSX G G.cd.cls X Ψ := by
    intro S hSs
    have hJne : Nonempty {J : Finset (Σ lam, Fin (S lam)) // J.card = vdim X} := by
      have hcard : (Finset.univ : Finset (Σ lam, Fin (S lam))).card = s := by
        simp [Finset.card_univ, Fintype.card_sigma, hSs.1]
      obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (n := vdim X)
        (by rw [hcard]; exact hds)
      exact ⟨⟨t, ht⟩⟩
    rcases Set.eq_empty_or_nonempty {Ψ : BMat G G.cd.cls S | IsReg G Ψ} with he | hne
    · refine ⟨1, one_pos, fun Ψ hΨ => ?_⟩
      have : Ψ ∈ {Ψ : BMat G G.cd.cls S | IsReg G Ψ} := hΨ
      rw [he] at this
      exact this.elim
    · obtain ⟨Ψ0, hΨ0, hmin⟩ := (isCompact_reg G S).exists_isMinOn hne
        (deltaSX_continuous G hcont X hX hd).continuousOn
      exact ⟨_, hpos S hSs Ψ0 hΨ0, fun Ψ hΨ => hmin hΨ⟩
  choose! c hc hcle using hS
  have hfin : {S : Fin G.cd.ℓ → ℕ | IsSplit G G.cd.cls s S}.Finite := by
    refine (Set.Finite.pi (t := fun lam => Set.Iic (Fintype.card (BIdx G G.cd.cls lam)))
      fun lam => Set.finite_Iic _).subset ?_
    intro S hS'
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const]
    exact hS'.2
  rcases hfin.toFinset.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun S hS' => ?_⟩
    have : S ∈ hfin.toFinset := hfin.mem_toFinset.2 hS'
    rw [he] at this
    exact absurd this (Finset.notMem_empty S)
  · obtain ⟨S0, hS0, hmin⟩ := hfin.toFinset.exists_min_image c hne
    exact ⟨c S0, hc S0 (hfin.mem_toFinset.1 hS0), fun S hS' Ψ hΨ =>
      (hmin S (hfin.mem_toFinset.2 hS')).trans (hcle S hS' Ψ hΨ)⟩

/-! ## 4b. Ingredients of the height inequality -/

/-- `Q_λ = T^{N L / r_λ}` (the draft's `Sec5Draft.QE`, same body). -/
abbrev QEH (lam : Fin G.cd.ℓ) (Nn L : ℕ) : G.E lam :=
  algebraMap (RatFunc Fq) (G.E lam)
    (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r)))

/-- `𝓕_N` of `lem:approxrel` (the draft's `Sec5Draft.familyF`, same body). -/
def familyFH (Nn L : ℕ) :
    Set (Σ S : Fin G.cd.ℓ → ℕ, ∀ lam, Fin (S lam) → G.Idx lam → G.E lam) :=
  {P | (∃ s, IsSplit G G.cd.cls s P.1) ∧ (∀ lam a i, P.2 lam a i ∈ intE G lam) ∧
    ∀ lam, IsRegMat G (fun a i => coeE G (P.2 lam a i) / coeE G (QEH G lam Nn L))}

/-- The draft statement `lem:approxrel`, specialised to `G` and `hG hmax`. -/
abbrev ApproxrelHyp : Prop :=
  ∀ (ρ : Fin G.cd.ℓ → ℝ),
    (∀ lam, 0 < ρ lam ∧ ∀ z : Einf G lam, ∃ c ∈ intE G lam, ‖z - coeE G c‖ ≤ ρ lam) →
    ∀ (Nn : ℕ), 1 ≤ Nn →
    (∀ lam, ρ lam < (Fintype.card Fq : ℝ) ^
      (Nn * (Finset.univ.lcm fun mu => (G.cd.ψ mu).r) / (G.cd.ψ lam).r)) →
    (familyFH G Nn (Finset.univ.lcm fun mu => (G.cd.ψ mu).r)).Finite ∧
    ∀ (s : ℕ) (y : Fin G.n → Kb), s ≤ sTot G Kb y →
      ∃ P ∈ familyFH G Nn (Finset.univ.lcm fun mu => (G.cd.ψ mu).r), IsSplit G G.cd.cls s P.1 ∧
        ∀ lam a, ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
            (rowEvalB G G.cd.cls (fun i => (P.2 lam a i : Kb)) y) ≤
          (⨆ mu, ρ mu ^ (G.cd.ψ mu).r) * hhat G y

omit [Fintype Fq] in
/-- **`q^{deg_τ b} ≤ |∂b|^r`** (from `Infra.EndoHeight.card_pow_le_absE_pow` at the top `τ`-degree, shared with
`lem:approxrel`'s `canHeight_evalAdd_endo_le`). `deg_τ` is a valuation on `End ψ ⊆ E` extending `r` times the degree
of `A`, and `∞` has a unique place above it in `E` (`minpoly_map_kinf_irreducible`). Proof: with
`P = ∑ p_i X^i` the minimal polynomial of `x = ∂b` (coefficients in `A`), `∑ ψ_{p_i} b^i = 0`; if
`e > r log_q |x|`, the term `b^d` has strictly the largest `τ`-degree, since
`deg p_i ≤ (d - i) log_q |x|` (spectral norm). -/
theorem pow_tauDeg_le_absE_pow [Fintype Fq] (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)
    {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) {e : ℕ} (he : b e ≠ 0) :
    (Fintype.card Fq : ℝ) ^ e ≤ absE (endField ψ) (b 0) ^ ψ.r := by
  classical
  obtain ⟨N, hN⟩ := hb.2.2.1
  have heN : e ≤ N := by
    by_contra h
    exact he (hN e (by omega))
  have hE'ne : b (Nat.findGreatest (fun i => b i ≠ 0) N) ≠ 0 :=
    Nat.findGreatest_spec (P := fun i => b i ≠ 0) heN he
  have heE' : e ≤ Nat.findGreatest (fun i => b i ≠ 0) N := Nat.le_findGreatest heN he
  have htop : ∀ i, Nat.findGreatest (fun i => b i ≠ 0) N < i → b i = 0 := by
    intro i hi
    by_cases hiN : i ≤ N
    · by_contra h
      exact Nat.findGreatest_is_greatest hi hiN h
    · exact hN i (by omega)
  refine le_trans ?_ (Infra.EndoHeight.card_pow_le_absE_pow ψ hb htop hE'ne)
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) heE'

/-- **`h(y_i) ≤ h_{ℙ^N}(1 : y)`**: the height of a coordinate is at most the projective height
of the point (both with the normalization `h(T) = log q`). In `L = k(y)`,
`h(y_i) = h_L(y_i : 1) / [L : k]` (`absLogHeight_of_mem`, `logHeight₁_eq_logHeight`) and
`(y_i : 1)` is a subfamily of `(1 : y)` (`logHeight_comp_le`). -/
theorem stdHeight_le_projHeight {N : ℕ} (y : Fin N → Kb) (i : Fin N) :
    ZilberPink.Infra.FFHeight.stdHeight Fq Kb (y i) ≤ projHeight Fq y := by
  classical
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : ∀ j, IsAlgebraic (RatFunc Fq) (y j) := fun j => Algebra.IsAlgebraic.isAlgebraic _
  unfold ZilberPink.Infra.FFHeight.stdHeight projHeight absProjHeight
  rw [dif_pos h]
  haveI : FiniteDimensional (RatFunc Fq) (IntermediateField.adjoin (RatFunc Fq) (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin (fun x ⟨j, hj⟩ => hj ▸ (h j).isIntegral)
  rw [ZilberPink.Infra.FFHeight.ratFuncAbsLogHeight,
    ZilberPink.Infra.FFHeight.absLogHeight_of_mem _ _ _
      (IntermediateField.adjoin (RatFunc Fq) (Set.range y))
      (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  letI : Height.AdmissibleAbsValues (IntermediateField.adjoin (RatFunc Fq) (Set.range y)) :=
    ZilberPink.Infra.FFHeight.admissibleAbsValues
      ((TauCeti.IsFunctionField.ratFunc Fq).finite_extension
        (E := IntermediateField.adjoin (RatFunc Fq) (Set.range y)))
      (Fintype.card Fq) (ZilberPink.Infra.FFHeight.one_lt_card (Fq := Fq))
  rw [ZilberPink.Infra.FFHeight.ffLogHeight, Height.logHeight₁_eq_logHeight]
  refine le_of_eq_of_le ?_ (Height.logHeight_comp_le ![some i, none] _)
  congr 1
  funext j
  fin_cases j <;> rfl

/-- `w(c) ≤ M` when `|c_i|^{r_λ} ≤ M` for all `i` and `M ≥ 1`. -/
theorem rowW_le (lam : Fin G.cd.ℓ) (c : G.Idx lam → Kb)
    (hc : ∀ i, c i ∈ endDiffs (G.cd.ψ lam)) {M : ℝ} (hM : 1 ≤ M)
    (hcM : ∀ i, absE (G.E lam) (c i) ^ (G.cd.ψ lam).r ≤ M) :
    (rowW G G.cd.cls c : ℝ) ≤ M := by
  classical
  have hent : ∀ j : G.Idx lam,
      (Fintype.card Fq : ℝ) ^ sSup {e : ℕ | endoOf G lam (c j) e ≠ 0} ≤ M := by
    intro j
    have hspec : IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (endoOf G lam (c j)) ∧
        endoOf G lam (c j) 0 = c j := Classical.epsilon_spec (hc j)
    by_cases hT : ({e : ℕ | endoOf G lam (c j) e ≠ 0}).Nonempty ∧
        BddAbove {e : ℕ | endoOf G lam (c j) e ≠ 0}
    · have hmem := Nat.sSup_mem hT.1 hT.2
      have := pow_tauDeg_le_absE_pow (G.cd.ψ lam) (G.cd.ψ_s lam) hspec.1 hmem
      rw [hspec.2] at this
      exact this.trans (hcM j)
    · have h0 : sSup {e : ℕ | endoOf G lam (c j) e ≠ 0} = 0 := by
        rcases not_and_or.mp hT with h | h
        · rw [Set.not_nonempty_iff_eq_empty.mp h, csSup_empty, bot_eq_zero]
        · exact Nat.sSup_of_not_bddAbove h
      rw [h0, pow_zero]; exact hM
  unfold rowW
  push_cast
  by_cases hne : Nonempty (G.Idx lam)
  · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite
      (f := fun j : G.Idx lam => sSup {e : ℕ | endoOf G lam (c j) e ≠ 0})
    rw [← hj]; exact hent j
  · rw [not_nonempty_iff] at hne
    rw [ciSup_of_empty, bot_eq_zero, pow_zero]; exact hM

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `genDeg` only depends on the family up to reindexing. -/
theorem genDeg_comp_equiv {N : ℕ} (X : Set (Fin N → Kb)) {ι κ : Type*} (e : κ ≃ ι)
    (f : ι → MvPolynomial (Fin N) Kb) : genDeg X (fun k => f (e k)) = genDeg X f := by
  have h : Set.range (fun k => toFun X (f (e k))) = Set.range (fun i => toFun X (f i)) :=
    e.surjective.range_comp (fun i => toFun X (f i))
  unfold genDeg
  split_ifs with hp
  · rw [h]
  · rfl

/-- `lem:polar` part 4 for tuples indexed by any `ι` with `#ι = dim X`. -/
theorem normDeg_smul_gen (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb))
    (hX : IsIrred X) (hd : 1 ≤ vdim X) {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim X)
    (blk : ι → Fin G.cd.ℓ) (m : ∀ j, G.Idx (blk j) → Kb)
    (hm : ∀ j i, m j i ∈ endDiffs (G.cd.ψ (blk j))) (c : ι → Polynomial Fq) (hc : ∀ j, c j ≠ 0) :
    (normDeg G G.cd.cls X blk (fun j i => polyToK (c j) * m j i) : ℝ) =
      (∏ j, absApow G (blk j) (c j)) * normDeg G G.cd.cls X blk m := by
  classical
  let e : Fin (vdim X) ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  have h := Sec5PolarProof.normDeg_smul G hG hmax X hX hd (fun k => blk (e k))
    (fun k => m (e k)) (fun k i => hm (e k) i) (fun k => c (e k)) (fun k => hc (e k))
  have h1 : normDeg G G.cd.cls X (fun k => blk (e k))
      (fun k i => polyToK (c (e k)) * m (e k) i) =
      normDeg G G.cd.cls X blk (fun j i => polyToK (c j) * m j i) :=
    genDeg_comp_equiv X e (fun j => rowPolyB G G.cd.cls (fun i => polyToK (c j) * m j i))
  have h2 : normDeg G G.cd.cls X (fun k => blk (e k)) (fun k => m (e k)) =
      normDeg G G.cd.cls X blk m :=
    genDeg_comp_equiv X e (fun j => rowPolyB G G.cd.cls (m j))
  rw [h1, h2, Equiv.prod_comp e (fun j => absApow G (blk j) (c j))] at h
  exact h

/-- `δ_X((ψ_j / Q_{λ(j)})_j) = Δ(ψ) / W^{#ι}` for integral rows `ψ_j`, when
`|Q_λ|^{r_λ} = W` for all `λ` (`lem:polar` part 4, twice). -/
theorem deltaE_div_QEH (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb))
    (hX : IsIrred X) (hd : 1 ≤ vdim X) {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim X)
    (blk : ι → Fin G.cd.ℓ) (ψ : ∀ j, G.Idx (blk j) → G.E (blk j))
    (hψ : ∀ j i, ψ j i ∈ intE G (blk j)) (Nn L : ℕ) (W : ℝ)
    (hW : ∀ j, absApow G (blk j) (Polynomial.X ^ (Nn * L / (G.cd.ψ (blk j)).r)) = W) :
    deltaE G G.cd.cls X blk (fun j i => ψ j i / QEH G (blk j) Nn L) =
      (normDeg G G.cd.cls X blk (fun j i => (ψ j i : Kb)) : ℝ) / W ^ Fintype.card ι := by
  classical
  have hend : ∀ j i, ((ψ j i : G.E (blk j)) : Kb) ∈ endDiffs (G.cd.ψ (blk j)) :=
    fun j i => hmax (blk j) _ (ψ j i).2 (hψ j i)
  set Qp : ι → Polynomial Fq := fun j => Polynomial.X ^ (Nn * L / (G.cd.ψ (blk j)).r) with hQp
  have hQ0 : ∀ j, Qp j ≠ 0 := fun j => pow_ne_zero _ Polynomial.X_ne_zero
  have hQK : ∀ j, ((QEH G (blk j) Nn L : G.E (blk j)) : Kb) = polyToK (Qp j) := fun j => rfl
  have hQK0 : ∀ j, polyToK (Fq := Fq) (Kb := Kb) (Qp j) ≠ 0 := by
    intro j
    simp only [polyToK, RingHom.coe_comp, Function.comp_apply, map_ne_zero_iff _
      (algebraMap (RatFunc Fq) Kb).injective]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2 (hQ0 j)
  set m' : ∀ j, G.Idx (blk j) → G.E (blk j) := fun j i => ψ j i / QEH G (blk j) Nn L with hm'
  have hm'K : ∀ j i, ((m' j i : G.E (blk j)) : Kb) = (ψ j i : Kb) / polyToK (Qp j) := by
    intro j i
    rw [← hQK j]
    exact IntermediateField.coe_div _ _ _
  have hex : ∃ a, IsClearing G G.cd.cls blk m' a := by
    refine ⟨Qp, fun j => ⟨hQ0 j, fun i => ?_⟩⟩
    rw [hm'K, mul_div_cancel₀ _ (hQK0 j)]
    exact hend j i
  have ha := Classical.epsilon_spec hex
  set a := Classical.epsilon (IsClearing G G.cd.cls blk m') with ha_def
  have hrows : ∀ j i, polyToK (Qp j) * (polyToK (a j) * ((m' j i : G.E (blk j)) : Kb)) =
      polyToK (a j) * (ψ j i : Kb) := by
    intro j i
    rw [hm'K]
    field_simp [hQK0 j]
  have h1 := normDeg_smul_gen G hG hmax X hX hd hι blk
    (fun j i => polyToK (a j) * ((m' j i : G.E (blk j)) : Kb)) (fun j i => (ha j).2 i) Qp hQ0
  have h2 := normDeg_smul_gen G hG hmax X hX hd hι blk (fun j i => ((ψ j i : G.E (blk j)) : Kb))
    hend a (fun j => (ha j).1)
  have hfun : (fun j (i : G.Idx (blk j)) =>
      polyToK (Qp j) * (polyToK (a j) * ((m' j i : G.E (blk j)) : Kb))) =
      fun j i => polyToK (a j) * ((ψ j i : G.E (blk j)) : Kb) := by
    funext j i; exact hrows j i
  rw [hfun, h2] at h1
  have hprodW : ∏ j, absApow G (blk j) (Qp j) = W ^ Fintype.card ι := by
    rw [Finset.prod_congr rfl fun j _ => hW j, Finset.prod_const, Finset.card_univ]
  rw [hprodW] at h1
  have hpa : 0 < ∏ j, absApow G (blk j) (a j) :=
    Finset.prod_pos fun j _ => pow_pos (by exact_mod_cast Fintype.card_pos) _
  have hWpos : 0 < W := by
    by_cases hι0 : Nonempty ι
    · obtain ⟨j⟩ := hι0
      rw [← hW j]; exact pow_pos (by exact_mod_cast Fintype.card_pos) _
    · exfalso
      rw [not_nonempty_iff, ← Fintype.card_eq_zero_iff, hι] at hι0
      omega
  show (normDeg G G.cd.cls X blk (fun j i => polyToK (a j) * ((m' j i : G.E (blk j)) : Kb)) : ℝ) /
      ∏ j, absApow G (blk j) (a j) = _
  rw [div_eq_div_iff hpa.ne' (pow_pos hWpos _).ne']
  linarith

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Entries of `ψ_λ` with `ψ_λ / Q_λ ∈ Reg` satisfy `|ψ_{ai}|^{r_λ} ≤ W = q^{N L}`. -/
theorem absE_pow_le_of_regMat (lam : Fin G.cd.ℓ) (Nn L : ℕ) (hrL : (G.cd.ψ lam).r ∣ L)
    (x : G.E lam) (hx : ‖coeE G x / coeE G (QEH G lam Nn L)‖ ≤ 1) :
    absE (G.E lam) (x : Kb) ^ (G.cd.ψ lam).r ≤ (Fintype.card Fq : ℝ) ^ (Nn * L) := by
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hq0 : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hne : algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r))
      ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2
        (pow_ne_zero _ Polynomial.X_ne_zero)
  have hQ : absE (G.E lam) ((QEH G lam Nn L : G.E lam) : Kb) =
      (Fintype.card Fq : ℝ) ^ (Nn * L / (G.cd.ψ lam).r) := by
    show absE (G.E lam) (algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq)
      (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r)))) = _
    rw [Sec5.absE_algebraMap _ _ hne, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow,
      zpow_natCast]
  rw [norm_div, Sec5.norm_coeE, Sec5.norm_coeE, hQ, div_le_one (pow_pos hq0 _)] at hx
  calc absE (G.E lam) (x : Kb) ^ (G.cd.ψ lam).r
      ≤ ((Fintype.card Fq : ℝ) ^ (Nn * L / (G.cd.ψ lam).r)) ^ (G.cd.ψ lam).r :=
        pow_le_pow_left₀ (absE_nonneg _ _) hx _
    _ = (Fintype.card Fq : ℝ) ^ (Nn * L) := by
        rw [← pow_mul, Nat.div_mul_cancel (dvd_mul_of_dvd_right hrL Nn)]

/-- A `d`-subset `J` of the rows of a blockwise matrix of type `S`, enumerated by `Fin d`. -/
def tupEquiv {S : Fin G.cd.ℓ → ℕ} {d : ℕ} (J : {J : Finset (Σ lam, Fin (S lam)) // J.card = d}) :
    Fin d ≃ J.1 :=
  (Fintype.equivFinOfCardEq (by simp [J.2])).symm

/-- The blocks of the rows of `J`. -/
abbrev tupBlk {S : Fin G.cd.ℓ → ℕ} {d : ℕ}
    (J : {J : Finset (Σ lam, Fin (S lam)) // J.card = d}) : Fin d → Fin G.cd.ℓ :=
  fun k => (tupEquiv G J k).1.1

/-- The rows of `J` (as rows of differentials). -/
abbrev tupRows {S : Fin G.cd.ℓ → ℕ} {d : ℕ} (Ψ : ∀ lam, Fin (S lam) → G.Idx lam → G.E lam)
    (J : {J : Finset (Σ lam, Fin (S lam)) // J.card = d}) : ∀ k, G.Idx (tupBlk G J k) → Kb :=
  fun k i => (Ψ (tupEquiv G J k).1.1 (tupEquiv G J k).1.2 i : Kb)

/-- **The height inequality of `thm:bhpos`**. Let `1 ≤ d ≤ s ≤ n - 1` and `δ^{(S)}_X ≥ c_3 > 0`
on `Reg_S` for every split `S` of `s`. There is a proper closed `Z` such that `ĥ` is bounded on
the points `y ∈ X ∖ Z` with `s(y) ≥ s`. (Manuscript: choose `N` with `|Q_λ| > ρ_λ` and
`c_3 W / (2 d deg X̄) ≥ 2 n d ρ_*`, `Z` the union of the exceptional sets of `prop:onetuple` for
the finitely many `d`-tuples of rows of members of `𝓕_N` with `Δ > 0`, and combine
`lem:approxrel`, `ĥ = h + O(1)` and `prop:onetuple`.) -/
theorem bhpos_height (honetuple : OnetupleHyp G) (happrox : ApproxrelHyp G)
    (hcont : Sec5PosN1.ContinuityHyp G)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X)
    (hd : 1 ≤ vdim X) (s : ℕ) (hds : vdim X ≤ s) (hsn : s + 1 ≤ G.n) (c3 : ℝ) (hc3 : 0 < c3)
    (hc3le : ∀ S : Fin G.cd.ℓ → ℕ, IsSplit G G.cd.cls s S →
      ∀ Ψ : BMat G G.cd.cls S, IsReg G Ψ → c3 ≤ deltaSX G G.cd.cls X Ψ) :
    ∃ Z : Set (Fin G.n → Kb), IsZarClosed Z ∧ ¬ X ⊆ Z ∧
      ∃ B : ℝ, ∀ y ∈ X \ Z, s ≤ sTot G Kb y → hhat G y ≤ B := by
  classical
  set d := vdim X with hdd
  set q : ℝ := (Fintype.card Fq : ℝ) with hq
  have hq2 : (2 : ℝ) ≤ q := by
    have : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
    rw [hq]; exact_mod_cast this
  have hq0 : 0 < q := by linarith
  set D : ℝ := ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) with hD
  have hD1 : 1 ≤ D := ZilberPink.Infra.Bezout.one_le_toNat_degIrr
    ((Infra.KerComponents.isIrred_iff_isIrredOver X).1 hX)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast (show 1 ≤ G.n by omega)
  -- `ρ_λ` from `lem:approx`
  choose ρ hρpos hρ using fun lam => Sec5.approx_proof G lam
  set ρs : ℝ := ⨆ mu, ρ mu ^ (G.cd.ψ mu).r with hρs_def
  have hρs : 0 ≤ ρs := Real.iSup_nonneg fun mu => pow_nonneg (hρpos mu).le _
  set L : ℕ := Finset.univ.lcm fun mu => (G.cd.ψ mu).r with hL
  have hrL : ∀ lam, (G.cd.ψ lam).r ∣ L := fun lam => Finset.dvd_lcm (Finset.mem_univ lam)
  have hLpos : 0 < L := by
    rw [Nat.pos_iff_ne_zero, hL, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨lam, -, h⟩
    exact (G.cd.ψ lam).r_pos.ne' h
  -- the choice of `N`
  set M : ℝ := ∑ lam, ρ lam + 2 * d * D * (1 + 2 * G.n * d * ρs) / c3 with hM
  set Nn : ℕ := ⌈M⌉₊ + 1 with hNn
  have hN1 : 1 ≤ Nn := by omega
  have hMN : M < Nn := by
    rw [hNn]; push_cast; exact lt_of_le_of_lt (Nat.le_ceil M) (by linarith)
  have hqpow : ∀ k : ℕ, (k : ℝ) < q ^ k := fun k =>
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ (by norm_num) hq2 k)
  have hexp : ∀ lam, Nn ≤ Nn * L / (G.cd.ψ lam).r := by
    intro lam
    rw [Nat.mul_div_assoc _ (hrL lam)]
    exact Nat.le_mul_of_pos_right _ (Nat.div_pos (Nat.le_of_dvd hLpos (hrL lam)) (G.cd.ψ lam).r_pos)
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hM2 : 2 * d * D * (1 + 2 * G.n * d * ρs) / c3 ≥ 0 := by positivity
  have hQ : ∀ lam, ρ lam < q ^ (Nn * L / (G.cd.ψ lam).r) := by
    intro lam
    have h1 : ρ lam ≤ ∑ lam, ρ lam :=
      Finset.single_le_sum (f := ρ) (fun mu _ => (hρpos mu).le) (Finset.mem_univ lam)
    calc ρ lam < Nn := by linarith
      _ < q ^ Nn := hqpow Nn
      _ ≤ q ^ (Nn * L / (G.cd.ψ lam).r) := pow_le_pow_right₀ hq1 (hexp lam)
  set W : ℝ := q ^ (Nn * L) with hW
  have hW1 : 1 ≤ W := one_le_pow₀ hq1
  have hWpos : 0 < W := by linarith
  have hWbig : 2 * d * D * (1 + 2 * G.n * d * ρs) / c3 < W := by
    calc 2 * d * D * (1 + 2 * G.n * d * ρs) / c3 ≤ M := by
          have : 0 ≤ ∑ lam, ρ lam := Finset.sum_nonneg fun mu _ => (hρpos mu).le
          linarith
      _ < Nn := hMN
      _ < q ^ Nn := hqpow Nn
      _ ≤ W := pow_le_pow_right₀ hq1 (Nat.le_mul_of_pos_right _ hLpos)
  have hε0 : 1 + 2 * G.n * d * ρs ≤ c3 * W / (2 * d * D) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ hc3] at hWbig
    linarith
  -- `|Q_λ|^{r_λ} = W`
  have hQW : ∀ lam, absApow G lam (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r)) = W := by
    intro lam
    rw [absApow, Polynomial.natDegree_X_pow, Nat.mul_div_cancel' (dvd_mul_of_dvd_right (hrL lam) Nn)]
  obtain ⟨hfin, hex⟩ := happrox ρ (fun lam => ⟨hρpos lam, hρ lam⟩) Nn hN1 hQ
  -- the exceptional sets of `prop:onetuple`
  have hOT : ∀ (P : Σ S : Fin G.cd.ℓ → ℕ, ∀ lam, Fin (S lam) → G.Idx lam → G.E lam)
      (J : {J : Finset (Σ lam, Fin (P.1 lam)) // J.card = d}),
      ∃ Z : Set (Fin G.n → Kb), IsZarClosed Z ∧ ¬ X ⊆ Z ∧ ∃ c : ℝ,
        (∀ k i, tupRows G P.2 J k i ∈ endDiffs (G.cd.ψ (tupBlk G J k))) →
        0 < normDeg G G.cd.cls X (tupBlk G J) (tupRows G P.2 J) →
        ∀ y ∈ X \ Z,
          (normDeg G G.cd.cls X (tupBlk G J) (tupRows G P.2 J) : ℝ) /
              (2 * D * ∑ j, ∏ i ∈ Finset.univ.erase j,
                (rowW G G.cd.cls (tupRows G P.2 J i) : ℝ)) * projHeight Fq y - c ≤
            ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb
              (rowEvalB G G.cd.cls (tupRows G P.2 J j) y) := by
    intro P J
    by_cases h : (∀ k i, tupRows G P.2 J k i ∈ endDiffs (G.cd.ψ (tupBlk G J k))) ∧
        0 < normDeg G G.cd.cls X (tupBlk G J) (tupRows G P.2 J)
    · obtain ⟨Z, hZ, hXZ, c, hc⟩ := honetuple X hX hd (tupBlk G J) (tupRows G P.2 J) h.1 h.2
      exact ⟨Z, hZ, hXZ, c, fun _ _ => hc⟩
    · refine ⟨∅, ⟨⊤, by rw [MvPolynomial.zeroLocus_top]; rfl⟩, fun hsub => ?_, 0,
        fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨x, hx⟩ := Sec5BH.nonempty_of_irred hX
      exact hsub hx
  choose Zf hZc hZX cf hcf using hOT
  set Fam := hfin.toFinset with hFam
  set Z : Set (Fin G.n → Kb) := ⋃ P ∈ Fam, ⋃ J ∈ (Finset.univ :
    Finset {J : Finset (Σ lam, Fin (P.1 lam)) // J.card = d}), Zf P J with hZdef
  have hZc' : ∀ P ∈ Fam, IsZarClosed (⋃ J ∈ (Finset.univ :
      Finset {J : Finset (Σ lam, Fin (P.1 lam)) // J.card = d}), Zf P J) := fun P _ =>
    Anomalous.isZarClosed_biUnion _ _ fun J _ => hZc P J
  refine ⟨Z, Anomalous.isZarClosed_biUnion _ _ hZc', fun hsub => ?_, ?_⟩
  · obtain ⟨P, -, hP⟩ := AdmissibleProof.irred_subset_biUnion hX _ _ hZc' hsub
    obtain ⟨J, -, hJ⟩ := AdmissibleProof.irred_subset_biUnion hX _ _ (fun J _ => hZc P J) hP
    exact hZX P J hJ
  -- constants
  choose Cψ hCψ using fun lam =>
    ZilberPink.Infra.FFHeight.exists_abs_canHeight_sub_stdHeight_le (G.cd.ψ lam)
  set Cs : ℝ := ∑ lam, |Cψ lam| with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨C0, hC0⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeightProd_sub_le G.φ
  set Csum : ℝ := ∑ P ∈ Fam, ∑ J : {J : Finset (Σ lam, Fin (P.1 lam)) // J.card = d}, |cf P J|
    with hCsum
  refine ⟨2 * (G.n * Csum + G.n * d * Cs) + 2 * |C0|, fun y hy hys => ?_⟩
  obtain ⟨P, hPF, hPs, hPh⟩ := hex s y hys
  have hyZ : y ∉ Z := hy.2
  have hPFam : P ∈ Fam := hfin.mem_toFinset.2 hPF
  -- a choice of `d` rows with `δ_X ≥ c_3`
  set Ψ : BMat G G.cd.cls P.1 := fun lam a i => coeE G (P.2 lam a i) / coeE G (QEH G lam Nn L)
    with hΨ
  have hreg : IsReg G Ψ := fun lam => hPF.2.2 lam
  have hc3y := hc3le P.1 hPs Ψ hreg
  have hJne : Nonempty {J : Finset (Σ lam, Fin (P.1 lam)) // J.card = d} := by
    have hcard : (Finset.univ : Finset (Σ lam, Fin (P.1 lam))).card = s := by
      simp [Finset.card_univ, Fintype.card_sigma, hPs.1]
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (n := d)
      (by rw [hcard]; exact hds)
    exact ⟨⟨t, ht⟩⟩
  obtain ⟨J, hJ⟩ := exists_eq_ciSup_of_finite (f := fun J : {J : Finset (Σ lam, Fin (P.1 lam)) //
    J.card = d} => deltaExt G G.cd.cls X (ι := J.1) (fun j => j.1.1) (fun j => Ψ j.1.1 j.1.2))
  have hc3J : c3 ≤ deltaExt G G.cd.cls X (ι := J.1) (fun j => j.1.1) (fun j => Ψ j.1.1 j.1.2) := by
    rw [hJ]; exact hc3y
  have hcardJ : Fintype.card J.1 = d := by simp [J.2]
  obtain ⟨-, -, hext, -⟩ := hcont X hX hd (ι := J.1) hcardJ (fun j => j.1.1)
  have hrow : (fun j : J.1 => Ψ j.1.1 j.1.2) = coeRows G G.cd.cls (fun j : J.1 => j.1.1)
      (fun j i => P.2 j.1.1 j.1.2 i / QEH G j.1.1 Nn L) := by
    funext j i
    exact (map_div₀ (coeEHom G j.1.1) _ _).symm
  rw [hrow, hext, deltaE_div_QEH G hG hmax X hX hd hcardJ (fun j : J.1 => j.1.1)
    (fun j i => P.2 j.1.1 j.1.2 i) (fun j i => hPF.2.1 _ _ _) Nn L W (fun j => hQW _),
    hcardJ] at hc3J
  have hreidx : normDeg G G.cd.cls X (fun j : J.1 => j.1.1) (fun j i => (P.2 j.1.1 j.1.2 i : Kb)) =
      normDeg G G.cd.cls X (tupBlk G J) (tupRows G P.2 J) :=
    (genDeg_comp_equiv X (tupEquiv G J)
      (fun j : J.1 => rowPolyB G G.cd.cls (fun i => (P.2 j.1.1 j.1.2 i : Kb)))).symm
  rw [hreidx, le_div_iff₀ (pow_pos hWpos _)] at hc3J
  set Δ : ℝ := (normDeg G G.cd.cls X (tupBlk G J) (tupRows G P.2 J) : ℝ) with hΔ
  have hΔpos : 0 < Δ := lt_of_lt_of_le (mul_pos hc3 (pow_pos hWpos _)) hc3J
  have hend : ∀ k i, tupRows G P.2 J k i ∈ endDiffs (G.cd.ψ (tupBlk G J k)) :=
    fun k i => hmax _ _ (P.2 _ _ i).2 (hPF.2.1 _ _ i)
  have hyZf : y ∉ Zf P J := fun h => hyZ (Set.mem_biUnion hPFam (Set.mem_biUnion
    (Finset.mem_coe.2 (Finset.mem_univ J)) h))
  have hot := hcf P J hend (Nat.cast_pos.mp hΔpos) y ⟨hy.1, hyZf⟩
  -- `w(m_j) ≤ W`
  have hw : ∀ k, (rowW G G.cd.cls (tupRows G P.2 J k) : ℝ) ≤ W := fun k =>
    rowW_le G _ _ (hend k) hW1 fun i =>
      absE_pow_le_of_regMat G _ Nn L (hrL _) _ ((hPF.2.2 _).1 _ i)
  have hw0 : ∀ k, (0 : ℝ) ≤ rowW G G.cd.cls (tupRows G P.2 J k) := fun k => Nat.cast_nonneg _
  set Sw : ℝ := ∑ j, ∏ i ∈ Finset.univ.erase j, (rowW G G.cd.cls (tupRows G P.2 J i) : ℝ)
    with hSw
  have hSwle : Sw ≤ d * W ^ (d - 1) := by
    calc Sw ≤ ∑ _j : Fin d, W ^ (d - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ∏ i ∈ Finset.univ.erase j, (rowW G G.cd.cls (tupRows G P.2 J i) : ℝ)
              ≤ ∏ _i ∈ Finset.univ.erase j, W := by
                gcongr with i hi
                exact hw i
            _ = W ^ (d - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                  Finset.card_univ, Fintype.card_fin]
      _ = d * W ^ (d - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSwpos : 0 < Sw := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    refine Finset.sum_pos (fun j _ => Finset.prod_pos fun i _ => ?_) Finset.univ_nonempty
    have : 1 ≤ rowW G G.cd.cls (tupRows G P.2 J i) := Nat.one_le_pow _ _ Fintype.card_pos
    exact_mod_cast this
  set ε : ℝ := Δ / (2 * D * Sw) with hε
  have hWd : W ^ d = W ^ (d - 1) * W := by
    rw [← pow_succ]; congr 1; omega
  have hεge : c3 * W / (2 * d * D) ≤ ε := by
    rw [hε, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : c3 * W * (2 * D) * Sw ≤ c3 * W * (2 * D) * (d * W ^ (d - 1)) :=
      mul_le_mul_of_nonneg_left hSwle (by positivity)
    have h2 : c3 * W * (2 * D) * (d * W ^ (d - 1)) = (2 * d * D) * (c3 * W ^ d) := by
      rw [hWd]; ring
    have h3 : (2 * d * D) * (c3 * W ^ d) ≤ (2 * d * D) * Δ :=
      mul_le_mul_of_nonneg_left hc3J (by positivity)
    linarith only [h1, h2, h3]
  have hε1 : 1 + 2 * G.n * d * ρs ≤ ε := hε0.trans hεge
  -- heights
  have hstd : ∀ k, ZilberPink.Infra.FFHeight.stdHeight Fq Kb
      (rowEvalB G G.cd.cls (tupRows G P.2 J k) y) ≤ ρs * hhat G y + Cs := by
    intro k
    have h1 := (abs_sub_le_iff.1 (hCψ (tupBlk G J k) (rowEvalB G G.cd.cls (tupRows G P.2 J k) y))).2
    have h2 : Cψ (tupBlk G J k) ≤ Cs := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun lam => |Cψ lam|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ _))
    have h3 : ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ (tupBlk G J k))
        (rowEvalB G G.cd.cls (tupRows G P.2 J k) y) ≤ ρs * hhat G y :=
      hPh (tupEquiv G J k).1.1 (tupEquiv G J k).1.2
    linarith only [h1, h2, h3]
  have hsumstd : ∑ k, ZilberPink.Infra.FFHeight.stdHeight Fq Kb
      (rowEvalB G G.cd.cls (tupRows G P.2 J k) y) ≤ d * (ρs * hhat G y + Cs) := by
    calc _ ≤ ∑ _k : Fin d, (ρs * hhat G y + Cs) := Finset.sum_le_sum fun k _ => hstd k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhatle : hhat G y ≤ G.n * projHeight Fq y + |C0| := by
    have h1 := (abs_sub_le_iff.1 (hC0 y)).1
    have h2 : ∑ i, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (y i) ≤ G.n * projHeight Fq y := by
      calc _ ≤ ∑ _i : Fin G.n, projHeight Fq y :=
            Finset.sum_le_sum fun i _ => stdHeight_le_projHeight y i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 := le_abs_self C0
    show ZilberPink.Infra.FFHeight.canHeightProd G.φ y ≤ _
    linarith only [h1, h2, h3]
  have hhat0 : 0 ≤ hhat G y := ZilberPink.Infra.FFHeight.canHeightProd_nonneg G.φ y
  have hcfle : |cf P J| ≤ Csum := by
    have h1 : |cf P J| ≤ ∑ J' : {J : Finset (Σ lam, Fin (P.1 lam)) // J.card = d}, |cf P J'| :=
      Finset.single_le_sum (f := fun J' => |cf P J'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ J)
    refine h1.trans ?_
    rw [hCsum]
    exact Finset.single_le_sum (fun P' _ => Finset.sum_nonneg fun J' _ => abs_nonneg (cf P' J'))
      hPFam
  -- the final estimate
  have hot' : ε * projHeight Fq y - cf P J ≤ d * (ρs * hhat G y + Cs) := hot.trans hsumstd
  have hn0 : (0 : ℝ) ≤ G.n := by linarith only [hn1]
  have hndρ : 0 ≤ 2 * G.n * d * ρs := by positivity
  have hεone : 1 ≤ ε := by linarith only [hε1, hndρ]
  have hε0' : 0 ≤ ε := by linarith only [hεone]
  have hA : ε * hhat G y ≤ ε * (G.n * projHeight Fq y) + ε * |C0| := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hhatle hε0'
  have hB : G.n * (ε * projHeight Fq y - cf P J) ≤ G.n * (d * (ρs * hhat G y + Cs)) :=
    mul_le_mul_of_nonneg_left hot' hn0
  have hC : G.n * d * ρs * hhat G y ≤ ((ε - 1) / 2) * hhat G y :=
    mul_le_mul_of_nonneg_right (by linarith only [hε1]) hhat0
  have hR0 : 0 ≤ G.n * |cf P J| + G.n * d * Cs := by positivity
  have hD' : G.n * |cf P J| + G.n * d * Cs ≤ ε * (G.n * |cf P J| + G.n * d * Cs) :=
    le_mul_of_one_le_left hR0 hεone
  have hcf : G.n * cf P J ≤ G.n * |cf P J| := mul_le_mul_of_nonneg_left (le_abs_self _) hn0
  have hC0' : 0 ≤ ε * |C0| := mul_nonneg hε0' (abs_nonneg _)
  have hEH : ε * hhat G y ≤ (ε + 1) * hhat G y := by linarith only [hhat0]
  have hAexp : ε * (G.n * projHeight Fq y) = G.n * (ε * projHeight Fq y) := by ring
  have hBexp : G.n * (d * (ρs * hhat G y + Cs)) = G.n * d * ρs * hhat G y + G.n * d * Cs := by
    ring
  have hBexp' : G.n * (ε * projHeight Fq y - cf P J) =
      G.n * (ε * projHeight Fq y) - G.n * cf P J := by ring
  have hEx : ((ε - 1) / 2) * hhat G y = (ε + 1) / 2 * hhat G y - hhat G y := by ring
  -- `((ε + 1) / 2) ĥ ≤ R + ε |C0|`
  have hstep : (ε + 1) / 2 * hhat G y ≤ G.n * |cf P J| + G.n * d * Cs + ε * |C0| := by
    linarith only [hA, hB, hC, hcf, hAexp, hBexp, hBexp', hEx, hhat0]
  have key : ε * hhat G y ≤ ε * (2 * (G.n * |cf P J| + G.n * d * Cs) + 2 * |C0|) := by
    have : ε * (2 * (G.n * |cf P J| + G.n * d * Cs) + 2 * |C0|) =
        2 * (ε * (G.n * |cf P J| + G.n * d * Cs)) + 2 * (ε * |C0|) := by ring
    rw [this]
    have h2 : (ε + 1) * hhat G y = 2 * ((ε + 1) / 2 * hhat G y) := by ring
    linarith only [hEH, h2, hstep, hD']
  have hfin' : hhat G y ≤ 2 * (G.n * |cf P J| + G.n * d * Cs) + 2 * |C0| :=
    le_of_mul_le_mul_left key (by linarith only [hεone])
  have : G.n * |cf P J| ≤ G.n * Csum := mul_le_mul_of_nonneg_left hcfle hn0
  linarith only [hfin', this]

/-- The height inequality of `thm:bhpos` under `Pos(X, s)` without `(i)_s`. -/
theorem bhpos_generic (honetuple : OnetupleHyp G) (happrox : ApproxrelHyp G) (hcont : Sec5PosN1.ContinuityHyp G)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X)
    (hd : 1 ≤ vdim X) (s : ℕ) (hds : vdim X ≤ s) (hsn : s + 1 ≤ G.n)
    (hpos : ∀ S : Fin G.cd.ℓ → ℕ, IsSplit G G.cd.cls s S →
      ∀ Ψ : BMat G G.cd.cls S, IsReg G Ψ → 0 < deltaSX G G.cd.cls X Ψ) :
    ∃ Z : Set (Fin G.n → Kb), IsZarClosed Z ∧ ¬ X ⊆ Z ∧
      ∃ B : ℝ, ∀ y ∈ X \ Z, s ≤ sTot G Kb y → hhat G y ≤ B := by
  obtain ⟨c3, hc3, hc3le⟩ := c3_pos G hcont X hX hd s hds hpos
  exact bhpos_height G honetuple happrox hcont hG hmax X hX hd s hds hsn c3 hc3 hc3le

/-! ## 5. `thm:bhpos` -/

/-- **`thm:bhpos`** from `prop:onetuple` and `prop:continuity` (draft types, specialised to `G`),
for `X` of dimension `d`, by strong induction on `d`. -/
theorem bhpos_aux (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (honetuple : OnetupleHyp G) (happrox : ApproxrelHyp G)
    (hcont : Sec5PosN1.ContinuityHyp G)
    (s : ℕ) (d : ℕ) : ∀ (X : Set (Fin G.n → Kb)), IsIrred X → vdim X = d →
    (∀ Y : Set (Fin G.n → Kb), IsIrred Y → Y ⊆ X → 1 ≤ varDim Y → Pos G Y s) →
    ∃ B : ℝ, ∀ y ∈ X \ anLocus G Kb s X, s ≤ sTot G Kb y → hhat G y ≤ B := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro X hX hXd hpos
  -- dimension zero: `X` is a point
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · obtain ⟨x, hx⟩ := Sec5BH.nonempty_of_irred hX
    refine ⟨hhat G x, fun y hy _ => ?_⟩
    rw [eq_singleton_of_vdim_zero G hX (hXd.trans hd0) hx] at hy
    rw [hy.1]
  -- `(i)_s`: nothing to prove
  by_cases hA : AltI G X s
  · obtain ⟨R, hR⟩ := hA
    exact ⟨0, fun y hy _ => absurd (mem_anLocus_of_altIWith G hR hy.1) hy.2⟩
  -- `s ≥ n`: torsion points
  by_cases hsn : G.n ≤ s
  · exact ⟨0, fun y _ hys => (hhat_eq_zero_of_torsion G
      (torsion_of_sTot G hP hT hG hmax (hsn.trans hys))).le⟩
  -- `s < d` is `(i)_s` with `H = G'`
  have hds : d ≤ s := by
    by_contra h
    exact hA ⟨_, altIWith_lieAll G hX (by omega)⟩
  have hposX := hpos X hX subset_rfl (by rw [Sec5BH.varDim_eq_vdim hX, hXd]; exact_mod_cast hd1)
  have hposS : ∀ S : Fin G.cd.ℓ → ℕ, IsSplit G G.cd.cls s S →
      ∀ Ψ : BMat G G.cd.cls S, IsReg G Ψ → 0 < deltaSX G G.cd.cls X Ψ :=
    hposX.resolve_left hA
  obtain ⟨Z, hZ, hXZ, BU, hBU⟩ := bhpos_generic G honetuple happrox hcont hG hmax X hX (by omega) s
    (by omega) (by omega) hposS
  -- components of `X ∩ Z`
  have hXZc : IsZarClosed (X ∩ Z) := Infra.isZarClosed_inter hX.1 hZ
  have hfin := Infra.setOf_isComponentOf_finite hXZc
  have hcomp : ∀ W, IsComponentOf W (X ∩ Z) →
      ∃ B : ℝ, ∀ y ∈ W \ anLocus G Kb s W, s ≤ sTot G Kb y → hhat G y ≤ B := by
    intro W hW
    have hlt := vdim_lt_of_component G hX hXZ hW.1 hW.2.1
    exact IH (vdim W) (hXd ▸ hlt) W hW.1 rfl fun Y hY hYW hY1 =>
      hpos Y hY (hYW.trans fun w hw => (hW.2.1 hw).1) hY1
  let Bf : Set (Fin G.n → Kb) → ℝ := fun W =>
    if h : IsComponentOf W (X ∩ Z) then (hcomp W h).choose else 0
  refine ⟨max BU (∑ W ∈ hfin.toFinset, |Bf W|), fun y hy hys => ?_⟩
  by_cases hyZ : y ∈ Z
  · obtain ⟨W, hW, hyW⟩ := exists_component G (Y := X ∩ Z) ⟨hy.1, hyZ⟩
    have hWX : W ⊆ X := fun w hw => (hW.2.1 hw).1
    have hle : hhat G y ≤ Bf W := by
      simp only [Bf, dif_pos hW]
      exact (hcomp W hW).choose_spec y ⟨hyW, fun han => hy.2 (anLocus_mono G hWX s han)⟩ hys
    have hmem : W ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).2 hW
    refine le_max_of_le_right (hle.trans ((le_abs_self _).trans ?_))
    exact Finset.single_le_sum (f := fun W => |Bf W|) (fun _ _ => abs_nonneg _) hmem
  · exact le_max_of_le_left (hBU y ⟨hy.1, hyZ⟩ hys)

/-- **`thm:bhpos`** from `prop:onetuple` and `prop:continuity` (draft types, specialised to `G`). -/
theorem bhpos_of_deps (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (honetuple : OnetupleHyp G) (happrox : ApproxrelHyp G)
    (hcont : Sec5PosN1.ContinuityHyp G)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (s : ℕ)
    (hpos : ∀ Y : Set (Fin G.n → Kb), IsIrred Y → Y ⊆ X → 1 ≤ varDim Y → Pos G Y s) :
    ∃ B : ℝ, ∀ y ∈ X \ anLocus G Kb s X, s ≤ sTot G Kb y → hhat G y ≤ B :=
  bhpos_aux G hP hT hG hmax honetuple happrox hcont s (vdim X) X hX rfl hpos

end Sec5BHPos

end

end ZilberPinkLowDim
