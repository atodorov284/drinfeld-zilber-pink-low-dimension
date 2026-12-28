module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Basic
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseC
public import DrinfeldZilberPinkLowDim.Infra.GenDegBezout
public import DrinfeldZilberPinkLowDim.Infra.PolarScaling

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:polar` (task ZL-19, `opus-zpl-s5b`)

Statement: `ZilberPinkLowDim.Sec5Draft.polar` (`StatementSec5Draft.lean`), discharged by
`polar_proof`.

1. *Pole orders.* For a valuation `v` of `k̄(X)` trivial on `k̄^×`, every coordinate has
   `v(y_i) ≥ -ord_H(v)`, so a polynomial `P` of total degree `≤ w` has `v(P) ≥ -w ord_H(v)`, that is
   `ord_P(v, P) ≤ w ord_H(v)` (`ordP_le_of_totalDegree_le`). The additive polynomial `f_b` has total
   degree `≤ w(b)` (`totalDegree_rowPolyB_le`). This is the first claim (`w(b)H - P_b ≥ 0`).
2. *Additivity.* Endomorphisms are determined by their differentials, so `f_{b+b'} = f_b + f_{b'}`
   (`rowPolyB_add`), and `ord_P(v, f + g) ≤ ord_P(v, f) + ord_P(v, g)`; with step 1 for `b'` this is the
   second claim.
3. *Intersection numbers* (third claim): the Bezout-type bound on field degrees
   `genDeg_le_degIrr_mul` (proved in `Infra/GenDegBezout`).
4. *Scaling* (fourth claim): `f_{c m} = ψ_c ∘ f_m` and the degree of `(z_j) ↦ (ψ_{c_j}(z_j))`
   (`normDeg_smul`, proved from `Infra/PolarScaling`).
-/

universe u v w

namespace ZilberPinkLowDim

namespace Sec5PolarProof

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

/-! ## 1. Lower bounds for valuations -/

section Val

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- `v x ≥ -k`. -/
def Good (k : ℕ) (x : K) : Prop := (((-(k : ℤ)) : ℤ) : WithTop ℤ) ≤ v x

variable {v}

theorem Good.mono {k k' : ℕ} {x : K} (h : Good v k x) (hk : k ≤ k') : Good v k' x :=
  le_trans (WithTop.coe_le_coe.2 (by omega)) h

theorem Good.add {k : ℕ} {x y : K} (hx : Good v k x) (hy : Good v k y) : Good v k (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem Good.mul {a b : ℕ} {x y : K} (hx : Good v a x) (hy : Good v b y) :
    Good v (a + b) (x * y) := by
  unfold Good at *
  rw [v.map_mul]
  have : (((-((a + b : ℕ) : ℤ)) : ℤ) : WithTop ℤ) = ((-(a : ℤ) : ℤ) : WithTop ℤ) + ((-(b : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← WithTop.coe_add]; congr 1; push_cast; ring
  rw [this]
  exact add_le_add hx hy

theorem Good.pow {a : ℕ} {x : K} (hx : Good v a x) (n : ℕ) : Good v (n * a) (x ^ n) := by
  induction n with
  | zero => simp [Good]
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hx
    rwa [show n * a + a = (n + 1) * a by ring] at this

theorem good_zero : Good v 0 (0 : K) := by simp [Good]

theorem good_sum {ι : Type*} (s : Finset ι) (f : ι → K) (k : ℕ) (h : ∀ i ∈ s, Good v k (f i)) :
    Good v k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (good_zero (v := v)).mono (Nat.zero_le k)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem good_prod {ι : Type*} (s : Finset ι) (f : ι → K) (k : ι → ℕ)
    (h : ∀ i ∈ s, Good v (k i) (f i)) : Good v (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Good]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ordP_le_of_good {k : ℕ} {x : K} (h : Good v k x) : ordP v x ≤ k := by
  unfold ordP Good at *
  generalize v x = z at h
  match z, h with
  | ⊤, _ => simp
  | (z : ℤ), h =>
    simp only
    have : -(k : ℤ) ≤ z := WithTop.coe_le_coe.1 h
    omega

theorem good_ordP (x : K) : Good v (ordP v x) x := by
  unfold ordP Good
  generalize v x = z
  match z with
  | ⊤ => exact le_top
  | (z : ℤ) =>
    simp only
    exact WithTop.coe_le_coe.2 (by omega)

theorem ordP_add_le (x y : K) : ordP v (x + y) ≤ ordP v x + ordP v y :=
  ordP_le_of_good (((good_ordP x).mono (Nat.le_add_right _ _)).add
    ((good_ordP y).mono (Nat.le_add_left _ _)))

end Val

/-! ## 2. Polynomials of bounded degree -/

section Poly

variable {Kb : Type v} [Field Kb]
variable {N : ℕ} (X : Set (Fin N → Kb)) [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime]

/-- `toFun X` as a ring homomorphism. -/
def toFunHom : MvPolynomial (Fin N) Kb →+* funField X :=
  (algebraMap (coordRing X) (funField X)).comp (Ideal.Quotient.mk _)

theorem toFunHom_apply (f : MvPolynomial (Fin N) Kb) : toFunHom X f = toFun X f := rfl

variable {X}

theorem good_coord (v : AddValuation (funField X) (WithTop ℤ)) (i : Fin N) :
    Good v (ordH X v) (toFun X (MvPolynomial.X i)) :=
  (good_ordP _).mono
    (le_ciSup (f := fun i => ordP v (toFun X (MvPolynomial.X i))) (Set.finite_range _).bddAbove i)

theorem good_const (v : AddValuation (funField X) (WithTop ℤ))
    (hv : ∀ c : Kb, c ≠ 0 → v (algebraMap Kb (funField X) c) = 0) (c : Kb) :
    Good v 0 (toFun X (MvPolynomial.C c)) := by
  have : toFun X (MvPolynomial.C c) = algebraMap Kb (funField X) c := rfl
  rw [this]
  by_cases hc : c = 0
  · subst hc; simp [Good]
  · simp [Good, hv c hc]

/-- **Pole order of a polynomial**: `ord_P(v, P) ≤ deg P · ord_H(v)`. -/
theorem ordP_le_of_totalDegree_le (v : AddValuation (funField X) (WithTop ℤ))
    (hv : ∀ c : Kb, c ≠ 0 → v (algebraMap Kb (funField X) c) = 0) (P : MvPolynomial (Fin N) Kb)
    (w : ℕ) (hP : P.totalDegree ≤ w) : ordP v (toFun X P) ≤ w * ordH X v := by
  apply ordP_le_of_good
  rw [← toFunHom_apply, P.as_sum, map_sum]
  apply good_sum
  intro s hs
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
  have hdeg : s.sum (fun _ e => e) ≤ w := le_trans (MvPolynomial.le_totalDegree hs) hP
  have h1 : Good v (0 + ∑ i, s i * ordH X v) (toFunHom X (MvPolynomial.C (P.coeff s)) *
      ∏ i, toFunHom X (MvPolynomial.X i ^ s i)) := by
    refine (good_const v hv _).mul (good_prod _ _ _ fun i _ => ?_)
    rw [map_pow]
    exact (good_coord v i).pow _
  refine h1.mono ?_
  rw [zero_add, ← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) hdeg)
  rw [Finsupp.sum_fintype _ _ (by simp)]

end Poly

/-! ## 3. Rows: degree and additivity -/

section Rows

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

theorem term_ne_zero_iff {N : ℕ} (j : Fin N) (a : Kb) (k : ℕ) :
    (MvPolynomial.C a * MvPolynomial.X j ^ k : MvPolynomial (Fin N) Kb) ≠ 0 ↔ a ≠ 0 := by
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, Ne, MvPolynomial.monomial_eq_zero]

/-- The polynomial `∑ᶠ_e a_e y_j^{q^e}` has total degree at most `q^{max {e : a_e ≠ 0}}`. -/
theorem totalDegree_addPoly_le {N : ℕ} (j : Fin N) (a : ℕ → Kb) :
    (∑ᶠ e : ℕ, MvPolynomial.C (a e) * MvPolynomial.X j ^ (Fintype.card Fq ^ e) :
        MvPolynomial (Fin N) Kb).totalDegree ≤
      Fintype.card Fq ^ sSup {e : ℕ | a e ≠ 0} := by
  classical
  set t : ℕ → MvPolynomial (Fin N) Kb :=
    fun e => MvPolynomial.C (a e) * MvPolynomial.X j ^ (Fintype.card Fq ^ e) with ht
  have hsupp : Function.support t = {e : ℕ | a e ≠ 0} := by
    ext e; simp only [Function.mem_support, Set.mem_ofPred_eq, ht]; exact term_ne_zero_iff j _ _
  by_cases hfin : (Function.support t).Finite
  · rw [finsum_eq_sum t hfin]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun e he => ?_)
    have hae : a e ≠ 0 := by
      have := (Set.Finite.mem_toFinset hfin).1 he
      rwa [hsupp] at this
    have hq : 0 < Fintype.card Fq := Fintype.card_pos
    rw [ht]; dsimp only
    rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ hae,
      Finsupp.sum_single_index rfl]
    refine Nat.pow_le_pow_right hq (le_csSup ?_ hae)
    rw [← hsupp]; exact hfin.bddAbove
  · rw [finsum_of_infinite_support hfin]
    simp

theorem totalDegree_rowPolyB_le {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ}
    (c : BIdx G β lam → Kb) : (rowPolyB G β c).totalDegree ≤ rowW G β c := by
  have hb : BddAbove (Set.range fun j => sSup {e : ℕ | endoOf G lam (c j) e ≠ 0}) :=
    (Set.finite_range _).bddAbove
  have key : ∀ j : BIdx G β lam,
      (∑ᶠ e : ℕ, MvPolynomial.C (endoOf G lam (c j) e) *
        MvPolynomial.X j.1 ^ (Fintype.card Fq ^ e) : MvPolynomial (Fin N) Kb).totalDegree ≤
        rowW G β c := fun j =>
    le_trans (totalDegree_addPoly_le j.1 _)
      (Nat.pow_le_pow_right Fintype.card_pos (le_ciSup hb j))
  exact le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => key j)

theorem endoOf_spec (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (endoOf G lam x) ∧ endoOf G lam x 0 = x :=
  Classical.epsilon_spec (p := fun b => IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) b ∧ b 0 = x) hx

theorem endo_eq_of_diff' {ψ : DrinfeldData Fq Kb} {b c : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    (hc : IsMorphG ψ ψ c) (h0 : b 0 = c 0) : b = c := by
  by_contra hne
  exact IsMorphG.coeff_zero_ne_zero (isMorphG_sub hb hc) (sub_ne_zero.2 hne) (by simp [h0])

theorem endoOf_add (lam : Fin G.cd.ℓ) {x y : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (hy : y ∈ endDiffs (G.cd.ψ lam)) :
    endoOf G lam (x + y) = endoOf G lam x + endoOf G lam y := by
  have hxy : x + y ∈ endDiffs (G.cd.ψ lam) :=
    ⟨_, isMorphG_add (endoOf_spec G lam hx).1 (endoOf_spec G lam hy).1, by
      simp [(endoOf_spec G lam hx).2, (endoOf_spec G lam hy).2]⟩
  refine endo_eq_of_diff' (endoOf_spec G lam hxy).1
    (isMorphG_add (endoOf_spec G lam hx).1 (endoOf_spec G lam hy).1) ?_
  simp [(endoOf_spec G lam hx).2, (endoOf_spec G lam hy).2, (endoOf_spec G lam hxy).2]

theorem endoOf_support_finite (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    {N : ℕ} (j : Fin N) :
    (Function.support fun e : ℕ => (MvPolynomial.C (endoOf G lam x e) *
      MvPolynomial.X j ^ (Fintype.card Fq ^ e) : MvPolynomial (Fin N) Kb)).Finite := by
  obtain ⟨-, -, ⟨M, hM⟩, -⟩ := (endoOf_spec G lam hx).1
  refine (Set.finite_Iic M).subset fun e he => ?_
  simp only [Function.mem_support] at he
  by_contra h
  exact he (by rw [hM e (by simpa using h)]; simp)

/-- `f_{b + b'} = f_b + f_{b'}` for rows with entries in `R_λ`. -/
theorem rowPolyB_add {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ}
    (b b' : BIdx G β lam → Kb) (hb : ∀ i, b i ∈ endDiffs (G.cd.ψ lam))
    (hb' : ∀ i, b' i ∈ endDiffs (G.cd.ψ lam)) :
    rowPolyB G β (b + b') = rowPolyB G β b + rowPolyB G β b' := by
  unfold rowPolyB
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← finsum_add_distrib (endoOf_support_finite G lam (hb j) j.1)
    (endoOf_support_finite G lam (hb' j) j.1)]
  refine finsum_congr fun e => ?_
  rw [Pi.add_apply, endoOf_add G lam (hb j) (hb' j), Pi.add_apply, map_add, add_mul]

end Rows

/-! ## 4. Field degrees: the Bezout bound and scaling -/

section Degrees

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb]

/-- **Bezout bound for field degrees.** For irreducible `X ⊆ 𝔸^N` of dimension `d` and `d`
polynomials `g_i`, `[k̄(X) : k̄(g_1, …, g_d)] ≤ deg X̄ ∏_i deg g_i` (inseparable part included;
both sides `0`-safe: `genDeg = 0` if the extension is infinite).

Proved in `ZilberPinkLowDim.Infra.GenDegBezout` (Hilbert functions, no intersection theory): if `r = [k̄(X) : L]` is finite, `L =
k̄(g)`, then `g` is algebraically independent (`trdeg k̄(X) = d`, `ringKrullDim_eq_trdeg_of_fg`);
choose `L`-independent `e_1, …, e_r ∈ k̄[X]` of degree `≤ H₀`; the `k̄`-independent functions
`e_i g^α` with `∑ α_i deg g_i ≤ H - H₀` lie in `F_H(X)`, so
`r · #{α : ∑ α_i D_i ≤ H - H₀} ≤ HF_X(H) ≤ (deg X̄ + ε) H^d / d!` (definition of `degIrr`), and
`#{α} ≥ (H - H₀ - ∑ D_i)^d / (d! ∏ D_i)`; let `H → ∞`. -/
theorem genDeg_le_degIrr_mul {N : ℕ} (X : Set (Fin N → Kb)) (hX : IsIrred X) {ι : Type*}
    [Fintype ι] (hι : Fintype.card ι = vdim X) (g : ι → MvPolynomial (Fin N) Kb) :
    (genDeg X g : ℕ∞) ≤ DenisAxSchanuel.Var.degIrr X * ∏ i, ((g i).totalDegree : ℕ∞) := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  exact GenDegBezout.genDeg_le_degIrr_mul' X hX hι g

theorem totalDegree_affine_le {N : ℕ} (a : Option (Fin N) → Kb) :
    (MvPolynomial.C (a none) + ∑ k, MvPolynomial.C (a (some k)) * MvPolynomial.X k :
      MvPolynomial (Fin N) Kb).totalDegree ≤ 1 := by
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k _ => ?_)
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X _).le

/-- `∏_{j ∈ S} P_{f_j} · H^{d - |S|} ≤ deg X̄ ∏_{j ∈ S} deg f_j` for any polynomials `f_j`. -/
theorem interPH_le_of_totalDegree {N : ℕ} (X : Set (Fin N → Kb)) (hX : IsIrred X) {d : ℕ}
    (hd : vdim X = d) (f : Fin d → MvPolynomial (Fin N) Kb) (w : Fin d → ℕ)
    (hw : ∀ j, (f j).totalDegree ≤ w j) (S : Finset (Fin d)) :
    interPH X f (S : Set (Fin d)) ≤ DenisAxSchanuel.Var.degIrr X * ∏ j ∈ S, (w j : ℕ∞) := by
  classical
  unfold interPH
  refine iSup_le fun ℓ => ?_
  have hcardS : Nat.card (S : Set (Fin d)) = S.card := by simp
  have hcard : Fintype.card ((S : Set (Fin d)) ⊕ Fin (vdim X - Nat.card (S : Set (Fin d)))) =
      vdim X := by
    rw [Fintype.card_sum, hcardS, Fintype.card_fin]
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    have : S.card ≤ d := by simpa using S.card_le_univ
    omega
  refine le_trans (genDeg_le_degIrr_mul X hX hcard _) ?_
  gcongr
  rw [Fintype.prod_sum_type]
  have h2 : ∏ i : Fin (vdim X - Nat.card (S : Set (Fin d))),
      ((Sum.elim (fun j : (S : Set (Fin d)) => f j) (fun i =>
        MvPolynomial.C (ℓ i none) + ∑ k, MvPolynomial.C (ℓ i (some k)) * MvPolynomial.X k)
          (Sum.inr i)).totalDegree : ℕ∞) ≤ 1 := by
    refine Finset.prod_le_one fun i _ => ?_
    simp only [Sum.elim_inr]
    exact_mod_cast totalDegree_affine_le _
  have h1 : ∏ j : (S : Set (Fin d)), ((Sum.elim (fun j : (S : Set (Fin d)) => f j) (fun i =>
        MvPolynomial.C (ℓ i none) + ∑ k, MvPolynomial.C (ℓ i (some k)) * MvPolynomial.X k)
          (Sum.inl j)).totalDegree : ℕ∞) ≤ ∏ j ∈ S, (w j : ℕ∞) := by
    rw [← Finset.prod_coe_sort S]
    refine Finset.prod_le_prod fun j _ => ?_
    simp only [Sum.elim_inl]
    exact_mod_cast hw j
  calc _ ≤ (∏ j ∈ S, (w j : ℕ∞)) * 1 := mul_le_mul' h1 h2
    _ = _ := mul_one _

end Degrees

section Scaling

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- **Scaling of the normalized degree** (`lem:polar`, last claim). `f_{c_j m_j} = ψ_{c_j} ∘ f_{m_j}`
and `(z_j) ↦ (ψ_{c_j}(z_j))` has degree `∏_j |c_j|^{r_{λ(j)}}`; if `f_𝐦|_X` is not dominant, both
sides vanish.

Proof plan: `endoOf (c x) = ψ_c ∘ endoOf x` (uniqueness of endomorphisms), so
`toFun f_{c m} = ψ_c(toFun f_m)`; `k̄(f_𝐦) / k̄(ψ_c(f_𝐦))` is finite (each `f_{m_j}` is a root of
`ψ_{c_j}(T) - ψ_{c_j}(f_{m_j})`), of degree `∏_j deg ψ_{c_j}` when the `f_{m_j}` are algebraically
independent; tower law. -/
theorem normDeg_smul (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb))
    (hX : IsIrred X) (hd : 1 ≤ vdim X) (blk : Fin (vdim X) → Fin G.cd.ℓ)
    (m : ∀ j, G.Idx (blk j) → Kb) (hm : ∀ j i, m j i ∈ endDiffs (G.cd.ψ (blk j)))
    (c : Fin (vdim X) → Polynomial Fq) (hc : ∀ j, c j ≠ 0) :
    (normDeg G G.cd.cls X blk (fun j i => polyToK (c j) * m j i) : ℝ) =
      (∏ j, absApow G (blk j) (c j)) * normDeg G G.cd.cls X blk m := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  have hdeg : ∀ j, (Invariant.phiAPoly (G.cd.ψ (blk j)) (c j)).natDegree =
      Fintype.card Fq ^ ((G.cd.ψ (blk j)).r * (c j).natDegree) := fun j =>
    PolarScaling.natDegree_phiAPoly _ (hc j)
  have h := PolarScaling.genDeg_aeval X hX (fun j => rowPolyB G G.cd.cls (m j))
    (fun j => rowPolyB G G.cd.cls (fun i => polyToK (c j) * m j i))
    (fun j => Invariant.phiAPoly (G.cd.ψ (blk j)) (c j))
    (fun j => by rw [hdeg j]; exact pow_pos Fintype.card_pos _)
    (fun j => PolarScaling.toFun_rowPolyB_smul G X G.cd.cls (m j) (hm j) (c j))
  unfold normDeg
  rw [h, Nat.cast_mul, mul_comm]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hdeg j, absApow]
  push_cast
  rfl

end Scaling

/-! ## 5. `lem:polar` -/

section Main

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

theorem polar_proof (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb))
    (hX : IsIrred X) [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (hd : 1 ≤ vdim X) :
    (∀ (lam : Fin G.cd.ℓ) (b : G.Idx lam → Kb), (∀ i, b i ∈ endDiffs (G.cd.ψ lam)) →
      ∀ v : AddValuation (funField X) (WithTop ℤ), IsDiscVal X v →
        ordP v (toFun X (rowPolyB G G.cd.cls b)) ≤ rowW G G.cd.cls b * ordH X v) ∧
    (∀ (lam : Fin G.cd.ℓ) (b b' : G.Idx lam → Kb), (∀ i, b i ∈ endDiffs (G.cd.ψ lam)) →
      (∀ i, b' i ∈ endDiffs (G.cd.ψ lam)) →
      ∀ v : AddValuation (funField X) (WithTop ℤ), IsDiscVal X v →
        ordP v (toFun X (rowPolyB G G.cd.cls (b + b'))) ≤
          ordP v (toFun X (rowPolyB G G.cd.cls b)) + rowW G G.cd.cls b' * ordH X v) ∧
    (∀ (blk : Fin (vdim X) → Fin G.cd.ℓ) (m : ∀ j, G.Idx (blk j) → Kb),
      (∀ j i, m j i ∈ endDiffs (G.cd.ψ (blk j))) → ∀ S : Finset (Fin (vdim X)),
        interPH X (fun j => rowPolyB G G.cd.cls (m j)) (S : Set (Fin (vdim X))) ≤
          (DenisAxSchanuel.Var.degIrr X) * ∏ j ∈ S, (rowW G G.cd.cls (m j) : ℕ∞)) ∧
    (∀ (blk : Fin (vdim X) → Fin G.cd.ℓ) (m : ∀ j, G.Idx (blk j) → Kb),
      (∀ j i, m j i ∈ endDiffs (G.cd.ψ (blk j))) → ∀ c : Fin (vdim X) → Polynomial Fq,
        (∀ j, c j ≠ 0) →
        (normDeg G G.cd.cls X blk (fun j i => polyToK (c j) * m j i) : ℝ) =
          (∏ j, absApow G (blk j) (c j)) * normDeg G G.cd.cls X blk m) := by
  refine ⟨fun lam b _ v hv => ordP_le_of_totalDegree_le v hv.1 _ _
      (totalDegree_rowPolyB_le G _ b),
    fun lam b b' hb hb' v hv => ?_,
    fun blk m _ S => interPH_le_of_totalDegree X hX rfl _ _
      (fun j => totalDegree_rowPolyB_le G _ (m j)) S,
    fun blk m hm c hc => normDeg_smul G hG hmax X hX hd blk m hm c hc⟩
  rw [rowPolyB_add G _ b b' hb hb', ← toFunHom_apply, map_add, toFunHom_apply, toFunHom_apply]
  exact le_trans (ordP_add_le _ _) (Nat.add_le_add_left
    (ordP_le_of_totalDegree_le v hv.1 _ _ (totalDegree_rowPolyB_le G _ b')) _)

end Main

end

end Sec5PolarProof

end ZilberPinkLowDim
