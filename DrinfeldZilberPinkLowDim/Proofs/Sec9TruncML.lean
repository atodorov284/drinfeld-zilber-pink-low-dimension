module

public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseB
public import DrinfeldZilberPinkLowDim.Proofs.Sec9SigmaExt
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Uniformizer
public import DrinfeldZilberPinkLowDim.Proofs.GaloisShort
public import DrinfeldZilberPinkLowDim.Infra.Sec7Conj
public import DrinfeldZilberPinkLowDim.Infra.TorsionExponent
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseHeight

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `lem:truncML` (`Sec9Draft.truncML`)

`truncML_proof` has the exact type of `Sec9Draft.truncML` and is proved from one sorried helper,
`truncML_core`, which carries the analytic content of the manuscript's proof (division of `x_{j,n}`
by `Φ_j^{k_n}` with height control, the coefficient formula `Φ_j^k = Z_j τ^{r_j k} Z_j^{-1}`, the
local ultrametric bound, the fixed pole set, and the convergence in (iii)) for the explicit
`Y_j = (y_{j,n}^{q^{r_j k_n}})_n` (`Yof`) and `c_{j,a} = (b_{j,-a}^{q^{r_j k_n}})_n` (`cof`).
Proved here:

* `qz_natCast`, `qz_neg_pow`, `qz_neg_mk_pow`: `x ↦ x^{q^k}` on `𝒦` (`Sec9Draft.qz`).
* `mem_cstar_of_pow`: (ii) "`c_{j,a}^{q^{-i}}` is componentwise a `q^{r_j k_n - i}`-th power with
  `r_j k_n - i → ∞`, so every fixed positive derivative vanishes on a set in `𝒰` by
  Lemma `lem:hasse`(a), and likewise for `Y_j^{q^{-e}}`."
* `hgt_qz`, `hgt_uTrunc_lt_top`: (iii) first clause, `𝔥(σ u_{j,N}) < ∞` since `𝔥(σ z_{j,-i}) = 0`.
* in `truncML_proof`: the memberships `Y_j, c_{j,a} ∈ (K^sep)^*` (`lem:uniformizer`,
  `uniformizer_inv_proof`), all of (ii) (including `u_{j,N} ∈ ∑_i C^* z_{j,-i}`, by reindexing the
  triangular sum; `C^*` is a field, `cstarFld`).

Author: `opus-zpl-s9i` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs.TruncMLParts

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

theorem aut_pow_apply_of {R : Type*} [CommRing R] (g : RingAut R) (p : ℕ)
    (hg : ∀ x, g x = x ^ p) (n : ℕ) (x : R) : (g ^ n) x = x ^ (p ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show (g ^ n * g) x = (g ^ n) (g x) from rfl, ih, hg, ← pow_mul, ← pow_succ']

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-- `qz i x = x^{q^i}` for `i ≥ 0`, `q = p^w`. -/
theorem qz_natCast (i : ℕ) (x : Kst (Kb := Kb) U) :
    qz p w U (i : ℤ) x = x ^ ((p ^ w) ^ i) := by
  rw [qz, zpow_natCast, qFrob, ← pow_mul,
    aut_pow_apply_of _ p (fun y => frobeniusEquiv_def _ p y), pow_mul]

/-- `qz (-i)` inverts `x ↦ x^{q^i}`. -/
theorem qz_neg_pow (i : ℕ) (y : Kst (Kb := Kb) U) :
    qz p w U (-(i : ℤ)) (y ^ ((p ^ w) ^ i)) = y := by
  rw [← qz_natCast, qz, qz, show ∀ (g : RingAut (Kst (Kb := Kb) U)) (a b : ℤ) (z : Kst (Kb := Kb) U),
      (g ^ a) ((g ^ b) z) = (g ^ (a + b)) z from fun g a b z => by rw [zpow_add]; rfl,
    neg_add_cancel, zpow_zero]
  rfl

/-- `qz (-i)` of a sequence of `q^{e_n}`-th powers, `e_n ≥ i`, is the sequence of
`q^{e_n - i}`-th powers. -/
theorem qz_neg_mk_pow (a : ℕ → Kb) (e : ℕ → ℕ) (i : ℕ) (hi : ∀ᶠ n in (U : Filter ℕ), i ≤ e n) :
    qz p w U (-(i : ℤ)) (Ultraproduct.mk U _ (fun n => a n ^ ((p ^ w) ^ e n))) =
      Ultraproduct.mk U _ (fun n => a n ^ ((p ^ w) ^ (e n - i))) := by
  have : Ultraproduct.mk U (fun _ : ℕ => Kb) (fun n => a n ^ ((p ^ w) ^ e n)) =
      (Ultraproduct.mk U _ (fun n => a n ^ ((p ^ w) ^ (e n - i)))) ^ ((p ^ w) ^ i) := by
    rw [← map_pow, Ultraproduct.mk_eq_mk_iff]
    filter_upwards [hi] with n hn
    show a n ^ ((p ^ w) ^ e n) = (a n ^ ((p ^ w) ^ (e n - i))) ^ ((p ^ w) ^ i)
    rw [← pow_mul (a n), ← pow_add (p ^ w), Nat.sub_add_cancel hn]
  rw [this, qz_neg_pow]

/-- **`lem:truncML`(ii), the mechanism.** A sequence of `q^{e_n}`-th powers of elements of
`K^sep`, with `e_n → ∞` along `𝒰`, lies in `C^*`: every fixed positive Hasse derivative vanishes
on it eventually (`lem:hasse`(a)). -/
theorem mem_cstar_of_pow (hw : 0 < w) (K : IntermediateField (RatFunc Fq) Kb)
    (D : HasseStr ℤ (Ksep K)) (a : ℕ → Kb) (ha : ∀ᶠ n in (U : Filter ℕ), a n ∈ Ksep K)
    (e : ℕ → ℕ) (he : Tendsto e (U : Filter ℕ) atTop) :
    Ultraproduct.mk U _ (fun n => a n ^ ((p ^ w) ^ e n)) ∈ Cstar U K D := by
  haveI : CharP (Ksep K) p := charP_ksep K p
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨_, rfl, ?_, fun ν hν => ?_⟩
  · filter_upwards [ha] with n hn
    exact pow_mem hn _
  · filter_upwards [ha, he.eventually_ge_atTop ν] with n hn hen
    have hmem : a n ^ ((p ^ w) ^ e n) ∈ Ksep K := pow_mem hn _
    rw [hasseKb, dif_pos hmem]
    have hx : (⟨a n ^ ((p ^ w) ^ e n), hmem⟩ : Ksep K) = (⟨a n, hn⟩ : Ksep K) ^ (p ^ (w * e n)) := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow]
      rw [pow_mul]
    rw [hx, HasseStr.hasse_pow_char_pow, if_neg]
    · rfl
    · intro hdvd
      have h1 := Nat.le_of_dvd hν hdvd
      have h2 : e n < p ^ e n := Nat.lt_pow_self hp
      have h3 : p ^ e n ≤ p ^ (w * e n) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hw)
      omega

/-! ### The construction and the assembly of `lem:truncML` -/

variable (G : ProdModule Fq Kb)

/-- `Y_j = (y_{j,n}^{q^{r_j k_n}})_n`. -/
def Yof (k : ℕ → ℕ) (y : Fin G.n → ℕ → Kb) (j : Fin G.n) : Kst (Kb := Kb) U :=
  Ultraproduct.mk U _ (fun n => y j n ^ ((p ^ w) ^ ((G.cd.ψ (G.cd.cls j)).r * k n)))

/-- `c_{j,a} = (b_{j,-a}^{q^{r_j k_n}})_n`, written as `((b_{j,-a}^{q^a})^{q^{r_j k_n - a}})_n`
(equal for `r_j k_n ≥ a`, i.e. for `𝒰`-almost all `n`), so that the base lies in `K^sep`. -/
def cof (Zinv : Fin G.cd.ℓ → ℤ → Kb) (k : ℕ → ℕ) (j : Fin G.n) (a : ℕ) : Kst (Kb := Kb) U :=
  Ultraproduct.mk U _ (fun n => (Zinv (G.cd.cls j) (-(a : ℤ)) ^ ((p ^ w) ^ a)) ^
    ((p ^ w) ^ ((G.cd.ψ (G.cd.cls j)).r * k n - a)))


/-- `𝔥(qz k x) = q^k 𝔥(x)`. -/
theorem hgt_qz (hM : ∀ n, 0 < M n) (k : ℤ) (x : Kst (Kb := Kb) U) :
    hgt (Fq := Fq) U M (qz p w U k x) = (p : ℝ≥0∞) ^ ((w : ℤ) * k) * hgt (Fq := Fq) U M x := by
  rw [hgt, hgt, qz, qFrob, ← zpow_natCast, ← zpow_mul]
  exact frakH_frob (Fq := Fq) p U M hM x _

/-- `𝔥(σ u_{j,N}) < ∞` when the data have finite heights (`lem:truncML`(iii), first clause:
`𝔥(σ z_{j,-i}) = 0`). -/
theorem hgt_uTrunc_lt_top (hU : UltraSetting U M) {K'' : IntermediateField (RatFunc Fq) Kb}
    (σ : Kb ≃ₐ[K''] Kb) (z : Fin G.n → ℤ → Kb) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (Y : Fin G.n → Kst (Kb := Kb) U) (hc : ∀ j a, hgt (Fq := Fq) U M (c j a) < ⊤)
    (hY : ∀ j, hgt (Fq := Fq) U M (Y j) < ⊤) (j : Fin G.n) (N : ℕ) :
    hgt (Fq := Fq) U M (uTrunc p w U G σ z c Y j N) < ⊤ := by
  have hM := hU.2.1
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hadd : ∀ a b : Kst (Kb := Kb) U, hgt (Fq := Fq) U M a < ⊤ → hgt (Fq := Fq) U M b < ⊤ →
      hgt (Fq := Fq) U M (a + b) < ⊤ := fun a b ha hb =>
    lt_of_le_of_lt (frakH_add_le (Fq := Fq) U M hM a b) (ENNReal.add_lt_top.2 ⟨ha, hb⟩)
  have hmul : ∀ a b : Kst (Kb := Kb) U, hgt (Fq := Fq) U M a < ⊤ → hgt (Fq := Fq) U M b < ⊤ →
      hgt (Fq := Fq) U M (a * b) < ⊤ := fun a b ha hb =>
    lt_of_le_of_lt (frakH_mul_le (Fq := Fq) U M hM a b) (ENNReal.add_lt_top.2 ⟨ha, hb⟩)
  have h0 : hgt (Fq := Fq) U M (0 : Kst (Kb := Kb) U) < ⊤ := by
    rw [hgt, frakH_zero]; exact ENNReal.zero_lt_top
  have hqz : ∀ (k : ℤ) (x : Kst (Kb := Kb) U), hgt (Fq := Fq) U M x < ⊤ →
      hgt (Fq := Fq) U M (qz p w U k x) < ⊤ := fun k x hx => by
    rw [hgt_qz p w U M hM]
    exact ENNReal.mul_lt_top (ENNReal.zpow_lt_top hp0 hpt _) hx
  unfold uTrunc
  refine Finset.sum_induction _ (fun v => hgt (Fq := Fq) U M v < ⊤) hadd h0 fun a _ => ?_
  refine Finset.sum_induction _ (fun v => hgt (Fq := Fq) U M v < ⊤) hadd h0 fun i _ => ?_
  refine hmul _ _ (hmul _ _ ?_ (hqz _ _ (hc j a))) (hqz _ _ (hY j))
  rw [hgt, frakH_diag (Fq := Fq) U M hU.1 hU.2.2]
  exact ENNReal.zero_lt_top


/-! ### The pieces of `truncML_core` (`opus-zpl-s9m`) -/

/-- **The choice of `k_n`.** For any cost function `B`, there is `k_n ≥ 1` with `k_n → ∞` along `𝒰`
and `k_n B(k_n) ≤ M_n` for `𝒰`-almost all `n` ("let `k_n` be maximal in `[1, n]` with
`k B_k ≤ M_n`, or `1` if there is none"). -/
theorem exists_seq_k (hU : UltraSetting U M) (B : ℕ → ℝ) :
    ∃ k : ℕ → ℕ, Tendsto k (U : Filter ℕ) atTop ∧ (∀ n, 1 ≤ k n) ∧
      ∀ᶠ n in (U : Filter ℕ), (k n : ℝ) * B (k n) ≤ M n := by
  classical
  let P : ℕ → ℕ → Prop := fun n k => 1 ≤ k ∧ (k : ℝ) * B k ≤ M n
  have hUc : (U : Filter ℕ) ≤ atTop := hU.1.trans Nat.cofinite_eq_atTop.le
  have hspec : ∀ n, 1 ≤ n → (1 : ℝ) * B 1 ≤ M n → P n (Nat.findGreatest (P n) n) := fun n hn hM =>
    Nat.findGreatest_spec (P := P n) hn ⟨le_refl _, by exact_mod_cast hM⟩
  refine ⟨fun n => max 1 (Nat.findGreatest (P n) n), ?_, fun n => le_max_left _ _, ?_⟩
  · refine tendsto_atTop.2 fun K₀ => hUc ?_
    set K1 := max K₀ 1 with hK1
    filter_upwards [eventually_ge_atTop K1, hU.2.2.eventually_ge_atTop ((K1 : ℝ) * B K1)] with n hn hM
    have : K1 ≤ Nat.findGreatest (P n) n := Nat.le_findGreatest hn ⟨le_max_right _ _, hM⟩
    have : K₀ ≤ K1 := le_max_left _ _
    exact le_trans (by omega) (le_max_right _ _)
  · filter_upwards [hUc (eventually_ge_atTop 1), hUc (hU.2.2.eventually_ge_atTop ((1 : ℝ) * B 1))]
      with n hn hM
    obtain ⟨h1, h2⟩ := hspec n hn hM
    rw [max_eq_right h1]
    exact h2

open ZilberPinkLowDim.Infra.TorsionExponent in
theorem psiAct_finset_sum (ψ : DrinfeldData Fq Kb) (c : Polynomial Fq) {ι : Type*} (S : Finset ι)
    (f : ι → Kb) : psiAct ψ c (∑ i ∈ S, f i) = ∑ i ∈ S, psiAct ψ c (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [psiAct_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, psiAct_add, ih]

open ZilberPinkLowDim.Infra.TorsionExponent in
/-- Elements of the `A`-span of a finite set `S₀` are `∑_{s ∈ S₀} ψ_{a_s}(s)`. -/
theorem psiSpan_finset (ψ : DrinfeldData Fq Kb) (S₀ : Finset Kb) {x : Kb}
    (hx : x ∈ psiSpan ψ (S₀ : Set Kb)) :
    ∃ a : Kb → Polynomial Fq, x = ∑ s ∈ S₀, psiAct ψ (a s) s := by
  classical
  have hM : IsPsiModule ψ {x | ∃ a : Kb → Polynomial Fq, x = ∑ s ∈ S₀, psiAct ψ (a s) s} := by
    refine ⟨⟨0, by simp [psiAct_zero_left]⟩, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a + b, by simp [psiAct_add_left, Finset.sum_add_distrib]⟩
    · rintro c _ ⟨a, rfl⟩
      exact ⟨fun s => c * a s, by rw [psiAct_finset_sum]; simp [psiAct_mul]⟩
  have hS : (S₀ : Set Kb) ⊆ {x | ∃ a : Kb → Polynomial Fq, x = ∑ s ∈ S₀, psiAct ψ (a s) s} := by
    intro s hs
    refine ⟨fun t => if t = s then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single s (fun t _ hts => by simp [hts, psiAct_zero_left])
      (fun h => absurd hs h)]
    simp [psiAct_one]
  exact Set.mem_sInter.1 hx _ ⟨hM, hS⟩

/-- **`Λ / Φ^k Λ` is finite**: a finite set of representatives. -/
theorem exists_reps (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb) (Λ : Set Kb)
    (hΛ : IsFGPsiModuleIn ψ K Λ) (k : ℕ) :
    ∃ R : Finset Kb, (↑R : Set Kb) ⊆ Λ ∧
      ∀ x ∈ Λ, ∃ y ∈ Λ, ∃ b ∈ R, x = psiAct ψ (Polynomial.X ^ k) y + b := by
  classical
  obtain ⟨-, hmod, S₀, rfl⟩ := hΛ
  have hS₀ : (S₀ : Set Kb) ⊆ psiSpan ψ (S₀ : Set Kb) := fun s hs =>
    Set.mem_sInter.2 fun _ hT => hT.2 hs
  have hcomb : ∀ {ι : Type _} (T : Finset ι) (g : ι → Polynomial Fq) (e : ι → Kb),
      (∀ i ∈ T, e i ∈ S₀) → ∑ i ∈ T, psiAct ψ (g i) (e i) ∈ psiSpan ψ (S₀ : Set Kb) :=
    fun T g e he => Finset.sum_induction _ (· ∈ psiSpan ψ (S₀ : Set Kb))
      (fun a b ha hb => hmod.2.1 a ha b hb) hmod.1
      fun i hi => hmod.2.2 (g i) (e i) (hS₀ (he i hi))
  haveI : Finite (Polynomial.degreeLT Fq k) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq k).toEquiv.symm
  let F : (S₀ → Polynomial.degreeLT Fq k) → Kb := fun f =>
    ∑ s : S₀, psiAct ψ (f s : Polynomial Fq) (s : Kb)
  refine ⟨(Set.finite_range F).toFinset, ?_, fun x hx => ?_⟩
  · intro b hb
    obtain ⟨f, rfl⟩ := (Set.Finite.mem_toFinset _).1 hb
    exact hcomb _ _ _ fun i _ => i.2
  obtain ⟨a, rfl⟩ := psiSpan_finset ψ S₀ hx
  have hmon : (Polynomial.X ^ k : Polynomial Fq).Monic := Polynomial.monic_X_pow k
  refine ⟨∑ s ∈ S₀, psiAct ψ (a s /ₘ Polynomial.X ^ k) s, hcomb _ _ _ fun i hi => hi,
    F fun s => ⟨a s %ₘ Polynomial.X ^ k, Polynomial.mem_degreeLT.2 (by
      simpa using Polynomial.degree_modByMonic_lt (a s) hmon)⟩,
    (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, ?_⟩
  simp only [F]
  rw [Finset.sum_coe_sort S₀ (fun s => psiAct ψ (a s %ₘ Polynomial.X ^ k) s), psiAct_finset_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← ZilberPinkLowDim.Infra.TorsionExponent.psiAct_mul,
    ← ZilberPinkLowDim.Infra.TorsionExponent.psiAct_add_left, add_comm, Polynomial.modByMonic_add_div]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem phiAG_X_pow' (ψ : DrinfeldData Fq Kb) (m : ℕ) :
    phiAG ψ (Polynomial.X ^ m) = addCompPowG (Fintype.card Fq) ψ.phiCoeffsG m := by
  funext j
  unfold phiAG
  rw [Polynomial.support_X_pow (R := Fq) m, Finset.sum_singleton, Polynomial.coeff_X_pow_self,
    map_one, map_one, one_mul]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem isTwSeries_twOfAdd (a : ℕ → Kb) (A : ℕ) (hA : ∀ i, A < i → a i = 0) :
    IsTwSeries (twOfAdd a) := by
  refine ⟨A, fun k hk => ?_⟩
  by_contra h
  apply hk
  unfold twOfAdd
  split_ifs with h0
  · exact hA _ (by omega)
  · rfl

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `twOfAdd` turns `q`-composition into the product of `k̄((τ^{-1}))`. -/
theorem twMul_twOfAdd (a b : ℕ → Kb) :
    twMul Fq (twOfAdd a) (twOfAdd b) = twOfAdd (addCompG (Fintype.card Fq) a b) := by
  classical
  funext m
  unfold twMul
  rcases lt_or_ge m 0 with hm | hm
  · rw [show twOfAdd (addCompG (Fintype.card Fq) a b) m = 0 from if_neg (by omega)]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : 0 ≤ k
    · have : twOfAdd b (m - k) = 0 := if_neg (by omega)
      rw [this, twistPow, if_pos hk, zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
    · simp [twOfAdd, hk]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [finsum_eq_sum_of_support_subset (s := (Finset.range (n + 1)).image (fun i : ℕ => (i : ℤ)))]
    · rw [Finset.sum_image (fun i _ j _ h => by exact_mod_cast h)]
      unfold twOfAdd addCompG
      rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast, if_pos (by omega),
        show ((n : ℤ) - i).toNat = n - i by omega, twistPow, if_pos (Int.natCast_nonneg _),
        Int.toNat_natCast]
    · intro k hk
      rw [Function.mem_support] at hk
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      by_cases hk0 : 0 ≤ k
      · by_cases hkn : k ≤ n
        · exact ⟨k.toNat, by omega, by omega⟩
        · exfalso; apply hk
          have : twOfAdd b (n - k) = 0 := if_neg (by omega)
          rw [this, twistPow, if_pos hk0, zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
      · exfalso; apply hk
        simp [twOfAdd, hk0]

/-- **The coefficient formula.** Since `Φ^k = Z τ^{r k} Z^{-1}`, the coefficient of `τ^{r k - ℓ}`
in `Φ^k` is `∑_{a + i = ℓ} z_{-i} b_{-a}^{q^{r k - i}}`, with `b_{-a}^{q^{rk-i}}` written as
`(b_{-a}^{q^a})^{q^{rk-ℓ}}`. -/
theorem phiPow_coeff (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb)
    (K : IntermediateField (RatFunc Fq) Kb) (Z : ℤ → Kb) (hZ : IsAdmissibleSeries ψ K Z)
    (Zinv : ℤ → Kb) (hZinv0 : ∀ m, 0 < m → Zinv m = 0) (hZZ : twMul Fq Z Zinv = twTauPow 0)
    (k ℓ : ℕ) (hℓ : ℓ ≤ ψ.r * k) :
    phiAG ψ (Polynomial.X ^ k) (ψ.r * k - ℓ) = ∑ i ∈ Finset.range (ℓ + 1),
      Z (-(i : ℤ)) * (Zinv (-((ℓ - i : ℕ) : ℤ)) ^ (Fintype.card Fq ^ (ℓ - i))) ^
        (Fintype.card Fq ^ (ψ.r * k - ℓ)) := by
  classical
  set Q := Fintype.card Fq with hQ
  set s := qFrob (Kb := Kb) p w
  have hD : ∀ i, ψ.r < i → ψ.phiCoeffsG i = 0 := fun i hi => by
    simp only [DrinfeldData.phiCoeffsG, if_neg (show i ≠ 0 by omega)]
    exact ψ.κ_supp i (Or.inr hi)
  have hDr : ψ.phiCoeffsG ψ.r ≠ 0 := by
    simp only [DrinfeldData.phiCoeffsG, if_neg ψ.r_pos.ne']
    exact ψ.κ_top
  have hdeg := ZilberPink.Infra.FFHeight.addCompPowG_degree Q Fintype.card_pos ψ.phiCoeffsG ψ.r hD hDr
  have hTk : ∀ k, IsTwSeries (twOfAdd (addCompPowG Q ψ.phiCoeffsG k)) := fun k =>
    isTwSeries_twOfAdd _ (ψ.r * k) (hdeg k).1
  have hTa : IsTwSeries (twOfAdd ψ.phiCoeffsG) := isTwSeries_twOfAdd _ ψ.r hD
  have hTZ : IsTwSeries Z := ⟨0, fun m hm => by
    by_contra h; exact hm (hZ.1 m (lt_of_not_ge h))⟩
  have hTZi : IsTwSeries Zinv := ⟨0, fun m hm => by
    by_contra h; exact hm (hZinv0 m (lt_of_not_ge h))⟩
  have hTt : ∀ n : ℕ, IsTwSeries (twTauPow (Kb := Kb) n) := fun n => ⟨n, fun m hm => by
    by_contra h; apply hm; unfold twTauPow; rw [if_neg (by omega)]⟩
  have htau : ∀ n : ℕ, toSkew p w (twTauPow (Kb := Kb) n) (hTt n) = SkewLaurent.single (n : ℤ) 1 := by
    intro n; ext m; rfl
  set Φ := toSkew p w _ hTa
  set Zs := toSkew p w Z hTZ
  set Zi := toSkew p w Zinv hTZi
  set P : ℕ → SkewLaurent s := fun k => toSkew p w _ (hTk k)
  have hP0 : P 0 = 1 := by
    ext m; simp only [P, toSkew, SkewLaurent.coeff_ofBddAbove, SkewLaurent.coeff_one, twOfAdd,
      addCompPowG, addIdG]
    split_ifs <;> first | rfl | omega
  have hPs : ∀ k, P (k + 1) = Φ * P k := fun k => by
    have := toSkew_mul p hq hTa (hTk k)
    rw [← this]
    ext m
    simp only [P, Φ, toSkew, SkewLaurent.coeff_ofBddAbove, twMul_twOfAdd]
    rfl
  have hΦZ : Φ * Zs = Zs * SkewLaurent.single (ψ.r : ℤ) 1 := by
    rw [← htau, ← toSkew_mul p hq hTa hTZ, ← toSkew_mul p hq hTZ (hTt _)]
    ext m
    exact congrFun hZ.2.2.2 m
  have hZZi : Zs * Zi = 1 := by
    rw [← toSkew_mul p hq hTZ hTZi]
    ext m
    simp only [toSkew, SkewLaurent.coeff_ofBddAbove, hZZ, twTauPow, SkewLaurent.coeff_one]
    rfl
  have hss : ∀ a b : ℤ, (SkewLaurent.single a 1 * SkewLaurent.single b 1 : SkewLaurent s) =
      SkewLaurent.single (a + b) 1 := fun a b => by
    rw [SkewLaurent.single_mul_single, map_one, one_mul]
  have hPZ : ∀ k, P k * Zs = Zs * SkewLaurent.single ((ψ.r * k : ℕ) : ℤ) 1 := by
    intro k
    induction k with
    | zero =>
      have h1 : (SkewLaurent.single 0 1 : SkewLaurent s) = 1 := by
        ext m; simp [SkewLaurent.coeff_single, SkewLaurent.coeff_one]
      rw [hP0, one_mul, Nat.mul_zero, Nat.cast_zero, h1, mul_one]
    | succ k ih =>
      rw [hPs, mul_assoc, ih, ← mul_assoc, hΦZ, mul_assoc, hss]
      congr 2
      push_cast; ring
  have hPk : P k = Zs * SkewLaurent.single ((ψ.r * k : ℕ) : ℤ) 1 * Zi := by
    rw [← hPZ, mul_assoc, hZZi, mul_one]
  -- read off the coefficient of `τ^{r k - ℓ}`
  have hcoef : phiAG ψ (Polynomial.X ^ k) (ψ.r * k - ℓ) = (P k).coeff ((ψ.r * k - ℓ : ℕ) : ℤ) := by
    rw [phiAG_X_pow']
    change _ = twOfAdd (addCompPowG Q ψ.phiCoeffsG k) ((ψ.r * k - ℓ : ℕ) : ℤ)
    unfold twOfAdd
    rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  rw [hcoef, hPk]
  have hZT : ∀ j, j > ((ψ.r * k : ℕ) : ℤ) →
      (Zs * SkewLaurent.single ((ψ.r * k : ℕ) : ℤ) 1).coeff j = 0 := fun j hj => by
    rw [SkewLaurent.coeff_mul_single]
    change Z _ * _ = 0
    rw [hZ.1 _ (by omega), zero_mul]
  rw [SkewLaurent.coeff_mul_eq_sum _ _ hZT (fun j hj => hZinv0 j hj) _ (a := ((ψ.r * k - ℓ : ℕ) : ℤ))
    (b := ((ψ.r * k : ℕ) : ℤ)) (by omega) le_rfl]
  refine Finset.sum_nbij' (fun j => (((ψ.r * k : ℕ) : ℤ) - j).toNat) (fun i => ((ψ.r * k : ℕ) : ℤ) - i)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ ℓ ∧ j = ((ψ.r * k : ℕ) : ℤ) - i :=
      ⟨(((ψ.r * k : ℕ) : ℤ) - j).toNat, by omega, by omega⟩
    rw [SkewLaurent.coeff_mul_single, map_one, mul_one]
    change Z _ * (s ^ _) (Zinv _) = _
    have e1 : ((ψ.r * k : ℕ) : ℤ) - i - ((ψ.r * k : ℕ) : ℤ) = -(i : ℤ) := by ring
    have e2 : (((ψ.r * k : ℕ) : ℤ) - (((ψ.r * k : ℕ) : ℤ) - i)).toNat = i := by omega
    have e3 : (((ψ.r * k - ℓ : ℕ) : ℤ) - (((ψ.r * k : ℕ) : ℤ) - i)) = -((ℓ - i : ℕ) : ℤ) := by omega
    have e4 : ((ψ.r * k : ℕ) : ℤ) - i = ((ψ.r * k - i : ℕ) : ℤ) := by omega
    rw [e1, e2, e3, e4, zpow_natCast, qFrob_pow_apply, pow_mul, ← hq, ← pow_mul, ← pow_add]
    congr 3
    omega

/-- `y ∈ K` has poles only in `S`. -/
def IntOut (K : IntermediateField (RatFunc Fq) Kb) (S : Finset (ValuationSubring K)) (y : Kb) :
    Prop :=
  ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩

/-- The subring of `k̄` of elements of `K` with poles only in `S`. -/
def intRing (K : IntermediateField (RatFunc Fq) Kb) (S : Finset (ValuationSubring K)) :
    Subring Kb where
  carrier := {y | IntOut K S y}
  zero_mem' := ⟨K.zero_mem, fun O _ _ => O.zero_mem⟩
  one_mem' := ⟨K.one_mem, fun O _ _ => O.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
    exact ⟨K.add_mem ha hb, fun O h1 h2 => O.add_mem _ _ (hA O h1 h2) (hB O h1 h2)⟩
  mul_mem' := by
    rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
    exact ⟨K.mul_mem ha hb, fun O h1 h2 => O.mul_mem _ _ (hA O h1 h2) (hB O h1 h2)⟩
  neg_mem' := by
    rintro a ⟨ha, hA⟩
    exact ⟨K.neg_mem ha, fun O h1 h2 => O.neg_mem _ (hA O h1 h2)⟩

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- An element `x` of a field with `x^n = x`, `n ≥ 2`, lies in every valuation subring. -/
theorem mem_valSubring_of_pow_eq {F : Type*} [Field F] (O : ValuationSubring F) (x : F) (n : ℕ)
    (hn : 2 ≤ n) (hx : x ^ n = x) : x ∈ O := by
  by_cases h0 : x = 0
  · rw [h0]; exact O.zero_mem
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · have h1 : x ^ (n - 1) = 1 := by
      have : x ^ (n - 1) * x = 1 * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hx, one_mul]
      exact mul_right_cancel₀ h0 this
    have : x = x⁻¹ ^ (n - 2) := by
      rw [inv_pow]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega, h1]
    rw [this]; exact O.pow_mem h _

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `addCompPowG` stays in a subring containing the coefficients. -/
theorem addCompPowG_mem_subring (Q : ℕ) (T : Subring Kb) (c : ℕ → Kb) (hc : ∀ j, c j ∈ T) :
    ∀ k m, addCompPowG Q c k m ∈ T
  | 0, m => by
    simp only [addCompPowG, addIdG]
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  | k + 1, m => by
    simp only [addCompPowG, addCompG]
    exact T.sum_mem fun i _ => T.mul_mem (hc i) (T.pow_mem (addCompPowG_mem_subring Q T c hc k _) _)

/-- **The fixed pole set.** A finite set `S` of places of `K` containing the places above `∞`,
outside which the generators of the `Λ_j` and the coefficients of all `ψ_{λ,a}` are integral. -/
theorem exists_poleSet (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (Λ : Fin G.n → Set Kb)
    (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j)) :
    ∃ S : Finset (ValuationSubring K),
      (∀ O : ValuationSubring K, O ≠ ⊤ →
        (⟨algebraMap (RatFunc Fq) Kb RatFunc.X, K.algebraMap_mem RatFunc.X⟩ : K) ∉ O → O ∈ S) ∧
      (∀ j, ∀ y ∈ Λ j, IntOut K S y) ∧
      ∀ lam (a : Polynomial Fq) m, IntOut K S (phiAG (G.cd.ψ lam) a m) := by
  classical
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional (RatFunc Fq) K := hK.1
  set θ : Kb := algebraMap (RatFunc Fq) Kb RatFunc.X with hθ
  choose S₀ hS₀ using fun j => (hΛ j).2.2
  -- the finitely many elements that must be integral
  let E : Finset Kb := {θ} ∪ (Finset.univ.biUnion fun lam : Fin G.cd.ℓ =>
      (Finset.range ((G.cd.ψ lam).r + 1)).image (G.cd.ψ lam).κ) ∪
    Finset.univ.biUnion fun j => S₀ j
  let poleSet : K → Finset (TauCeti.Place Fq K) := fun a =>
    if h : a = 0 then ∅ else (TauCeti.Divisor.poles (Sec9Proofs.hFK K) (Units.mk0 a h)).support
  have hpole : ∀ (a : K) (P : TauCeti.Place Fq K), a ∉ P.integers → P ∈ poleSet a := by
    intro a P ha
    have h0 : a ≠ 0 := by rintro rfl; exact ha P.integers.zero_mem
    simp only [poleSet, dif_neg h0]
    rw [TauCeti.Divisor.mem_support_poles_iff]
    have := mt P.mem_integers_iff_ord_nonneg.2 ha
    simp only [Units.val_mk0]
    omega
  let S : Finset (ValuationSubring K) := E.biUnion fun e =>
    if h : e ∈ K then (poleSet ⟨e, h⟩).image TauCeti.Place.integers else ∅
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hplace : ∀ O : ValuationSubring K, O ≠ ⊤ → ∃ P : TauCeti.Place Fq K, P.integers = O :=
    fun O hO => (TauCeti.Place.existsUnique_integers_eq (Sec9Proofs.hFK K)
      (fun c => mem_valSubring_of_pow_eq O _ _ hq2 (by rw [← map_pow, FiniteField.pow_card]))
      hO).exists
  have hkey : ∀ e ∈ E, ∀ he : e ∈ K, ∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S →
      (⟨e, he⟩ : K) ∈ O := by
    intro e heE he O hO hOS
    obtain ⟨P, rfl⟩ := hplace O hO
    by_contra hn
    exact hOS (Finset.mem_biUnion.2 ⟨e, heE, by
      rw [dif_pos he]; exact Finset.mem_image.2 ⟨P, hpole _ P hn, rfl⟩⟩)
  have hI : ∀ e ∈ E, e ∈ K → e ∈ intRing K S := fun e heE he =>
    ⟨he, fun O hO hOS => hkey e heE he O hO hOS⟩
  have hθE : θ ∈ E := by simp [E]
  have hθK : θ ∈ K := K.algebraMap_mem RatFunc.X
  -- coefficients
  have hconst : ∀ c : Fq, algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c) ∈
      intRing K S := fun c => by
    refine ⟨K.algebraMap_mem _, fun O _ _ => mem_valSubring_of_pow_eq O _ _ hq2 ?_⟩
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    rw [← map_pow, ← map_pow, FiniteField.pow_card]
  have hcoef : ∀ lam i, (G.cd.ψ lam).phiCoeffsG i ∈ intRing K S := by
    intro lam i
    unfold DrinfeldData.phiCoeffsG
    split_ifs with hi
    · exact hI θ hθE hθK
    · by_cases hir : (G.cd.ψ lam).r < i
      · rw [(G.cd.ψ lam).κ_supp i (Or.inr hir)]; exact (intRing K S).zero_mem
      · refine hI _ ?_ (hK.2.1 lam i)
        simp only [E, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
        exact Or.inl (Or.inr ⟨lam, Finset.mem_univ _, i, by omega, rfl⟩)
  have hphi : ∀ lam (a : Polynomial Fq) m, phiAG (G.cd.ψ lam) a m ∈ intRing K S := by
    intro lam a m
    unfold phiAG
    exact (intRing K S).sum_mem fun k _ => (intRing K S).mul_mem (hconst _)
      (addCompPowG_mem_subring _ _ _ (hcoef lam) k m)
  refine ⟨S, fun O hO hθO => ?_, fun j y hy => ?_, hphi⟩
  · by_contra hOS
    exact hθO (hkey θ hθE hθK O hO hOS)
  · -- `Λ_j ⊆ intRing`: it is a `ψ`-module containing the generators
    have hM : IsPsiModule (G.cd.ψ (G.cd.cls j)) (intRing K S : Set Kb) := by
      refine ⟨(intRing K S).zero_mem, fun a ha b hb => (intRing K S).add_mem ha hb, fun a z hz => ?_⟩
      by_cases ha : a = 0
      · rw [ha, ZilberPinkLowDim.Infra.TorsionExponent.psiAct_zero_left]
        exact (intRing K S).zero_mem
      have hdeg := ZilberPink.Infra.FFHeight.phiAG_degree (G.cd.ψ (G.cd.cls j)) ha
      unfold psiAct
      rw [DenisAxSchanuel.evalAdd_eq_sum hdeg.1]
      exact (intRing K S).sum_mem fun i _ => (intRing K S).mul_mem (hphi _ _ _)
        ((intRing K S).pow_mem hz _)
    have hgen : (S₀ j : Set Kb) ⊆ intRing K S := fun e he => by
      have heΛ : e ∈ Λ j := by rw [hS₀ j]; exact Set.mem_sInter.2 fun _ hT => hT.2 he
      refine hI e ?_ ((hΛ j).1 heΛ)
      simp only [E, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨j, Finset.mem_univ _, he⟩
    rw [hS₀ j] at hy
    exact Set.mem_sInter.1 hy _ ⟨hM, hgen⟩

/-! #### The convergence (iii): the algebra of `ρ(σ) = σ(Z) Z^{-1}` -/

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem skewOf_eq_toSkew (f : ℤ → Kb) (hf : IsTwSeries f) :
    (skewOf f : SkewLaurent (qFrob (Kb := Kb) p w)) = toSkew p w f hf := by
  unfold skewOf; rw [dif_pos (show BddAbove (Function.support f) from hf)]; rfl

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem isTwSeries_of_le (f : ℤ → Kb) (hf : ∀ m, 0 < m → f m = 0) : IsTwSeries f :=
  ⟨0, fun m hm => by by_contra h; exact hm (hf m (lt_of_not_ge h))⟩

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `ρ(σ) = σ(Z) Z^{-1}` for Weil degree `0`, with `Z^{-1}` the series `Zinv`. -/
theorem rho_eq (hq : Fintype.card Fq = p ^ w) (Z Zinv : ℤ → Kb) (hZ0 : ∀ m, 0 < m → Z m = 0)
    (hZi0 : ∀ m, 0 < m → Zinv m = 0) (h1 : twMul Fq Z Zinv = twTauPow 0)
    (h2 : twMul Fq Zinv Z = twTauPow 0) {K'' : IntermediateField (RatFunc Fq) Kb}
    (σ : Kb ≃ₐ[K''] Kb) :
    rho p w Z σ 0 = skewOf (fun m => σ (Z m)) * skewOf Zinv := by
  have hT0 : IsTwSeries (twTauPow (Kb := Kb) 0) := isTwSeries_of_le _ fun m hm => by
    unfold twTauPow; rw [if_neg (by omega)]
  have hone : toSkew p w (twTauPow (Kb := Kb) 0) hT0 = 1 := by
    ext m; simp only [toSkew, SkewLaurent.coeff_ofBddAbove, twTauPow, SkewLaurent.coeff_one]; rfl
  have hZ := isTwSeries_of_le Z hZ0
  have hZi := isTwSeries_of_le Zinv hZi0
  have e1 : (skewOf Z : SkewLaurent (qFrob (Kb := Kb) p w)) * skewOf Zinv = 1 := by
    rw [skewOf_eq_toSkew p w _ hZ, skewOf_eq_toSkew p w _ hZi, ← toSkew_mul p hq hZ hZi, ← hone]
    ext m; exact congrFun h1 m
  have e2 : (skewOf Zinv : SkewLaurent (qFrob (Kb := Kb) p w)) * skewOf Z = 1 := by
    rw [skewOf_eq_toSkew p w _ hZ, skewOf_eq_toSkew p w _ hZi, ← toSkew_mul p hq hZi hZ, ← hone]
    ext m; exact congrFun h2 m
  have hinv : Ring.inverse (skewOf Z : SkewLaurent (qFrob (Kb := Kb) p w)) = skewOf Zinv := by
    rw [show (skewOf Z : SkewLaurent (qFrob (Kb := Kb) p w)) =
      ((⟨skewOf Z, skewOf Zinv, e1, e2⟩ : (SkewLaurent (qFrob (Kb := Kb) p w))ˣ) : _) from rfl,
      Ring.inverse_unit]
    rfl
  have hs1 : (SkewLaurent.single 0 1 : SkewLaurent (qFrob (Kb := Kb) p w)) = 1 := by
    ext m; simp [SkewLaurent.coeff_single, SkewLaurent.coeff_one]
  unfold rho
  rw [hinv, hs1, mul_one]

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem rho_coeff_pos (hq : Fintype.card Fq = p ^ w) (Z Zinv : ℤ → Kb)
    (hZ0 : ∀ m, 0 < m → Z m = 0)
    (hZi0 : ∀ m, 0 < m → Zinv m = 0) (h1 : twMul Fq Z Zinv = twTauPow 0)
    (h2 : twMul Fq Zinv Z = twTauPow 0) {K'' : IntermediateField (RatFunc Fq) Kb}
    (σ : Kb ≃ₐ[K''] Kb) (m : ℤ) (hm : 0 < m) : (rho p w Z σ 0).coeff m = 0 := by
  have hσZ : IsTwSeries (fun m => σ (Z m)) := isTwSeries_of_le _ fun m hm => by
    rw [hZ0 m hm, map_zero]
  rw [rho_eq p w hq Z Zinv hZ0 hZi0 h1 h2 σ, skewOf_eq_toSkew p w _ hσZ,
    skewOf_eq_toSkew p w _ (isTwSeries_of_le Zinv hZi0),
    SkewLaurent.coeff_mul_eq_sum _ _ (Bf := 0) (Bg := 0)
      (fun k hk => show σ (Z k) = 0 by rw [hZ0 k hk, map_zero]) (fun k hk => hZi0 k hk) m
      (a := m) (b := 0) (by omega) le_rfl]
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `ρ(σ) Z = σ(Z)`, coefficientwise. -/
theorem rho_mul_Z_coeff (hq : Fintype.card Fq = p ^ w) (Z Zinv : ℤ → Kb)
    (hZ0 : ∀ m, 0 < m → Z m = 0)
    (hZi0 : ∀ m, 0 < m → Zinv m = 0) (h1 : twMul Fq Z Zinv = twTauPow 0)
    (h2 : twMul Fq Zinv Z = twTauPow 0) {K'' : IntermediateField (RatFunc Fq) Kb}
    (σ : Kb ≃ₐ[K''] Kb) (t : ℕ) :
    ∑ e ∈ Finset.range (t + 1), (rho p w Z σ 0).coeff (-(e : ℤ)) *
      ((qFrob (Kb := Kb) p w) ^ (-(e : ℤ))) (Z (-((t - e : ℕ) : ℤ))) = σ (Z (-(t : ℤ))) := by
  have hσZ : IsTwSeries (fun m => σ (Z m)) := isTwSeries_of_le _ fun m hm => by
    rw [hZ0 m hm, map_zero]
  have hZ := isTwSeries_of_le Z hZ0
  have hZi := isTwSeries_of_le Zinv hZi0
  have e2 : (skewOf Zinv : SkewLaurent (qFrob (Kb := Kb) p w)) * skewOf Z = 1 := by
    have hT0 : IsTwSeries (twTauPow (Kb := Kb) 0) := isTwSeries_of_le _ fun m hm => by
      unfold twTauPow; rw [if_neg (by omega)]
    have hone : toSkew p w (twTauPow (Kb := Kb) 0) hT0 = 1 := by
      ext m; simp only [toSkew, SkewLaurent.coeff_ofBddAbove, twTauPow, SkewLaurent.coeff_one]; rfl
    rw [skewOf_eq_toSkew p w _ hZ, skewOf_eq_toSkew p w _ hZi, ← toSkew_mul p hq hZi hZ, ← hone]
    ext m; exact congrFun h2 m
  have hprod : rho p w Z σ 0 * skewOf Z = skewOf (fun m => σ (Z m)) := by
    rw [rho_eq p w hq Z Zinv hZ0 hZi0 h1 h2 σ, mul_assoc, e2, mul_one]
  have hc := congrArg (fun f : SkewLaurent (qFrob (Kb := Kb) p w) => f.coeff (-(t : ℤ))) hprod
  rw [skewOf_eq_toSkew p w _ hσZ] at hc
  change _ = σ (Z (-(t : ℤ))) at hc
  rw [SkewLaurent.coeff_mul_eq_sum _ _ (Bf := 0) (Bg := 0)
      (fun k hk => rho_coeff_pos p w hq Z Zinv hZ0 hZi0 h1 h2 σ k hk)
      (fun k hk => by rw [skewOf_eq_toSkew p w _ hZ]; exact hZ0 k hk) _
      (a := -(t : ℤ)) (b := 0) (by omega) le_rfl] at hc
  rw [← hc, skewOf_eq_toSkew p w _ hZ]
  refine Finset.sum_nbij' (fun e => -(e : ℤ)) (fun k => (-k).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_range] at he; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
  · intro e _; simp
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro e he
    simp only [Finset.mem_range] at he
    show _ = (rho p w Z σ 0).coeff (-(e : ℤ)) * ((qFrob (Kb := Kb) p w) ^ (-(e : ℤ)))
      (Z (-(t : ℤ) - -(e : ℤ)))
    rw [show -(t : ℤ) - -(e : ℤ) = -((t - e : ℕ) : ℤ) by omega]

theorem frob_zpow_eq_qz (e : ℕ) (y : Kst (Kb := Kb) U) :
    ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _) ^ (-((w * e : ℕ) : ℤ))) y =
      qz p w U (-(e : ℤ)) y := by
  unfold qz qFrob
  rw [← zpow_natCast, ← zpow_mul]
  congr 2
  push_cast; ring

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem skewOf_coeff' {R : Type*} [CommRing R] {s : RingAut R} (f : ℤ → R)
    (hf : BddAbove (Function.support f)) : (skewOf (s := s) f).coeff = f := by
  unfold skewOf; rw [dif_pos hf]; rfl

/-- The partial sums of `embedL ρ` (`ρ` with no positive powers of `τ`) applied to `y`. -/
theorem truncApply_embedL (hw : 0 < w) (ρ : Lk (Kb := Kb) p w) (hρ : ∀ m, 0 < m → ρ.coeff m = 0)
    (N' : ℕ) (y : Kst (Kb := Kb) U) :
    truncApply (embedL p w (Kst (Kb := Kb) U) ρ) N' y =
      ∑ e ∈ Finset.range (N' / w + 1), dg U (ρ.coeff (-(e : ℤ))) * qz p w U (-(e : ℤ)) y := by
  classical
  set g : ℤ → Kst (Kb := Kb) U := fun n => if (w : ℤ) ∣ n then
    algebraMap Kb (Kst (Kb := Kb) U) (ρ.coeff (n / w)) else 0 with hg
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hgz : ∀ k, 0 < k → g k = 0 := by
    intro k hk
    simp only [hg]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hwz.ne', hρ m (by nlinarith), map_zero]
    · rfl
  have hE : (embedL p w (Kst (Kb := Kb) U) ρ).coeff = g :=
    skewOf_coeff' _ ⟨0, fun k hk => by by_contra h; exact hk (hgz k (lt_of_not_ge h))⟩
  unfold truncApply
  rw [hE]
  have himg : (Finset.range (N' / w + 1)).image (fun e : ℕ => -((w * e : ℕ) : ℤ)) ⊆
      Finset.Icc (-(N' : ℤ)) N' := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range] at he
    have : w * e ≤ N' := by
      have := Nat.mul_le_of_le_div w e N' (by omega)
      linarith [Nat.mul_comm w e]
    rw [Finset.mem_Icc]
    constructor
    · have : ((w * e : ℕ) : ℤ) ≤ N' := by exact_mod_cast this
      omega
    · have : (0 : ℤ) ≤ ((w * e : ℕ) : ℤ) := Int.natCast_nonneg _
      omega
  rw [← Finset.sum_subset himg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hg]
    rw [if_pos (by push_cast; exact Dvd.intro (-(e : ℤ)) (by ring)), frob_zpow_eq_qz]
    push_cast
    rw [show -((w : ℤ) * e) = (w : ℤ) * (-(e : ℤ)) by ring, Int.mul_ediv_cancel_left _ hwz.ne']
    rfl
  · intro i _ j _ hij
    have h' : ((w * i : ℕ) : ℤ) = ((w * j : ℕ) : ℤ) := by simpa using hij
    exact Nat.eq_of_mul_eq_mul_left hw (by exact_mod_cast h')
  · intro k hkI hk
    simp only [hg]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hwz.ne']
      rcases lt_or_ge 0 m with hm | hm
      · rw [hρ m hm, map_zero, zero_mul]
      · exfalso
        refine hk (Finset.mem_image.2 ⟨(-m).toNat, ?_, ?_⟩)
        · rw [Finset.mem_Icc] at hkI
          rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hw]
          have h1 : (w : ℤ) * (-m) ≤ N' := by linarith [hkI.1]
          have h2 : (((-m).toNat * w : ℕ) : ℤ) = (-m) * w := by
            push_cast; rw [Int.toNat_of_nonneg (by omega)]
          have : (((-m).toNat * w : ℕ) : ℤ) ≤ N' := by rw [h2]; linarith
          exact_mod_cast this
        · push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
    · rw [zero_mul]

/-! #### The convergence (iii): `qz`, `𝔥` and finite sums on `𝒦` -/

theorem qz_qz (k l : ℤ) (y : Kst (Kb := Kb) U) : qz p w U k (qz p w U l y) = qz p w U (k + l) y := by
  unfold qz; rw [zpow_add]; rfl

theorem qz_mul (k : ℤ) (a b : Kst (Kb := Kb) U) : qz p w U k (a * b) = qz p w U k a * qz p w U k b := by
  unfold qz; exact map_mul _ _ _

theorem qz_add (k : ℤ) (a b : Kst (Kb := Kb) U) : qz p w U k (a + b) = qz p w U k a + qz p w U k b := by
  unfold qz; exact map_add _ _ _

theorem qz_sum (k : ℤ) {ι : Type*} (s : Finset ι) (f : ι → Kst (Kb := Kb) U) :
    qz p w U k (∑ i ∈ s, f i) = ∑ i ∈ s, qz p w U k (f i) := by
  unfold qz; exact map_sum _ _ _

theorem dg_eq_algebraMap (c : Kb) : dg U c = algebraMap Kb (Kst (Kb := Kb) U) c := rfl

theorem qz_dg (k : ℤ) (c : Kb) : qz p w U k (dg U c) = dg U (((qFrob (Kb := Kb) p w) ^ k) c) := by
  have hnat : ∀ (n : ℕ) (d : Kb), qz p w U (n : ℤ) (dg U d) = dg U (((qFrob (Kb := Kb) p w) ^ (n : ℤ)) d) := by
    intro n d
    rw [qz_natCast, zpow_natCast, aut_pow_apply_of _ (p ^ w) (fun y => by
      unfold qFrob; rw [aut_pow_apply_of _ p (fun y => frobeniusEquiv_def _ p y)]) n d]
    rw [dg_eq_algebraMap, dg_eq_algebraMap, map_pow]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n c
  · set d := ((qFrob (Kb := Kb) p w) ^ (-(n : ℤ))) c
    have hc : c = ((qFrob (Kb := Kb) p w) ^ (n : ℤ)) d := by
      rw [← RingAut.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
    conv_lhs => rw [hc, ← hnat n d]
    rw [qz_qz, neg_add_cancel]
    unfold qz; rw [zpow_zero]; rfl

variable {U M} in
theorem hgt_sum_le (hM : ∀ n, 0 < M n) {ι : Type*} (s : Finset ι) (f : ι → Kst (Kb := Kb) U) :
    hgt (Fq := Fq) U M (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hgt (Fq := Fq) U M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hgt, frakH_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frakH_add_le (Fq := Fq) U M hM _ _).trans (add_le_add le_rfl ih)

variable {U M} in
theorem hgt_sub_le (hM : ∀ n, 0 < M n) (a b : Kst (Kb := Kb) U) :
    hgt (Fq := Fq) U M (a - b) ≤ hgt (Fq := Fq) U M a + hgt (Fq := Fq) U M b := by
  rw [sub_eq_add_neg]
  refine (frakH_add_le (Fq := Fq) U M hM _ _).trans (le_of_eq ?_)
  rw [hgt, hgt, frakH_neg]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem sum_range_ind {A : Type*} [AddCommMonoid A] (m L : ℕ) (h : m ≤ L) (f : ℕ → A) :
    ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range L, if i < m then f i else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem box2 {A : Type*} [AddCommMonoid A] (L n1 : ℕ) (n2 : ℕ → ℕ) (h1 : n1 ≤ L)
    (h2 : ∀ a, n2 a ≤ L) (f : ℕ → ℕ → A) :
    ∑ a ∈ Finset.range n1, ∑ e ∈ Finset.range (n2 a), f a e =
      ∑ a ∈ Finset.range L, ∑ e ∈ Finset.range L, if a < n1 ∧ e < n2 a then f a e else 0 := by
  rw [sum_range_ind n1 L h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a < n1
  · rw [if_pos ha, sum_range_ind (n2 a) L (h2 a)]
    simp [ha]
  · simp [ha]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem box3 {A : Type*} [AddCommMonoid A] (L n1 : ℕ) (n2 : ℕ → ℕ) (n3 : ℕ → ℕ → ℕ)
    (h1 : n1 ≤ L) (h2 : ∀ a, n2 a ≤ L) (h3 : ∀ a e, n3 a e ≤ L) (f : ℕ → ℕ → ℕ → A) :
    ∑ a ∈ Finset.range n1, ∑ e ∈ Finset.range (n2 a), ∑ i ∈ Finset.range (n3 a e), f a e i =
      ∑ a ∈ Finset.range L, ∑ e ∈ Finset.range L, ∑ i ∈ Finset.range L,
        if a < n1 ∧ e < n2 a ∧ i < n3 a e then f a e i else 0 := by
  rw [box2 L n1 n2 h1 h2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
  by_cases hae : a < n1 ∧ e < n2 a
  · rw [if_pos hae, sum_range_ind (n3 a e) L (h3 a e)]
    simp [hae]
  · rw [if_neg hae]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (fun h => hae ⟨h.1, h.2.1⟩)]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem geom45_le (L : ℕ) : ∑ k ∈ Finset.range L, ((4 : ℝ) / 5) ^ k ≤ 5 := by
  rw [geom_sum_eq (by norm_num) L, div_le_iff_of_neg (by norm_num)]
  have : 0 ≤ ((4 : ℝ) / 5) ^ L := by positivity
  linarith

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem triple_geom (X : ℝ) (hX : 0 ≤ X) (L : ℕ) :
    ∑ a ∈ Finset.range L, ∑ e ∈ Finset.range L, ∑ i ∈ Finset.range L,
      X * ((4 : ℝ) / 5) ^ a * ((4 : ℝ) / 5) ^ e * ((4 : ℝ) / 5) ^ i ≤ 125 * X := by
  have h5 := geom45_le L
  have hu : ∀ k : ℕ, 0 ≤ ((4 : ℝ) / 5) ^ k := fun k => by positivity
  calc _ = ∑ a ∈ Finset.range L, ∑ e ∈ Finset.range L, (X * ((4 : ℝ) / 5) ^ a * ((4 : ℝ) / 5) ^ e) *
        ∑ i ∈ Finset.range L, ((4 : ℝ) / 5) ^ i := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ Finset.range L, ∑ e ∈ Finset.range L, (X * ((4 : ℝ) / 5) ^ a * ((4 : ℝ) / 5) ^ e) * 5 := by
        gcongr with a _ e _
    _ = ∑ a ∈ Finset.range L, (X * ((4 : ℝ) / 5) ^ a * 5) * ∑ e ∈ Finset.range L, ((4 : ℝ) / 5) ^ e := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
    _ ≤ ∑ a ∈ Finset.range L, (X * ((4 : ℝ) / 5) ^ a * 5) * 5 := by
        gcongr with a _
    _ = (X * 25) * ∑ a ∈ Finset.range L, ((4 : ℝ) / 5) ^ a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ (X * 25) * 5 := by gcongr
    _ = 125 * X := by ring

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem double_geom (X : ℝ) (hX : 0 ≤ X) (L : ℕ) :
    ∑ a ∈ Finset.range L, ∑ t ∈ Finset.range L,
      X * ((4 : ℝ) / 5) ^ a * ((4 : ℝ) / 5) ^ t ≤ 25 * X := by
  have h5 := geom45_le L
  have hu : ∀ k : ℕ, 0 ≤ ((4 : ℝ) / 5) ^ k := fun k => by positivity
  calc _ = ∑ a ∈ Finset.range L, (X * ((4 : ℝ) / 5) ^ a) * ∑ t ∈ Finset.range L, ((4 : ℝ) / 5) ^ t := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ Finset.range L, (X * ((4 : ℝ) / 5) ^ a) * 5 := by
        gcongr with a _
    _ = (X * 5) * ∑ a ∈ Finset.range L, ((4 : ℝ) / 5) ^ a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ (X * 5) * 5 := by gcongr
    _ = 25 * X := by ring

set_option maxHeartbeats 1000000 in
/-- **(iii), the convergence.** `σ(Z) W_j` has the triangular partial sums `σ(u_{j,N})`, and
`Z W_j = [x_j]` by (i), so `[σ u_{j,N}] → σ(Z) Z^{-1} [x_j]`. Only the heights of the data and
the bound (i) enter. -/
theorem truncML_conv (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (K : IntermediateField (RatFunc Fq) Kb)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Zinv : Fin G.cd.ℓ → ℤ → Kb) (hZinv : ∀ lam, (∀ m, 0 < m → Zinv lam m = 0) ∧
      twMul Fq (Zc lam) (Zinv lam) = twTauPow 0 ∧ twMul Fq (Zinv lam) (Zc lam) = twTauPow 0)
    (x Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hY : ∀ j, hgt (Fq := Fq) U M (Y j) < ⊤) (hc : ∀ j a, hgt (Fq := Fq) U M (c j a) = 0)
    (hs : ∀ j N, hgt (Fq := Fq) U M (x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
        (fun j => Zc (G.cd.cls j)) c Y j N) ≤
      hgt (Fq := Fq) U M (Y j) * ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ /
        ((Fintype.card Fq : ℝ≥0∞) - 1))
    (σ : Kb ≃ₐ[K] Kb) (hσ : IsWeilDeg Fq σ 0) (j : Fin G.n) :
    TendstoInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun N => uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j N)
      (fun _ : Fin 1 => embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0))
      (fun _ => x j) := by
  classical
  set q := Fintype.card Fq with hqdef
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, pow_zero] at hq; omega
    · exact h
  have hM := hU.2.1
  obtain ⟨hZi0, hZZ1, hZZ2⟩ := hZinv (G.cd.cls j)
  have hz0 := (hZc (G.cd.cls j)).1
  set z : ℤ → Kb := Zc (G.cd.cls j) with hz
  set ρ := rho p w z σ 0 with hρdef
  have hρ : ∀ m, 0 < m → ρ.coeff m = 0 := rho_coeff_pos p w hq z (Zinv _) hz0 hZi0 hZZ1 hZZ2 σ
  set H := hgt (Fq := Fq) U M (Y j) with hH
  set Hr := H.toReal with hHr
  have hHeq : H = ENNReal.ofReal Hr := (ENNReal.ofReal_toReal (hY j).ne).symm
  have hHr0 : 0 ≤ Hr := ENNReal.toReal_nonneg
  set r : ℝ := (q : ℝ)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr12 : r ≤ 1 / 2 := by rw [hr, one_div]; exact inv_anti₀ (by norm_num) hqR
  set u : ℝ := 4 / 5 with hu
  have hu0 : 0 ≤ u := by norm_num [hu]
  have hu1 : u ≤ 1 := by norm_num [hu]
  have hru : r ≤ u ^ 3 := by rw [hu]; linarith
  -- powers and heights
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hpq : ∀ n : ℕ, (p : ℝ≥0∞) ^ ((w : ℤ) * -(n : ℤ)) = ENNReal.ofReal (r ^ n) := by
    intro n
    rw [show (w : ℤ) * -(n : ℤ) = -((w * n : ℕ) : ℤ) by push_cast; ring, ENNReal.zpow_neg,
      zpow_natCast, pow_mul, show (p : ℝ≥0∞) ^ w = (q : ℝ≥0∞) by rw [← Nat.cast_pow]; exact congrArg _ hq.symm,
      ENNReal.ofReal_pow hr0, hr, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.inv_pow]
  set τ : ℕ → ℕ → Kst (Kb := Kb) U := fun a i =>
    qz p w U (-(i : ℤ)) (c j a) * qz p w U (-((a + i : ℕ) : ℤ)) (Y j) with hτdef
  have hτ : ∀ a i, hgt (Fq := Fq) U M (τ a i) ≤ ENNReal.ofReal (Hr * r ^ (a + i)) := by
    intro a i
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans (le_of_eq ?_)
    have h1 := hgt_qz (Fq := Fq) p w U M hM (-(i : ℤ)) (c j a)
    have h2 := hgt_qz (Fq := Fq) p w U M hM (-((a + i : ℕ) : ℤ)) (Y j)
    rw [hc j a, mul_zero] at h1
    unfold hgt at h1 h2
    rw [h1, h2, zero_add, hpq]
    change ENNReal.ofReal (r ^ (a + i)) * H = _
    rw [hHeq, ← ENNReal.ofReal_mul (pow_nonneg hr0 _), mul_comm]
  have hdgτ : ∀ (d : Kb) a i, hgt (Fq := Fq) U M (dg U d * τ a i) ≤
      ENNReal.ofReal (Hr * r ^ (a + i)) := by
    intro d a i
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    rw [frakH_diag (Fq := Fq) U M hU.1 hU.2.2, zero_add]
    exact hτ a i
  have hshift : ∀ e a i : ℕ, qz p w U (-(e : ℤ)) (τ a i) = τ a (i + e) := by
    intro e a i
    simp only [hτdef]
    rw [qz_mul, qz_qz, qz_qz]
    congr 2 <;> push_cast <;> ring
  have hqinv : ∀ n : ℕ, ((q : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal (r ^ n) := by
    intro n
    rw [ENNReal.ofReal_pow hr0, hr, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.inv_pow]
  have hq1' : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) - 1 :=
    ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top (by exact_mod_cast (show 1 + 1 ≤ q by omega))
  -- the ε-argument
  intro ε hε
  obtain ⟨δ, hδ0, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ : 0 < δ := ENNReal.ofReal_pos.1 hδpos
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, u ^ T₀ < δ / (152 * (Hr + 1)) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num [hu])
  refine ⟨w * T₀ + T₀, fun N hN N' hN' => ?_⟩
  set E' := N' / w with hE'
  set T := min E' N with hT
  have hTN : T ≤ N := min_le_right _ _
  have hTE : T ≤ E' := min_le_left _ _
  have hT0 : T₀ ≤ T := le_min (by rw [hE', Nat.le_div_iff_mul_le hw]; nlinarith) (by omega)
  set Fe : ℕ → ℕ → ℕ → Kst (Kb := Kb) U := fun a e i =>
    dg U (ρ.coeff (-(e : ℤ)) * ((qFrob (Kb := Kb) p w) ^ (-(e : ℤ))) (z (-(i : ℤ)))) * τ a (i + e)
    with hFe
  set Gt : ℕ → ℕ → Kst (Kb := Kb) U := fun a t => dg U (σ (z (-(t : ℤ)))) * τ a t with hGt
  set sN := x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N
    with hsN
  have hσu : ∀ n, uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j n =
      ∑ a ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1 - a), Gt a t := by
    intro n; unfold uTrunc; simp only [hGt, hτdef, mul_assoc]; rfl
  have hurefl : uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N =
      ∑ a ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1 - a), dg U (z (-(i : ℤ))) * τ a i := by
    unfold uTrunc; simp only [hτdef, mul_assoc, AlgEquiv.coe_refl, id_eq]; rfl
  set S := ∑ e ∈ Finset.range (E' + 1), dg U (ρ.coeff (-(e : ℤ))) * qz p w U (-(e : ℤ)) sN with hS
  set A := ∑ a ∈ Finset.range (N + 1), ∑ e ∈ Finset.range (E' + 1),
    ∑ i ∈ Finset.range (N + 1 - a), Fe a e i with hA
  have hV : truncApplyRow (fun _ : Fin 1 => embedL p w (Kst (Kb := Kb) U) ρ) N' (fun _ => x j) =
      S + A := by
    unfold truncApplyRow
    rw [Fin.sum_univ_one, truncApply_embedL p w U hw ρ hρ N' (x j)]
    have hx : x j = sN + ∑ a ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1 - a),
        dg U (z (-(i : ℤ))) * τ a i := by rw [hsN, hurefl]; ring
    rw [hx]
    simp only [qz_add, qz_sum, qz_mul, qz_dg, hshift, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun i _ => ?_
    simp only [hFe, dg_eq_algebraMap, map_mul]
    ring
  have hσuT : uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j T =
      ∑ a ∈ Finset.range (T + 1), ∑ e ∈ Finset.range (T + 1 - a),
        ∑ i ∈ Finset.range (T + 1 - a - e), Fe a e i := by
    rw [hσu T]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_range_diag_flip (T + 1 - a) (fun e i => Fe a e i)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hGt, hFe]
    rw [← rho_mul_Z_coeff p w hq z (Zinv _) hz0 hZi0 hZZ1 hZZ2 σ t, dg_eq_algebraMap, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have : t - e + e = t := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 he))
    rw [this, dg_eq_algebraMap]
  set L := N + E' + 2 with hL
  have hAB : A - uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j T =
      ∑ a ∈ Finset.range L, ∑ e ∈ Finset.range L, ∑ i ∈ Finset.range L,
        if (a < N + 1 ∧ e < E' + 1 ∧ i < N + 1 - a) ∧
          ¬(a < T + 1 ∧ e < T + 1 - a ∧ i < T + 1 - a - e) then Fe a e i else 0 := by
    rw [hσuT, hA, box3 L (N + 1) (fun _ => E' + 1) (fun a _ => N + 1 - a) (by omega)
      (fun _ => by omega) (fun _ _ => by omega),
      box3 L (T + 1) (fun a => T + 1 - a) (fun a e => T + 1 - a - e) (by omega)
      (fun _ => by omega) (fun _ _ => by omega)]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun i _ => ?_
    by_cases h2 : a < T + 1 ∧ e < T + 1 - a ∧ i < T + 1 - a - e
    · have h1 : a < N + 1 ∧ e < E' + 1 ∧ i < N + 1 - a := by omega
      rw [if_pos h1, if_pos h2, sub_self, if_neg (fun h => h.2 h2)]
    · by_cases h1 : a < N + 1 ∧ e < E' + 1 ∧ i < N + 1 - a
      · rw [if_pos h1, if_neg h2, sub_zero, if_pos ⟨h1, h2⟩]
      · rw [if_neg h1, if_neg h2, sub_zero, if_neg (fun h => h1 h.1)]
  have hGG : uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j N -
      uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j T =
      ∑ a ∈ Finset.range L, ∑ t ∈ Finset.range L,
        if (a < N + 1 ∧ t < N + 1 - a) ∧ ¬(a < T + 1 ∧ t < T + 1 - a) then Gt a t else 0 := by
    rw [hσu N, hσu T, box2 L (N + 1) (fun a => N + 1 - a) (by omega) (fun _ => by omega),
      box2 L (T + 1) (fun a => T + 1 - a) (by omega) (fun _ => by omega)]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h2 : a < T + 1 ∧ t < T + 1 - a
    · have h1 : a < N + 1 ∧ t < N + 1 - a := by omega
      rw [if_pos h1, if_pos h2, sub_self, if_neg (fun h => h.2 h2)]
    · by_cases h1 : a < N + 1 ∧ t < N + 1 - a
      · rw [if_pos h1, if_neg h2, sub_zero, if_pos ⟨h1, h2⟩]
      · rw [if_neg h1, if_neg h2, sub_zero, if_neg (fun h => h1 h.1)]
  -- the decomposition
  rw [hV]
  have hdec : uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j N - (S + A) =
      (uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j N -
        uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j T) - S -
      (A - uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j T) := by ring
  rw [hdec, hGG, hAB]
  have hpow_le : ∀ n : ℕ, T < n → r ^ n ≤ u ^ T * u ^ n := by
    intro n hn
    calc r ^ n ≤ (u ^ 3) ^ n := pow_le_pow_left₀ hr0 hru n
      _ = u ^ (3 * n) := by rw [← pow_mul]
      _ ≤ u ^ (T + n) := pow_le_pow_of_le_one hu0 hu1 (by omega)
      _ = u ^ T * u ^ n := pow_add _ _ _
  -- bound of the `G` part
  have hb1 : hgt (Fq := Fq) U M (∑ a ∈ Finset.range L, ∑ t ∈ Finset.range L,
      if (a < N + 1 ∧ t < N + 1 - a) ∧ ¬(a < T + 1 ∧ t < T + 1 - a) then Gt a t else 0) ≤
      ENNReal.ofReal (25 * (Hr * u ^ T)) := by
    refine (hgt_sum_le hM _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => hgt_sum_le hM _ _).trans ?_
    have hpt : ∀ a t, hgt (Fq := Fq) U M (if (a < N + 1 ∧ t < N + 1 - a) ∧
        ¬(a < T + 1 ∧ t < T + 1 - a) then Gt a t else 0) ≤
        ENNReal.ofReal (Hr * u ^ T * u ^ a * u ^ t) := by
      intro a t
      split_ifs with h
      · refine (hdgτ _ a t).trans (ENNReal.ofReal_le_ofReal ?_)
        have := mul_le_mul_of_nonneg_left (hpow_le (a + t) (by omega)) hHr0
        rw [pow_add u a t] at this
        exact this.trans (le_of_eq (by ring))
      · rw [hgt, frakH_zero]; exact zero_le
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun t _ => hpt a t).trans ?_
    have hnn : ∀ a t : ℕ, 0 ≤ Hr * u ^ T * u ^ a * u ^ t := fun a t =>
      mul_nonneg (mul_nonneg (mul_nonneg hHr0 (pow_nonneg hu0 _)) (pow_nonneg hu0 _)) (pow_nonneg hu0 _)
    rw [show (∑ a ∈ Finset.range L, ∑ t ∈ Finset.range L, ENNReal.ofReal (Hr * u ^ T * u ^ a * u ^ t)) =
        ENNReal.ofReal (∑ a ∈ Finset.range L, ∑ t ∈ Finset.range L, Hr * u ^ T * u ^ a * u ^ t) from by
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun t _ => hnn a t)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => hnn a t)]]
    exact ENNReal.ofReal_le_ofReal (double_geom _ (mul_nonneg hHr0 (pow_nonneg hu0 _)) L)
  -- bound of the `F` part
  have hb2 : hgt (Fq := Fq) U M (∑ a ∈ Finset.range L, ∑ e ∈ Finset.range L, ∑ i ∈ Finset.range L,
      if (a < N + 1 ∧ e < E' + 1 ∧ i < N + 1 - a) ∧
        ¬(a < T + 1 ∧ e < T + 1 - a ∧ i < T + 1 - a - e) then Fe a e i else 0) ≤
      ENNReal.ofReal (125 * (Hr * u ^ T)) := by
    refine (hgt_sum_le hM _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => hgt_sum_le hM _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ => hgt_sum_le hM _ _).trans ?_
    have hpt : ∀ a e i, hgt (Fq := Fq) U M (if (a < N + 1 ∧ e < E' + 1 ∧ i < N + 1 - a) ∧
        ¬(a < T + 1 ∧ e < T + 1 - a ∧ i < T + 1 - a - e) then Fe a e i else 0) ≤
        ENNReal.ofReal (Hr * u ^ T * u ^ a * u ^ e * u ^ i) := by
      intro a e i
      split_ifs with h
      · refine (hdgτ _ a (i + e)).trans (ENNReal.ofReal_le_ofReal ?_)
        have := mul_le_mul_of_nonneg_left (hpow_le (a + (i + e)) (by omega)) hHr0
        rw [show u ^ (a + (i + e)) = u ^ a * u ^ e * u ^ i by ring] at this
        exact this.trans (le_of_eq (by ring))
      · rw [hgt, frakH_zero]; exact zero_le
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ =>
      Finset.sum_le_sum fun i _ => hpt a e i).trans ?_
    have hnn : ∀ a e i : ℕ, 0 ≤ Hr * u ^ T * u ^ a * u ^ e * u ^ i := fun a e i =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hHr0 (pow_nonneg hu0 _)) (pow_nonneg hu0 _))
        (pow_nonneg hu0 _)) (pow_nonneg hu0 _)
    rw [show (∑ a ∈ Finset.range L, ∑ e ∈ Finset.range L, ∑ i ∈ Finset.range L,
        ENNReal.ofReal (Hr * u ^ T * u ^ a * u ^ e * u ^ i)) =
        ENNReal.ofReal (∑ a ∈ Finset.range L, ∑ e ∈ Finset.range L, ∑ i ∈ Finset.range L,
          Hr * u ^ T * u ^ a * u ^ e * u ^ i) from by
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun e _ =>
        Finset.sum_nonneg fun i _ => hnn a e i)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg fun i _ => hnn a e i)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn a e i)]]
    exact ENNReal.ofReal_le_ofReal (triple_geom _ (mul_nonneg hHr0 (pow_nonneg hu0 _)) L)
  -- bound of the `s_N` part
  have hsN_le : hgt (Fq := Fq) U M sN ≤ ENNReal.ofReal (Hr * r ^ N) := by
    refine (hs j N).trans ?_
    change H * _ / _ ≤ _
    rw [hHeq, hqinv, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_mul hHr0]
    calc ((q : ℝ≥0∞) - 1)⁻¹ * ENNReal.ofReal (Hr * r ^ N) ≤ 1 * ENNReal.ofReal (Hr * r ^ N) := by
          gcongr; exact ENNReal.inv_le_one.2 hq1'
      _ = _ := one_mul _
  have hb3 : hgt (Fq := Fq) U M S ≤ ENNReal.ofReal (2 * (Hr * u ^ T)) := by
    refine (hgt_sum_le hM _ _).trans ?_
    have hpt : ∀ e : ℕ, hgt (Fq := Fq) U M (dg U (ρ.coeff (-(e : ℤ))) * qz p w U (-(e : ℤ)) sN) ≤
        ENNReal.ofReal (Hr * r ^ N * r ^ e) := by
      intro e
      refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
      rw [frakH_diag (Fq := Fq) U M hU.1 hU.2.2, zero_add]
      have := hgt_qz (Fq := Fq) p w U M hM (-(e : ℤ)) sN
      unfold hgt at this hsN_le
      rw [this, hpq, mul_comm (Hr * r ^ N), ENNReal.ofReal_mul (pow_nonneg hr0 _)]
      gcongr
    refine (Finset.sum_le_sum fun e _ => hpt e).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => mul_nonneg (mul_nonneg hHr0 (pow_nonneg hr0 _))
      (pow_nonneg hr0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ e ∈ Finset.range (E' + 1), r ^ e ≤ 2 :=
      (Finset.sum_le_sum fun e _ => pow_le_pow_left₀ hr0 hr12 e).trans (sum_geometric_two_le _)
    have h3 : r ^ N ≤ u ^ T := by
      calc r ^ N ≤ u ^ N := pow_le_pow_left₀ hr0 (hru.trans (pow_le_of_le_one hu0 hu1 (by norm_num))) N
        _ ≤ u ^ T := pow_le_pow_of_le_one hu0 hu1 hTN
    have h4 : 0 ≤ Hr * r ^ N := mul_nonneg hHr0 (pow_nonneg hr0 _)
    have h7 := mul_le_mul_of_nonneg_left h2 h4
    have h8 := mul_le_mul_of_nonneg_left h3 hHr0
    linarith
  -- conclusion
  refine lt_of_le_of_lt ((hgt_sub_le hM _ _).trans (add_le_add ((hgt_sub_le hM _ _).trans
    (add_le_add hb1 hb3)) hb2)) (lt_of_le_of_lt ?_ hδε)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : u ^ T ≤ u ^ T₀ := pow_le_pow_of_le_one hu0 hu1 hT0
  have h6 : u ^ T₀ * (152 * (Hr + 1)) < δ := by
    rwa [lt_div_iff₀ (by positivity)] at hT₀
  have h7 : Hr * u ^ T ≤ (Hr + 1) * u ^ T₀ :=
    mul_le_mul (by linarith) h5 (pow_nonneg hu0 _) (by linarith)
  linarith

omit [IsAlgClosed Kb] in
theorem stdH_sum_le' {ι : Type*} (S : Finset ι) (f : ι → Kb) :
    ZilberPink.Infra.FFHeight.stdHeight Fq Kb (∑ i ∈ S, f i) ≤
      ∑ i ∈ S, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [stdH_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (stdH_add_le _ _).trans (by linarith)

/-- `𝔥`-comparison with a cost `f_n = o(M_n)`. -/
theorem seqHt_le_of_cost (hM : ∀ n, 0 < M n) (a b : ℕ → Kb) (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ)
    (hf : Tendsto (fun n => f n / M n) (U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ n in (U : Filter ℕ), ZilberPink.Infra.FFHeight.stdHeight Fq Kb (a n) ≤
      c * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (b n) + f n) :
    seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U a ≤
      ENNReal.ofReal c * seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U b := by
  unfold seqHt
  have h0 : limsup (fun n => ENNReal.ofReal (f n / M n)) (U : Filter ℕ) = 0 := by
    have := ENNReal.tendsto_ofReal hf
    rw [ENNReal.ofReal_zero] at this
    exact this.limsup_eq
  calc limsup (fun n => ENNReal.ofReal (ZilberPink.Infra.FFHeight.stdHeight Fq Kb (a n) / M n))
        (U : Filter ℕ)
      ≤ limsup ((fun n => ENNReal.ofReal c *
          ENNReal.ofReal (ZilberPink.Infra.FFHeight.stdHeight Fq Kb (b n) / M n)) +
          fun n => ENNReal.ofReal (f n / M n)) (U : Filter ℕ) := by
        refine limsup_le_limsup (h.mono fun n hn => ?_)
        simp only [Pi.add_apply]
        rw [← ENNReal.ofReal_mul hc]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le)
        rw [mul_div_assoc', ← add_div]
        exact div_le_div_of_nonneg_right hn (hM n).le
    _ = _ := by
        rw [limsup_add_ultra, h0, add_zero, ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]

/-- The components of `u_{j,N}` for `Y = Yof`, `c = cof`: for `r_j k_n ≥ N` they are the top
`N + 1` terms of `Φ_j^{k_n}(y_{j,n})` (`phiPow_coeff`). -/
theorem uTrunc_Yof_cof (hq : Fintype.card Fq = p ^ w) (K : IntermediateField (RatFunc Fq) Kb)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Zinv : Fin G.cd.ℓ → ℤ → Kb) (hZinv0 : ∀ lam m, 0 < m → Zinv lam m = 0)
    (hZZ : ∀ lam, twMul Fq (Zc lam) (Zinv lam) = twTauPow 0)
    (k : ℕ → ℕ) (hk : Tendsto k (U : Filter ℕ) atTop) (y : Fin G.n → ℕ → Kb) (j : Fin G.n)
    (N : ℕ) :
    uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) (cof p w U G Zinv k)
        (Yof p w U G k y) j N =
      Ultraproduct.mk U _ (fun n => ∑ ℓ ∈ Finset.range (N + 1),
        phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n) ((G.cd.ψ (G.cd.cls j)).r * k n - ℓ) *
          y j n ^ (Fintype.card Fq ^ ((G.cd.ψ (G.cd.cls j)).r * k n - ℓ))) := by
  classical
  set ψ := G.cd.ψ (G.cd.cls j) with hψ
  set r := ψ.r with hr
  have hr1 : 1 ≤ r := ψ.r_pos
  have hev : ∀ᶠ n in (U : Filter ℕ), N ≤ r * k n := by
    filter_upwards [hk.eventually_ge_atTop N] with n hn
    exact le_trans hn (Nat.le_mul_of_pos_left _ hr1)
  set base : ℕ → Kb := fun a => Zinv (G.cd.cls j) (-(a : ℤ)) ^ ((p ^ w) ^ a) with hbase
  have hterm : ∀ a i, a + i ≤ N →
      dg U ((AlgEquiv.refl : Kb ≃ₐ[K] Kb) (Zc (G.cd.cls j) (-(i : ℤ)))) *
          qz p w U (-(i : ℤ)) (cof p w U G Zinv k j a) *
          qz p w U (-((a + i : ℕ) : ℤ)) (Yof p w U G k y j) =
        Ultraproduct.mk U _ (fun n => Zc (G.cd.cls j) (-(i : ℤ)) *
          base a ^ ((p ^ w) ^ (r * k n - a - i)) * y j n ^ ((p ^ w) ^ (r * k n - (a + i)))) := by
    intro a i hai
    unfold cof Yof
    rw [qz_neg_mk_pow p w U _ (fun n => r * k n - a) i (by
        filter_upwards [hev] with n hn; omega),
      qz_neg_mk_pow p w U (y j) (fun n => r * k n) (a + i) (by
        filter_upwards [hev] with n hn; omega)]
    simp only [AlgEquiv.coe_refl, id_eq, dg, diag]
    rw [← map_mul, ← map_mul]
    rfl
  unfold uTrunc
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun i hi => hterm a i (by
    simp only [Finset.mem_range] at ha hi; omega)]
  simp_rw [← map_sum]
  rw [Ultraproduct.mk_eq_mk_iff]
  filter_upwards [hev] with n hn
  simp only [Finset.sum_apply]
  rw [← Finset.sum_range_diag_flip (N + 1) (fun a i => Zc (G.cd.cls j) (-(i : ℤ)) *
    base a ^ ((p ^ w) ^ (r * k n - a - i)) * y j n ^ ((p ^ w) ^ (r * k n - (a + i))))]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓN : ℓ ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
  rw [phiPow_coeff p w hq ψ K (Zc (G.cd.cls j)) (hZc _) (Zinv (G.cd.cls j)) (hZinv0 _) (hZZ _)
    (k n) ℓ (le_trans hℓN hn), Finset.sum_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiℓ : i ≤ ℓ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e1 : ℓ + 1 - 1 - i = ℓ - i := by omega
  have e2 : ℓ - (ℓ - i) = i := by omega
  rw [e1, e2, hbase]
  simp only
  rw [← hq, show r * k n - (ℓ - i) - i = r * k n - ℓ by omega,
    show r * k n - (ℓ - i + i) = r * k n - ℓ by omega]

/-- **(i) and the data**: division of `x_{j,n}` by `Φ_j^{k_n}` with height control. -/
theorem truncML_div (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Zinv : Fin G.cd.ℓ → ℤ → Kb) (hZinv : ∀ lam, (∀ m, 0 < m → Zinv lam m = 0) ∧
      twMul Fq (Zc lam) (Zinv lam) = twTauPow 0 ∧ twMul Fq (Zinv lam) (Zc lam) = twTauPow 0 ∧
      ∀ a : ℕ, IsSeparable K (Zinv lam (-(a : ℤ)) ^ (Fintype.card Fq ^ a)))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤) :
    ∃ (k : ℕ → ℕ) (y : Fin G.n → ℕ → Kb), Tendsto k (U : Filter ℕ) atTop ∧
      (∀ j, ∀ᶠ n in (U : Filter ℕ), y j n ∈ Λ j) ∧
      let Y := Yof p w U G k y
      let c := cof p w U G Zinv k
      let z : Fin G.n → ℤ → Kb := fun j => Zc (G.cd.cls j)
      let u : Fin G.n → ℕ → Kst (Kb := Kb) U :=
        fun j N => uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) z c Y j N
      (∀ j, hgt (Fq := Fq) U M (Y j) < ⊤) ∧
      (∀ j a, hgt (Fq := Fq) U M (c j a) = 0) ∧
      (∀ j N, u j N ∈ upowOf U (K : Set Kb) ∧ x j - u j N ∈ upowOf U (K : Set Kb)) ∧
      (∃ S : Finset (ValuationSubring K),
        (∀ O : ValuationSubring K, O ≠ ⊤ →
          (⟨algebraMap (RatFunc Fq) Kb RatFunc.X, K.algebraMap_mem RatFunc.X⟩ : K) ∉ O → O ∈ S) ∧
        ∀ j N, x j - u j N ∈ upowOf U {y : Kb | ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩}) ∧
      (∀ j N, hgt (Fq := Fq) U M (x j - u j N) ≤
        hgt (Fq := Fq) U M (Y j) * ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ /
          ((Fintype.card Fq : ℝ≥0∞) - 1)) := by
  classical
  set q := Fintype.card Fq with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq1
  have hM := hU.2.1
  have hpw : p ^ w = q := hq.symm
  -- representatives of `Λ_j / Φ_j^k Λ_j`
  choose R hRΛ hR using fun j k => exists_reps (G.cd.ψ (G.cd.cls j)) K (Λ j) (hΛ j) k
  -- `q^{r k} h(z) ≤ h(Φ^k z) + E`
  have hE : ∀ (j : Fin G.n) (k : ℕ), ∃ E : ℝ, 0 ≤ E ∧ ∀ z : Kb,
      (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb z ≤
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb
          (psiAct (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k) z) + E := by
    intro j k
    have hX : (Polynomial.X ^ k : Polynomial Fq) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hdeg := ZilberPink.Infra.FFHeight.phiAG_degree (G.cd.ψ (G.cd.cls j)) hX
    rw [Polynomial.natDegree_X_pow] at hdeg
    obtain ⟨C, hC⟩ := exists_abs_stdHeight_evalAdd_sub_le (Fq := Fq) hdeg.1 hdeg.2
    refine ⟨|C|, abs_nonneg _, fun z => ?_⟩
    have h1 := (abs_le.1 (hC z)).1
    have h2 := le_abs_self C
    unfold psiAct
    linarith
  choose E hE0 hE using hE
  -- the cost function
  let Bj : Fin G.n → ℕ → ℝ := fun j k =>
    (∑ b ∈ R j k, ZilberPink.Infra.FFHeight.stdHeight Fq Kb b) + E j k +
      ∑ m ∈ Finset.range ((G.cd.ψ (G.cd.cls j)).r * k + 1),
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k) m) +
      ∑ a ∈ Finset.range (k + 1), (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k) *
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a))
  have hBj0 : ∀ j k, 0 ≤ Bj j k := fun j k => by
    have h1 := Finset.sum_nonneg fun b (_ : b ∈ R j k) =>
      stdH_nonneg (Fq := Fq) (Kb := Kb) b
    have h2 := Finset.sum_nonneg fun m (_ : m ∈ Finset.range ((G.cd.ψ (G.cd.cls j)).r * k + 1)) =>
      stdH_nonneg (Fq := Fq) (Kb := Kb) (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k) m)
    have h3 := Finset.sum_nonneg fun a (_ : a ∈ Finset.range (k + 1)) =>
      mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ q) ((G.cd.ψ (G.cd.cls j)).r * k))
        (stdH_nonneg (Fq := Fq) (Kb := Kb) (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)))
    have := hE0 j k
    simp only [Bj]
    linarith
  let B : ℕ → ℝ := fun k => ∑ j, Bj j k
  have hBjB : ∀ j k, Bj j k ≤ B k := fun j k =>
    Finset.single_le_sum (fun j _ => hBj0 j k) (Finset.mem_univ j)
  obtain ⟨k, hk, hk1, hkB⟩ := exists_seq_k U M hU B
  have hcost : Tendsto (fun n => B (k n) / M n) (U : Filter ℕ) (𝓝 0) := by
    have hinv : Tendsto (fun n => ((k n : ℝ))⁻¹) (U : Filter ℕ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
    refine squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (Finset.sum_nonneg fun j _ => hBj0 j (k n)) (hM n).le) ?_ hinv
    filter_upwards [hkB] with n hn
    have hk0 : (0 : ℝ) < k n := by exact_mod_cast hk1 n
    rw [div_le_iff₀ (hM n)]
    rw [inv_mul_eq_div, le_div_iff₀ hk0]
    linarith
  -- representative sequences
  choose xs hxs hxsΛ using hx
  have hdiv : ∀ j n, ∃ yb : Kb × Kb, xs j n ∈ Λ j → (yb.1 ∈ Λ j ∧ yb.2 ∈ R j (k n) ∧
      xs j n = psiAct (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n) yb.1 + yb.2) := by
    intro j n
    by_cases h : xs j n ∈ Λ j
    · obtain ⟨y, hy, b, hb, e⟩ := hR j (k n) _ h
      exact ⟨(y, b), fun _ => ⟨hy, hb, e⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose yb hyb using hdiv
  set y : Fin G.n → ℕ → Kb := fun j n => (yb j n).1 with hydef
  set bb : Fin G.n → ℕ → Kb := fun j n => (yb j n).2 with hbbdef
  have hgood : ∀ j, ∀ᶠ n in (U : Filter ℕ), xs j n ∈ Λ j ∧ y j n ∈ Λ j ∧ bb j n ∈ R j (k n) ∧
      xs j n = psiAct (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n) (y j n) + bb j n := fun j =>
    (hxsΛ j).mono fun n hn => ⟨hn, hyb j n hn⟩
  refine ⟨k, y, hk, fun j => (hgood j).mono fun n hn => hn.2.1, ?_⟩
  intro Y c z u
  -- heights of the data
  have hYeq : ∀ j, Y j = Ultraproduct.mk U _ (fun n => y j n ^
      (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n))) := fun j => by
    show Yof p w U G k y j = _
    unfold Yof; rw [hpw]
  have hhY : ∀ j n, ZilberPink.Infra.FFHeight.stdHeight Fq Kb
      (y j n ^ (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n))) =
      (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (y j n) :=
    fun j n => by rw [stdH_pow]; push_cast; rfl
  have hYx : ∀ j, hgt (Fq := Fq) U M (Y j) ≤ hgt (Fq := Fq) U M (x j) := by
    intro j
    rw [hYeq, hxs j, hgt, hgt, frakH_mk, frakH_mk]
    have := seqHt_le_of_cost (Fq := Fq) U M hM (fun n => y j n ^ (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n)))
      (xs j) 1 zero_le_one _ hcost ?_
    · rwa [ENNReal.ofReal_one, one_mul] at this
    filter_upwards [hgood j] with n hn
    rw [hhY]
    have h1 := hE j (k n) (y j n)
    have h2 : psiAct (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n) (y j n) = xs j n + -bb j n := by
      rw [hn.2.2.2]; ring
    rw [h2] at h1
    have h3 := stdH_add_le (Fq := Fq) (Kb := Kb) (xs j n) (-bb j n)
    rw [stdH_neg] at h3
    have h4 : ZilberPink.Infra.FFHeight.stdHeight Fq Kb (bb j n) ≤
        ∑ b ∈ R j (k n), ZilberPink.Infra.FFHeight.stdHeight Fq Kb b :=
      Finset.single_le_sum (fun b _ => stdH_nonneg (Fq := Fq) (Kb := Kb) b) hn.2.2.1
    have h5 := hBjB j (k n)
    have h6 : (∑ b ∈ R j (k n), ZilberPink.Infra.FFHeight.stdHeight Fq Kb b) + E j (k n) ≤
        Bj j (k n) := by
      have h2 := Finset.sum_nonneg fun m (_ : m ∈ Finset.range ((G.cd.ψ (G.cd.cls j)).r * k n + 1)) =>
        stdH_nonneg (Fq := Fq) (Kb := Kb) (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n) m)
      have h3 := Finset.sum_nonneg fun a (_ : a ∈ Finset.range (k n + 1)) =>
        mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ q) ((G.cd.ψ (G.cd.cls j)).r * k n))
          (stdH_nonneg (Fq := Fq) (Kb := Kb) (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)))
      simp only [Bj]
      linarith
    linarith
  have hYh : ∀ j, hgt (Fq := Fq) U M (Y j) < ⊤ := fun j => lt_of_le_of_lt (hYx j) (hxh j)
  -- `𝔥(c_{j,a}) = 0`
  have hch : ∀ j a, hgt (Fq := Fq) U M (c j a) = 0 := by
    intro j a
    refine le_antisymm ?_ (zero_le)
    have hceq : c j a = Ultraproduct.mk U _ (fun n => (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)) ^
        (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n - a))) := by
      show cof p w U G Zinv k j a = _
      unfold cof; rw [hpw]
    rw [hceq, hgt, frakH_mk]
    have := seqHt_le_of_cost (Fq := Fq) U M hM (fun n => (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)) ^
        (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n - a))) (fun _ => (0 : Kb)) 0 le_rfl _ hcost ?_
    · rwa [ENNReal.ofReal_zero, zero_mul] at this
    filter_upwards [hk.eventually_ge_atTop a] with n hn
    rw [stdH_pow, zero_mul, zero_add]
    have h1 : ((q ^ ((G.cd.ψ (G.cd.cls j)).r * k n - a) : ℕ) : ℝ) ≤
        (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) := by
      push_cast
      exact pow_le_pow_right₀ hqR.le (Nat.sub_le _ _)
    have h2 : (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) *
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)) ≤
        Bj j (k n) := by
      have h3 := Finset.single_le_sum (f := fun a : ℕ => (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) *
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)))
        (fun a _ => mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ q) _)
          (stdH_nonneg (Fq := Fq) (Kb := Kb) _)) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
      have h4 := Finset.sum_nonneg fun b (_ : b ∈ R j (k n)) =>
        stdH_nonneg (Fq := Fq) (Kb := Kb) b
      have h5 := Finset.sum_nonneg fun m (_ : m ∈ Finset.range ((G.cd.ψ (G.cd.cls j)).r * k n + 1)) =>
        stdH_nonneg (Fq := Fq) (Kb := Kb) (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n) m)
      have := hE0 j (k n)
      simp only [Bj]
      linarith
    have h6 := stdH_nonneg (Fq := Fq) (Kb := Kb) (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a))
    nlinarith [hBjB j (k n)]
  -- the pole set and the components of `u_{j,N}`
  obtain ⟨S, hS1, hSΛ, hSφ⟩ := exists_poleSet G K hK Λ hΛ
  have hκK : ∀ lam i, (G.cd.ψ lam).κ i ∈ K := hK.2.1
  set uval : Fin G.n → ℕ → ℕ → Kb := fun j N n => ∑ ℓ ∈ Finset.range (N + 1),
    phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n) ((G.cd.ψ (G.cd.cls j)).r * k n - ℓ) *
      y j n ^ (Fintype.card Fq ^ ((G.cd.ψ (G.cd.cls j)).r * k n - ℓ)) with huval
  have hu : ∀ j N, u j N = Ultraproduct.mk U _ (uval j N) := fun j N =>
    uTrunc_Yof_cof p w U G hq K Zc hZc Zinv (fun lam => (hZinv lam).1) (fun lam => (hZinv lam).2.1)
      k hk y j N
  have hΛK : ∀ j, Λ j ⊆ (K : Set Kb) := fun j => (hΛ j).1
  have huK : ∀ j N n, y j n ∈ Λ j → uval j N n ∈ K := fun j N n hy =>
    sum_mem fun ℓ _ => mul_mem (ZilberPinkLowDim.Rigid.phiAG_mem _ (hκK _) _ _)
      (pow_mem (hΛK j hy) _)
  have huI : ∀ j N n, y j n ∈ Λ j → uval j N n ∈ intRing K S := fun j N n hy =>
    (intRing K S).sum_mem fun ℓ _ => (intRing K S).mul_mem (hSφ _ _ _)
      ((intRing K S).pow_mem (hSΛ j _ hy) _)
  have hxu : ∀ j N, x j - u j N = Ultraproduct.mk U _ (fun n => xs j n - uval j N n) := fun j N => by
    rw [hxs j, hu j N, ← map_sub]; rfl
  refine ⟨hYh, hch, fun j N => ⟨⟨uval j N, hu j N, ?_⟩, ⟨_, hxu j N, ?_⟩⟩,
    ⟨S, hS1, fun j N => ⟨_, hxu j N, ?_⟩⟩, fun j N => ?_⟩
  · filter_upwards [hgood j] with n hn
    exact huK j N n hn.2.1
  · filter_upwards [hgood j] with n hn
    exact sub_mem (hΛK j hn.1) (huK j N n hn.2.1)
  · filter_upwards [hgood j] with n hn
    exact (intRing K S).sub_mem (hSΛ j _ hn.1) (huI j N n hn.2.1)
  -- the height bound of (i)
  have hjN : ∀ᶠ n in (U : Filter ℕ), N ≤ (G.cd.ψ (G.cd.cls j)).r * k n := by
    filter_upwards [hk.eventually_ge_atTop N] with n hn
    exact le_trans hn (Nat.le_mul_of_pos_left _ (G.cd.ψ (G.cd.cls j)).r_pos)
  set cN : ℝ := ((q : ℝ) ^ N)⁻¹ / ((q : ℝ) - 1) with hcN
  have hq0 : (0 : ℝ) < q := by linarith
  have hcN0 : 0 ≤ cN := div_nonneg (inv_nonneg.2 (pow_nonneg hq0.le _)) (by linarith)
  have key : ∀ᶠ n in (U : Filter ℕ), ZilberPink.Infra.FFHeight.stdHeight Fq Kb
      (xs j n - uval j N n) ≤ cN * ZilberPink.Infra.FFHeight.stdHeight Fq Kb
        (y j n ^ (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n))) + B (k n) := by
    filter_upwards [hgood j, hjN] with n hn hNn
    set ψ := G.cd.ψ (G.cd.cls j) with hψ
    set r := ψ.r with hr
    set L := r * k n - N with hL
    set F : ℕ → Kb := fun m => phiAG ψ (Polynomial.X ^ k n) m * y j n ^ (q ^ m) with hF
    have hpsi : psiAct ψ (Polynomial.X ^ k n) (y j n) = ∑ m ∈ Finset.range (r * k n + 1), F m := by
      unfold psiAct
      have hX : (Polynomial.X ^ k n : Polynomial Fq) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
      have hdeg := ZilberPink.Infra.FFHeight.phiAG_degree ψ hX
      rw [Polynomial.natDegree_X_pow] at hdeg
      rw [DenisAxSchanuel.evalAdd_eq_sum hdeg.1]
      simp only [F, Algebra.algebraMap_self, RingHom.id_apply]
      rfl
    have hsplit : ∑ m ∈ Finset.range (r * k n + 1), F m =
        ∑ m ∈ Finset.range L, F m + uval j N n := by
      rw [show r * k n + 1 = L + (N + 1) by omega, Finset.sum_range_add]
      congr 1
      rw [huval]
      simp only
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓN : ℓ ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
      simp only [F]
      rw [show L + (N + 1 - 1 - ℓ) = r * k n - ℓ by omega]
    have hs : xs j n - uval j N n = bb j n + ∑ m ∈ Finset.range L, F m := by
      rw [hn.2.2.2, hpsi, hsplit]; ring
    rw [hs, hhY]
    have hy0 := stdH_nonneg (Fq := Fq) (Kb := Kb) (y j n)
    have h1 := stdH_add_le (Fq := Fq) (Kb := Kb) (bb j n) (∑ m ∈ Finset.range L, F m)
    have h2 := stdH_sum_le' (Fq := Fq) (Finset.range L) F
    have h3 : ∀ m, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (F m) ≤
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb (phiAG ψ (Polynomial.X ^ k n) m) +
          (q : ℝ) ^ m * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (y j n) := fun m => by
      refine (stdH_mul_le _ _).trans (le_of_eq ?_)
      rw [stdH_pow]; push_cast; rfl
    have h4 : ∑ m ∈ Finset.range L, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (F m) ≤
        ∑ m ∈ Finset.range L, ZilberPink.Infra.FFHeight.stdHeight Fq Kb
          (phiAG ψ (Polynomial.X ^ k n) m) +
        (∑ m ∈ Finset.range L, (q : ℝ) ^ m) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (y j n) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ => h3 m
    have h5 : ∑ m ∈ Finset.range L, ZilberPink.Infra.FFHeight.stdHeight Fq Kb
          (phiAG ψ (Polynomial.X ^ k n) m) ≤
        ∑ m ∈ Finset.range (r * k n + 1), ZilberPink.Infra.FFHeight.stdHeight Fq Kb
          (phiAG ψ (Polynomial.X ^ k n) m) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun m _ _ => stdH_nonneg (Fq := Fq) (Kb := Kb) _
    have h6 : ∑ m ∈ Finset.range L, (q : ℝ) ^ m ≤ (q : ℝ) ^ L / ((q : ℝ) - 1) := by
      rw [geom_sum_eq (ne_of_gt hqR)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h7 : (q : ℝ) ^ L / ((q : ℝ) - 1) = cN * (q : ℝ) ^ (r * k n) := by
      rw [hcN, hL, pow_sub₀ _ hq0.ne' hNn]
      ring
    have h8 : ZilberPink.Infra.FFHeight.stdHeight Fq Kb (bb j n) ≤
        ∑ b ∈ R j (k n), ZilberPink.Infra.FFHeight.stdHeight Fq Kb b :=
      Finset.single_le_sum (fun b _ => stdH_nonneg (Fq := Fq) (Kb := Kb) b) hn.2.2.1
    have h9 : (∑ b ∈ R j (k n), ZilberPink.Infra.FFHeight.stdHeight Fq Kb b) +
        ∑ m ∈ Finset.range (r * k n + 1), ZilberPink.Infra.FFHeight.stdHeight Fq Kb
          (phiAG ψ (Polynomial.X ^ k n) m) ≤ B (k n) := by
      have h3 := Finset.sum_nonneg fun a (_ : a ∈ Finset.range (k n + 1)) =>
        mul_nonneg (pow_nonneg hq0.le (r * k n))
          (stdH_nonneg (Fq := Fq) (Kb := Kb) (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)))
      have := hE0 j (k n)
      have := hBjB j (k n)
      simp only [Bj] at this
      linarith
    have h10 := mul_le_mul_of_nonneg_right h6 hy0
    rw [h7] at h10
    nlinarith
  rw [hxu j N, hgt, frakH_mk]
  have hYm : hgt (Fq := Fq) U M (Y j) = seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun n => y j n ^ (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n))) := by
    rw [hYeq, hgt, frakH_mk]
  have := seqHt_le_of_cost (Fq := Fq) U M hM _ _ cN hcN0 _ hcost key
  rw [← hYm] at this
  refine this.trans (le_of_eq ?_)
  have hc : ENNReal.ofReal cN = ((q : ℝ≥0∞) ^ N)⁻¹ / ((q : ℝ≥0∞) - 1) := by
    rw [hcN, ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_natCast, ENNReal.ofReal_sub _ zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hc, mul_comm, mul_div_assoc]

/-- **The analytic core of `lem:truncML`** (division by `Φ_j^{k_n}` with height
control, the coefficient formula `Φ_j^k = Z_j τ^{r_j k} Z_j^{-1}`, the local ultrametric bound,
the fixed pole set, and the convergence in (iii)). For the explicit `Y = Yof`, `c = cof` built from a
sequence `k_n → ∞` and `y_{j,n} ∈ Λ_j`: the heights of the data, (i) and (iii) of `TruncML`. -/
theorem truncML_core (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Zinv : Fin G.cd.ℓ → ℤ → Kb) (hZinv : ∀ lam, (∀ m, 0 < m → Zinv lam m = 0) ∧
      twMul Fq (Zc lam) (Zinv lam) = twTauPow 0 ∧ twMul Fq (Zinv lam) (Zc lam) = twTauPow 0 ∧
      ∀ a : ℕ, IsSeparable K (Zinv lam (-(a : ℤ)) ^ (Fintype.card Fq ^ a)))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤) :
    ∃ (k : ℕ → ℕ) (y : Fin G.n → ℕ → Kb), Tendsto k (U : Filter ℕ) atTop ∧
      (∀ j, ∀ᶠ n in (U : Filter ℕ), y j n ∈ Λ j) ∧
      let Y := Yof p w U G k y
      let c := cof p w U G Zinv k
      let z : Fin G.n → ℤ → Kb := fun j => Zc (G.cd.cls j)
      let u : Fin G.n → ℕ → Kst (Kb := Kb) U :=
        fun j N => uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) z c Y j N
      (∀ j, hgt (Fq := Fq) U M (Y j) < ⊤) ∧
      (∀ j a, hgt (Fq := Fq) U M (c j a) = 0) ∧
      (∀ j N, u j N ∈ upowOf U (K : Set Kb) ∧ x j - u j N ∈ upowOf U (K : Set Kb)) ∧
      (∃ S : Finset (ValuationSubring K),
        (∀ O : ValuationSubring K, O ≠ ⊤ →
          (⟨algebraMap (RatFunc Fq) Kb RatFunc.X, K.algebraMap_mem RatFunc.X⟩ : K) ∉ O → O ∈ S) ∧
        ∀ j N, x j - u j N ∈ upowOf U {y : Kb | ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩}) ∧
      (∀ j N, hgt (Fq := Fq) U M (x j - u j N) ≤
        hgt (Fq := Fq) U M (Y j) * ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ /
          ((Fintype.card Fq : ℝ≥0∞) - 1)) ∧
      ∀ σ : Kb ≃ₐ[K] Kb, IsWeilDeg Fq σ 0 →
        ∀ j, TendstoInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
          (fun N => uTrunc p w U G σ z c Y j N)
          (fun _ : Fin 1 => embedL p w (Kst (Kb := Kb) U) (rho p w (z j) σ 0)) (fun _ => x j) := by
  obtain ⟨k, y, hk, hy, hYh, hch, hi1, hi2, hi3⟩ :=
    truncML_div p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Zinv hZinv Λ hΛ x hx hxh
  exact ⟨k, y, hk, hy, hYh, hch, hi1, hi2, hi3, fun σ hσ j =>
    truncML_conv p w U M G hq hU K Zc hZc Zinv (fun lam => ⟨(hZinv lam).1, (hZinv lam).2.1,
      (hZinv lam).2.2.1⟩) x _ _ hYh hch hi3 σ hσ j⟩

/-- **`lem:truncML`** (exact statement `Sec9Draft.truncML`), from `truncML_core`; the data
memberships and (ii) are proved here (`mem_cstar_of_pow`). -/
theorem truncML_proof (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤) :
    ∃ Y c, TruncML p w U M G K D Zc x Y c := by
  classical
  choose Zinv hZinv using fun lam =>
    uniformizer_inv_proof G hG K hK lam (Zc lam) (hZc lam)
  obtain ⟨k, y, hk, hy, hYh, hch, hi1, hi2, hi3, hiii⟩ :=
    truncML_core p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Zinv hZinv Λ hΛ x hx hxh
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, pow_zero] at hq
      exact absurd hq (Fintype.one_lt_card (α := Fq)).ne'
    · exact h
  have hqc : Fintype.card Fq = p ^ w := hq
  set Y := Yof p w U G k y
  set c := cof p w U G Zinv k
  have hyK : ∀ j, ∀ᶠ n in (U : Filter ℕ), y j n ∈ Ksep K := fun j => by
    filter_upwards [hy j] with n hn
    exact mem_ksep_of_mem K ((hΛ j).1 hn)
  have hbK : ∀ j (a : ℕ), Zinv (G.cd.cls j) (-(a : ℤ)) ^ ((p ^ w) ^ a) ∈ Ksep K := fun j a => by
    have := (hZinv (G.cd.cls j)).2.2.2 a
    rw [hqc] at this
    exact mem_separableClosure_iff.mpr this
  -- `r_j k_n - e → ∞`
  have hlim : ∀ j (e : ℕ), Tendsto (fun n => (G.cd.ψ (G.cd.cls j)).r * k n - e)
      (U : Filter ℕ) atTop := fun j e => by
    have hr := (G.cd.ψ (G.cd.cls j)).r_pos
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hk.eventually_ge_atTop (b + e)] with n hn
    have : k n ≤ (G.cd.ψ (G.cd.cls j)).r * k n := Nat.le_mul_of_pos_left _ hr
    omega
  have hcY : ∀ j (a i : ℕ), qz p w U (-(i : ℤ)) (c j a) ∈ Cstar U K D := fun j a i => by
    show qz p w U (-(i : ℤ)) (cof p w U G Zinv k j a) ∈ _
    rw [cof, qz_neg_mk_pow p w U _ _ i ((hlim j a).eventually_ge_atTop i)]
    exact mem_cstar_of_pow p w U hw K D _ (Eventually.of_forall fun n => hbK j a) _
      (by simpa only [Nat.sub_sub] using hlim j (a + i))
  have hYc : ∀ j (e : ℕ), qz p w U (-(e : ℤ)) (Y j) ∈ Cstar U K D := fun j e => by
    show qz p w U (-(e : ℤ)) (Yof p w U G k y j) ∈ _
    have hge : ∀ᶠ n in (U : Filter ℕ), e ≤ (G.cd.ψ (G.cd.cls j)).r * k n := by
      simpa using (hlim j 0).eventually_ge_atTop e
    rw [Yof, qz_neg_mk_pow p w U (y j) (fun n => (G.cd.ψ (G.cd.cls j)).r * k n) e hge]
    exact mem_cstar_of_pow p w U hw K D _ (hyK j) _ (hlim j e)
  have hcY' : ∀ j (a : ℕ) (i : ℤ), qz p w U (-i) (c j a) ∈ Cstar U K D := fun j a i => by
    cases i with
    | ofNat i => exact hcY j a i
    | negSucc m =>
      have h0 := hcY j a 0
      have e0 : qz p w U (-((0 : ℕ) : ℤ)) (c j a) = c j a := by simp [qz]
      rw [e0] at h0
      rw [show -(Int.negSucc m) = ((m + 1 : ℕ) : ℤ) by simp [Int.negSucc_eq], qz_natCast]
      exact (cstarFld (U := U) (K := K) D).pow_mem h0 _
  refine ⟨Y, c, ⟨fun j => ⟨⟨_, rfl, ?_⟩, hYh j⟩, fun j a => ⟨⟨_, rfl, ?_⟩, hch j a⟩, hi1, hi2,
    hi3, hcY', hYc, fun j N => ?_, fun σ hσ => ⟨fun j N =>
    hgt_uTrunc_lt_top p w U M G hU σ _ c Y (fun j a => by rw [hch j a]; exact ENNReal.zero_lt_top)
      hYh j N, hiii σ hσ⟩⟩⟩
  · filter_upwards [hyK j] with n hn
    exact pow_mem hn _
  · exact Eventually.of_forall fun n => pow_mem (hbK j a) _
  · -- `u_{j,N} = ∑_i γ_i z_{j,-i}` with `γ_i ∈ C^*`
    let γ : ℕ → Kst (Kb := Kb) U := fun i => ∑ a ∈ Finset.range (N + 1 - i),
      qz p w U (-(i : ℤ)) (c j a) * qz p w U (-((a + i : ℕ) : ℤ)) (Y j)
    refine ⟨γ, fun i => ?_, ?_⟩
    · exact (cstarFld (U := U) (K := K) D).sum_mem fun a _ =>
        (cstarFld (U := U) (K := K) D).mul_mem (hcY j a i) (hYc j (a + i))
    · simp only [uTrunc, γ, Finset.sum_mul, AlgEquiv.coe_refl, id_eq]
      rw [Finset.sum_comm' (t' := Finset.range (N + 1))
        (s' := fun i => Finset.range (N + 1 - i))]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        ring
      · intro a i
        simp only [Finset.mem_range]
        omega

end

end ZilberPinkLowDim.Sec9Proofs.TruncMLParts
