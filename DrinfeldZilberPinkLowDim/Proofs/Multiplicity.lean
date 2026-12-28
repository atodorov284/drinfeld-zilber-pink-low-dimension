module

public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Infra.Colength
public import DrinfeldZilberPinkLowDim.Infra.LinearPrime
public import DrinfeldZilberPinkLowDim.Infra.TruncLocal
public import DrinfeldZilberPinkLowDim.Infra.InsepLength
public import DrinfeldZilberPinkLowDim.Infra.LinearDescent
public import DrinfeldZilberPinkLowDim.Infra.InsepTower
public import DrinfeldZilberPinkLowDim.Proofs.ZL16
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.ALAux
public import DrinfeldZilberPinkLowDim.Proofs.Quotient

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:multiplicity` and `cor:insep` (task ZL-13)

Goal document: `goals/zilber-pink-low-dim/STATEMENTS.md` section 4, task ZL-13. Manuscript:
`~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`, Lemma `lem:multiplicity` and
Corollary `cor:insep`.

Proves `multiplicity_bound` and `insep_bound` of `ZilberPinkLowDim.Statement` as
`multiplicity_bound_proof` and `insep_bound_proof`, from three helpers (statement-first split):

* `localMult_eq_formalColength` (first paragraph of the proof of `lem:multiplicity`): completing at
  `P` and translating, `ℓ(P, H)` is the colength of `I_V(P + z) + I_{Ĥ}` in `k̄⟦z⟧`; in the
  logarithmic coordinates `z = exp(w)` the germ `Ĥ` becomes the linear space `Lie H`, cut out by
  the linear forms `ℓ_c(w) = ∑ c_i β_i w_i`, `c ∈ R_λ` (normalized product, `m_i = 1`).
  `formalColength` is the colength of `J_P + (ℓ_c)` with `J_P = I_V(P + exp(w))`.
  Assembled from `localMult_eq_iSup` and `Colength.colength_eq_iSup` (both lengths are suprema of
  truncated lengths, Nakayama; proved), `locTruncLength_eq_truncLength` (the truncated comparison:
  localization of an artinian quotient, translation, truncation and the substitution
  `z = exp_G(w)` modulo `𝔪^j`; PROVED via `ZilberPinkLowDim/Infra/TruncLocal.lean`) and
  `germIdeal_specialSet` (`log(Ĥ_R) = Lie H_R`), whose
  inclusion `⊇` is proved (`linIdeal_le_germIdeal`) and whose inclusion `⊆` is reduced
  (`germIdeal_le_linIdeal`, proved) to the primality of the ideal of linear forms
  (`linIdeal_isPrime`, PROVED via `ZilberPinkLowDim/Infra/LinearPrime.lean`).
* `formalColength_uniform` (second paragraph, Nakayama and the noetherian descending chain of the
  closed sets `Z_M`): PROVED, via `Colength.exists_colength_bound` in
  `ZilberPinkLowDim/Infra/Colength.lean` (upper semicontinuity of the colength of
  `(f_1(P + s), …, f_m(P + s)) + (linear forms)` in `(P, linear forms)`: truncation to degree
  `< M`, `length_A = dim_k` for modules killed by `𝔪^M`, rank via minors, noetherian
  stabilization). No hypothesis beyond `IsNormalized` (`m_i = 1`) is used.
* `insepDeg_le_mul_localMult` (the proof of `cor:insep`; assembled from two PROVED helpers
  `insepDeg_le_length_of_definedOver` (geometric length bounds the inseparable degree,
  `Infra/InsepLength.lean`) and `exists_defField` (`I_V + I_{t+H_R}` is generated over a
  field `F ⊇ K` with `[K(x) : K]_insep ≤ c [F(x) : F]_insep`, via `Infra/LinearDescent.lean` and
  `Infra/InsepTower.lean`)): for `P ∈ t + H` with `t` torsion
  and `P` isolated in `V ∩ (P + H)`, `[K(P) : K]_insep ≤ c ℓ(P, H)`. Here `c` is the inseparable
  degree of a finite extension of `K` over which the vanishing ideal of `V` is generated (in Lean,
  `IsDefinedOver K V` only says that `V` is the zero set of polynomials over `K`; the manuscript's
  "geometrically irreducible over `K`" gives `c = 1`). `H` is defined over `K` and `t` is
  separable over `K` (`prop:quotient`), and a finite local algebra with residue field `κ` over a
  field `K'` has geometric points of length at least `[κ : K']_insep`.

Proved here: `localMult_lt_top_of_isolated` (at an isolated point of `V ∩ (P + H)` the local ring
of `𝒪/(I_V + I_{P+H})` has dimension `0`, by the Nullstellensatz, hence is artinian of finite
length), the reduction of `lem:isolation` used in `cor:insep` (`optimal_isolated`: an optimal
point `x` is isolated in `V ∩ (t + H)` for a torsion translate `t + H ∋ x` of dimension
`dim ⟨x⟩`, without the special closure `⟨x⟩` itself), and the two wirings.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace Multiplicity

variable (G : ProdModule Fq Kb)

/-! ### The formal colength -/

/-- The ideal `J_P + (ℓ_c : c ∈ R)` of `k̄⟦w⟧`: `J_P` is the image of `I_V` under
`f ↦ f(P + exp_G(w))`, and `ℓ_c(w) = ∑_{i ∈ I_λ} c_i ν(w)_i` are the linear forms cutting out
`Lie H_R` (for a normalized product `ν(w)_i = β_i w_i`). -/
def formalIdeal (V : Set (Fin G.n → Kb)) (P : Fin G.n → Kb) (R : G.RelSys) :
    Ideal (MvPowerSeries (Fin G.n) Kb) :=
  Ideal.span ((fun f => MvPolynomial.eval₂ (algebraMap Kb (MvPowerSeries (Fin G.n) Kb))
      (fun i => algebraMap Kb (MvPowerSeries (Fin G.n) Kb) (P i) + G.expSeries Kb i) f) ''
      (MvPolynomial.vanishingIdeal Kb V : Set (MvPolynomial (Fin G.n) Kb))) ⊔
    Ideal.span {g | ∃ (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam), c ∈ R.R lam ∧
      g = G.form (MvPowerSeries (Fin G.n) Kb) lam c
        (G.nu (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb)))}

/-- The colength of `formalIdeal` (the length of `k̄⟦w⟧ ⧸ (J_P + (ℓ))`). -/
def formalColength (V : Set (Fin G.n → Kb)) (P : Fin G.n → Kb) (R : G.RelSys) : ℕ∞ :=
  Module.length (MvPowerSeries (Fin G.n) Kb)
    (MvPowerSeries (Fin G.n) Kb ⧸ formalIdeal G V P R)

/-! ### Helpers (statement-first, open) -/

/-- The `n`-th truncated local length `length 𝒪_{𝔸^n,P} ⧸ (I + 𝔪_P^j)`. -/
def locTruncLength {n : ℕ} (I : Ideal (MvPolynomial (Fin n) Kb)) (P : Fin n → Kb) (j : ℕ) : ℕ∞ :=
  Module.length (Localization.AtPrime (pointIdeal P))
    (Localization.AtPrime (pointIdeal P) ⧸ (Ideal.map (algebraMap (MvPolynomial (Fin n) Kb)
      (Localization.AtPrime (pointIdeal P))) I ⊔
        IsLocalRing.maximalIdeal (Localization.AtPrime (pointIdeal P)) ^ j))

omit [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `ℓ(P) = ⨆_j length 𝒪_{𝔸^n,P} ⧸ (I_V + I_W + 𝔪_P^j)` (Nakayama in the noetherian local ring
`𝒪_{𝔸^n,P}`). -/
theorem localMult_eq_iSup {n : ℕ} (V W : Set (Fin n → Kb)) (P : Fin n → Kb) :
    localMult V W P = ⨆ j : ℕ, locTruncLength
      (MvPolynomial.vanishingIdeal Kb V ⊔ MvPolynomial.vanishingIdeal Kb W) P j := by
  have : IsNoetherianRing (Localization.AtPrime (pointIdeal P)) :=
    IsLocalization.isNoetherianRing (pointIdeal P).primeCompl _ inferInstance
  exact Colength.length_quot_eq_iSup _ (IsNoetherian.noetherian _)
    (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge _

/-- **Completion and the exponential substitution, truncated at level `j`.**
`𝒪_{𝔸^n,P} ⧸ (I_V + I_{P+H} + 𝔪_P^j) ≅ k̄[z] ⧸ (I_V(P+z) + I_H(z) + (z)^j) ≅
k̄⟦w⟧ ⧸ (I_V(P + exp w) + I_H(exp w) + 𝔪^j)`: localizing an artinian local quotient, translating
by `P`, truncating, and the substitution `z = exp_G(w)`, which induces an automorphism of
`k̄⟦w⟧ ⧸ 𝔪^j` since `exp_G(w)_i ≡ w_i mod 𝔪^2` (`two_le_order_expSeries_sub`). Valid for any
`V`, `H` and `P`. -/
theorem locTruncLength_eq_truncLength (V H : Set (Fin G.n → Kb)) (P : Fin G.n → Kb) (j : ℕ) :
    locTruncLength (MvPolynomial.vanishingIdeal Kb V ⊔
      MvPolynomial.vanishingIdeal Kb (transl P H)) P j =
      Colength.truncLength (Ideal.map (Colength.substHom (G.expSeries Kb) P)
        (MvPolynomial.vanishingIdeal Kb V) ⊔ G.germIdeal Kb H) j := by
  set s := G.expSeries Kb
  have hs : ∀ i, s i - MvPowerSeries.X i ∈ Colength.maxI Kb G.n ^ 2 := fun i =>
    Colength.mem_pow_of_lowZero 2 fun d hd =>
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd)
        (Intrinsic.two_le_order_expSeries_sub G (C := Kb) i))
  have hs0 : ∀ i, MvPowerSeries.constantCoeff (s i) = 0 := fun i => by
    have h := Colength.lowZero_of_mem_pow 2 (hs i) 0 (by simp)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
      MvPowerSeries.constantCoeff_X, sub_zero] at h
    exact h
  have hτ : ∀ (x : Fin G.n → Kb) (f : MvPolynomial (Fin G.n) Kb),
      MvPolynomial.eval x (TruncLocal.τ P f) = MvPolynomial.eval (P + x) f := by
    intro x f
    have : (MvPolynomial.eval x).comp (TruncLocal.τ P : MvPolynomial (Fin G.n) Kb →+* _) =
        MvPolynomial.eval (P + x) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [TruncLocal.τ]
      · simp [TruncLocal.τ]
    exact congrArg (fun φ => φ f) this
  have hmem : ∀ f, f ∈ MvPolynomial.vanishingIdeal Kb (transl P H) ↔
      TruncLocal.τ P f ∈ MvPolynomial.vanishingIdeal Kb H := by
    intro f
    rw [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro h x hx
      have h1 : MvPolynomial.eval (P + x) f = 0 := h (P + x) ⟨x, hx, rfl⟩
      change MvPolynomial.eval x (TruncLocal.τ P f) = 0
      rw [hτ]
      exact h1
    · rintro h _ ⟨x, hx, rfl⟩
      have h1 : MvPolynomial.eval x (TruncLocal.τ P f) = 0 := h x hx
      rw [hτ] at h1
      exact h1
  have hsub : ∀ f, Colength.substHom s P f =
      MvPolynomial.aeval s (TruncLocal.τ P f) := by
    intro f
    rw [TruncLocal.substHom_eq s hs0, TruncLocal.Φ, MvPowerSeries.substAlgHom_coe]
  have hgerm : Ideal.map (Colength.substHom s P) (MvPolynomial.vanishingIdeal Kb (transl P H)) =
      G.germIdeal Kb H := by
    rw [Intrinsic.germIdeal_eq, Ideal.map]
    congr 1
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨_, (hmem f).1 hf, (hsub f).symm⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨(TruncLocal.τ P).symm f, (hmem _).2 (by simpa using hf), ?_⟩
      rw [hsub, AlgEquiv.apply_symm_apply]
  rw [← hgerm, ← Ideal.map_sup]
  exact TruncLocal.length_loc_eq_truncLength s hs0 P hs _ j

/-- The ideal `(ℓ_c(β w) : c ∈ R)` of the linear forms cutting out `Lie H_R`. -/
def linIdeal (R : G.RelSys) : Ideal (MvPowerSeries (Fin G.n) Kb) :=
  Ideal.span {g | ∃ (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam), c ∈ R.R lam ∧
    g = G.form (MvPowerSeries (Fin G.n) Kb) lam c
      (G.nu (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb)))}

/-- `Lie H_R ⊆ log(Ĥ_R)`: each `ℓ_c(ν w)`, `c ∈ R`, lies in the germ ideal of `H_R`. For a common
denominator `B ∈ R_λ` of `c`, `exists_relation_poly` gives `F ∈ I(H_R)` with
`F(exp_G w) = e_ψ(B ℓ_c(ν w))`, and `e_ψ(u) = u · unit`. -/
theorem linIdeal_le_germIdeal (R : G.RelSys) :
    linIdeal G R ≤ G.germIdeal Kb (R.specialSet Kb) := by
  classical
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  refine Ideal.span_le.2 ?_
  rintro _ ⟨lam, c, hc, rfl⟩
  obtain ⟨B, hB, hB0, hBc⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s lam) c
  let Bm : G.E lam := ⟨B, IntermediateField.subset_adjoin _ _ hB⟩
  have hc'' : Bm • c ∈ R.R lam := Submodule.smul_mem _ _ hc
  obtain ⟨F, hF⟩ := FormalCriterion.exists_relation_poly G Kb lam (fun i => B * (c i : Kb)) hBc
  have hF' := hF (fun j => (MvPowerSeries.X j : MvPowerSeries (Fin G.n) Kb))
    (fun j => MvPowerSeries.constantCoeff_X j)
  have hexp : (fun j => G.expSubst Kb j (MvPowerSeries.X j)) = G.expSeries Kb :=
    funext fun j => FormalCriterion.expSubst_X G Kb j
  rw [hexp] at hF'
  set w : MvPowerSeries (Fin G.n) Kb := ∑ i : G.Idx lam, MvPowerSeries.C
    (algebraMap Kb Kb (B * (c i : Kb) * G.β i.1)) * MvPowerSeries.X i.1 ^ G.m i.1 with hw
  have hFmem : F ∈ MvPolynomial.vanishingIdeal Kb (R.specialSet Kb) := by
    rw [SpecialGeneric.vanishingIdeal_specialSet]
    refine SpecialGeneric.mem_specialIdeal_of_aeval_eq Kb R lam (Bm • c) hc'' F ?_
    rw [hF']
    rfl
  have hwmem : w ∈ G.germIdeal Kb (R.specialSet Kb) := by
    refine FormalCriterion.mem_of_addSubst_mem' (Fintype.card Fq) hQ
      (FormalCriterion.eC (C := Kb) (G.cd.ψ lam)) ?_ ?_ _ ?_
    · simp [FormalCriterion.eC, DenisAxSchanuel.expCoeff_zero]
    · rw [hw, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_mul, map_pow, MvPowerSeries.constantCoeff_X,
          zero_pow (FormalCriterion.m_ne_zero' G i.1), mul_zero]
    · rw [← hF', Intrinsic.germIdeal_eq]
      exact Ideal.subset_span ⟨F, hFmem, rfl⟩
  have hwB : w = MvPowerSeries.C B * G.form (MvPowerSeries (Fin G.n) Kb) lam c
      (G.nu (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb))) := by
    rw [hw, FormalCriterion.form_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ProdModule.nu, Algebra.algebraMap_self, RingHom.id_apply, map_mul,
      MvPowerSeries.algebraMap_apply]
    ring
  have : G.form (MvPowerSeries (Fin G.n) Kb) lam c
      (G.nu (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb))) =
      MvPowerSeries.C B⁻¹ * w := by
    rw [hwB, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hB0, map_one, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ hwmem

/-- **The linear ideal is prime** (open): for a normalized product the generators `ℓ_c(β w)` are
linear forms, and an ideal of `k̄⟦w⟧` generated by linear forms is prime (after a linear change of
coordinates it is `(w_1, …, w_r)`, with quotient `k̄⟦w_{r+1}, …, w_n⟧`). -/
theorem linIdeal_isPrime (hG : IsNormalized G) (R : G.RelSys) : (linIdeal G R).IsPrime := by
  refine LinearPrime.isPrime_span_of_linear _ ?_
  rintro _ ⟨lam, c, -, rfl⟩
  rw [SetLike.mem_coe, ProdModule.form, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.proj_apply, ProdModule.nu]
  rw [hG.1 i.1, pow_one, smul_eq_mul, ← mul_assoc, ← map_mul, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)

/-- **`log(Ĥ_R) ⊆ Lie H_R`**: `(ℓ_c)` is a prime ideal at which `X` satisfies `R`, so every
`f ∈ I(H_R) = R.specialIdeal` has `f(exp_G w) ∈ (ℓ_c)` by the definition of `specialIdeal`. -/
theorem germIdeal_le_linIdeal (hG : IsNormalized G) (R : G.RelSys) :
    G.germIdeal Kb (R.specialSet Kb) ≤ linIdeal G R := by
  haveI := linIdeal_isPrime G hG R
  set 𝔭 := linIdeal G R
  have hsat : R.Sat (G.xS Kb 𝔭) := by
    rw [RelSys.Sat, FormalCriterion.mem_subspace_iff]
    intro lam c hc
    have h := FormalCriterion.map_form_nu G (Ideal.Quotient.mk 𝔭) (fun _ => rfl) lam c
      (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb))
    rw [show G.xS Kb 𝔭 = fun i => Ideal.Quotient.mk 𝔭 (MvPowerSeries.X i) from rfl, ← h,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨lam, c, hc, rfl⟩
  rw [Intrinsic.germIdeal_eq, Ideal.span_le]
  rintro _ ⟨f, hf, rfl⟩
  rw [SpecialGeneric.vanishingIdeal_specialSet] at hf
  have h1 := (Submodule.mem_iInf _).1 hf ⟨𝔭, inferInstance, hsat⟩
  rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, Intrinsic.eval_eS_eq,
    Ideal.Quotient.eq_zero_iff_mem] at h1
  exact h1

/-- **`log(Ĥ) = Lie H`** (first paragraph of the proof of `lem:multiplicity`): for a normalized
product the germ ideal of `H_R` in logarithmic coordinates is generated by the linear forms
`ℓ_c(β w)`, `c ∈ R`. -/
theorem germIdeal_specialSet (hG : IsNormalized G) (R : G.RelSys) :
    G.germIdeal Kb (R.specialSet Kb) = linIdeal G R :=
  le_antisymm (germIdeal_le_linIdeal G hG R) (linIdeal_le_germIdeal G R)

/-- **`lem:multiplicity`, first paragraph** (completion at `P`, translation, and the formal
logarithm: `log(Ĥ) = Lie H` because `Ĥ` is smooth with tangent space `Lie H` and `θ`-stable, so the
graph `f = ∑_{j ≥ 2} f_j` satisfies `θ^j f_j = θ f_j`, hence `f = 0`). -/
theorem localMult_eq_formalColength (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hG : IsNormalized G) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (P : Fin G.n → Kb)
    (hPV : P ∈ V) (R : G.RelSys) :
    localMult V (transl P (R.specialSet Kb)) P = formalColength G V P R := by
  rw [localMult_eq_iSup, formalColength, ← Colength.colength, Colength.colength_eq_iSup]
  refine iSup_congr fun j => ?_
  rw [locTruncLength_eq_truncLength G V (R.specialSet Kb) P j, germIdeal_specialSet G hG R]
  rfl

/-- **`lem:multiplicity`, second paragraph.** For an ideal `J` of colength `e ≤ ∞`, the length of
`k̄⟦w⟧/(J + 𝔪^j)` increases strictly with `j` until it reaches `e` (Nakayama), so `e ≥ M` iff
`dim k̄⟦w⟧/(J + 𝔪^M) ≥ M`. The sets `Z_M` of pairs `(P, L)` (`L` in a chart of the Grassmannian)
with this property are closed and decreasing, hence stabilize at the set of pairs with infinite
colength. -/
theorem formalColength_uniform (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) :
    ∃ M₀ : ℕ, ∀ P ∈ V, ∀ R : G.RelSys, formalColength G V P R < ⊤ →
      formalColength G V P R ≤ M₀ := by
  classical
  obtain ⟨m, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (MvPolynomial.vanishingIdeal Kb V))
  obtain ⟨M₀, hM₀⟩ := Colength.exists_colength_bound (G.expSeries Kb) f
  refine ⟨M₀, fun P _ R h => ?_⟩
  set S : Set (MvPowerSeries (Fin G.n) Kb) := {g | ∃ (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam),
    c ∈ R.R lam ∧ g = G.form (MvPowerSeries (Fin G.n) Kb) lam c
      (G.nu (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb)))} with hSdef
  have hS : S ⊆ (Submodule.span Kb (Set.range (MvPowerSeries.X (σ := Fin G.n) (R := Kb))) :
      Set (MvPowerSeries (Fin G.n) Kb)) := by
    rintro _ ⟨lam, c, -, rfl⟩
    rw [SetLike.mem_coe, ProdModule.form, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.smul_apply, LinearMap.proj_apply, ProdModule.nu]
    rw [hG.1 i.1, pow_one, smul_eq_mul, ← mul_assoc, ← map_mul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)
  obtain ⟨B, hB⟩ := Colength.exists_linForm_span S hS
  have hI : formalIdeal G V P R =
      Ideal.span (Set.range fun j => Colength.substHom (G.expSeries Kb) P (f j)) ⊔
        Ideal.span (Set.range fun r => Colength.linForm (B r)) := by
    rw [formalIdeal, ← hSdef, hB]
    congr 1
    change Ideal.map (Colength.substHom (G.expSeries Kb) P) (MvPolynomial.vanishingIdeal Kb V) = _
    rw [← hf, Ideal.map_span, ← Set.range_comp]
    rfl
  unfold formalColength at h ⊢
  rw [hI] at h ⊢
  exact hM₀ P B h

omit [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- If `pointIdeal P` is the only prime between `I` and `pointIdeal P`, then
`𝒪_{𝔸^n,P}/I` has finite length (it is noetherian of dimension `0`, hence artinian). -/
theorem length_lt_top_of_primes {n : ℕ} (I : Ideal (MvPolynomial (Fin n) Kb)) (P : Fin n → Kb)
    (h : ∀ q : Ideal (MvPolynomial (Fin n) Kb), q.IsPrime → I ≤ q → q ≤ pointIdeal P →
      q = pointIdeal P) :
    Module.length (Localization.AtPrime (pointIdeal P))
      (Localization.AtPrime (pointIdeal P) ⧸ Ideal.map (algebraMap (MvPolynomial (Fin n) Kb)
        (Localization.AtPrime (pointIdeal P))) I) < ⊤ := by
  set p := pointIdeal P
  set L := Localization.AtPrime p
  set J := Ideal.map (algebraMap (MvPolynomial (Fin n) Kb) L) I
  have hdim : Ring.KrullDimLE 0 (L ⧸ J) := Ring.KrullDimLE.mk₀ fun Q hQ => by
    set Q' := Q.comap (Ideal.Quotient.mk J)
    have hQ' : Q'.IsPrime := Ideal.comap_isPrime _ _
    set q := Q'.comap (algebraMap (MvPolynomial (Fin n) Kb) L)
    have hq : q.IsPrime := Ideal.comap_isPrime _ _
    have hIq : I ≤ q := by
      intro f hf
      change Ideal.Quotient.mk J (algebraMap _ L f) ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf)]
      exact Q.zero_mem
    have hqp : q ≤ p := by
      have hdisj := (IsLocalization.isPrime_iff_isPrime_disjoint p.primeCompl L Q').mp hQ'
      intro f hf
      by_contra hfp
      exact Set.disjoint_left.mp hdisj.2 (show f ∈ (p.primeCompl : Set _) from hfp) hf
    have hqe := h q hq hIq hqp
    have hQ'max : Q' = IsLocalRing.maximalIdeal L := by
      refine le_antisymm (IsLocalRing.le_maximalIdeal hQ'.ne_top) ?_
      have hle : Ideal.map (algebraMap (MvPolynomial (Fin n) Kb) L) q ≤ Q' := Ideal.map_comap_le
      rw [hqe] at hle
      rwa [Localization.AtPrime.map_eq_maximalIdeal] at hle
    have hQeq : Q = Ideal.map (Ideal.Quotient.mk J) Q' :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q).symm
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk J)
        Ideal.Quotient.mk_surjective (show Q'.IsMaximal from hQ'max ▸ inferInstance) with
      htop | hmax
    · exact absurd (hQeq.trans htop) hQ.ne_top
    · exact hQeq ▸ hmax
  have hA := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero (R := L ⧸ J)
  rw [lt_top_iff_ne_top, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨inferInstance, isArtinian_of_surjective_algebraMap (R := L ⧸ J)
    Ideal.Quotient.mk_surjective⟩

/-- At an isolated point `P` of `V ∩ (P + H)` the local ring `𝒪_{𝔸^n,P}/(I_V + I_{P+H})` has
dimension `0`, hence finite length. -/
theorem localMult_lt_top_of_isolated (V : Set (Fin G.n → Kb)) (hV : IsIrred V)
    (P : Fin G.n → Kb) (R : G.RelSys)
    (hiso : IsIsolatedIn G Kb P (V ∩ transl P (R.specialSet Kb))) :
    localMult V (transl P (R.specialSet Kb)) P < ⊤ := by
  set W := transl P (R.specialSet Kb)
  have hW : IsZarClosed W := (OptimalProofs.isIrred_transl_specialSet G P R).1
  -- a closed set is cut out by its vanishing ideal
  have hcl : ∀ X : Set (Fin G.n → Kb), IsZarClosed X → ∀ x,
      (∀ f ∈ MvPolynomial.vanishingIdeal Kb X, MvPolynomial.aeval x f = 0) → x ∈ X := by
    rintro X ⟨J0, rfl⟩ x hx
    exact fun f hf => hx f (MvPolynomial.le_vanishingIdeal_zeroLocus J0 hf)
  refine length_lt_top_of_primes _ P fun q hq hIq hqp => ?_
  set Z := MvPolynomial.zeroLocus Kb q
  have hZv : MvPolynomial.vanishingIdeal Kb Z = q := by
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hq.radical]
  have hZ : IsIrred Z := ⟨⟨q, rfl⟩, hZv ▸ hq⟩
  have hPZ : P ∈ Z := fun f hf => by
    have := hqp hf
    simpa [pointIdeal] using this
  have hZsub : Z ⊆ V ∩ W := fun x hx =>
    ⟨hcl V hV.1 x fun f hf => hx f (hIq (Ideal.mem_sup_left hf)),
      hcl W hW x fun f hf => hx f (hIq (Ideal.mem_sup_right hf))⟩
  have hZP := hiso.2 Z hZ hPZ hZsub
  rw [← hZv, hZP]
  ext f
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  simp [pointIdeal]

omit [IsAlgClosed Kb] in
/-- **Geometric length bounds the inseparable degree** (proof of `cor:insep`, commutative algebra;
PROVED via `ZilberPinkLowDim/Infra/InsepLength.lean`). Let `I ⊆ k̄[Y]` be generated by
polynomials with coefficients in a subfield `F` and let `P` be a zero of `I`. Then
`[F(P) : F]_insep ≤ length 𝒪_{𝔸^n,P} ⧸ I 𝒪`. Proof: let `E₀` be the separable closure of `F` in
`κ = F(P)`, so `[κ : E₀] = [κ : F]_insep` and `κ / E₀` is purely inseparable. Then
`T = k̄ ⊗_{E₀} κ` is a quotient of `k̄[Y] ⧸ I` (`Y ↦ 1 ⊗ P`), local with nil maximal ideal
`ker(μ : T → k̄)` (`x^{q^N} = μ(x)^{q^N} ⊗ 1`), so the quotient map factors through `𝒪_{𝔸^n,P}`,
and `length T = dim_{k̄} T = [κ : E₀]` (residue field `k̄`). -/
theorem insepDeg_le_length_of_definedOver (F : IntermediateField (RatFunc Fq) Kb) {n : ℕ}
    (S : Set (MvPolynomial (Fin n) Kb)) (hSF : ∀ f ∈ S, ∀ m, f.coeff m ∈ F) (P : Fin n → Kb)
    (hP : ∀ f ∈ S, MvPolynomial.eval P f = 0) :
    (insepDeg F P : ℕ∞) ≤ Module.length (Localization.AtPrime (pointIdeal P))
      (Localization.AtPrime (pointIdeal P) ⧸ Ideal.map (algebraMap (MvPolynomial (Fin n) Kb)
        (Localization.AtPrime (pointIdeal P))) (Ideal.span S)) :=
  InsepLength.insepDeg_le_length F S hSF P hP


/-! ### Fields of definition (helpers for `exists_defField`) -/

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The coefficients of `e_G` lie in a good field (normalized product: `φ_i = ψ_{λ(i)}`). -/
theorem coeff_expSeries_mem (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (i : Fin G.n) (m : Fin G.n →₀ ℕ) :
    MvPowerSeries.coeff m (G.expSeries Kb i) ∈ K := by
  classical
  change (if h : ∃ k, m = Finsupp.single i ((G.φ i).Q0 ^ k) then
    G.expCoeffC Kb i (Nat.find h) else 0) ∈ K
  split_ifs with h
  · change algebraMap Kb Kb ((G.φ i).expCoeff _) ∈ K
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    refine x0b_expCoeff_mem (G.φ i) K.toSubfield (K.algebraMap_mem RatFunc.X) (fun j => ?_) _
    rw [hG.2 i]
    exact hK.2.1 _ j
  · exact K.zero_mem

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The endomorphism fields lie in a good field. -/
theorem E_le (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (lam : Fin G.cd.ℓ) :
    G.E lam ≤ K := by
  rw [ProdModule.E, endField, IntermediateField.adjoin_le_iff]
  rintro _ ⟨b, hb, rfl⟩
  exact hK.2.2 lam b hb 0

/-- `f ∈ I(H_R)` iff `f(e_G(w)) ∈ (ℓ_c : c ∈ R)`. -/
theorem mem_vanishingIdeal_specialSet_iff (hG : IsNormalized G) (R : G.RelSys)
    (f : MvPolynomial (Fin G.n) Kb) :
    f ∈ MvPolynomial.vanishingIdeal Kb (R.specialSet Kb) ↔
      MvPolynomial.aeval (G.expSeries Kb) f ∈ linIdeal G R := by
  constructor
  · intro hf
    apply germIdeal_le_linIdeal G hG R
    rw [Intrinsic.germIdeal_eq]
    exact Ideal.subset_span ⟨f, hf, rfl⟩
  · intro hf
    rw [SpecialGeneric.vanishingIdeal_specialSet]
    refine (Submodule.mem_iInf _).2 fun 𝔭 => ?_
    obtain ⟨𝔭, hp, hsat⟩ := 𝔭
    rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, Intrinsic.eval_eS_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    refine (Ideal.span_le.2 ?_) hf
    rintro _ ⟨lam, c, hc, rfl⟩
    rw [RelSys.Sat, FormalCriterion.mem_subspace_iff] at hsat
    have h := FormalCriterion.map_form_nu G (Ideal.Quotient.mk 𝔭) (fun _ => rfl) lam c
      (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb))
    rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, h]
    exact hsat lam c hc

set_option synthInstance.maxHeartbeats 400000 in
/-- **`I(H_R)` is generated over a good field `K`.** The forms `ℓ_c(β w)` have coefficients in
`K` and `e_G` is defined over `K`, so `LinearDescent.mem_span_rational` applies. -/
theorem vanishingIdeal_specialSet_eq_span (hG : IsNormalized G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (R : G.RelSys) :
    MvPolynomial.vanishingIdeal Kb (R.specialSet Kb) = Ideal.span
      {f | f ∈ MvPolynomial.vanishingIdeal Kb (R.specialSet Kb) ∧ ∀ m, f.coeff m ∈ K} := by
  classical
  refine le_antisymm (fun f hf => ?_) (Ideal.span_le.2 fun f hf => hf.1)
  let expK : Fin G.n → MvPowerSeries (Fin G.n) K := fun i m =>
    ⟨MvPowerSeries.coeff m (G.expSeries Kb i), coeff_expSeries_mem G hG K hK i m⟩
  have hexpK : ∀ i, MvPowerSeries.map (algebraMap K Kb) (expK i) = G.expSeries Kb i := by
    intro i
    ext m
    rw [MvPowerSeries.coeff_map]
    rfl
  set Sgen : Set (MvPowerSeries (Fin G.n) Kb) := {g | ∃ (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam), c ∈ R.R lam ∧ g = G.form (MvPowerSeries (Fin G.n) Kb) lam c
      (G.nu (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb)))} with hSgen
  set Sk : Set (MvPowerSeries (Fin G.n) K) :=
    {g | MvPowerSeries.map (algebraMap K Kb) g ∈ Sgen} with hSkdef
  have hgen : ∀ (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam),
      ∃ gK : MvPowerSeries (Fin G.n) K,
        gK ∈ Submodule.span K (Set.range (MvPowerSeries.X (σ := Fin G.n) (R := K))) ∧
        MvPowerSeries.map (algebraMap K Kb) gK = G.form (MvPowerSeries (Fin G.n) Kb) lam c
          (G.nu (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb))) := by
    intro lam c
    have hmem : ∀ i : G.Idx lam, (c i : Kb) * G.β i.1 ∈ K := fun i =>
      mul_mem (E_le G K hK lam (c i).2) (by
        have h := QuotientProof.beta_mem_endDiffs G hG i.1
        obtain ⟨b, hb, hb0⟩ := h
        rw [← hb0]
        exact hK.2.2 _ b hb 0)
    refine ⟨∑ i : G.Idx lam, (⟨_, hmem i⟩ : K) • MvPowerSeries.X i.1,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩),
      ?_⟩
    rw [FormalCriterion.form_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPowerSeries.smul_eq_C_mul, RingHom.map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X,
      ProdModule.nu, hG.1 i.1, pow_one, ← mul_assoc, ← RingHom.map_mul]
    rfl
  have himg : MvPowerSeries.map (algebraMap K Kb) '' Sk = Sgen := by
    ext g
    constructor
    · rintro ⟨g', hg', rfl⟩
      exact hg'
    · rintro ⟨lam, c, hc, rfl⟩
      obtain ⟨gK, -, hgK⟩ := hgen lam c
      exact ⟨gK, ⟨lam, c, hc, hgK⟩, hgK⟩
  have hSk : Sk ⊆ (Submodule.span K (Set.range (MvPowerSeries.X (σ := Fin G.n) (R := K))) :
      Set (MvPowerSeries (Fin G.n) K)) := by
    rintro g ⟨lam, c, -, hg⟩
    obtain ⟨gK, hspan, hgK⟩ := hgen lam c
    have : g = gK := by
      ext m
      have h2 := congrArg (MvPowerSeries.coeff m) (hg.trans hgK.symm)
      rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at h2
      exact h2
    rw [this]
    exact hspan
  have hlin : linIdeal G R = Ideal.span (MvPowerSeries.map (algebraMap K Kb) '' Sk) := by
    rw [himg]
    rfl
  have hΦ : ∀ g : MvPolynomial (Fin G.n) K,
      (MvPolynomial.aeval (G.expSeries Kb)).toLinearMap (MvPolynomial.map (algebraMap K Kb) g) =
        MvPowerSeries.map (algebraMap K Kb) (MvPolynomial.aeval expK g) := by
    intro g
    rw [AlgHom.toLinearMap_apply, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
    congr 1
    · ext a
      simp [MvPowerSeries.algebraMap_apply]
  have hf' : (MvPolynomial.aeval (G.expSeries Kb)).toLinearMap f ∈
      Ideal.span (MvPowerSeries.map (algebraMap K Kb) '' Sk) := by
    rw [← hlin]
    exact (mem_vanishingIdeal_specialSet_iff G hG R f).1 hf
  have h := LinearDescent.mem_span_rational (k := K) (Ω := Kb)
    (fun g => MvPolynomial.aeval expK g) _ hΦ Sk hSk f hf'
  refine Ideal.span_mono ?_ h
  rintro p ⟨hp1, hp2⟩
  refine ⟨(mem_vanishingIdeal_specialSet_iff G hG R p).2 (hlin ▸ hp1), fun m => ?_⟩
  obtain ⟨a, ha⟩ := hp2 m
  rw [← ha]
  exact a.2

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Polynomials with coefficients in `F` form the range of `map (F → k̄)`. -/
theorem mem_range_map_iff {n : ℕ} (F : IntermediateField (RatFunc Fq) Kb)
    (p : MvPolynomial (Fin n) Kb) :
    p ∈ (MvPolynomial.map (σ := Fin n) (algebraMap F Kb)).range ↔ ∀ m, p.coeff m ∈ F := by
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h m
    by_cases hm : p.coeff m = 0
    · rw [hm]; exact F.zero_mem
    · obtain ⟨a, ha⟩ := h (MvPolynomial.coeff_mem_coeffs m hm)
      rw [← ha]; exact a.2
  · intro h c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, h m⟩, rfl⟩

set_option synthInstance.maxHeartbeats 400000 in
omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Translating by a point with coordinates in `F` preserves polynomials over `F`. -/
theorem coeff_shift_mem {n : ℕ} (F : IntermediateField (RatFunc Fq) Kb) (t : Fin n → Kb)
    (ht : ∀ i, t i ∈ F) (p : MvPolynomial (Fin n) Kb) (hp : ∀ m, p.coeff m ∈ F) :
    ∀ m, (GermRegular.shift t p).coeff m ∈ F := by
  rw [← mem_range_map_iff]
  obtain ⟨q, rfl⟩ := (mem_range_map_iff F p).2 hp
  clear hp
  change MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (t i))
    (MvPolynomial.map (algebraMap F Kb) q) ∈ _
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, by simp⟩
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    refine mul_mem hp ⟨MvPolynomial.X i - MvPolynomial.C ⟨t i, ht i⟩, ?_⟩
    simp

/-- `I(t + H) = shift_t(I(H))` for `I(H)` spanned by `T`. -/
theorem vanishingIdeal_transl_eq_span {n : ℕ} (t : Fin n → Kb) (X : Set (Fin n → Kb))
    (T : Set (MvPolynomial (Fin n) Kb)) (hT : MvPolynomial.vanishingIdeal Kb X = Ideal.span T) :
    MvPolynomial.vanishingIdeal Kb (transl t X) = Ideal.span (GermRegular.shift t '' T) := by
  rw [ALProof.vanishingIdeal_transl]
  apply le_antisymm
  · intro f hf
    rw [Ideal.mem_comap, hT] at hf
    have h := Ideal.mem_map_of_mem (GermRegular.shift t) hf
    rw [Ideal.map_span] at h
    convert h using 1
    change f = GermRegular.shift t ((GermRegular.shift t).symm f)
    rw [AlgEquiv.apply_symm_apply]
  · rw [Ideal.span_le]
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, hT]
    change (GermRegular.shift t).symm (GermRegular.shift t p) ∈ _
    rw [AlgEquiv.symm_apply_apply]
    exact Ideal.subset_span hp

/-- **Field of definition of `V ∩ (t + H_R)`** (proof of `cor:insep`, field theory; PROVED).
Let `I_V = (g_1, …, g_r)` (Hilbert basis theorem), `L = K(coefficients of the g_j)` (finite over
`K`) and `c = [L : K]`. For torsion `t` put `F = K(t)(L)`. `I_{H_R}` is generated over `K`
(`vanishingIdeal_specialSet_eq_span`: `f ∈ I(H_R)` iff `f(e_G(w)) ∈ (ℓ_c(β w))`, the forms and
`e_G` are defined over `K`, and `LinearDescent.mem_span_rational`), so `I_{t+H_R}` is generated
over `K(t) ⊆ F`. The `t_i` are separable over `K` (`ZL16.isSeparable_of_torsion`), so
`[K(x) : K]_insep ≤ [L : K] [F(x) : F]_insep` (`InsepTower.insep_le_mul`). -/
theorem exists_defField (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) :
    ∃ c : ℕ, ∀ (t : Fin G.n → Kb) (R : G.RelSys), IsTorsion G Kb t →
      ∃ (F : IntermediateField (RatFunc Fq) Kb) (S : Set (MvPolynomial (Fin G.n) Kb)),
        (∀ x : Fin G.n → Kb, insepDeg K x ≤ c * insepDeg F x) ∧ (∀ f ∈ S, ∀ m, f.coeff m ∈ F) ∧
        MvPolynomial.vanishingIdeal Kb V ⊔
          MvPolynomial.vanishingIdeal Kb (transl t (R.specialSet Kb)) = Ideal.span S := by
  classical
  obtain ⟨sV, hsV⟩ := IsNoetherian.noetherian (MvPolynomial.vanishingIdeal Kb V)
  set Cset : Set Kb := ⋃ f ∈ sV, (f.coeffs : Set Kb) with hCset
  haveI : Finite Cset :=
    (sV.finite_toSet.biUnion fun f _ => f.coeffs.finite_toSet).to_subtype
  haveI : Algebra.IsAlgebraic K Kb := Algebra.IsAlgebraic.tower_top (K := RatFunc Fq) K
  set Lk : IntermediateField K Kb := IntermediateField.adjoin K Cset
  haveI : FiniteDimensional K Lk := IntermediateField.finiteDimensional_adjoin fun _ _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := K) _).isIntegral
  refine ⟨Module.finrank K Lk, fun t R ht => ?_⟩
  obtain ⟨a, ha, hPhi⟩ := ht
  have hsep : ∀ i, IsSeparable K (t i) := fun i =>
    ZL16.isSeparable_of_torsion (G.φ i) K (fun j => by rw [hG.2 i]; exact hK.2.1 _ j) a ha (t i)
      (congrFun hPhi i)
  set Ks : IntermediateField K Kb := IntermediateField.adjoin K (Set.range t)
  set Fk : IntermediateField Ks Kb := IntermediateField.adjoin Ks (Lk : Set Kb)
  set F : IntermediateField (RatFunc Fq) Kb := (Fk.restrictScalars K).restrictScalars (RatFunc Fq)
  have hmemF : ∀ y, y ∈ F ↔ y ∈ Fk := fun y => Iff.rfl
  have hKF : ∀ y ∈ K, y ∈ F := fun y hy => (hmemF y).2
    (Fk.algebraMap_mem (algebraMap K Ks ⟨y, hy⟩))
  have htF : ∀ i, t i ∈ F := fun i => (hmemF _).2
    (Fk.algebraMap_mem ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩)
  have hCF : ∀ y ∈ Cset, y ∈ F := fun y hy => (hmemF y).2
    (IntermediateField.subset_adjoin Ks (Lk : Set Kb) (IntermediateField.subset_adjoin K _ hy))
  set T := {f | f ∈ MvPolynomial.vanishingIdeal Kb (R.specialSet Kb) ∧ ∀ m, f.coeff m ∈ K}
  refine ⟨F, (sV : Set (MvPolynomial (Fin G.n) Kb)) ∪ GermRegular.shift t '' T, ?_, ?_, ?_⟩
  · intro x
    exact InsepTower.insep_le_mul Lk t hsep x
  · rintro f (hf | ⟨p, hp, rfl⟩) m
    · by_cases hm : f.coeff m = 0
      · rw [hm]; exact F.zero_mem
      · exact hCF _ (Set.mem_biUnion hf (MvPolynomial.coeff_mem_coeffs m hm))
    · exact coeff_shift_mem F t htF p (fun m => hKF _ (hp.2 m)) m
  · rw [Ideal.span_union, vanishingIdeal_transl_eq_span t _ T
      (vanishingIdeal_specialSet_eq_span G hG K hK R)]
    congr 1
    exact hsV.symm

/-- **Proof of `cor:insep`, field-theoretic part.** `c` is the inseparable degree of a finite
extension of `K` over which `I_V` is generated. -/
theorem insepDeg_le_mul_localMult (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) :
    ∃ c : ℕ, ∀ P ∈ V, ∀ (t : Fin G.n → Kb) (R : G.RelSys), IsTorsion G Kb t →
      P ∈ transl t (R.specialSet Kb) →
      IsIsolatedIn G Kb P (V ∩ transl P (R.specialSet Kb)) →
      (insepDeg K P : ℕ∞) ≤ c * localMult V (transl P (R.specialSet Kb)) P := by
  obtain ⟨c, hc⟩ := exists_defField G hG K hK V hV hVK
  refine ⟨c, fun P hPV t R ht hPt _ => ?_⟩
  obtain ⟨F, S, hFx, hSF, hIS⟩ := hc t R ht
  have hsg : IsAlgSubgroup (R.specialSet Kb) :=
    (SpecialGeneric.special_isConnAlgSubgroup_aux Kb R).1.1
  have heq : transl P (R.specialSet Kb) = transl t (R.specialSet Kb) :=
    WeakCIT.transl_eq_of_mem hsg hPt
  have hzero : ∀ f ∈ S, MvPolynomial.eval P f = 0 := by
    intro f hf
    have h1 : f ∈ Ideal.span S := Ideal.subset_span hf
    rw [← hIS] at h1
    have hle : MvPolynomial.vanishingIdeal Kb V ⊔
        MvPolynomial.vanishingIdeal Kb (transl t (R.specialSet Kb)) ≤
        MvPolynomial.vanishingIdeal Kb {P} :=
      sup_le (MvPolynomial.vanishingIdeal_anti_mono (Set.singleton_subset_iff.2 hPV))
        (MvPolynomial.vanishingIdeal_anti_mono (Set.singleton_subset_iff.2 hPt))
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff P f).1 (hle h1)
  have hA := insepDeg_le_length_of_definedOver F S hSF P hzero
  unfold localMult
  rw [heq, hIS]
  calc (insepDeg K P : ℕ∞) ≤ ((c * insepDeg F P : ℕ) : ℕ∞) := by exact_mod_cast hFx P
    _ = (c : ℕ∞) * (insepDeg F P : ℕ∞) := by push_cast; rfl
    _ ≤ _ := mul_le_mul_right hA _

/-! ### Proved reductions -/

open OptimalProofs in
/-- **`lem:isolation` without `⟨x⟩`.** An optimal point `x` of `V` lies in a torsion translate
`t + H_R` with `dim H_R = dim ⟨x⟩`, and is isolated in `V ∩ (t + H_R)`. -/
theorem optimal_isolated {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (V : Set (Fin G.n → C)) {x : Fin G.n → C} (hx : x ∈ optimalPoints G C V) :
    ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ x ∈ transl t (R.specialSet C) ∧
      IsIsolatedIn G C x (V ∩ transl t (R.specialSet C)) := by
  obtain ⟨t, R, ht, hd, hsub⟩ := specialDim_spec G {x}
  have hxS : x ∈ transl t (R.specialSet C) := hsub rfl
  refine ⟨t, R, ht, hxS, ⟨hx.2.1 rfl, hxS⟩, fun Z hZ hxZ hZS => ?_⟩
  by_contra hne
  have h := hx.2.2 Z hZ (Set.singleton_subset_iff.2 hxZ) (hZS.trans Set.inter_subset_left) hne
  have hsd : specialDim G C Z ≤ specialDim G C {x} := by
    rw [← hd]
    exact specialDim_le G ht (hZS.trans Set.inter_subset_right)
  obtain ⟨dZ, hdZ, -⟩ := dimNat G hZ
  obtain ⟨dW, hdW, -⟩ := dimNat G hx.1
  have hmono := varDim_mono (Set.singleton_subset_iff.2 hxZ)
  rw [hdZ, hdW] at h hmono
  have h' : specialDim G C {x} + dZ < specialDim G C Z + dW := by exact_mod_cast h
  have hmono' : dW ≤ dZ := by exact_mod_cast hmono
  omega

end Multiplicity

open Multiplicity

section Galois

variable (G : ProdModule Fq Kb)

/-- **`lem:multiplicity`.** -/
theorem multiplicity_bound_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) :
    ∃ N₀ : ℕ, ∀ P ∈ V, ∀ R : G.RelSys,
      IsIsolatedIn G Kb P (V ∩ transl P (R.specialSet Kb)) →
        localMult V (transl P (R.specialSet Kb)) P ≤ N₀ := by
  obtain ⟨M₀, hM₀⟩ := formalColength_uniform G hP hT hG V hV
  refine ⟨M₀, fun P hPV R hiso => ?_⟩
  have hfin := localMult_lt_top_of_isolated G V hV P R hiso
  rw [localMult_eq_formalColength G hP hT hG V hV P hPV R] at hfin ⊢
  exact hM₀ P hPV R hfin

/-- **`cor:insep`.** -/
theorem insep_bound_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) :
    ∃ N₀ : ℕ, ∀ P ∈ optimalPoints G Kb V, insepDeg K P ≤ N₀ := by
  obtain ⟨N₀, hN₀⟩ := multiplicity_bound_proof G hP hT hG hmax K hK V hV hVK
  obtain ⟨c, hc⟩ := insepDeg_le_mul_localMult G hP hT hG hmax K hK V hV hVK
  refine ⟨c * N₀, fun P hPopt => ?_⟩
  obtain ⟨t, R, ht, hPt, hiso⟩ := optimal_isolated G V hPopt
  have hsg : IsAlgSubgroup (R.specialSet Kb) :=
    (SpecialGeneric.special_isConnAlgSubgroup_aux Kb R).1.1
  have heq : transl P (R.specialSet Kb) = transl t (R.specialSet Kb) :=
    WeakCIT.transl_eq_of_mem hsg hPt
  rw [← heq] at hiso
  have hPV : P ∈ V := hPopt.2.1 rfl
  have h1 := hc P hPV t R ht hPt hiso
  have h2 := hN₀ P hPV R hiso
  have h3 : (insepDeg K P : ℕ∞) ≤ ((c * N₀ : ℕ) : ℕ∞) := by
    refine h1.trans ?_
    push_cast
    exact mul_le_mul_right h2 _
  exact_mod_cast h3

end Galois

end

end ZilberPinkLowDim
