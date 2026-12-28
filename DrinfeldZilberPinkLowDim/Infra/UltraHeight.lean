module

public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.Ultraproduct
public import DrinfeldZilberPinkLowDim.Infra.SkewLaurent
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.FieldTheory.Perfect

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Ultrapowers with normalized heights and the completed space

Infrastructure for `ssec:ultra` of *The Zilber-Pink Conjecture for Drinfeld Modules in Low
Dimension* (`sec:ML`), task ZL-21.

The lab's ultraproduct is the hand-rolled `WeakZilberPink.Ultraproduct U K = (∏ K_i)/U`
(`WeakZilberPink/Infra/Ultraproduct.lean`), with Łoś for quantifier-free formulas
(`Ultraproduct.holds_mk_iff`) and algebraic closedness (`Ultraproduct.isAlgClosed`). Mathlib's
`FirstOrder.Language.Ultraproduct` is not needed (route decision R1 of
`goals/weak-zilber-pink/INFRA.md`). This file adds, for an ultrapower `𝒦 = X^ℕ/U` of a field `X`
with a height `h : X → ℝ` and a normalizing sequence `M_n`:

* `Ultraproduct.charP`: an ultraproduct of fields of characteristic `p` has characteristic `p`
  (proved); then `𝒦` is perfect when it is algebraically closed (Mathlib).
* `seqHt h M U a = lim_U h(a_n)/M_n ∈ [0, ∞]` (`Filter.limsup` along the ultrafilter, which is the
  ultrafilter limit in the compact space `[0, ∞]`; negative quotients are truncated at `0`, which
  does not matter for nonnegative heights).
* `frakH h M U x`, the manuscript's `𝔥(x)` on `𝒦`, with `frakH_mk` (`𝔥([a]) = seqHt a`, proved).
* `Fb`, `F0`: the sets `{𝔥 < ∞}` and `{𝔥 = 0}`.
* `truncApply R N x = ∑_{-N ≤ k ≤ N} R_k τ_0^k(x)` for a skew Laurent series `R ∈ 𝒦((τ_0^{-1}))`
  (twist `s`, in the application the `p`-Frobenius `frobeniusEquiv 𝒦 p`), the partial sums defining
  the action of `𝕃` on `\widehat{𝓜}`.
* `IsZeroInCompletion`, `TendstoInCompletion`: the statements `R[x] = 0` and `[v_N] → R[x]` in
  `\widehat{𝓜}`, expressed through `𝔥` and the partial sums. For `x` with `𝔥(x_j) < ∞` and `R`
  with coefficients in `F_0`, the element `R[x]` of `\widehat{𝓜}` is the limit of the classes of
  the partial sums (manuscript: "A monomial `cτ_0^j` with `c ∈ F_0` acts with Lipschitz constant
  `p^j`, so `\widehat{𝓜}` is a left module over `𝕃`"), and `d([a],[b]) = 𝔥(a - b)`, so these
  predicates say exactly `R[x] = 0`, resp. `[v_N] → R[x]`, without building the completion.
-/

namespace ZilberPinkLowDim

noncomputable section

open Filter WeakZilberPink

open scoped ENNReal Topology

section CharP

variable {ι : Type*} (U : Ultrafilter ι) (K : ι → Type*) [∀ i, Field (K i)]

/-- An ultraproduct of fields of characteristic `p` has characteristic `p`. -/
theorem Ultraproduct.charP (p : ℕ) [∀ i, CharP (K i) p] : CharP (Ultraproduct U K) p := by
  refine ⟨fun n => ?_⟩
  have : ((n : ℕ) : Ultraproduct U K) = Ultraproduct.mk U K (fun _ => (n : _)) := by
    rw [← map_natCast (Ultraproduct.mk U K) n]; rfl
  rw [this, Ultraproduct.mk_eq_zero_iff]
  simp only [CharP.cast_eq_zero_iff (K _) p]
  exact eventually_const

end CharP

section Height

variable {X : Type*} [Field X] (h : X → ℝ) (M : ℕ → ℝ) (U : Ultrafilter ℕ)

/-- The ultrapower `𝒦 = X^ℕ / U`. -/
abbrev UPow (X : Type*) [Field X] (U : Ultrafilter ℕ) : Type _ := Ultraproduct U (fun _ : ℕ => X)

instance UPow.charP (p : ℕ) [CharP X p] : CharP (UPow X U) p := Ultraproduct.charP U _ p

instance UPow.isAlgClosed [IsAlgClosed X] : IsAlgClosed (UPow X U) := Ultraproduct.isAlgClosed

/-- The elements of `𝒦` represented by sequences that lie in `S` for `U`-almost all `n` (the
ultrapower `S^*` of a subset `S ⊆ X`, e.g. `K^*`, `(K^sep)^*`, `Λ_j^*`). -/
def upowOf (S : Set X) : Set (UPow X U) :=
  {x | ∃ a : ℕ → X, x = Ultraproduct.mk U _ a ∧ ∀ᶠ n in (U : Filter ℕ), a n ∈ S}

/-- `lim_U h(a_n) / M_n ∈ [0, ∞]` for a sequence `a`. -/
def seqHt (a : ℕ → X) : ℝ≥0∞ :=
  limsup (fun n => ENNReal.ofReal (h (a n) / M n)) (U : Filter ℕ)

omit [Field X] in
theorem seqHt_congr {a b : ℕ → X} (hab : ∀ᶠ n in (U : Filter ℕ), a n = b n) :
    seqHt h M U a = seqHt h M U b :=
  limsup_congr (by filter_upwards [hab] with n hn; rw [hn])

/-- **The normalized height `𝔥` on `𝒦`** (`ssec:ultra`): `𝔥([a]) = lim_U h(a_n)/M_n`. -/
def frakH (x : UPow X U) : ℝ≥0∞ :=
  seqHt h M U (Classical.choose (Ultraproduct.mk_surjective (U := U) (K := fun _ : ℕ => X) x))

theorem frakH_mk (a : ℕ → X) : frakH h M U (Ultraproduct.mk U _ a) = seqHt h M U a := by
  unfold frakH
  apply seqHt_congr
  have := Classical.choose_spec (Ultraproduct.mk_surjective (U := U) (K := fun _ : ℕ => X)
    (Ultraproduct.mk U _ a))
  exact Ultraproduct.mk_eq_mk_iff.1 this

/-- `F_b = {𝔥 < ∞}`. -/
def Fb : Set (UPow X U) := {x | frakH h M U x < ⊤}

/-- `F_0 = {𝔥 = 0}`. -/
def F0 : Set (UPow X U) := {x | frakH h M U x = 0}

/-- The diagonal embedding `X → 𝒦`. -/
def diag (c : X) : UPow X U := Ultraproduct.mk U _ (fun _ => c)

end Height

section Action

variable {𝒦 : Type*} [Field 𝒦] {s : RingAut 𝒦}

/-- The partial sum `∑_{-N ≤ k ≤ N} R_k s^k(x)` of the action of `R ∈ 𝒦((τ_0^{-1}))_s` on `x`. -/
def truncApply (R : SkewLaurent s) (N : ℕ) (x : 𝒦) : 𝒦 :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, R.coeff k * (s ^ k) x

/-- The partial sums of a row `R ∈ 𝕃^g` applied to `x ∈ 𝒦^g`. -/
def truncApplyRow {g : ℕ} (R : Fin g → SkewLaurent s) (N : ℕ) (x : Fin g → 𝒦) : 𝒦 :=
  ∑ j, truncApply (R j) N (x j)

variable {X : Type*} [Field X] (h : X → ℝ) (M : ℕ → ℝ) (U : Ultrafilter ℕ)

/-- `R[x] = 0` in `\widehat{𝓜}`: `𝔥` of the partial sums tends to `0`. -/
def IsZeroInCompletion {s : RingAut (UPow X U)} {g : ℕ} (R : Fin g → SkewLaurent s)
    (x : Fin g → UPow X U) : Prop :=
  Tendsto (fun N => frakH h M U (truncApplyRow R N x)) atTop (𝓝 0)

/-- `[v_N] → R[x]` in `\widehat{𝓜}`: `𝔥(v_N - (partial sum)_{N'})` is small for large `N, N'`. -/
def TendstoInCompletion {s : RingAut (UPow X U)} {g : ℕ} (v : ℕ → UPow X U)
    (R : Fin g → SkewLaurent s) (x : Fin g → UPow X U) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ N' ≥ N₀,
    frakH h M U (v N - truncApplyRow R N' x) < ε

end Action

end

end ZilberPinkLowDim
