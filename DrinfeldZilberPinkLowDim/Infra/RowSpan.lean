module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Card

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Row spaces over a division ring stable under a diagonal representation

Abstract linear algebra behind paragraphs two and three of the proof of `prop:algind`
(*The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, `sec:ML`):

"Let `U ⊆ 𝕃^g` be the left `𝕃`-span of the rows `Q(D_σ-1)`. Every row of `U` kills `[x]`, and
`Q(D_σ-1)D_η = Q(D_{ση}-1)-Q(D_η-1)`, so `U` is stable under right multiplication by every `D_η`.
Take the reduced echelon basis of `U`. First, `Q ∈ U`. Indeed, reducing `Q` against `U` leaves a row
`β` supported on the non-pivot columns, and `β(D_σ-1) ∈ U` is supported there too, hence `0`. Since
each `ρ_j` is nontrivial on `W''`, `β = 0`. Next, the echelon rows intertwine. For an echelon row
`R` with pivot `i`, the row `RD_σ-ρ_i(σ)R ∈ U` vanishes on all pivot columns, so it is `0`, that is
`R_jρ_j(σ) = ρ_i(σ)R_j`. By Lemma `lem:intertwiner`, `R_jΦ_j = Φ_iR_j`, so `R𝐓 = Φ_iR ∈ U`. Hence
`U` is stable under `𝐓`, `Q𝐓^m[x] = 0` for all `m ≥ 0`."

Setting: a division ring `D` (the manuscript's ambient `𝒦((τ_0^{-1}))`) and a subring `S` closed
under inverses (the manuscript's `𝕃 = F_0((τ_0^{-1}))`). `U` is the left `S`-span of the rows
`Q(D_σ - 1)` (`InSpan`). The reduced echelon basis is used only through its defining properties:
a set `P` of pivot columns and rows `E_i ∈ U` (`i ∈ P`) with `E_i` equal to the unit vector `e_i`
on `P`, such that an element of `U` vanishing on `P` is `0` (`exists_pivots`). "Kills `[x]`" is an
abstract predicate `Good`, closed under addition and left multiplication by `S`.

Author: `opus-zpl-s9n` (2026-12-26).
-/

namespace ZilberPinkLowDim.RowSpan

variable {D : Type*} [DivisionRing D] (S : Subring D) {g : ℕ}

/-- The left `S`-span of a set of rows. -/
inductive InSpan (gens : Set (Fin g → D)) : (Fin g → D) → Prop
  | gen {v : Fin g → D} : v ∈ gens → InSpan gens v
  | zero : InSpan gens 0
  | add {u v : Fin g → D} : InSpan gens u → InSpan gens v → InSpan gens (u + v)
  | smul {c : D} {v : Fin g → D} : c ∈ S → InSpan gens v → InSpan gens (fun j => c * v j)

variable {S}

theorem InSpan.neg {gens : Set (Fin g → D)} {v : Fin g → D} (h : InSpan S gens v) :
    InSpan S gens (-v) := by
  have := InSpan.smul (S := S) (c := -1) (S.neg_mem S.one_mem) h
  convert this using 1
  funext j; simp

theorem InSpan.sub {gens : Set (Fin g → D)} {u v : Fin g → D} (hu : InSpan S gens u)
    (hv : InSpan S gens v) : InSpan S gens (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem InSpan.sum {gens : Set (Fin g → D)} {ι : Type*} (s : Finset ι) (v : ι → Fin g → D)
    (h : ∀ i ∈ s, InSpan S gens (v i)) : InSpan S gens (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InSpan.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem InSpan.mem {gens : Set (Fin g → D)} (hgens : ∀ v ∈ gens, ∀ j, v j ∈ S) {v : Fin g → D}
    (h : InSpan S gens v) : ∀ j, v j ∈ S := by
  induction h with
  | gen hv => exact hgens _ hv
  | zero => intro j; exact S.zero_mem
  | add _ _ ihu ihv => intro j; exact S.add_mem (ihu j) (ihv j)
  | smul hc _ ih => intro j; exact S.mul_mem hc (ih j)

/-- Right multiplication of a row by a diagonal matrix. -/
def rmul (v : Fin g → D) (d : Fin g → D) : Fin g → D := fun j => v j * d j

theorem rmul_add (u v d : Fin g → D) : rmul (u + v) d = rmul u d + rmul v d := by
  funext j; simp [rmul, add_mul]

theorem rmul_smul (c : D) (v d : Fin g → D) :
    rmul (fun j => c * v j) d = fun j => c * rmul v d j := by
  funext j; simp [rmul, mul_assoc]

theorem rmul_sum {ι : Type*} (s : Finset ι) (v : ι → Fin g → D) (d : Fin g → D) :
    rmul (∑ i ∈ s, v i) d = ∑ i ∈ s, rmul (v i) d := by
  funext j; simp only [rmul, Finset.sum_apply, Finset.sum_mul]

/-- A set `U` stable under a right multiplication `r` that is additive and commutes with left
scalar multiplication: it suffices to check generators. -/
theorem InSpan.rmul_of_gens {gens : Set (Fin g → D)} (d : Fin g → D)
    (hg : ∀ v ∈ gens, InSpan S gens (rmul v d)) {v : Fin g → D} (h : InSpan S gens v) :
    InSpan S gens (rmul v d) := by
  induction h with
  | gen hv => exact hg _ hv
  | zero => convert (InSpan.zero : InSpan S gens 0) using 1; funext j; simp [rmul]
  | add _ _ ihu ihv => rw [rmul_add]; exact ihu.add ihv
  | smul hc _ ih => rw [rmul_smul]; exact InSpan.smul hc ih

/-- **Pivot columns** (the reduced echelon basis of `U`). For an additive set `U` of rows with
entries in `S`, closed under left multiplication by `S`, there are pivot columns `P` and rows
`E_i ∈ U`, `i ∈ P`, with `(E_i)_k = δ_{ik}` for `k ∈ P`, such that an element of `U` vanishing on
`P` is `0`. -/
theorem exists_pivots (hinv : ∀ c ∈ S, c⁻¹ ∈ S) (U : (Fin g → D) → Prop) (h0 : U 0)
    (hadd : ∀ u v, U u → U v → U (u + v)) (hsmul : ∀ c ∈ S, ∀ v, U v → U (fun j => c * v j))
    (hS : ∀ v, U v → ∀ j, v j ∈ S) :
    ∃ (P : Finset (Fin g)) (E : Fin g → Fin g → D),
      (∀ i ∈ P, U (E i) ∧ ∀ k ∈ P, E i k = if k = i then 1 else 0) ∧
      ∀ u, U u → (∀ k ∈ P, u k = 0) → u = 0 := by
  classical
  -- `P` is "surjective" if every `S`-valued vector on `P` is the restriction of an element of `U`.
  let Surj : Finset (Fin g) → Prop := fun P =>
    ∀ v : Fin g → D, (∀ k, v k ∈ S) → ∃ u, U u ∧ ∀ k ∈ P, u k = v k
  have hsurj0 : Surj ∅ := fun v _ => ⟨0, h0, by simp⟩
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Surj) Finset.card
    ⟨∅, by simpa using hsurj0⟩
  rw [Finset.mem_filter] at hP
  have hPs : Surj P := hP.2
  have hE : ∀ i, ∃ u, U u ∧ ∀ k ∈ P, u k = (if k = i then 1 else 0) := fun i =>
    hPs _ (fun k => by split_ifs; exacts [S.one_mem, S.zero_mem])
  choose E hEU hEP using hE
  refine ⟨P, E, fun i _ => ⟨hEU i, hEP i⟩, ?_⟩
  intro u hu hP0
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hjP : j ∉ P := fun h => hj (hP0 j h)
  have hins : Surj (insert j P) := by
    intro v hv
    obtain ⟨u', hu', hu'P⟩ := hPs v hv
    have ht : (v j - u' j) * (u j)⁻¹ ∈ S :=
      S.mul_mem (S.sub_mem (hv j) (hS _ hu' j)) (hinv _ (hS _ hu j))
    refine ⟨u' + fun k => (v j - u' j) * (u j)⁻¹ * u k, hadd _ _ hu' (hsmul _ ht u hu), ?_⟩
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simp [mul_assoc, inv_mul_cancel₀ hj]
    · simp [hP0 k hk, hu'P k hk]
  have hc := hmax (insert j P) (by simp [hins])
  rw [Finset.card_insert_of_notMem hjP] at hc
  omega

/-- **`U 𝐓 ⊆ U` and `Q ∈ U`, hence `Q 𝐓^m` kills `[x]`** (proof of `prop:algind`, paragraphs two
and three). `W` is the group `W''` (as a predicate `Wp` on a type), `ρ j σ` the entries of `D_σ`,
`Φ j` those of `𝐓`. Hypotheses: `ρ` is multiplicative on `W''` (`hmul`, used for
`Q(D_σ-1)D_η = Q(D_{ση}-1)-Q(D_η-1)`), each `ρ_j` is nontrivial on `W''` (`hnt`), and
`lem:intertwiner` (`hint`). `Good` is "kills `[x]`". -/
theorem good_pow (hinv : ∀ c ∈ S, c⁻¹ ∈ S) {W : Type*} (Wp : W → Prop) (ρ : Fin g → W → D)
    (Φ Q : Fin g → D) (hQS : ∀ j, Q j ∈ S) (hρS : ∀ j σ, Wp σ → ρ j σ ∈ S) (hΦS : ∀ j, Φ j ∈ S)
    (hmul : ∀ σ η, Wp σ → Wp η → ∃ ζ, Wp ζ ∧ ∀ j, ρ j ζ = ρ j σ * ρ j η)
    (hnt : ∀ j, ∃ σ, Wp σ ∧ ρ j σ ≠ 1)
    (hint : ∀ i j (R : D), R ≠ 0 → (∀ σ, Wp σ → R * ρ j σ = ρ i σ * R) → R * Φ j = Φ i * R)
    (Good : (Fin g → D) → Prop) (h0 : Good 0)
    (hadd : ∀ u v, (∀ j, u j ∈ S) → (∀ j, v j ∈ S) → Good u → Good v → Good (u + v))
    (hsmul : ∀ c ∈ S, ∀ v, (∀ j, v j ∈ S) → Good v → Good (fun j => c * v j))
    (hgen : ∀ σ, Wp σ → Good (fun j => Q j * (ρ j σ - 1))) :
    ∀ m : ℕ, Good (fun j => Q j * Φ j ^ m) := by
  classical
  set gens : Set (Fin g → D) := {v | ∃ σ, Wp σ ∧ v = fun j => Q j * (ρ j σ - 1)} with hgens_def
  have hgS : ∀ v ∈ gens, ∀ j, v j ∈ S := by
    rintro v ⟨σ, hσ, rfl⟩ j
    exact S.mul_mem (hQS j) (S.sub_mem (hρS j σ hσ) S.one_mem)
  -- Every row of `U` kills `[x]`.
  have hgood : ∀ v, InSpan S gens v → Good v := by
    intro v hv
    induction hv with
    | gen hv => obtain ⟨σ, hσ, rfl⟩ := hv; exact hgen σ hσ
    | zero => exact h0
    | add hu hv ihu ihv => exact hadd _ _ (hu.mem hgS) (hv.mem hgS) ihu ihv
    | smul hc hv ih => exact hsmul _ hc _ (hv.mem hgS) ih
  -- `U` is stable under right multiplication by every `D_η`.
  have hD : ∀ η, Wp η → ∀ v, InSpan S gens v → InSpan S gens (rmul v (fun j => ρ j η)) := by
    intro η hη v hv
    refine InSpan.rmul_of_gens _ ?_ hv
    rintro v ⟨σ, hσ, rfl⟩
    obtain ⟨ζ, hζ, hζρ⟩ := hmul σ η hσ hη
    have h1 : InSpan S gens (fun j => Q j * (ρ j ζ - 1)) := InSpan.gen ⟨ζ, hζ, rfl⟩
    have h2 : InSpan S gens (fun j => Q j * (ρ j η - 1)) := InSpan.gen ⟨η, hη, rfl⟩
    convert h1.sub h2 using 1
    funext j
    simp only [rmul, Pi.sub_apply, hζρ]
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, sub_sub_sub_cancel_right]
  have hD1 : ∀ η, Wp η → ∀ v, InSpan S gens v →
      InSpan S gens (rmul v (fun j => ρ j η - 1)) := by
    intro η hη v hv
    convert (hD η hη v hv).sub hv using 1
    funext j; simp [rmul, mul_sub]
  -- Pivots.
  obtain ⟨P, E, hE, hinj⟩ := exists_pivots hinv (InSpan S gens) InSpan.zero
    (fun _ _ hu hv => hu.add hv) (fun _ hc _ hv => InSpan.smul hc hv) (fun _ hv => hv.mem hgS)
  -- Spanning: every `u ∈ U` is `∑_{i ∈ P} u_i E_i`.
  have hspan : ∀ u, InSpan S gens u → u = ∑ i ∈ P, fun j => u i * E i j := by
    intro u hu
    have hsum : InSpan S gens (∑ i ∈ P, fun j => u i * E i j) :=
      InSpan.sum _ _ fun i hi => InSpan.smul (hu.mem hgS i) (hE i hi).1
    have := hinj _ (hu.sub hsum) (by
      intro k hk
      simp only [Pi.sub_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · rw [(hE k hk).2 k hk, if_pos rfl, mul_one, sub_self]
      · intro i hi hik
        rw [(hE i hi).2 k hk, if_neg (Ne.symm hik), mul_zero]
      · intro h; exact absurd hk h)
    exact sub_eq_zero.1 this
  -- `Q ∈ U`.
  have hQU : InSpan S gens Q := by
    set β : Fin g → D := Q - ∑ i ∈ P, fun j => Q i * E i j with hβ
    have hβP : ∀ k ∈ P, β k = 0 := by
      intro k hk
      simp only [hβ, Pi.sub_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · rw [(hE k hk).2 k hk, if_pos rfl, mul_one, sub_self]
      · intro i hi hik
        rw [(hE i hi).2 k hk, if_neg (Ne.symm hik), mul_zero]
      · intro h; exact absurd hk h
    have hβ0 : ∀ σ, Wp σ → rmul β (fun j => ρ j σ - 1) = 0 := by
      intro σ hσ
      refine hinj _ ?_ ?_
      · have hQg : InSpan S gens (rmul Q (fun j => ρ j σ - 1)) := InSpan.gen ⟨σ, hσ, rfl⟩
        have hs : InSpan S gens (rmul (∑ i ∈ P, fun j => Q i * E i j) (fun j => ρ j σ - 1)) := by
          rw [rmul_sum]
          refine InSpan.sum _ _ fun i hi => ?_
          rw [rmul_smul]
          exact InSpan.smul (hQS i) (hD1 σ hσ _ (hE i hi).1)
        have := hQg.sub hs
        rw [hβ]
        convert this using 1
        funext j; simp [rmul, sub_mul]
      · intro k hk
        simp [rmul, hβP k hk]
    have hβz : β = 0 := by
      funext j
      obtain ⟨σ, hσ, hne⟩ := hnt j
      have := congrFun (hβ0 σ hσ) j
      simp only [rmul, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
    have : Q = ∑ i ∈ P, fun j => Q i * E i j := sub_eq_zero.1 hβz
    rw [this]
    exact InSpan.sum _ _ fun i hi => InSpan.smul (hQS i) (hE i hi).1
  -- The echelon rows intertwine: `E_i 𝐓 = Φ_i E_i`.
  have hET : ∀ i ∈ P, rmul (E i) Φ = fun j => Φ i * E i j := by
    intro i hi
    have hcomm : ∀ σ, Wp σ → ∀ j, E i j * ρ j σ = ρ i σ * E i j := by
      intro σ hσ
      have h1 : InSpan S gens (rmul (E i) (fun j => ρ j σ) - fun j => ρ i σ * E i j) :=
        (hD σ hσ _ (hE i hi).1).sub (InSpan.smul (hρS i σ hσ) (hE i hi).1)
      have h2 := hinj _ h1 (by
        intro k hk
        simp only [rmul, Pi.sub_apply]
        rw [(hE i hi).2 k hk]
        split_ifs with hki
        · subst hki; simp
        · simp)
      intro j
      have := congrFun h2 j
      simp only [rmul, Pi.sub_apply, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    funext j
    by_cases hz : E i j = 0
    · simp [rmul, hz]
    · exact hint i j _ hz fun σ hσ => hcomm σ hσ j
  -- `U 𝐓 ⊆ U`.
  have hT : ∀ u, InSpan S gens u → InSpan S gens (rmul u Φ) := by
    intro u hu
    rw [hspan u hu, rmul_sum]
    refine InSpan.sum _ _ fun i hi => ?_
    rw [rmul_smul, hET i hi]
    exact InSpan.smul (hu.mem hgS i) (InSpan.smul (hΦS i) (hE i hi).1)
  have hpow : ∀ m : ℕ, InSpan S gens (fun j => Q j * Φ j ^ m) := by
    intro m
    induction m with
    | zero => simpa using hQU
    | succ m ih =>
      convert hT _ ih using 1
      funext j; simp [rmul, pow_succ, mul_assoc]
  exact fun m => hgood _ (hpow m)

end ZilberPinkLowDim.RowSpan
