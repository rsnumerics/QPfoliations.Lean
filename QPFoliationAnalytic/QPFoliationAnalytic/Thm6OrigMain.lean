import QPFoliationAnalytic.Thm6OrigBackward
import QPFoliationAnalytic.Thm6OrigSym
import QPFoliationAnalytic.Thm6Existence

/-!
# Theorem 7 in the original coordinates: the reduction to normalised coordinates

`Thm6OrigHyp.toReal` (forward) turns the hypotheses on `F`, the torus `K` and the frame `W` into
the hypotheses on the normalised map `normF ω F K W`; `theorem6_original_of_normalised`
(backward) turns Theorem 7 for the normalised map on a strip into Theorem 7 in the original
coordinates. `theorem6_original_of_real` combines the two with any proof of the normalised
theorem from real-phase hypotheses.
-/

namespace QPFoliation

set_option linter.unusedSectionVars false

open Set Metric Filter Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
  [∀ i, CompleteSpace (Xb i)]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {conj : E → E} {ω : E} {F : X → E → X} {K : E → X} {A : E → X →L[ℂ] X}
  {W : E → (∀ i, Xb i) ≃L[ℂ] X} {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ}
  {I : Finset ι} {amin bm r MF MW δ₀ : ℝ}

/-- **Reduction, backward direction.** Theorem 7 for the normalised map on some strip implies
Theorem 7 in the original coordinates. -/
theorem theorem6_original_of_normalised
    (H : Thm6OrigHyp conj ω F K A W Λ Λinv α β I amin bm r MF MW δ₀) {σ : ℕ}
    (hreal : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      Thm6Statement (strip conj δ) ω (normF ω F K W) Λ α β I σ (r / max MW 1)) :
    Thm6OrigStatement conj ω F K W Λ α β I σ δ₀ r := by
  obtain ⟨δ, hδ, hδ₀, ρt, ρt', MU, Ut, c, hS, hR, hsym, hU⟩ := hreal
  obtain ⟨ρ, ρ', hy, hSol⟩ := H.sol_of_norm hδ₀ hS
  exact ⟨δ, ρ, ρ', MU, _, c, hδ, hδ₀, hSol, hR,
    fun γ φ JX J HS => HS.concl_of_norm hδ₀ hy
      (hsym γ φ J (HS.toSym H.isConj H.omega hδ₀ H.W_bound)),
    fun δ' _ hle => H.unique_of_norm (hle.trans hδ₀)
      (hU _ (fun _ h => lt_of_lt_of_le h hle) (H.isConj.isOpen_strip δ')
        fun θ => ⟨fun h => H.isConj.add_mem_strip h H.omega,
          fun h => by simpa using H.isConj.sub_mem_strip h H.omega⟩)⟩

/-- **Theorem 7 in the original coordinates**, given the normalised theorem on a strip for
real-phase hypotheses (`hreal`, to be instantiated with the strip-wiring theorem). -/
theorem theorem6_original_of_real
    (H : Thm6OrigHyp conj ω F K A W Λ Λinv α β I amin bm r MF MW δ₀)
    (hreal : ∀ r' M' : ℝ,
      Thm6RealHyp conj ω (normF ω F K W) Λ Λinv α β I amin bm r' M' δ₀ →
      ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
        Thm6Statement (strip conj δ) ω (normF ω F K W) Λ α β I ⌊beth amin bm⌋₊ r') :
    Thm6OrigStatement conj ω F K W Λ α β I ⌊beth amin bm⌋₊ δ₀ r := by
  obtain ⟨M', HR⟩ := H.toReal
  exact theorem6_original_of_normalised H (hreal _ M' HR)

end

end QPFoliation
