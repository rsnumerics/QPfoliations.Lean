import QPFoliationAnalytic.Thm6OrigMain
import QPFoliationAnalytic.Thm6RealMain

/-!
# Theorem 7 in the original coordinates, with hypotheses at the real phases only

`theorem6_original` combines
* the reduction to normalised coordinates (`Thm6OrigHyp.toReal`, `sol_of_norm`, `unique_of_norm`),
* the passage from the real phases to a complex strip, i.e. the bound part of Lemma C.1
  (`theorem6_real`),
* Theorem 7 in normalised coordinates (`theorem6`).
-/

namespace QPFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
  [∀ i, CompleteSpace (Xb i)]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {conj : E → E} {ω : E} {F : X → E → X} {K : E → X} {A : E → X →L[ℂ] X}
  {W : E → (∀ i, Xb i) ≃L[ℂ] X} {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ}
  {I : Finset ι} {amin bm r MF MW δ₀ : ℝ}

/-- **Theorem 7** in the original coordinates. -/
theorem theorem6_original
    (H : Thm6OrigHyp conj ω F K A W Λ Λinv α β I amin bm r MF MW δ₀) :
    Thm6OrigStatement conj ω F K W Λ α β I ⌊beth amin bm⌋₊ δ₀ r :=
  theorem6_original_of_real H fun _ _ HR => theorem6_real HR

end QPFoliation

#print axioms QPFoliation.theorem6_original
