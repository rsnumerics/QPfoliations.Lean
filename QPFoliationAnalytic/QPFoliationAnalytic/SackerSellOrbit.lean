import Mathlib
import PaperLib.Dynamics.NonautonomousDichotomy.DiscreteSpectrum

/-!
# Structure of the dichotomy spectrum along an orbit (Section 1.1)

The paper quotes the Sacker–Sell theorem: the dichotomy spectrum consists of at most `n = dim X`
intervals. PaperLib (google-deepmind/formal-papers) contains a machine-checked proof of the
discrete-time version for a two-sided sequence of invertible matrices
(`Dynamics.exists_discreteZSpectrum_decomposition`). Here it is instantiated for the sequence
`k ↦ A(θ + kω)` obtained by following one orbit of the rotation.

Differences from the paper: (i) the cocycle is assumed invertible, (ii) the spectrum is that of a
single orbit, in logarithmic scale and inside `[-∞, +∞]` (a rate `α` of the paper corresponds to
`log α`), (iii) that the spectrum is the same for all orbits of a minimal rotation, and uniform
in `θ`, is **not** proved here.
-/

namespace QPFoliation

open Dynamics Set

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The sequence of matrices seen along the orbit of `θ`. -/
def orbitEquivSeq (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) (θ : Θ) (k : ℤ) : X ≃L[ℝ] X := A ((τ ^ k) θ)

/-- **Sacker–Sell along an orbit.** For an invertible cocycle on a finite-dimensional space the
(exponential) dichotomy spectrum of the orbit sequence `k ↦ A(θ + kω)` is the union of `m`
disjoint closed intervals with `1 ≤ m ≤ dim X`. -/
theorem sackerSell_orbit [Nontrivial X] [FiniteDimensional ℝ X] (τ : Θ ≃ Θ)
    (A : Θ → X ≃L[ℝ] X) (θ : Θ) :
    ∃ (m : ℕ) (a_end b_end : Fin m → EReal), 1 ≤ m ∧ m ≤ Module.finrank ℝ X ∧
      (∀ i : Fin m, a_end i ≤ b_end i) ∧
      (∀ i j : Fin m, i < j → b_end i < a_end j) ∧
      discreteZSpectrum (fun k n ↦ (discreteZEvol (orbitEquivSeq τ A θ) k n : X →L[ℝ] X))
        discreteExpZRate = ⋃ i : Fin m, Icc (a_end i) (b_end i) :=
  exists_discreteZSpectrum_decomposition (isInvertibleDiscreteZEvol_discreteZEvol _)
    isTwoSidedDiscreteGrowthRate_discreteExpZRate

end QPFoliation

#print axioms QPFoliation.sackerSell_orbit
