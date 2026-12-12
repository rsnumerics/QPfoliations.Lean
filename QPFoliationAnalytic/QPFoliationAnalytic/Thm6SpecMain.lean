import QPFoliationAnalytic.Thm6SpecHolo
import QPFoliationAnalytic.Thm6ProjMain

/-!
# Theorem 7 from the dichotomy spectrum

`theorem6_spectral`: Theorem 7 with the hypotheses of the paper, stated at the real phases:
an analytic invariant torus, exponential dichotomies of the linearised system in the resolvent
intervals, analytic frames of the spectral bundles (H2) and the non-resonance conditions.
The proof chains

* `Thm6SpecHyp.toProj`: (ED-commute), the spectral projections, their holomorphic extension by
  Lemma C.1 and the growth bounds on the spectral bundles;
* `theorem6_proj`: Proposition 4 (frames and block-diagonal form), the reduction to normalised
  coordinates, the extension of the block bounds to a strip, and Steps 1 to 4.
-/

namespace QPFoliation

open Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {m : ℕ} {d : Fin m → ℕ}
variable {conj : E → E} {ω : E} {F : (n → ℂ) → E → (n → ℂ)} {K : E → (n → ℂ)}
  {A : E → Matrix n n ℂ} {Q Nd : Fin (m + 1) → E → Matrix n n ℂ}
  {V : ∀ i : Fin m, E → Matrix n (Fin (d i)) ℂ}
  {α β : Fin m → ℝ} {I : Finset (Fin m)} {amin bm r MF δ₀ : ℝ}

/-- **Theorem 7**, from the dichotomy spectrum at the real phases. `P` are the holomorphic
extensions of the spectral projections `P_i = P_i^{ED} - P_{i-1}^{ED}`. -/
theorem theorem6_spectral (H : Thm6SpecHyp conj ω F K A Q Nd V α β I amin bm r MF δ₀) :
    ∃ P : Fin m → E → Matrix n n ℂ,
      (∀ i θ, conj θ = θ → P i θ = Q i.succ θ - Q i.castSucc θ) ∧
      Thm6FullStatement conj ω F K A P V α β I ⌊beth amin bm⌋₊ δ₀ r := by
  obtain ⟨δ, P, _, hδ₀, hP, HP⟩ := H.toProj
  obtain ⟨δ', W, Wq, h0, hle, C, hWq, h6, hre, hpe⟩ := theorem6_proj HP
  exact ⟨P, hP, δ', W, Wq, h0, hle.trans hδ₀, C, hWq, h6, fun h => hre (h.mono hδ₀),
    fun p hp h => hpe p hp (h.mono hδ₀)⟩

end QPFoliation
