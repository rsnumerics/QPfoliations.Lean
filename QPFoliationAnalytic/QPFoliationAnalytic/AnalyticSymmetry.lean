import Mathlib

/-!
# Realness of the invariant torus

If the data of the invariance equation commute with a symmetry (in the paper: complex conjugation
`θ ↦ θ̄` on the strip and `x ↦ x̄` on `X_ℂ`, because `F` and `K₀` are real on real arguments), then
the invariant torus has the same symmetry, **by uniqueness**. In particular `K(θ)` is real for
real `θ` (`invariant_torus_real`). The statement is abstract: it uses only the uniqueness clause
of the invariant-torus theorem (`torus_theorem`, `torus_theorem_holOn`).
-/

namespace QPFoliation

variable {Θ X : Type*} [NormedAddCommGroup X] {τ γ : Θ → Θ} {J : X → X} {F : X → Θ → X}
  {K₀ K : Θ → X} {r : ℝ}

/-- **Symmetry of the invariant torus.** `γ` is the conjugation of the phase, `J` the conjugation
of the state; both are involutions, `J` is an isometry, `γ` commutes with the rotation `τ`, and
`F`, `K₀` are equivariant. If `K` is the unique invariant torus with `sup |K - K₀| < r`, then
`K(γ θ) = J (K θ)`. -/
theorem invariant_torus_symmetric (hγ : ∀ θ, γ (γ θ) = θ) (hγτ : ∀ θ, γ (τ θ) = τ (γ θ))
    (hJ : ∀ x, J (J x) = x) (hJd : ∀ x y, ‖J x - J y‖ = ‖x - y‖)
    (hF : ∀ x θ, F (J x) (γ θ) = J (F x θ)) (hK₀ : ∀ θ, K₀ (γ θ) = J (K₀ θ))
    (hKb : ∃ r' < r, ∀ θ, ‖K θ - K₀ θ‖ ≤ r') (hKinv : ∀ θ, K (τ θ) = F (K θ) θ)
    (huniq : ∀ K' : Θ → X, (∃ r' < r, ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
      (∀ θ, K' (τ θ) = F (K' θ) θ) → K' = K) (θ : Θ) : K (γ θ) = J (K θ) := by
  have hK₀' : ∀ θ, K₀ θ = J (K₀ (γ θ)) := fun θ => by
    have := hK₀ (γ θ)
    rwa [hγ] at this
  have key : (fun θ => J (K (γ θ))) = K := by
    refine huniq _ ?_ ?_
    · obtain ⟨r', hr', hb⟩ := hKb
      refine ⟨r', hr', fun θ => ?_⟩
      rw [hK₀' θ, hJd]
      exact hb (γ θ)
    · intro θ
      show J (K (γ (τ θ))) = F (J (K (γ θ))) θ
      have h1 := hF (J (K (γ θ))) θ
      rw [hJ] at h1
      rw [hγτ, hKinv, h1, hJ]
  have := congrFun key (γ θ)
  simp only [hγ] at this
  exact this.symm

/-- **The invariant torus is real on real points**: if `γ θ = θ` then `K θ` is fixed by `J`. -/
theorem invariant_torus_real (hγ : ∀ θ, γ (γ θ) = θ) (hγτ : ∀ θ, γ (τ θ) = τ (γ θ))
    (hJ : ∀ x, J (J x) = x) (hJd : ∀ x y, ‖J x - J y‖ = ‖x - y‖)
    (hF : ∀ x θ, F (J x) (γ θ) = J (F x θ)) (hK₀ : ∀ θ, K₀ (γ θ) = J (K₀ θ))
    (hKb : ∃ r' < r, ∀ θ, ‖K θ - K₀ θ‖ ≤ r') (hKinv : ∀ θ, K (τ θ) = F (K θ) θ)
    (huniq : ∀ K' : Θ → X, (∃ r' < r, ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
      (∀ θ, K' (τ θ) = F (K' θ) θ) → K' = K) {θ : Θ} (hθ : γ θ = θ) : J (K θ) = K θ := by
  have := invariant_torus_symmetric hγ hγτ hJ hJd hF hK₀ hKb hKinv huniq θ
  rw [hθ] at this
  exact this.symm

end QPFoliation
