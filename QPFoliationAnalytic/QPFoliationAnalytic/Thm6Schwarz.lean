import Mathlib

/-!
# Higher-order Schwarz lemma (uniform Taylor remainder bounds)

A holomorphic map that is bounded by `M` on the ball of radius `r` and vanishes to order `j` at
the centre satisfies `‖G x‖ ≤ M (‖x‖/r)^j`. This turns the pointwise statement "the residual is
`O(|x|^j)`" into a bound that is uniform in the phase `θ` (used for (FOIL-residual) and
(FOIL-F-contracts)).
-/

namespace QPFoliation

open Set Metric Filter Topology Asymptotics

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- **Schwarz lemma of order `j`.** -/
theorem schwarz_order {G : X → Y} {r M : ℝ} {j : ℕ} (hd : DifferentiableOn ℂ G (ball 0 r))
    (hM : ∀ x, ‖x‖ < r → ‖G x‖ ≤ M) (hO : G =O[𝓝 0] fun x : X => ‖x‖ ^ j) {x : X}
    (hx : ‖x‖ < r) : ‖G x‖ ≤ M * (‖x‖ / r) ^ j := by
  rcases j with _ | j
  · simpa using hM x hx
  have h0 : G 0 = 0 := by
    obtain ⟨c, hc⟩ := hO.bound
    have := hc.self_of_nhds
    simpa using this
  have hmaps : MapsTo G (ball 0 r) (closedBall (G 0) M) := fun y hy => by
    rw [h0, mem_closedBall_zero_iff]; exact hM y (by simpa using hy)
  have ho : (G · - G 0) =o[𝓝 0] fun w : X => ‖w - 0‖ ^ j := by
    simp only [h0, sub_zero]
    refine hO.trans_isLittleO ?_
    have : (fun x : X => ‖x‖ ^ (j + 1)) = fun x : X => ‖x‖ ^ j * ‖x‖ := by
      funext x; rw [pow_succ]
    rw [this]
    have h1 : (fun x : X => ‖x‖ ^ j * ‖x‖) =o[𝓝 0] fun x : X => ‖x‖ ^ j * (1 : ℝ) := by
      refine (isBigO_refl _ _).mul_isLittleO ?_
      rw [isLittleO_one_iff]
      exact tendsto_norm_zero
    simpa using h1
  have := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hmaps ho
    (z := x) (by simpa using hx)
  simpa [h0] using this

/-- Parametrised version: uniform in the phase `θ ∈ S`. -/
theorem schwarz_order_param {G : X → E → Y} {S : Set E} {r M : ℝ} {j : ℕ}
    (hd : ∀ θ ∈ S, DifferentiableOn ℂ (fun x => G x θ) (ball 0 r))
    (hM : ∀ θ ∈ S, ∀ x, ‖x‖ < r → ‖G x θ‖ ≤ M)
    (hO : ∀ θ ∈ S, (fun x => G x θ) =O[𝓝 0] fun x : X => ‖x‖ ^ j) {θ : E} (hθ : θ ∈ S) {x : X}
    (hx : ‖x‖ < r) : ‖G x θ‖ ≤ M * (‖x‖ / r) ^ j :=
  schwarz_order (hd θ hθ) (hM θ hθ) (hO θ hθ) hx

end QPFoliation
