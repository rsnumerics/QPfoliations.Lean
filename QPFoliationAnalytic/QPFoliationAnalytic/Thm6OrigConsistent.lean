import QPFoliationAnalytic.Thm6Original
import QPFoliationAnalytic.Thm6Consistent

/-!
# The hypotheses of Theorem 7 in the original coordinates are satisfiable

The nonlinear example of `Thm6Consistent.lean`, `F(x,θ) = (x₀/2, x₁/5 + x₀²)` with the fast block
selected (`ℶ_I ≈ 2.32`), over the phase space `E = ℂ` with complex conjugation, torus `K = 0` and
the trivial frame `W = id`. `theorem6_original_example` applies `theorem6_original` to it.
-/

namespace QPFoliation

open Set Metric Filter Topology

namespace Thm6OrigExample

/-- Complex conjugation on the phase space `ℂ`. -/
noncomputable def cj (θ : ℂ) : ℂ := (starRingEnd ℂ) θ

theorem isConj_cj : IsConj cj where
  map_add x y := by simp [cj]
  map_smul c x := by simp [cj]
  invol x := by simp [cj]
  norm_map x := by simp [cj]

/-- The torus `K = 0`. -/
noncomputable def K (_ : ℂ) : Fin 2 → ℂ := 0

/-- The trivial frame. -/
noncomputable def W (_ : ℂ) : (∀ _ : Fin 2, ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.refl ℂ _

/-- The linearisation about the torus. -/
noncomputable def A (θ : ℂ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  blockDiag (Xb := fun _ : Fin 2 => ℂ) fun i => Thm6Example.Lam i θ

end Thm6OrigExample

open Thm6OrigExample in
/-- **Non-vacuity of the hypotheses of Theorem 7 in the original coordinates.** -/
theorem thm6OrigHyp_consistent :
    Thm6OrigHyp (Xb := fun _ : Fin 2 => ℂ) Thm6OrigExample.cj (1 : ℂ) Thm6Example.F
      Thm6OrigExample.K Thm6OrigExample.A Thm6OrigExample.W Thm6Example.Lam Thm6Example.LamInv
      Thm6Example.lam Thm6Example.lam ({1} : Finset (Fin 2)) (1 / 5) (1 / 2) 1 2 1 1 := by
  have H := thm6Hyp_consistent
  exact
  { isConj := isConj_cj
    omega := by simp [cj]
    δ₀_pos := one_pos
    r_pos := one_pos
    K_holo := differentiableOn_const _
    F_holo := by
      intro θ _ x hx
      have hx' : ‖x‖ < 1 := by simpa [K] using hx
      exact (H.F_holo (x, θ) ⟨by simpa using hx', mem_univ _⟩).differentiableAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hx', mem_univ _⟩)
    F_bound := by
      intro θ _ x hx
      exact H.F_bound θ (mem_univ _) x (by simpa [K] using hx)
    K_bound := by intro θ _; simp [K]
    K_inv := by intro θ _; simpa [K] using H.F_zero θ (mem_univ _)
    F_deriv := by intro θ _; simpa [K, A] using H.F_deriv θ (mem_univ _)
    W_holo := by
      unfold W
      exact differentiableOn_const _
    W_bound := by
      intro θ _
      exact ContinuousLinearMap.norm_id_le
    Wsymm_bound := by
      intro θ _
      exact ContinuousLinearMap.norm_id_le
    semiconj := by
      intro θ _
      ext x i
      simp [A, W]
    Λ_holo := fun _ => differentiableOn_const _
    Λ_bound := fun i => ⟨‖Thm6Example.Lam i 0‖, fun _ _ => le_rfl⟩
    α_nonneg := H.α_nonneg
    α_le_β := H.α_le_β
    β_le := H.β_le
    bm_lt_one := H.bm_lt_one
    amin_pos := H.amin_pos
    amin_le := H.amin_le
    amin_attained := H.amin_attained
    I_proper := H.I_proper
    straight := by
      intro i β' hβ'
      obtain ⟨C, hC⟩ := H.straight i β' hβ'
      exact ⟨C, fun θ _ k => hC θ (mem_univ _) k⟩
    Λinv_left := fun i hi θ _ => H.Λinv_left i hi θ (mem_univ _)
    Λinv_right := fun i hi θ _ => H.Λinv_right i hi θ (mem_univ _)
    inverse := by
      intro i hi α' h1 h2
      obtain ⟨C, hC⟩ := H.inverse i hi α' h1 h2
      exact ⟨C, fun θ _ k => hC θ (mem_univ _) k⟩
    nonres := H.nonres }

/-- Theorem 7 in the original coordinates applied to the example. -/
theorem theorem6_original_example :
    Thm6OrigStatement (Xb := fun _ : Fin 2 => ℂ) Thm6OrigExample.cj (1 : ℂ) Thm6Example.F
      Thm6OrigExample.K Thm6OrigExample.W Thm6Example.Lam Thm6Example.lam Thm6Example.lam
      ({1} : Finset (Fin 2)) ⌊beth (1 / 5) (1 / 2)⌋₊ 1 1 :=
  theorem6_original thm6OrigHyp_consistent

end QPFoliation

#print axioms QPFoliation.thm6OrigHyp_consistent
#print axioms QPFoliation.theorem6_original_example
