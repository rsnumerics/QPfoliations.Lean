import Mathlib
import QPFoliation.Step4Convergence
import QPFoliationAnalytic.Thm6Step4Induct
import QPFoliationAnalytic.Thm6Step4Uniform

/-!
# Theorem 7, part 3: uniqueness of the foliation (Step 4)

`Thm6Hyp.step4`: under the hypotheses of Theorem 7 (normalised coordinates, `Thm6Hyp`), every
solution `(U, polyR σ c)` of the invariance equation in the sense of `Thm6Sol` satisfies
`Thm6Unique`: any other solution `(U', R')` with `D₁U'(0,θ) = M(θ) U¹` is `U' = T ∘ U` on a ball
of radius independent of `θ`, with `T(z,θ)` jointly holomorphic, `D₁T(0,θ) = M(θ)`, `T(·,θ)`
uniformly invertible, and the two maps have the same level sets.

The proof follows the paper: normalise by `M(θ)` (`V = M⁻¹ U'`, `Q = M(θ+ω)⁻¹ R'(M(θ)·,θ)`),
construct the formal conjugacy to all orders (`Thm6Hyp.step4_all`, using the non-resonance
conditions and Step 2), and conclude with the convergence argument (`step4_unique_foliation`).
This gives the pointwise statement `Thm6UniqueAt` (`Thm6Hyp.step4_pointwise`); the uniform
statement follows from `Thm6Sol.unique_of_uniqueAt` (`Thm6Step4Uniform.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace QPFoliation

open Filter Topology Set Metric Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

/-- **Theorem 7, part 3, pointwise form**: for each phase `θ` separately, `U' = T_θ ∘ U` near
`0` (the per-fibre convergence argument `step4_unique_foliation`). -/
theorem Thm6Hyp.step4_pointwise (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) [∀ i, CompleteSpace (Xb i)]
    {σ : ℕ} {ρ ρ' MU : ℝ} {U : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (hsol : Thm6Sol S ω F Λ I σ ρ ρ' MU U c) : Thm6UniqueAt S ω F I U := by
  intro U' R' M r' B' hr' hU' hU'b hR' hR'b hU'0 hinv hU'd hMinv θ hθ
  set V : (∀ i, Xb i) → E → LeafSp Xb I := fun x θ => (M θ).symm (U' x θ) with hV
  set Q : LeafSp Xb I → E → LeafSp Xb I :=
    fun z θ => (M (θ + ω)).symm (R' (M θ z) θ) with hQ
  have hR'0 : ∀ θ ∈ S, R' 0 θ = 0 := fun θ hθ => by
    have := (hinv θ hθ).self_of_nhds
    rw [hU'0 θ hθ, H.F_zero θ hθ, hU'0 _ ((H.shift θ).mp hθ)] at this
    exact this
  have hρ' : 0 < ρ' := hsol.ρ_pos.trans_le hsol.ρ_le
  have Dt : Step4Data S ω F I σ c U V Q (min ρ' r') MU (B' * B') :=
    { r₀_pos := lt_min hρ' hr'
      U_holo := fun θ hθ =>
        (differentiableOn_slice hsol.U_holo hθ).mono (ball_subset_ball (min_le_left _ _))
      U_bound := fun θ hθ x hx => hsol.U_bound θ hθ x (hx.trans_le (min_le_left _ _))
      U_zero := hsol.U_zero
      U_deriv := hsol.U_deriv
      V_holo := fun θ hθ =>
        ((M θ).symm : LeafSp Xb I →L[ℂ] LeafSp Xb I).differentiable.comp_differentiableOn
          ((differentiableOn_slice hU' hθ).mono (ball_subset_ball (min_le_right _ _)))
      V_bound := fun θ hθ x hx => by
        have h1 := ((M θ).symm : LeafSp Xb I →L[ℂ] LeafSp Xb I).le_opNorm (U' x θ)
        refine h1.trans ?_
        exact mul_le_mul (hMinv θ hθ) (hU'b θ hθ x (hx.trans_le (min_le_right _ _)))
          (norm_nonneg _) ((norm_nonneg _).trans (hMinv θ hθ))
      V_zero := fun θ hθ => by
        show (M θ).symm (U' 0 θ) = 0
        rw [hU'0 θ hθ, map_zero]
      V_deriv := fun θ hθ => by
        have h1 := ((M θ).symm : LeafSp Xb I →L[ℂ] LeafSp Xb I).hasFDerivAt.comp
          (0 : ∀ i, Xb i) (hU'd θ hθ)
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
        simp
      Q_holo := fun θ hθ => by
        have hg : ∀ᶠ y in 𝓝 (0 : LeafSp Xb I),
            DifferentiableAt ℂ (fun y => (M (θ + ω)).symm (R' y θ)) y :=
          eventually_differentiableAt_of_ball hr'
            (((M (θ + ω)).symm : LeafSp Xb I →L[ℂ] LeafSp Xb I).differentiable.comp_differentiableOn
              (differentiableOn_slice hR' hθ))
        exact eventually_differentiableAt_comp (f := fun z => M θ z) hg
          (Eventually.of_forall fun z =>
            (M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).differentiableAt) (map_zero _)
      Q_zero := fun θ hθ => by
        show (M (θ + ω)).symm (R' (M θ 0) θ) = 0
        rw [map_zero, hR'0 θ hθ, map_zero]
      invU := fun θ hθ => eventually_of_mem (ball_mem_nhds 0 hsol.ρ_pos) fun x hx =>
        hsol.invariance θ hθ x (by simpa using hx)
      invV := fun θ hθ => by
        filter_upwards [hinv θ hθ] with x hx
        show (M (θ + ω)).symm (R' (M θ ((M θ).symm (U' x θ))) θ)
          = (M (θ + ω)).symm (U' (F x θ) (θ + ω))
        rw [ContinuousLinearEquiv.apply_symm_apply, hx] }
  have hUan : AnalyticAt ℂ (fun x => U x θ) 0 :=
    (Dt.U_holo θ hθ).analyticAt_of_completeSpace (ball_mem_nhds 0 Dt.r₀_pos)
  have hVan : AnalyticAt ℂ (fun x => V x θ) 0 :=
    (Dt.V_holo θ hθ).analyticAt_of_completeSpace (ball_mem_nhds 0 Dt.r₀_pos)
  have hW : (fderiv ℂ (fun x => U x θ) 0).comp (leafIncl Xb I)
      = ContinuousLinearMap.id ℂ (LeafSp Xb I) := by
    rw [(Dt.U_deriv θ hθ).fderiv]
    exact ContinuousLinearMap.ext fun z => leafProj_leafIncl z
  have hnorm : fderiv ℂ (fun x => V x θ) 0 = fderiv ℂ (fun x => U x θ) 0 := by
    rw [(Dt.U_deriv θ hθ).fderiv, (Dt.V_deriv θ hθ).fderiv]
  obtain ⟨T, hTan, hTd, hconj, W, hWn, hlev⟩ :=
    step4_unique_foliation (𝕜 := ℂ) hUan (Dt.U_zero θ hθ) hVan hW hnorm
      (fun j => H.step4_formal Dt hθ j)
  refine ⟨fun z => M θ (T z), ?_, ?_, ?_, W, hWn, ?_⟩
  · exact ((M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).analyticAt (T 0)).comp hTan
  · have h1 := (M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).hasFDerivAt.comp (0 : LeafSp Xb I) hTd
    exact h1.congr_fderiv (ContinuousLinearMap.comp_id _)
  · filter_upwards [hconj] with x hx
    have hx' : (M θ).symm (U' x θ) = T (U x θ) := hx
    rw [← hx', ContinuousLinearEquiv.apply_symm_apply]
  · intro x hx y hy
    rw [← hlev x hx y hy]
    exact ((M θ).symm.injective.eq_iff).symm

/-- **Theorem 7, part 3 (uniqueness of the invariant foliation), uniform in the phase.** The
pointwise result `Thm6Hyp.step4_pointwise` is upgraded to a single jointly holomorphic
`T(z,θ) = U'(S(z,θ),θ)` (with `S` a uniform right inverse of `U`) by
`Thm6Sol.unique_of_uniqueAt`. -/
theorem Thm6Hyp.step4 (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) [∀ i, CompleteSpace (Xb i)]
    {σ : ℕ} {ρ ρ' MU : ℝ} {U : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (hsol : Thm6Sol S ω F Λ I σ ρ ρ' MU U c) : Thm6Unique S ω F I U :=
  hsol.unique_of_uniqueAt H.isOpen (H.step4_pointwise hsol)

end QPFoliation
