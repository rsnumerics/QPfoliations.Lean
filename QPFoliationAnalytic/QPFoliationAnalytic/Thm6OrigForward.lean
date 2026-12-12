import QPFoliationAnalytic.Thm6OrigSetting
import QPFoliationAnalytic.Thm6Schwarz

/-!
# Theorem 7: reduction to normalised coordinates, forward direction

From the hypotheses in the original coordinates (`Thm6OrigHyp`) we derive the hypotheses in the
normalised coordinates with real-phase information (`Thm6RealHyp`) for the map
`normF ω F K W`, i.e. `F̃(y,θ) = W(θ+ω)⁻¹ (F(K(θ) + W(θ) y, θ) - K(θ+ω))`.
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

theorem orig_strip_mono {δ δ' : ℝ} (h : δ ≤ δ') : strip conj δ ⊆ strip conj δ' :=
  fun _ hθ => lt_of_lt_of_le (show ‖dev conj _‖ < δ from hθ) h

namespace Thm6OrigHyp

variable (H : Thm6OrigHyp conj ω F K A W Λ Λinv α β I amin bm r MF MW δ₀)
include H

theorem norm_W_le {θ : E} (hθ : θ ∈ strip conj δ₀) :
    ‖(W θ : (∀ i, Xb i) →L[ℂ] X)‖ ≤ max MW 1 := (H.W_bound θ hθ).trans (le_max_left _ _)

theorem norm_Wsymm_le {θ : E} (hθ : θ ∈ strip conj δ₀) :
    ‖((W θ).symm : X →L[ℂ] (∀ i, Xb i))‖ ≤ max MW 1 :=
  (H.Wsymm_bound θ hθ).trans (le_max_left _ _)

theorem norm_W_apply_le {θ : E} (hθ : θ ∈ strip conj δ₀) (y : ∀ i, Xb i) :
    ‖W θ y‖ ≤ max MW 1 * ‖y‖ :=
  ((W θ : (∀ i, Xb i) →L[ℂ] X).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (H.norm_W_le hθ) (norm_nonneg _))

theorem norm_Wsymm_apply_le {θ : E} (hθ : θ ∈ strip conj δ₀) (x : X) :
    ‖(W θ).symm x‖ ≤ max MW 1 * ‖x‖ :=
  (((W θ).symm : X →L[ℂ] (∀ i, Xb i)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (H.norm_Wsymm_le hθ) (norm_nonneg _))

theorem add_mem {δ : ℝ} {θ : E} (hθ : θ ∈ strip conj δ) : θ + ω ∈ strip conj δ :=
  H.isConj.add_mem_strip hθ H.omega

theorem zero_mem : (0 : E) ∈ strip conj δ₀ :=
  IsConj.real_mem_strip H.δ₀_pos H.isConj.map_zero

theorem MF_nonneg : 0 ≤ MF := (norm_nonneg _).trans (H.K_bound 0 H.zero_mem)

theorem K_diffAt {θ : E} (hθ : θ ∈ strip conj δ₀) : DifferentiableAt ℂ K θ :=
  (H.K_holo θ hθ).differentiableAt ((H.isConj.isOpen_strip δ₀).mem_nhds hθ)

theorem W_diffAt {θ : E} (hθ : θ ∈ strip conj δ₀) :
    DifferentiableAt ℂ (fun θ => (W θ : (∀ i, Xb i) →L[ℂ] X)) θ :=
  (H.W_holo θ hθ).differentiableAt ((H.isConj.isOpen_strip δ₀).mem_nhds hθ)

theorem Wsymm_diffAt {θ : E} (hθ : θ ∈ strip conj δ₀) :
    DifferentiableAt ℂ (fun θ => ((W θ).symm : X →L[ℂ] (∀ i, Xb i))) θ := by
  have e : (fun θ => ((W θ).symm : X →L[ℂ] (∀ i, Xb i)))
      = fun θ => ContinuousLinearMap.inverse (W θ : (∀ i, Xb i) →L[ℂ] X) :=
    funext fun θ => (ContinuousLinearMap.inverse_equiv _).symm
  rw [e]
  have h1 : DifferentiableAt ℂ (ContinuousLinearMap.inverse : ((∀ i, Xb i) →L[ℂ] X) → _)
      (W θ : (∀ i, Xb i) →L[ℂ] X) :=
    (contDiffAt_map_inverse (n := 1) (W θ)).differentiableAt one_ne_zero
  exact h1.comp θ (H.W_diffAt hθ)

/-- The chart `(y,θ) ↦ K(θ) + W(θ) y` is jointly holomorphic. -/
theorem chart_diffAt {θ : E} (hθ : θ ∈ strip conj δ₀) (y : ∀ i, Xb i) :
    DifferentiableAt ℂ (fun p : (∀ i, Xb i) × E => K p.2 + W p.2 p.1) (y, θ) := by
  have h1 : DifferentiableAt ℂ (fun p : (∀ i, Xb i) × E => K p.2) (y, θ) :=
    (H.K_diffAt hθ).comp (y, θ) differentiableAt_snd
  have h2 : DifferentiableAt ℂ (fun p : (∀ i, Xb i) × E => (W p.2 : (∀ i, Xb i) →L[ℂ] X))
      (y, θ) :=
    DifferentiableAt.comp (y, θ) (f := fun p : (∀ i, Xb i) × E => p.2)
      (g := fun θ => (W θ : (∀ i, Xb i) →L[ℂ] X)) (H.W_diffAt hθ) differentiableAt_snd
  exact h1.add (h2.clm_apply differentiableAt_fst)

/-- The inverse chart `(x,θ) ↦ W(θ)⁻¹ (x - K(θ))` is jointly holomorphic. -/
theorem invChart_diffAt {θ : E} (hθ : θ ∈ strip conj δ₀) (x : X) :
    DifferentiableAt ℂ (fun p : X × E => (W p.2).symm (p.1 - K p.2)) (x, θ) := by
  have h1 : DifferentiableAt ℂ (fun p : X × E => K p.2) (x, θ) :=
    (H.K_diffAt hθ).comp (x, θ) differentiableAt_snd
  have h2 : DifferentiableAt ℂ (fun p : X × E => ((W p.2).symm : X →L[ℂ] (∀ i, Xb i)))
      (x, θ) :=
    DifferentiableAt.comp (x, θ) (f := fun p : X × E => p.2)
      (g := fun θ => ((W θ).symm : X →L[ℂ] (∀ i, Xb i))) (H.Wsymm_diffAt hθ) differentiableAt_snd
  exact h2.clm_apply (differentiableAt_fst.sub h1)

/-- Joint holomorphy of `normF` at points of the chart domain. -/
theorem normF_diffAt {θ : E} (hθ : θ ∈ strip conj δ₀) {y : ∀ i, Xb i} (hy : ‖W θ y‖ < r) :
    DifferentiableAt ℂ (fun p : (∀ i, Xb i) × E => normF ω F K W p.1 p.2) (y, θ) := by
  have hθω : θ + ω ∈ strip conj δ₀ := H.add_mem hθ
  have hsh : DifferentiableAt ℂ (fun p : (∀ i, Xb i) × E => p.2 + ω) (y, θ) :=
    differentiableAt_snd.add_const ω
  have hWs : DifferentiableAt ℂ
      (fun p : (∀ i, Xb i) × E => ((W (p.2 + ω)).symm : X →L[ℂ] (∀ i, Xb i))) (y, θ) :=
    DifferentiableAt.comp (y, θ) (f := fun p : (∀ i, Xb i) × E => p.2 + ω)
      (g := fun θ => ((W θ).symm : X →L[ℂ] (∀ i, Xb i))) (H.Wsymm_diffAt hθω) hsh
  have hKs : DifferentiableAt ℂ (fun p : (∀ i, Xb i) × E => K (p.2 + ω)) (y, θ) :=
    DifferentiableAt.comp (y, θ) (f := fun p : (∀ i, Xb i) × E => p.2 + ω) (g := K)
      (H.K_diffAt hθω) hsh
  have hF0 : DifferentiableAt ℂ (fun p : X × E => F p.1 p.2) (K θ + W θ y, θ) :=
    H.F_holo θ hθ _ (by simpa using hy)
  have hF : DifferentiableAt ℂ (fun p : (∀ i, Xb i) × E => F (K p.2 + W p.2 p.1) p.2) (y, θ) :=
    DifferentiableAt.comp (y, θ) (g := fun p : X × E => F p.1 p.2)
      (f := fun p : (∀ i, Xb i) × E => (K p.2 + W p.2 p.1, p.2)) hF0
      ((H.chart_diffAt hθ y).prodMk differentiableAt_snd)
  exact hWs.clm_apply (hF.sub hKs)

theorem normF_bound {θ : E} (hθ : θ ∈ strip conj δ₀) {y : ∀ i, Xb i} (hy : ‖W θ y‖ < r) :
    ‖normF ω F K W y θ‖ ≤ max MW 1 * (MF + MF) := by
  have hθω : θ + ω ∈ strip conj δ₀ := H.add_mem hθ
  have h1 : ‖F (K θ + W θ y) θ - K (θ + ω)‖ ≤ MF + MF :=
    (norm_sub_le _ _).trans
      (add_le_add (H.F_bound θ hθ _ (by simpa using hy)) (H.K_bound _ hθω))
  exact (H.norm_Wsymm_apply_le hθω _).trans
    (mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one (le_max_right _ _)))

theorem W_apply_lt {θ : E} (hθ : θ ∈ strip conj δ₀) {y : ∀ i, Xb i} {s : ℝ}
    (hy : ‖y‖ < s / max MW 1) : ‖W θ y‖ < s := by
  have hM : (0 : ℝ) < max MW 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  calc ‖W θ y‖ ≤ max MW 1 * ‖y‖ := H.norm_W_apply_le hθ y
    _ < max MW 1 * (s / max MW 1) := mul_lt_mul_of_pos_left hy hM
    _ = s := by field_simp

theorem normF_zero_real {θ : E} (hθ : conj θ = θ) : normF ω F K W 0 θ = 0 := by
  simp [normF, H.K_inv θ hθ]

theorem normF_deriv_real {θ : E} (hθ : conj θ = θ) :
    HasFDerivAt (fun y => normF ω F K W y θ) (blockDiag fun i => Λ i θ) 0 := by
  have h1 : HasFDerivAt (fun y : ∀ i, Xb i => K θ + W θ y) (W θ : (∀ i, Xb i) →L[ℂ] X) 0 :=
    ((W θ : (∀ i, Xb i) →L[ℂ] X).hasFDerivAt).const_add (K θ)
  have h2 : HasFDerivAt (fun x => F x θ) (A θ) (K θ + W θ 0) := by
    simpa using H.F_deriv θ hθ
  have h3 : HasFDerivAt (fun y : ∀ i, Xb i => F (K θ + W θ y) θ - K (θ + ω))
      ((A θ).comp (W θ : (∀ i, Xb i) →L[ℂ] X)) 0 := (h2.comp 0 h1).sub_const _
  have h4 : HasFDerivAt (fun y : ∀ i, Xb i => (W (θ + ω)).symm (F (K θ + W θ y) θ - K (θ + ω)))
      (((W (θ + ω)).symm : X →L[ℂ] (∀ i, Xb i)).comp
        ((A θ).comp (W θ : (∀ i, Xb i) →L[ℂ] X))) 0 :=
    (((W (θ + ω)).symm : X →L[ℂ] (∀ i, Xb i)).hasFDerivAt).comp 0 h3
  have e : ((W (θ + ω)).symm : X →L[ℂ] (∀ i, Xb i)).comp
      ((A θ).comp (W θ : (∀ i, Xb i) →L[ℂ] X)) = blockDiag fun i => Λ i θ := by
    rw [H.semiconj θ hθ]
    ext v
    simp
  rw [← e]
  exact h4

/-- **Reduction, forward direction.** The hypotheses in the original coordinates imply the
hypotheses in the normalised coordinates for `normF`. -/
theorem toReal : ∃ M' : ℝ,
    Thm6RealHyp conj ω (normF ω F K W) Λ Λinv α β I amin bm (r / max MW 1) M' δ₀ := by
  have hM : (0 : ℝ) < max MW 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max MW 1 * (MF + MF), ?_⟩
  exact
    { isConj := H.isConj
      omega := H.omega
      δ₀_pos := H.δ₀_pos
      r_pos := div_pos H.r_pos hM
      F_holo := by
        rintro ⟨y, θ⟩ ⟨hy, hθ⟩
        have hy' : ‖y‖ < r / max MW 1 := by simpa using hy
        exact (H.normF_diffAt hθ (H.W_apply_lt hθ hy')).differentiableWithinAt
      F_bound := fun θ hθ y hy => H.normF_bound hθ (H.W_apply_lt hθ hy)
      Λ_holo := H.Λ_holo
      Λ_bound := H.Λ_bound
      F_zero := fun θ hθ => H.normF_zero_real hθ
      F_deriv := fun θ hθ => H.normF_deriv_real hθ
      α_nonneg := H.α_nonneg
      α_le_β := H.α_le_β
      β_le := H.β_le
      bm_lt_one := H.bm_lt_one
      amin_pos := H.amin_pos
      amin_le := H.amin_le
      amin_attained := H.amin_attained
      I_proper := H.I_proper
      straight := H.straight
      Λinv_left := H.Λinv_left
      Λinv_right := H.Λinv_right
      inverse := H.inverse
      nonres := H.nonres }

end Thm6OrigHyp

end

end QPFoliation
