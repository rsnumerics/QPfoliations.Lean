import Mathlib
import PaperLib.Analysis.BanachHolomorphic.Analyticity
import TauCeti.Analysis.Complex.UniformLimit
import QPFoliationAnalytic.Thm6Schwarz

/-!
# A quantitative inverse function theorem for a holomorphic family (Step 3, `R⁻¹`)

For a family `R(·,θ)` of holomorphic maps with `R(0,θ) = 0` and invertible linear part `L(θ)`
(uniformly bounded inverse `Li(θ)`), bounded on the unit ball uniformly in `θ ∈ S`, we construct
the local inverse `lgInv R rin u θ` on a ball of radius `rZ0` that does not depend on `θ`,
together with the Lipschitz constants `L₀, L₁, L₂` of Step 3 and joint holomorphy in `(u,θ)`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace QPFoliation

open Set Metric Filter Topology

section Cauchy

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- The derivative of a holomorphic map is holomorphic. -/
theorem holo_fderiv_differentiableOn {f : X → Y} {s : Set X} (hs : IsOpen s)
    (hd : DifferentiableOn ℂ f s) : DifferentiableOn ℂ (fderiv ℂ f) s := by
  have hc : ContDiffOn ℂ 2 f s := hd.contDiffOn_of_completeSpace hs
  exact (hc.fderiv_of_isOpen hs (m := 1) (by norm_num)).differentiableOn (by norm_num)

/-- Cauchy estimate on the half ball. -/
theorem holo_fderiv_bound {f : X → Y} {c : X} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball c r)) (hM : ∀ y ∈ ball c r, ‖f y‖ ≤ M) {z : X}
    (hz : z ∈ ball c (r / 2)) : ‖fderiv ℂ f z‖ ≤ 4 * M / r := by
  have hsub : ball z (r / 2) ⊆ ball c r := fun y hy => by
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle y z c]
  have := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hd.mono hsub) (half_pos hr)
    fun y hy => hM y (hsub hy)
  calc ‖fderiv ℂ f z‖ ≤ 2 * M / (r / 2) := this
    _ = 4 * M / r := by field_simp; ring

/-- The derivative is Lipschitz on the quarter ball, with a constant that depends on the bound
and the radius only. -/
theorem holo_fderiv_lipschitz {f : X → Y} {c : X} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball c r)) (hM : ∀ y ∈ ball c r, ‖f y‖ ≤ M) {z z' : X}
    (hz : z ∈ ball c (r / 4)) (hz' : z' ∈ ball c (r / 4)) :
    ‖fderiv ℂ f z - fderiv ℂ f z'‖ ≤ 32 * M / r ^ 2 * ‖z - z'‖ := by
  have hsub : ball c (r / 2) ⊆ ball c r := ball_subset_ball (by linarith)
  have hgd : DifferentiableOn ℂ (fderiv ℂ f) (ball c (r / 2)) :=
    (holo_fderiv_differentiableOn isOpen_ball hd).mono hsub
  have hgb : ∀ y ∈ ball c (r / 2), ‖fderiv ℂ f y‖ ≤ 4 * M / r := fun y hy =>
    holo_fderiv_bound hr hd hM hy
  have hb : ∀ y ∈ ball c (r / 4), ‖fderiv ℂ (fderiv ℂ f) y‖ ≤ 32 * M / r ^ 2 := fun y hy => by
    have := holo_fderiv_bound (half_pos hr) hgd hgb (z := y) (by
      rw [mem_ball] at hy ⊢; linarith)
    calc ‖fderiv ℂ (fderiv ℂ f) y‖ ≤ 4 * (4 * M / r) / (r / 2) := this
      _ = 32 * M / r ^ 2 := by field_simp; ring
  have hsub4 : ball c (r / 4) ⊆ ball c (r / 2) := ball_subset_ball (by linarith)
  exact (convex_ball c (r / 4)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hgd y (hsub4 hy)).differentiableAt (isOpen_ball.mem_nhds (hsub4 hy))) hb hz' hz

end Cauchy

section Inverse

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Hypotheses on the family `R(·,θ)`. -/
structure LeafMapHyp (S : Set E) (R : Z → E → Z) (L Li : E → Z →L[ℂ] Z) (MR CLi : ℝ) :
    Prop where
  isOpen : IsOpen S
  holo : DifferentiableOn ℂ (fun q : Z × E => R q.1 q.2) (ball 0 1 ×ˢ S)
  bound : ∀ θ ∈ S, ∀ z, ‖z‖ < 1 → ‖R z θ‖ ≤ MR
  MR_nonneg : 0 ≤ MR
  zero : ∀ θ ∈ S, R 0 θ = 0
  deriv : ∀ θ ∈ S, HasFDerivAt (fun z => R z θ) (L θ) 0
  left : ∀ θ ∈ S, ∀ z, Li θ (L θ z) = z
  right : ∀ θ ∈ S, ∀ z, L θ (Li θ z) = z
  Li_bound : ∀ θ ∈ S, ‖Li θ‖ ≤ CLi
  CLi_pos : 0 < CLi

/-- Lipschitz constant of `D₁R` on the quarter ball. -/
noncomputable def lgK2 (MR : ℝ) : ℝ := 32 * MR + 1

/-- Radius of the ball on which `R(·,θ)` is inverted. -/
noncomputable def lgRin (MR CLi : ℝ) : ℝ := min (1 / 4) (1 / (2 * CLi * lgK2 MR))

/-- Radius of the ball on which `R(·,θ)⁻¹` is defined. -/
noncomputable def lgRZ (MR CLi : ℝ) : ℝ := lgRin MR CLi / (4 * CLi)

open Classical in
/-- The local inverse `R(·,θ)⁻¹`. -/
noncomputable def lgInv (R : Z → E → Z) (rin : ℝ) (u : Z) (θ : E) : Z :=
  if h : ∃ z, ‖z‖ < rin ∧ R z θ = u then h.choose else 0

/-- `D₁R⁻¹`. -/
noncomputable def lgInvD (R : Z → E → Z) (rin : ℝ) (u : Z) (θ : E) : Z →L[ℂ] Z :=
  ContinuousLinearMap.inverse (fderiv ℂ (fun z => R z θ) (lgInv R rin u θ))

variable {S : Set E} {R : Z → E → Z} {L Li : E → Z →L[ℂ] Z} {MR CLi : ℝ}

theorem lgK2_pos (hMR : 0 ≤ MR) : 0 < lgK2 MR := by unfold lgK2; linarith

namespace LeafMapHyp

variable (H : LeafMapHyp S R L Li MR CLi)
include H

theorem rin_pos : 0 < lgRin MR CLi := by
  have := lgK2_pos H.MR_nonneg
  have := H.CLi_pos
  unfold lgRin
  positivity

theorem rin_le : lgRin MR CLi ≤ 1 / 4 := min_le_left _ _

theorem K2_rin : lgK2 MR * lgRin MR CLi ≤ 1 / (2 * CLi) := by
  have hK := lgK2_pos H.MR_nonneg
  have hC := H.CLi_pos
  calc lgK2 MR * lgRin MR CLi ≤ lgK2 MR * (1 / (2 * CLi * lgK2 MR)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
    _ = 1 / (2 * CLi) := by field_simp

theorem rZ_pos : 0 < lgRZ MR CLi := div_pos H.rin_pos (by have := H.CLi_pos; positivity)

theorem fib_diff {θ : E} (hθ : θ ∈ S) : DifferentiableOn ℂ (fun z => R z θ) (ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun z : Z => (z, θ)) (ball 0 1) :=
    (differentiable_id.prodMk (differentiable_const θ)).differentiableOn
  exact H.holo.comp h1 fun z hz => ⟨hz, hθ⟩

theorem fib_diffAt {θ : E} (hθ : θ ∈ S) {z : Z} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun z => R z θ) z :=
  (H.fib_diff hθ z (by simpa using hz)).differentiableAt (isOpen_ball.mem_nhds (by simpa using hz))

theorem fderiv_zero {θ : E} (hθ : θ ∈ S) : fderiv ℂ (fun z => R z θ) 0 = L θ :=
  (H.deriv θ hθ).fderiv

/-- `‖D₁R(z,θ) - D₁R(z',θ)‖ ≤ K₂ ‖z - z'‖` on the quarter ball. -/
theorem dR_lip {θ : E} (hθ : θ ∈ S) {z z' : Z} (hz : ‖z‖ < 1 / 4) (hz' : ‖z'‖ < 1 / 4) :
    ‖fderiv ℂ (fun z => R z θ) z - fderiv ℂ (fun z => R z θ) z'‖ ≤ lgK2 MR * ‖z - z'‖ := by
  have := holo_fderiv_lipschitz (c := (0 : Z)) one_pos (H.fib_diff hθ)
    (fun y hy => H.bound θ hθ y (by simpa using hy)) (z := z) (z' := z')
    (by simpa using hz) (by simpa using hz')
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold lgK2
  norm_num

theorem dR_close {θ : E} (hθ : θ ∈ S) {z : Z} (hz : ‖z‖ < lgRin MR CLi) :
    ‖fderiv ℂ (fun z => R z θ) z - L θ‖ ≤ 1 / (2 * CLi) := by
  have h := H.dR_lip hθ (hz.trans_le H.rin_le) (z' := 0) (by norm_num)
  rw [H.fderiv_zero hθ, sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hz.le (lgK2_pos H.MR_nonneg).le).trans H.K2_rin)

/-- `R(·,θ) - L(θ)` is `1/(2 C_L)`-Lipschitz on the ball of radius `rin`. -/
theorem approx {θ : E} (hθ : θ ∈ S) {z z' : Z} (hz : ‖z‖ < lgRin MR CLi)
    (hz' : ‖z'‖ < lgRin MR CLi) :
    ‖R z θ - R z' θ - L θ (z - z')‖ ≤ 1 / (2 * CLi) * ‖z - z'‖ := by
  have hd : ∀ y ∈ ball (0 : Z) (lgRin MR CLi),
      DifferentiableAt ℂ (fun z => R z θ - L θ z) y := fun y hy =>
    (H.fib_diffAt hθ (lt_of_lt_of_le (by simpa using hy) (H.rin_le.trans (by norm_num)))).sub
      (L θ).differentiableAt
  have hb : ∀ y ∈ ball (0 : Z) (lgRin MR CLi),
      ‖fderiv ℂ (fun z => R z θ - L θ z) y‖ ≤ 1 / (2 * CLi) := fun y hy => by
    have hy' : ‖y‖ < lgRin MR CLi := by simpa using hy
    have e : fderiv ℂ (fun z => R z θ - L θ z) y = fderiv ℂ (fun z => R z θ) y - L θ := by
      have := ((H.fib_diffAt hθ (hy'.trans_le (H.rin_le.trans (by norm_num)))).hasFDerivAt.sub
        (L θ).hasFDerivAt).fderiv
      exact this
    rw [e]
    exact H.dR_close hθ hy'
  have := (convex_ball (0 : Z) (lgRin MR CLi)).norm_image_sub_le_of_norm_fderiv_le hd hb
    (x := z') (y := z) (by simpa using hz') (by simpa using hz)
  simpa [map_sub, sub_sub_sub_comm] using this

/-- `R(·,θ)` is expanding: `‖z - z'‖ ≤ 2 C_L ‖R z - R z'‖`. -/
theorem lower {θ : E} (hθ : θ ∈ S) {z z' : Z} (hz : ‖z‖ < lgRin MR CLi)
    (hz' : ‖z'‖ < lgRin MR CLi) : ‖z - z'‖ ≤ 2 * CLi * ‖R z θ - R z' θ‖ := by
  have hC := H.CLi_pos
  have h1 : ‖z - z'‖ ≤ CLi * ‖L θ (z - z')‖ := by
    calc ‖z - z'‖ = ‖Li θ (L θ (z - z'))‖ := by rw [H.left θ hθ]
      _ ≤ ‖Li θ‖ * ‖L θ (z - z')‖ := (Li θ).le_opNorm _
      _ ≤ CLi * ‖L θ (z - z')‖ := mul_le_mul_of_nonneg_right (H.Li_bound θ hθ) (norm_nonneg _)
  have h2 : ‖L θ (z - z')‖ ≤ ‖R z θ - R z' θ‖ + 1 / (2 * CLi) * ‖z - z'‖ := by
    have := H.approx hθ hz hz'
    have h3 : ‖L θ (z - z')‖ ≤ ‖R z θ - R z' θ‖ + ‖R z θ - R z' θ - L θ (z - z')‖ := by
      have := norm_sub_le (R z θ - R z' θ) (R z θ - R z' θ - L θ (z - z'))
      simpa using this
    linarith
  have h4 : CLi * (1 / (2 * CLi) * ‖z - z'‖) = ‖z - z'‖ / 2 := by field_simp
  have := mul_le_mul_of_nonneg_left h2 hC.le
  rw [mul_add, h4] at this
  linarith

/-- Lower bound for the derivative. -/
theorem dR_lower {θ : E} (hθ : θ ∈ S) {z : Z} (hz : ‖z‖ < lgRin MR CLi) (x : Z) :
    ‖x‖ ≤ 2 * CLi * ‖fderiv ℂ (fun z => R z θ) z x‖ := by
  have hC := H.CLi_pos
  set T := fderiv ℂ (fun z => R z θ) z
  have h1 : ‖x‖ ≤ CLi * ‖L θ x‖ := by
    calc ‖x‖ = ‖Li θ (L θ x)‖ := by rw [H.left θ hθ]
      _ ≤ ‖Li θ‖ * ‖L θ x‖ := (Li θ).le_opNorm _
      _ ≤ CLi * ‖L θ x‖ := mul_le_mul_of_nonneg_right (H.Li_bound θ hθ) (norm_nonneg _)
  have h2 : ‖L θ x‖ ≤ ‖T x‖ + 1 / (2 * CLi) * ‖x‖ := by
    have h3 : ‖(T - L θ) x‖ ≤ 1 / (2 * CLi) * ‖x‖ :=
      ((T - L θ).le_opNorm x).trans (mul_le_mul_of_nonneg_right (H.dR_close hθ hz) (norm_nonneg _))
    have h4 : ‖L θ x‖ ≤ ‖T x‖ + ‖(T - L θ) x‖ := by
      have := norm_sub_le (T x) ((T - L θ) x)
      simpa using this
    linarith
  have h4 : CLi * (1 / (2 * CLi) * ‖x‖) = ‖x‖ / 2 := by field_simp
  have := mul_le_mul_of_nonneg_left h2 hC.le
  rw [mul_add, h4] at this
  linarith

/-- The linear part as an equivalence. -/
noncomputable def eL {θ : E} (hθ : θ ∈ S) : Z ≃L[ℂ] Z :=
  ContinuousLinearEquiv.equivOfInverse (L θ) (Li θ) (H.left θ hθ) (H.right θ hθ)

/-- The derivative `D₁R(z,θ)` is invertible for `‖z‖ < rin`, with `‖inverse‖ ≤ 2 C_L`. -/
theorem dR_equiv {θ : E} (hθ : θ ∈ S) {z : Z} (hz : ‖z‖ < lgRin MR CLi) :
    ∃ e : Z ≃L[ℂ] Z, (e : Z →L[ℂ] Z) = fderiv ℂ (fun z => R z θ) z ∧
      ‖(e.symm : Z →L[ℂ] Z)‖ ≤ 2 * CLi := by
  have hC := H.CLi_pos
  set T := fderiv ℂ (fun z => R z θ) z with hT
  set t : Z →L[ℂ] Z := (Li θ).comp (L θ - T) with ht
  have htn : ‖t‖ < 1 := by
    have h1 : ‖L θ - T‖ ≤ 1 / (2 * CLi) := by rw [norm_sub_rev]; exact H.dR_close hθ hz
    calc ‖t‖ ≤ ‖Li θ‖ * ‖L θ - T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ CLi * (1 / (2 * CLi)) := mul_le_mul (H.Li_bound θ hθ) h1 (norm_nonneg _) hC.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  let u : (Z →L[ℂ] Z)ˣ := Units.oneSub t htn
  let e : Z ≃L[ℂ] Z := (ContinuousLinearEquiv.ofUnit u).trans (H.eL hθ)
  have he : (e : Z →L[ℂ] Z) = T := by
    ext x
    show L θ ((1 - t) x) = T x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ht,
      ContinuousLinearMap.comp_apply, map_sub, H.right θ hθ]
    abel
  refine ⟨e, he, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
  have := H.dR_lower hθ hz (e.symm y)
  rw [← hT, ← he] at this
  simpa using this

/-- Surjectivity: every `u` with `‖u‖ < rZ0` has a preimage in the ball of radius `rin`. -/
theorem surj {θ : E} (hθ : θ ∈ S) {u : Z} (hu : ‖u‖ < lgRZ MR CLi) :
    ∃ z, ‖z‖ < lgRin MR CLi ∧ R z θ = u := by
  have hC := H.CLi_pos
  have hr := H.rin_pos
  by_cases hLi : ‖Li θ‖ = 0
  · have hz : ∀ z : Z, z = 0 := fun z => by
      have : Li θ = 0 := norm_eq_zero.mp hLi
      rw [← H.left θ hθ z, this]; rfl
    exact ⟨0, by simpa using hr, by rw [H.zero θ hθ, hz u]⟩
  have hLi0 : 0 < ‖Li θ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hLi)
  set c : NNReal := ⟨1 / (2 * CLi), by positivity⟩ with hc
  have happ : ApproximatesLinearOn (fun z => R z θ) (H.eL hθ : Z →L[ℂ] Z)
      (ball 0 (lgRin MR CLi)) c := fun x hx y hy => by
    have := H.approx hθ (z := x) (z' := y) (by simpa using hx) (by simpa using hy)
    exact this
  have hsub : closedBall (0 : Z) (lgRin MR CLi / 2) ⊆ ball 0 (lgRin MR CLi) :=
    closedBall_subset_ball (by linarith)
  have hs := happ.surjOn_closedBall_of_nonlinearRightInverse
    (H.eL hθ).toNonlinearRightInverse (ε := lgRin MR CLi / 2) (b := 0) (by positivity) hsub
  have hnn : ((H.eL hθ).toNonlinearRightInverse.nnNorm : ℝ) = ‖Li θ‖ := rfl
  have hmem : u ∈ closedBall (R 0 θ) ((((H.eL hθ).toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - c)
      * (lgRin MR CLi / 2)) := by
    rw [H.zero θ hθ, mem_closedBall_zero_iff, hnn]
    have h1 : 1 / CLi ≤ ‖Li θ‖⁻¹ := by
      rw [one_div]; exact inv_anti₀ hLi0 (H.Li_bound θ hθ)
    have h2 : (c : ℝ) = 1 / (2 * CLi) := rfl
    have h3 : lgRZ MR CLi = (1 / CLi - 1 / (2 * CLi)) * (lgRin MR CLi / 2) := by
      unfold lgRZ; field_simp; ring
    calc ‖u‖ ≤ lgRZ MR CLi := hu.le
      _ = (1 / CLi - 1 / (2 * CLi)) * (lgRin MR CLi / 2) := h3
      _ ≤ (‖Li θ‖⁻¹ - c) * (lgRin MR CLi / 2) := by
          rw [h2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨z, hz, hzu⟩ := hs hmem
  exact ⟨z, by simpa using hsub hz, hzu⟩

theorem lgInv_eq {θ : E} (hθ : θ ∈ S) {z u : Z} (hz : ‖z‖ < lgRin MR CLi) (hzu : R z θ = u) :
    lgInv R (lgRin MR CLi) u θ = z := by
  have h : ∃ z, ‖z‖ < lgRin MR CLi ∧ R z θ = u := ⟨z, hz, hzu⟩
  unfold lgInv
  rw [dif_pos h]
  have h1 := H.lower hθ h.choose_spec.1 hz
  rw [h.choose_spec.2, hzu, sub_self, norm_zero, mul_zero] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

theorem lgInv_spec {θ : E} (hθ : θ ∈ S) {u : Z} (hu : ‖u‖ < lgRZ MR CLi) :
    ‖lgInv R (lgRin MR CLi) u θ‖ < lgRin MR CLi ∧ R (lgInv R (lgRin MR CLi) u θ) θ = u := by
  obtain ⟨z, hz, hzu⟩ := H.surj hθ hu
  rw [H.lgInv_eq hθ hz hzu]
  exact ⟨hz, hzu⟩

theorem lgInv_zero {θ : E} (hθ : θ ∈ S) : lgInv R (lgRin MR CLi) 0 θ = 0 :=
  H.lgInv_eq hθ (by simpa using H.rin_pos) (H.zero θ hθ)

theorem lgInv_lip {θ : E} (hθ : θ ∈ S) {u v : Z} (hu : ‖u‖ < lgRZ MR CLi)
    (hv : ‖v‖ < lgRZ MR CLi) :
    ‖lgInv R (lgRin MR CLi) u θ - lgInv R (lgRin MR CLi) v θ‖ ≤ 2 * CLi * ‖u - v‖ := by
  have h1 := H.lgInv_spec hθ hu
  have h2 := H.lgInv_spec hθ hv
  have := H.lower hθ h1.1 h2.1
  rwa [h1.2, h2.2] at this

theorem lgInv_continuousAt {θ : E} (hθ : θ ∈ S) {u : Z} (hu : ‖u‖ < lgRZ MR CLi) :
    ContinuousAt (fun u => lgInv R (lgRin MR CLi) u θ) u := by
  refine continuousAt_of_locally_lipschitz (sub_pos.mpr hu) (2 * CLi) fun y hy => ?_
  have hy' : ‖y‖ < lgRZ MR CLi := by
    have := norm_sub_norm_le y u
    rw [dist_eq_norm] at hy
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  exact H.lgInv_lip hθ hy' hu

theorem lgInv_hasFDerivAt {θ : E} (hθ : θ ∈ S) {u : Z} (hu : ‖u‖ < lgRZ MR CLi) :
    HasFDerivAt (fun u => lgInv R (lgRin MR CLi) u θ) (lgInvD R (lgRin MR CLi) u θ) u := by
  have hs := H.lgInv_spec hθ hu
  obtain ⟨e, he, -⟩ := H.dR_equiv hθ hs.1
  have h1 : HasFDerivAt (fun z => R z θ) (e : Z →L[ℂ] Z) (lgInv R (lgRin MR CLi) u θ) := by
    rw [he]
    exact (H.fib_diffAt hθ (hs.1.trans_le (H.rin_le.trans (by norm_num)))).hasFDerivAt
  have h2 : ∀ᶠ y in 𝓝 u, R (lgInv R (lgRin MR CLi) y θ) θ = y := by
    have : ∀ᶠ y in 𝓝 u, ‖y‖ < lgRZ MR CLi := (continuous_norm.tendsto u).eventually_lt_const hu
    exact this.mono fun y hy => (H.lgInv_spec hθ hy).2
  have h3 := HasFDerivAt.of_local_left_inverse (H.lgInv_continuousAt hθ hu) h1 h2
  have h4 : lgInvD R (lgRin MR CLi) u θ = (e.symm : Z →L[ℂ] Z) := by
    unfold lgInvD
    rw [← he, ContinuousLinearMap.inverse_equiv]
  rw [h4]
  exact h3

theorem lgInvD_norm_le {θ : E} (hθ : θ ∈ S) {u : Z} (hu : ‖u‖ < lgRZ MR CLi) :
    ‖lgInvD R (lgRin MR CLi) u θ‖ ≤ 2 * CLi := by
  obtain ⟨e, he, hn⟩ := H.dR_equiv hθ (H.lgInv_spec hθ hu).1
  unfold lgInvD
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact hn

theorem lgInvD_zero {θ : E} (hθ : θ ∈ S) : lgInvD R (lgRin MR CLi) 0 θ = Li θ := by
  unfold lgInvD
  rw [H.lgInv_zero hθ, H.fderiv_zero hθ]
  have : (L θ : Z →L[ℂ] Z) = ((H.eL hθ : Z ≃L[ℂ] Z) : Z →L[ℂ] Z) := rfl
  rw [this, ContinuousLinearMap.inverse_equiv]
  rfl

/-- Lipschitz constant of `D₁R⁻¹`. -/
theorem lgInvD_lip {θ : E} (hθ : θ ∈ S) {u v : Z} (hu : ‖u‖ < lgRZ MR CLi)
    (hv : ‖v‖ < lgRZ MR CLi) :
    ‖lgInvD R (lgRin MR CLi) u θ - lgInvD R (lgRin MR CLi) v θ‖
      ≤ 8 * CLi ^ 3 * lgK2 MR * ‖u - v‖ := by
  have hC := H.CLi_pos
  have hsu := H.lgInv_spec hθ hu
  have hsv := H.lgInv_spec hθ hv
  obtain ⟨e₁, he₁, hn₁⟩ := H.dR_equiv hθ hsu.1
  obtain ⟨e₂, he₂, hn₂⟩ := H.dR_equiv hθ hsv.1
  have h1 : lgInvD R (lgRin MR CLi) u θ = (e₁.symm : Z →L[ℂ] Z) := by
    unfold lgInvD; rw [← he₁, ContinuousLinearMap.inverse_equiv]
  have h2 : lgInvD R (lgRin MR CLi) v θ = (e₂.symm : Z →L[ℂ] Z) := by
    unfold lgInvD; rw [← he₂, ContinuousLinearMap.inverse_equiv]
  have h3 : (e₁.symm : Z →L[ℂ] Z) - (e₂.symm : Z →L[ℂ] Z)
      = (e₁.symm : Z →L[ℂ] Z).comp (((e₂ : Z →L[ℂ] Z) - (e₁ : Z →L[ℂ] Z)).comp
          (e₂.symm : Z →L[ℂ] Z)) := by
    ext x
    simp
  have h4 : ‖(e₂ : Z →L[ℂ] Z) - (e₁ : Z →L[ℂ] Z)‖ ≤ lgK2 MR * (2 * CLi * ‖u - v‖) := by
    rw [he₁, he₂, norm_sub_rev]
    refine (H.dR_lip hθ (hsu.1.trans_le H.rin_le) (hsv.1.trans_le H.rin_le)).trans ?_
    exact mul_le_mul_of_nonneg_left (H.lgInv_lip hθ hu hv) (lgK2_pos H.MR_nonneg).le
  rw [h1, h2, h3]
  have hK := lgK2_pos H.MR_nonneg
  calc ‖(e₁.symm : Z →L[ℂ] Z).comp (((e₂ : Z →L[ℂ] Z) - (e₁ : Z →L[ℂ] Z)).comp
          (e₂.symm : Z →L[ℂ] Z))‖
      ≤ ‖(e₁.symm : Z →L[ℂ] Z)‖ * (‖(e₂ : Z →L[ℂ] Z) - (e₁ : Z →L[ℂ] Z)‖
          * ‖(e₂.symm : Z →L[ℂ] Z)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 2 * CLi * (lgK2 MR * (2 * CLi * ‖u - v‖) * (2 * CLi)) := by
        gcongr
    _ = 8 * CLi ^ 3 * lgK2 MR * ‖u - v‖ := by ring

theorem isOpen_dom : IsOpen (ball (0 : Z) 1 ×ˢ S) := isOpen_ball.prod H.isOpen

/-- The fibre derivative is the partial derivative of the joint map. -/
theorem fderiv_fib {θ : E} (hθ : θ ∈ S) {z : Z} (hz : ‖z‖ < 1) :
    fderiv ℂ (fun z => R z θ) z
      = (fderiv ℂ (fun q : Z × E => R q.1 q.2) (z, θ)).comp (ContinuousLinearMap.inl ℂ Z E) := by
  have hp : (z, θ) ∈ ball (0 : Z) 1 ×ˢ S := ⟨by simpa using hz, hθ⟩
  have h1 : HasFDerivAt (fun q : Z × E => R q.1 q.2)
      (fderiv ℂ (fun q : Z × E => R q.1 q.2) (z, θ)) (z, θ) :=
    ((H.holo _ hp).differentiableAt (H.isOpen_dom.mem_nhds hp)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : Z => (z, θ)) (ContinuousLinearMap.inl ℂ Z E) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const θ z)
  exact (h1.comp z h2).fderiv

/-- **Joint holomorphy of `(u,θ) ↦ R⁻¹(u,θ)`.** (Proved directly, so that the phase space `E`
need not be complete.) -/
theorem lgInv_differentiableAt {θ₀ : E} (hθ : θ₀ ∈ S) {u₀ : Z} (hu : ‖u₀‖ < lgRZ MR CLi) :
    DifferentiableAt ℂ (fun q : Z × E => lgInv R (lgRin MR CLi) q.1 q.2) (u₀, θ₀) := by
  have hC := H.CLi_pos
  have hs := H.lgInv_spec hθ hu
  set φ : Z × E → Z := fun q => lgInv R (lgRin MR CLi) q.1 q.2 with hφ
  set z₀ := lgInv R (lgRin MR CLi) u₀ θ₀ with hz₀
  have hz1 : ‖z₀‖ < 1 := hs.1.trans_le (H.rin_le.trans (by norm_num))
  have hp₀ : (z₀, θ₀) ∈ ball (0 : Z) 1 ×ˢ S := ⟨by simpa using hz1, hθ⟩
  set D := fderiv ℂ (fun q : Z × E => R q.1 q.2) (z₀, θ₀) with hD
  have hDfull : HasFDerivAt (fun q : Z × E => R q.1 q.2) D (z₀, θ₀) :=
    ((H.holo _ hp₀).differentiableAt (H.isOpen_dom.mem_nhds hp₀)).hasFDerivAt
  obtain ⟨ez, hez, -⟩ := H.dR_equiv hθ hs.1
  have hDz : ∀ x : Z, D (x, 0) = ez x := fun x => by
    have h1 := H.fderiv_fib hθ hz1
    rw [← hez] at h1
    have := congrArg (fun T : Z →L[ℂ] Z => T x) h1
    simpa using this.symm
  have hDsplit : ∀ (x : Z) (b : E), D (x, b) = ez x + D (0, b) := fun x b => by
    have : (x, b) = (x, (0 : E)) + ((0 : Z), b) := by simp
    rw [this, map_add, hDz]
  -- good points
  have hgood : ∀ᶠ q : Z × E in 𝓝 (u₀, θ₀), ‖q.1‖ < lgRZ MR CLi ∧ q.2 ∈ S := by
    have h1 : ∀ᶠ q : Z × E in 𝓝 (u₀, θ₀), ‖q.1‖ < lgRZ MR CLi :=
      ((continuous_norm.comp continuous_fst).tendsto (u₀, θ₀)).eventually_lt_const hu
    have h2 : ∀ᶠ q : Z × E in 𝓝 (u₀, θ₀), q.2 ∈ S :=
      (continuous_snd.tendsto (u₀, θ₀)) (H.isOpen.mem_nhds hθ)
    exact h1.and h2
  -- `φ` is Lipschitz at the point
  have hO1 : (fun q : Z × E => q.1 - u₀) =O[𝓝 (u₀, θ₀)] fun q => q - (u₀, θ₀) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun q => by
      rw [one_mul]; exact norm_fst_le (q - (u₀, θ₀)))
  have hOs : (fun q : Z × E => q.2 - θ₀) =O[𝓝 (u₀, θ₀)] fun q => q - (u₀, θ₀) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun q => by
      rw [one_mul]; exact norm_snd_le (q - (u₀, θ₀)))
  have hθd : DifferentiableAt ℂ (fun θ : E => R z₀ θ) θ₀ := by
    have h1 : DifferentiableAt ℂ (fun θ : E => (z₀, θ)) θ₀ :=
      (differentiableAt_const z₀).prodMk differentiableAt_id
    exact ((H.holo _ hp₀).differentiableAt (H.isOpen_dom.mem_nhds hp₀)).comp θ₀ h1
  have hO2 : (fun q : Z × E => R z₀ q.2 - R z₀ θ₀) =O[𝓝 (u₀, θ₀)] fun q => q - (u₀, θ₀) :=
    ((hθd.hasFDerivAt.isBigO_sub).comp_tendsto (continuous_snd.tendsto (u₀, θ₀))).trans hOs
  have hφO : (fun q : Z × E => φ q - z₀) =O[𝓝 (u₀, θ₀)] fun q => q - (u₀, θ₀) := by
    refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound (2 * CLi) ?_) (hO1.sub hO2)
    filter_upwards [hgood] with q hq
    have h1 := H.lgInv_spec hq.2 hq.1
    have h2 := H.lower hq.2 h1.1 hs.1
    rw [h1.2] at h2
    have h3 : q.1 - u₀ - (R z₀ q.2 - R z₀ θ₀) = q.1 - R z₀ q.2 := by rw [hs.2]; abel
    rw [h3]
    exact h2
  have htend : Tendsto (fun q : Z × E => (φ q, q.2)) (𝓝 (u₀, θ₀)) (𝓝 (z₀, θ₀)) := by
    have h0 : Tendsto (fun q : Z × E => q - (u₀, θ₀)) (𝓝 (u₀, θ₀)) (𝓝 0) := by
      have h : Continuous fun q : Z × E => q - (u₀, θ₀) := by fun_prop
      exact h.tendsto' _ _ (sub_self _)
    have h1 : Tendsto (fun q : Z × E => φ q - z₀) (𝓝 (u₀, θ₀)) (𝓝 0) := hφO.trans_tendsto h0
    have h2 : Tendsto φ (𝓝 (u₀, θ₀)) (𝓝 z₀) := by
      have := h1.add_const z₀
      simpa using this
    exact h2.prodMk_nhds (continuous_snd.tendsto (u₀, θ₀))
  have hpO : (fun q : Z × E => (φ q, q.2) - (z₀, θ₀)) =O[𝓝 (u₀, θ₀)] fun q => q - (u₀, θ₀) := by
    have := hφO.prod_left hOs
    simpa using this
  have hlo := (hDfull.isLittleO.comp_tendsto htend).trans_isBigO hpO
  let T : Z × E →L[ℂ] Z := (ez.symm : Z →L[ℂ] Z).comp (ContinuousLinearMap.fst ℂ Z E
      - D.comp ((ContinuousLinearMap.inr ℂ Z E).comp (ContinuousLinearMap.snd ℂ Z E)))
  have hlo2 : (fun q : Z × E => (ez.symm : Z →L[ℂ] Z)
      (R (φ q) q.2 - R z₀ θ₀ - D ((φ q, q.2) - (z₀, θ₀)))) =o[𝓝 (u₀, θ₀)]
      fun q => q - (u₀, θ₀) :=
    ((ez.symm : Z →L[ℂ] Z).isBigO_comp _ _).trans_isLittleO hlo
  have hfin : HasFDerivAt φ T (u₀, θ₀) := by
    refine HasFDerivAt.of_isLittleO ?_
    have hneg := hlo2.neg_left
    refine hneg.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hgood] with q hq
    have h1 := H.lgInv_spec hq.2 hq.1
    have h2 : R (φ q) q.2 = q.1 := h1.2
    have h3 : D ((φ q, q.2) - (z₀, θ₀)) = ez (φ q - z₀) + (D (0, q.2) - D (0, θ₀)) := by
      have h5 : D (0, q.2 - θ₀) = D (0, q.2) - D (0, θ₀) := by rw [← map_sub]; simp
      rw [Prod.mk_sub_mk, hDsplit, h5]
    have h4 : φ (u₀, θ₀) = z₀ := rfl
    rw [h2, hs.2, h3, h4]
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, map_sub, map_add, ContinuousLinearEquiv.symm_apply_apply,
      Prod.fst_sub, Prod.snd_sub]
    abel
  exact hfin.differentiableAt

/-- **Joint holomorphy of `(u,θ) ↦ D₁R⁻¹(u,θ)`.** -/
theorem lgInvD_differentiableAt {θ₀ : E} (hθ : θ₀ ∈ S) {u₀ : Z} (hu : ‖u₀‖ < lgRZ MR CLi) :
    DifferentiableAt ℂ (fun q : Z × E => lgInvD R (lgRin MR CLi) q.1 q.2) (u₀, θ₀) := by
  have hs := H.lgInv_spec hθ hu
  set z₀ := lgInv R (lgRin MR CLi) u₀ θ₀ with hz₀
  have hz1 : ‖z₀‖ < 1 := hs.1.trans_le (H.rin_le.trans (by norm_num))
  have hp₀ : (z₀, θ₀) ∈ ball (0 : Z) 1 ×ˢ S := ⟨by simpa using hz1, hθ⟩
  have hG := H.lgInv_differentiableAt hθ hu
  have hfd : DifferentiableAt ℂ (fderiv ℂ (fun q : Z × E => R q.1 q.2)) (z₀, θ₀) :=
    (holo_fderiv_differentiableOn H.isOpen_dom H.holo _ hp₀).differentiableAt
      (H.isOpen_dom.mem_nhds hp₀)
  have hpair : DifferentiableAt ℂ
      (fun q : Z × E => (lgInv R (lgRin MR CLi) q.1 q.2, q.2)) (u₀, θ₀) :=
    hG.prodMk differentiableAt_snd
  have hcomp : DifferentiableAt ℂ (fun q : Z × E =>
      (fderiv ℂ (fun q : Z × E => R q.1 q.2) (lgInv R (lgRin MR CLi) q.1 q.2, q.2)).comp
        (ContinuousLinearMap.inl ℂ Z E)) (u₀, θ₀) :=
    (hfd.comp (u₀, θ₀) hpair).clm_comp (differentiableAt_const _)
  obtain ⟨ez, hez, -⟩ := H.dR_equiv hθ hs.1
  have hval : (fderiv ℂ (fun q : Z × E => R q.1 q.2) (z₀, θ₀)).comp
      (ContinuousLinearMap.inl ℂ Z E) = (ez : Z →L[ℂ] Z) := by
    rw [hez, H.fderiv_fib hθ hz1]
  have hinv : DifferentiableAt ℂ (ContinuousLinearMap.inverse : (Z →L[ℂ] Z) → (Z →L[ℂ] Z))
      ((fderiv ℂ (fun q : Z × E => R q.1 q.2) (z₀, θ₀)).comp
        (ContinuousLinearMap.inl ℂ Z E)) := by
    rw [hval]
    exact (contDiffAt_map_inverse (n := 1) ez).differentiableAt (by norm_num)
  have hc2 := hinv.comp (u₀, θ₀) hcomp
  refine hc2.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ q in 𝓝 (u₀, θ₀),
      (lgInv R (lgRin MR CLi) q.1 q.2, q.2) ∈ ball (0 : Z) 1 ×ˢ S :=
    hpair.continuousAt (H.isOpen_dom.mem_nhds hp₀)
  filter_upwards [hnear] with q hq
  show lgInvD R (lgRin MR CLi) q.1 q.2 = _
  unfold lgInvD
  rw [H.fderiv_fib hq.2 (by simpa using hq.1)]
  rfl

end LeafMapHyp

end Inverse

end QPFoliation
