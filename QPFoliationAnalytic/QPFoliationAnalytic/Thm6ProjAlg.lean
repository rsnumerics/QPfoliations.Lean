import QPFoliationAnalytic.Thm6FullSetting
import QPFoliationAnalytic.Thm6Original

/-!
# Linking Proposition 4 to Theorem 7: matrix and cocycle algebra

Helper lemmas: `matCLM` is multiplicative, bounded by entrywise bounds and holomorphic when the
entries are; the frame equivalence `y ↦ Σ_i W_i y_i`; the cocycles of the blocks `Λ_i` and of
their inverses expressed through `matProp` and `matBack`.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Matrix

section mat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c]

theorem proj_matCLM_apply (M : Matrix a b ℂ) (v : b → ℂ) : matCLM M v = M *ᵥ v := rfl

theorem proj_matCLM_mul (M : Matrix a b ℂ) (N : Matrix b c ℂ) :
    matCLM (M * N) = (matCLM M).comp (matCLM N) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show (M * N) *ᵥ v = M *ᵥ (N *ᵥ v)
  rw [Matrix.mulVec_mulVec]

theorem proj_matCLM_one : matCLM (1 : Matrix b b ℂ) = ContinuousLinearMap.id ℂ (b → ℂ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show (1 : Matrix b b ℂ) *ᵥ v = v
  rw [Matrix.one_mulVec]

theorem proj_norm_matCLM_le (M : Matrix a b ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i j, ‖M i j‖ ≤ B) : ‖matCLM M‖ ≤ Fintype.card b * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  show ‖(M *ᵥ v) i‖ ≤ _
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, M i j * v j‖ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : b, B * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (hB i j) (norm_le_pi_norm v j) (norm_nonneg _) hB0
    _ = Fintype.card b * B * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem proj_hol_norm {S : Set E} {M : E → Matrix a b ℂ} (h : Prop4Hol S M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ θ ∈ S, ‖matCLM (M θ)‖ ≤ c := by
  obtain ⟨B, hB⟩ := h.2
  refine ⟨Fintype.card b * max B 0, by positivity, fun θ hθ => ?_⟩
  exact proj_norm_matCLM_le _ (le_max_right _ _) fun i j => (hB θ hθ i j).trans (le_max_left _ _)

theorem proj_matCLM_eq_sum [DecidableEq a] (M : Matrix a b ℂ) :
    matCLM M = ∑ i, ∑ j, M i j •
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : b => ℂ) j).smulRight
        (Pi.single i (1 : ℂ) : a → ℂ)) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp only [proj_matCLM_apply, Matrix.mulVec, dotProduct, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [Ne.symm hik]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem proj_matCLM_diffOn {S : Set E} {M : E → Matrix a b ℂ}
    (h : ∀ i j, DifferentiableOn ℂ (fun θ => M θ i j) S) :
    DifferentiableOn ℂ (fun θ => matCLM (M θ)) S := by
  classical
  simp only [proj_matCLM_eq_sum]
  exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
    (h i j).smul_const _

end mat

section frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {d : ι → ℕ}

/-- `y ↦ Σ_i W_i y_i`. -/
noncomputable def proj_WL (Wm : ∀ i, Matrix n (Fin (d i)) ℂ) :
    (∀ i, Fin (d i) → ℂ) →L[ℂ] (n → ℂ) :=
  ∑ i, (matCLM (Wm i)).comp (ContinuousLinearMap.proj i)

/-- `x ↦ (U_i x)_i`. -/
noncomputable def proj_UL (Um : ∀ i, Matrix (Fin (d i)) n ℂ) :
    (n → ℂ) →L[ℂ] (∀ i, Fin (d i) → ℂ) :=
  ContinuousLinearMap.pi fun i => matCLM (Um i)

theorem proj_WL_apply (Wm : ∀ i, Matrix n (Fin (d i)) ℂ) (y : ∀ i, Fin (d i) → ℂ) :
    proj_WL Wm y = ∑ i, Wm i *ᵥ y i := by
  simp only [proj_WL, ContinuousLinearMap.sum_apply]
  rfl

theorem proj_UL_apply (Um : ∀ i, Matrix (Fin (d i)) n ℂ) (x : n → ℂ) (i : ι) :
    proj_UL Um x i = Um i *ᵥ x := rfl

theorem proj_norm_WL_le (Wm : ∀ i, Matrix n (Fin (d i)) ℂ) :
    ‖proj_WL Wm‖ ≤ ∑ i, ‖matCLM (Wm i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun y => ?_
  rw [proj_WL_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((matCLM (Wm i)).le_opNorm (y i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg _))

theorem proj_norm_UL_le (Um : ∀ i, Matrix (Fin (d i)) n ℂ) :
    ‖proj_UL Um‖ ≤ ∑ i, ‖matCLM (Um i)‖ := by
  have h0 : 0 ≤ ∑ i, ‖matCLM (Um i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun x => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg h0 (norm_nonneg _))]
  intro i
  refine ((matCLM (Um i)).le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun i => ‖matCLM (Um i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)

/-- The frame as a continuous linear equivalence. -/
noncomputable def proj_frameEquiv (Wm : ∀ i, Matrix n (Fin (d i)) ℂ)
    (Um : ∀ i, Matrix (Fin (d i)) n ℂ) (hself : ∀ i, Um i * Wm i = 1)
    (hne : ∀ i k, i ≠ k → Um i * Wm k = 0) (hsum : ∑ i, Wm i * Um i = 1) :
    (∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (proj_WL Wm) (proj_UL Um)
    (fun y => by
      funext i
      rw [proj_UL_apply, proj_WL_apply, Matrix.mulVec_sum]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mulVec_mulVec, hself, Matrix.one_mulVec]
      · intro k _ hki
        rw [Matrix.mulVec_mulVec, hne i k (Ne.symm hki), Matrix.zero_mulVec]
      · intro h; exact absurd (Finset.mem_univ i) h)
    (fun x => by
      rw [proj_WL_apply]
      simp only [proj_UL_apply, Matrix.mulVec_mulVec]
      rw [← Matrix.sum_mulVec, hsum, Matrix.one_mulVec])

theorem proj_frameEquiv_coe (Wm : ∀ i, Matrix n (Fin (d i)) ℂ)
    (Um : ∀ i, Matrix (Fin (d i)) n ℂ) (hself : ∀ i, Um i * Wm i = 1)
    (hne : ∀ i k, i ≠ k → Um i * Wm k = 0) (hsum : ∑ i, Wm i * Um i = 1) :
    ((proj_frameEquiv Wm Um hself hne hsum : (∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ)) :
      (∀ i, Fin (d i) → ℂ) →L[ℂ] (n → ℂ)) = proj_WL Wm := rfl

theorem proj_frameEquiv_symm_coe (Wm : ∀ i, Matrix n (Fin (d i)) ℂ)
    (Um : ∀ i, Matrix (Fin (d i)) n ℂ) (hself : ∀ i, Um i * Wm i = 1)
    (hne : ∀ i k, i ≠ k → Um i * Wm k = 0) (hsum : ∑ i, Wm i * Um i = 1) :
    (((proj_frameEquiv Wm Um hself hne hsum).symm : (n → ℂ) ≃L[ℂ] (∀ i, Fin (d i) → ℂ)) :
      (n → ℂ) →L[ℂ] (∀ i, Fin (d i) → ℂ)) = proj_UL Um := rfl

end frame

section cocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem proj_iter_add (ω θ : E) (k : ℕ) : (fun θ : E => θ + ω)^[k] θ = θ + (k : ℂ) • ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]; push_cast; rw [add_smul, one_smul, add_assoc]

theorem proj_iter_sub (ω θ : E) (k : ℕ) : (fun θ : E => θ - ω)^[k] θ = θ - (k : ℂ) • ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]; push_cast; rw [add_smul, one_smul, sub_sub]

theorem proj_propagator_matProp (ω : E) (M : E → Matrix n n ℂ) (θ : E) (k : ℕ) :
    propagator (fun θ => θ + ω) (fun θ => matCLM (M θ)) θ k = matCLM (matProp ω M θ k) := by
  induction k with
  | zero => exact proj_matCLM_one.symm
  | succ k ih =>
    rw [propagator_succ', ih, proj_iter_add]
    exact (proj_matCLM_mul _ _).symm

theorem proj_propagator_matBack (ω : E) (L : E → Matrix n n ℂ) (θ : E) (k : ℕ) :
    propagator (fun θ => θ - ω) (fun θ => matCLM (L (θ - ω))) θ k
      = matCLM (matBack ω L θ k) := by
  induction k with
  | zero => exact proj_matCLM_one.symm
  | succ k ih =>
    rw [propagator_succ', ih, proj_iter_sub]
    show (matCLM (L (θ - (k : ℂ) • ω - ω))).comp _ = matCLM (L (θ - ((k : ℂ) + 1) • ω) * _)
    rw [proj_matCLM_mul, add_smul, one_smul, sub_sub]

end cocycle

end QPFoliation
