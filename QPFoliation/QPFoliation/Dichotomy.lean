import Mathlib

/-!
# Exponential dichotomies and the linear cohomological equation
(Definition 1, Lemma 3, the series of Step 1 and the homogeneous equations of Step 4)

`Θ` is an arbitrary set and `τ` plays the role of the rotation `θ ↦ θ + ω`. No topology on `Θ` is
used: these are the *bounded-solution* statements. Analyticity in `θ` is not formalised.
-/

namespace QPFoliation

open Filter Topology

/-! ## One-sided summation: `u(θ) - B(θ) u(θ+ω) = η(θ)` -/

section OneSided

variable {Θ V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `cocycle τ B θ k = B(θ) B(θ+ω) ⋯ B(θ+(k-1)ω)`. -/
def cocycle (τ : Θ → Θ) (B : Θ → V →L[ℝ] V) (θ : Θ) : ℕ → V →L[ℝ] V
  | 0 => ContinuousLinearMap.id ℝ V
  | k + 1 => (cocycle τ B θ k).comp (B (τ^[k] θ))

theorem cocycle_succ' (τ : Θ → Θ) (B : Θ → V →L[ℝ] V) (θ : Θ) (k : ℕ) :
    cocycle τ B θ (k + 1) = (B θ).comp (cocycle τ B (τ θ) k) := by
  induction k with
  | zero => ext x; simp [cocycle]
  | succ k ih =>
    rw [cocycle, ih, cocycle, ContinuousLinearMap.comp_assoc, Function.iterate_succ_apply]

variable {τ : Θ → Θ} {B : Θ → V →L[ℝ] V} {C q : ℝ}

theorem cocycle_term_le (hB : ∀ θ k, ‖cocycle τ B θ k‖ ≤ C * q ^ k) {η : Θ → V} {M : ℝ}
    (hη : ∀ θ, ‖η θ‖ ≤ M) (θ : Θ) (k : ℕ) :
    ‖cocycle τ B θ k (η (τ^[k] θ))‖ ≤ C * M * q ^ k := by
  have hC : 0 ≤ C := by have := hB θ 0; simp only [pow_zero, mul_one] at this
                        exact (norm_nonneg _).trans this
  calc ‖cocycle τ B θ k (η (τ^[k] θ))‖ ≤ ‖cocycle τ B θ k‖ * ‖η (τ^[k] θ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * q ^ k) * M :=
        mul_le_mul (hB θ k) (hη _) (norm_nonneg _) ((norm_nonneg _).trans (hB θ k))
    _ = C * M * q ^ k := by ring

theorem cocycle_summable [CompleteSpace V] (hq0 : 0 ≤ q) (hq : q < 1) (hB : ∀ θ k, ‖cocycle τ B θ k‖ ≤ C * q ^ k)
    {η : Θ → V} {M : ℝ} (hη : ∀ θ, ‖η θ‖ ≤ M) (θ : Θ) :
    Summable fun k => cocycle τ B θ k (η (τ^[k] θ)) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq).mul_left (C * M))
    (cocycle_term_le hB hη θ)

/-- The series solution of Step 1 (eq. FOIL-hom-fw-iter-exp with `k → ∞`). -/
noncomputable def seriesSol (τ : Θ → Θ) (B : Θ → V →L[ℝ] V) (η : Θ → V) (θ : Θ) : V :=
  ∑' k, cocycle τ B θ k (η (τ^[k] θ))

variable [CompleteSpace V]

/-- **Existence.** If `‖B(θ)⋯B(θ+(k-1)ω)‖ ≤ C q^k` with `q < 1` and `η` is bounded, the series
solves `u(θ) - B(θ) u(θ+ω) = η(θ)` (eq. FOIL-hom-fw-iter). -/
theorem seriesSol_spec (hq0 : 0 ≤ q) (hq : q < 1) (hB : ∀ θ k, ‖cocycle τ B θ k‖ ≤ C * q ^ k)
    {η : Θ → V} {M : ℝ} (hη : ∀ θ, ‖η θ‖ ≤ M) (θ : Θ) :
    seriesSol τ B η θ - B θ (seriesSol τ B η (τ θ)) = η θ := by
  have hs := cocycle_summable hq0 hq hB hη θ
  have hs' := cocycle_summable hq0 hq hB hη (τ θ)
  unfold seriesSol
  rw [hs.tsum_eq_zero_add, (B θ).map_tsum hs']
  have : ∀ k, cocycle τ B θ (k + 1) (η (τ^[k + 1] θ))
      = B θ (cocycle τ B (τ θ) k (η (τ^[k] (τ θ)))) := by
    intro k
    rw [cocycle_succ', Function.iterate_succ_apply]
    rfl
  simp only [this]
  simp [cocycle]

/-- The solution is bounded: `sup |u| ≤ C/(1-q) sup |η|`; it depends linearly on `η` by
construction. -/
theorem seriesSol_bound (hq0 : 0 ≤ q) (hq : q < 1) (hB : ∀ θ k, ‖cocycle τ B θ k‖ ≤ C * q ^ k)
    {η : Θ → V} {M : ℝ} (hη : ∀ θ, ‖η θ‖ ≤ M) (θ : Θ) :
    ‖seriesSol τ B η θ‖ ≤ C * M * (1 - q)⁻¹ :=
  tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq0 hq).mul_left (C * M))
    (cocycle_term_le hB hη θ)

omit [CompleteSpace V] in
/-- **Uniqueness.** A bounded solution of the homogeneous equation `v(θ) = B(θ) v(θ+ω)` vanishes.
This is the statement used for the "external" components in Step 4. -/
theorem homogeneous_eq_zero (hq0 : 0 ≤ q) (hq : q < 1)
    (hB : ∀ θ k, ‖cocycle τ B θ k‖ ≤ C * q ^ k) {v : Θ → V} {M : ℝ} (hv : ∀ θ, ‖v θ‖ ≤ M)
    (h : ∀ θ, v θ = B θ (v (τ θ))) (θ : Θ) : v θ = 0 := by
  have hiter : ∀ k, v θ = cocycle τ B θ k (v (τ^[k] θ)) := by
    intro k
    induction k with
    | zero => simp [cocycle]
    | succ k ih =>
      rw [cocycle, ContinuousLinearMap.comp_apply, Function.iterate_succ_apply', ← h]
      exact ih
  have hle : ∀ k, ‖v θ‖ ≤ C * M * q ^ k := by
    intro k
    rw [hiter k]
    exact cocycle_term_le hB hv θ k
  have hlim : Tendsto (fun k : ℕ => C * M * q ^ k) atTop (𝓝 (C * M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul _
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim hle)

/-- Existence and uniqueness of the bounded solution of `u(θ) - B(θ) u(θ+ω) = η(θ)`. -/
theorem existsUnique_bounded_solution (hq0 : 0 ≤ q) (hq : q < 1)
    (hB : ∀ θ k, ‖cocycle τ B θ k‖ ≤ C * q ^ k) {η : Θ → V} {M : ℝ} (hη : ∀ θ, ‖η θ‖ ≤ M) :
    ∃! u : Θ → V, (∃ M', ∀ θ, ‖u θ‖ ≤ M') ∧ ∀ θ, u θ - B θ (u (τ θ)) = η θ := by
  refine ⟨seriesSol τ B η, ⟨⟨_, seriesSol_bound hq0 hq hB hη⟩, seriesSol_spec hq0 hq hB hη⟩, ?_⟩
  rintro u ⟨⟨M', hM'⟩, hu⟩
  funext θ
  have hd : ∀ θ, ‖u θ - seriesSol τ B η θ‖ ≤ M' + C * M * (1 - q)⁻¹ := fun θ =>
    (norm_sub_le _ _).trans (add_le_add (hM' θ) (seriesSol_bound hq0 hq hB hη θ))
  have := homogeneous_eq_zero (v := fun θ => u θ - seriesSol τ B η θ) hq0 hq hB hd (fun θ => by
    have h1 := hu θ
    have h2 := seriesSol_spec hq0 hq hB hη θ
    simp only [map_sub]
    rw [← sub_eq_zero] at h1 h2 ⊢
    have : u θ - seriesSol τ B η θ - (B θ (u (τ θ)) - B θ (seriesSol τ B η (τ θ)))
        = (u θ - B θ (u (τ θ)) - η θ) - (seriesSol τ B η θ - B θ (seriesSol τ B η (τ θ)) - η θ) := by
      abel
    rw [this, h1, h2, sub_zero]) θ
  exact sub_eq_zero.mp this

end OneSided

/-! ## Definition 1 and Lemma 3 -/

section Dichotomy

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The propagator `Φ(θ,k) = A(θ+(k-1)ω) ⋯ A(θ)`, defined by `Φ(θ,k+1) = Φ(θ+ω,k) A(θ)`. -/
def fwd (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) : Θ → ℕ → X →L[ℝ] X
  | _, 0 => ContinuousLinearMap.id ℝ X
  | θ, k + 1 => (fwd τ A (τ θ) k).comp (A θ : X →L[ℝ] X)

/-- The backward product `A⁻¹(θ-kω) ⋯ A⁻¹(θ-ω)` of Definition 1. -/
def bwd (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) : Θ → ℕ → X →L[ℝ] X
  | _, 0 => ContinuousLinearMap.id ℝ X
  | θ, k + 1 => (bwd τ A (τ.symm θ) k).comp ((A (τ.symm θ)).symm : X →L[ℝ] X)

/-- **Definition 1 exactly as printed** (for invertible `A`): the same number `α` appears in both
inequalities. -/
structure IsDichotomyLiteral (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) (P : Θ → X →L[ℝ] X) (α : ℝ) :
    Prop where
  idem : ∀ θ x, P θ (P θ x) = P θ x
  inv : ∀ θ x, P (τ θ) (A θ x) = A θ (P θ x)
  bound : ∃ C > 0, ∀ k θ, ‖(fwd τ A θ k).comp (P θ)‖ ≤ C * α ^ k ∧
    ‖(bwd τ A θ k).comp (1 - P θ)‖ ≤ C * (α ^ k)⁻¹

/-- The dichotomy needed in the proof of Lemma 3 (and in the standard literature): rates
`a < 1` forwards on `rng P` and `b < 1` backwards on `ker P` (in the paper `a = α₋`,
`b = 1/α₊` with `α₋ < 1 < α₊`). -/
structure IsHyperbolic (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) (P : Θ → X →L[ℝ] X) (C a b : ℝ) :
    Prop where
  idem : ∀ θ x, P θ (P θ x) = P θ x
  inv : ∀ θ x, P (τ θ) (A θ x) = A θ (P θ x)
  stable : ∀ θ k, ‖(fwd τ A θ k).comp (P θ)‖ ≤ C * a ^ k
  unstable : ∀ θ k, ‖(bwd τ A θ k).comp (1 - P θ)‖ ≤ C * b ^ k

section Counterexample

variable (τ : Θ ≃ Θ)

private theorem fwd_refl (θ : Θ) (k : ℕ) :
    fwd τ (fun _ => ContinuousLinearEquiv.refl ℝ ℝ) θ k = ContinuousLinearMap.id ℝ ℝ := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih => rw [fwd, ih]; ext; simp

private theorem bwd_refl (θ : Θ) (k : ℕ) :
    bwd τ (fun _ => ContinuousLinearEquiv.refl ℝ ℝ) θ k = ContinuousLinearMap.id ℝ ℝ := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih => rw [bwd, ih]; ext; simp

/-- **Definition 1 as printed is too weak.** For the scalar cocycle `A ≡ 1` *every* `α > 0`
admits a "dichotomy" in the sense of the printed definition (with `P = I` if `α ≥ 1` and `P = 0`
if `α ≤ 1`), so the resolvent set is `(0,∞)` and the dichotomy spectrum is empty, although it
should be `{1}`. -/
theorem literal_resolvent_is_everything {α : ℝ} (hα : 0 < α) :
    ∃ P : Θ → ℝ →L[ℝ] ℝ, IsDichotomyLiteral τ (fun _ => ContinuousLinearEquiv.refl ℝ ℝ) P α := by
  rcases le_total 1 α with h | h
  · refine ⟨fun _ => ContinuousLinearMap.id ℝ ℝ, ⟨fun _ _ => rfl, fun _ _ => rfl, 1, one_pos, ?_⟩⟩
    intro k θ
    rw [fwd_refl, bwd_refl]
    constructor
    · calc ‖(ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.id ℝ ℝ)‖ ≤ 1 :=
            ContinuousLinearMap.norm_id_le
        _ ≤ 1 * α ^ k := by rw [one_mul]; exact one_le_pow₀ h
    · have : (1 : ℝ →L[ℝ] ℝ) - ContinuousLinearMap.id ℝ ℝ = 0 := sub_self _
      rw [this]
      simp only [ContinuousLinearMap.comp_zero, norm_zero]
      positivity
  · refine ⟨fun _ => 0, ⟨fun _ _ => by simp, fun _ _ => by simp, 1, one_pos, ?_⟩⟩
    intro k θ
    rw [fwd_refl, bwd_refl]
    constructor
    · simp only [ContinuousLinearMap.comp_zero, norm_zero]
      positivity
    · rw [sub_zero, one_mul]
      calc ‖(ContinuousLinearMap.id ℝ ℝ).comp (1 : ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
            ContinuousLinearMap.norm_id_le
        _ ≤ (α ^ k)⁻¹ := (one_le_inv₀ (pow_pos hα k)).mpr (pow_le_one₀ hα.le h)

/-- **Lemma 3 fails for Definition 1 as printed.** For `A ≡ 1` we have `1 ∈ 𝓡(A;ω)` in the sense
of the printed definition, but `x(θ+ω) = A(θ) x(θ) + η(θ)` with `η = 0` has the two distinct
bounded solutions `x ≡ 0` and `x ≡ 1`. -/
theorem lemma3_fails_for_literal_definition [Nonempty Θ] :
    (∃ P : Θ → ℝ →L[ℝ] ℝ, IsDichotomyLiteral τ (fun _ => ContinuousLinearEquiv.refl ℝ ℝ) P 1) ∧
    ∃ x y : Θ → ℝ, x ≠ y ∧ (∀ θ, ‖x θ‖ ≤ 1) ∧ (∀ θ, ‖y θ‖ ≤ 1) ∧
      (∀ θ, x (τ θ) = ContinuousLinearEquiv.refl ℝ ℝ (x θ) + 0) ∧
      (∀ θ, y (τ θ) = ContinuousLinearEquiv.refl ℝ ℝ (y θ) + 0) := by
  refine ⟨literal_resolvent_is_everything τ one_pos, fun _ => 0, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h (Classical.arbitrary Θ)
    simp at this
  all_goals simp

end Counterexample


/-! ### Lemma 3 for the corrected notion of dichotomy -/

section Lemma3

variable {τ : Θ ≃ Θ} {A : Θ → X ≃L[ℝ] X} {P : Θ → X →L[ℝ] X} {C a b : ℝ}

/-- Stable transfer map `B_s(θ) = A(θ-ω) P(θ-ω)`. -/
def Bs (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) (P : Θ → X →L[ℝ] X) (θ : Θ) : X →L[ℝ] X :=
  ((A (τ.symm θ) : X →L[ℝ] X)).comp (P (τ.symm θ))

/-- Unstable transfer map `B_u(θ) = A(θ)⁻¹ (I - P(θ+ω))`. -/
def Bu (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) (P : Θ → X →L[ℝ] X) (θ : Θ) : X →L[ℝ] X :=
  (((A θ).symm : X →L[ℝ] X)).comp (1 - P (τ θ))

theorem Bs_apply (θ : Θ) (y : X) : Bs τ A P θ y = A (τ.symm θ) (P (τ.symm θ) y) := rfl

theorem Bu_apply (θ : Θ) (y : X) : Bu τ A P θ y = (A θ).symm (y - P (τ θ) y) := by
  simp [Bu]

theorem one_sub_apply' (θ : Θ) (y : X) : (1 - P θ) y = y - P θ y := by simp

theorem IsHyperbolic.inv_symm (h : IsHyperbolic τ A P C a b) (θ : Θ) (y : X) :
    P θ ((A θ).symm y) = (A θ).symm (P (τ θ) y) := by
  have := h.inv θ ((A θ).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [this, ContinuousLinearEquiv.symm_apply_apply]

/-- invariance, written at `θ - ω`. -/
theorem IsHyperbolic.inv' (h : IsHyperbolic τ A P C a b) (θ : Θ) (y : X) :
    A (τ.symm θ) (P (τ.symm θ) y) = P θ (A (τ.symm θ) y) := by
  have := h.inv (τ.symm θ) y
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- `B_s(θ) ⋯ B_s(θ-(k-1)ω) P(θ-kω) = Φ(θ-kω,k) P(θ-kω)`: the interleaved projections can be
collected by invariance. -/
theorem cocycle_Bs_apply (h : IsHyperbolic τ A P C a b) (θ : Θ) (k : ℕ) (x : X) :
    cocycle τ.symm (Bs τ A P) θ k (P (τ.symm^[k] θ) x)
      = fwd τ A (τ.symm^[k] θ) k (P (τ.symm^[k] θ) x) := by
  induction k generalizing x with
  | zero => simp [cocycle, fwd]
  | succ k ih =>
    have e1 : τ.symm^[k + 1] θ = τ.symm (τ.symm^[k] θ) := Function.iterate_succ_apply' _ _ _
    rw [e1]
    have hA : A (τ.symm (τ.symm^[k] θ)) (P (τ.symm (τ.symm^[k] θ)) x)
        = P (τ.symm^[k] θ) (A (τ.symm (τ.symm^[k] θ)) x) := h.inv' _ x
    have hBs : Bs τ A P (τ.symm^[k] θ) (P (τ.symm (τ.symm^[k] θ)) x)
        = P (τ.symm^[k] θ) (A (τ.symm (τ.symm^[k] θ)) x) := by
      rw [Bs_apply, h.idem, hA]
    calc cocycle τ.symm (Bs τ A P) θ (k + 1) (P (τ.symm (τ.symm^[k] θ)) x)
        = cocycle τ.symm (Bs τ A P) θ k
            (Bs τ A P (τ.symm^[k] θ) (P (τ.symm (τ.symm^[k] θ)) x)) := rfl
      _ = fwd τ A (τ.symm^[k] θ) k
            (A (τ.symm (τ.symm^[k] θ)) (P (τ.symm (τ.symm^[k] θ)) x)) := by rw [hBs, ih, ← hA]
      _ = fwd τ A (τ (τ.symm (τ.symm^[k] θ))) k
            (A (τ.symm (τ.symm^[k] θ)) (P (τ.symm (τ.symm^[k] θ)) x)) := by
          rw [Equiv.apply_symm_apply]
      _ = fwd τ A (τ.symm (τ.symm^[k] θ)) (k + 1) (P (τ.symm (τ.symm^[k] θ)) x) := rfl

theorem cocycle_Bs_succ (h : IsHyperbolic τ A P C a b) (θ : Θ) (k : ℕ) :
    cocycle τ.symm (Bs τ A P) θ (k + 1)
      = (fwd τ A (τ.symm^[k + 1] θ) (k + 1)).comp (P (τ.symm^[k + 1] θ)) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ← cocycle_Bs_apply h]
  have e1 : τ.symm^[k + 1] θ = τ.symm (τ.symm^[k] θ) := Function.iterate_succ_apply' _ _ _
  rw [e1]
  show cocycle τ.symm (Bs τ A P) θ k (Bs τ A P (τ.symm^[k] θ) x)
    = cocycle τ.symm (Bs τ A P) θ k
        (Bs τ A P (τ.symm^[k] θ) (P (τ.symm (τ.symm^[k] θ)) x))
  rw [Bs_apply, Bs_apply, h.idem]

theorem IsHyperbolic.P_compl (h : IsHyperbolic τ A P C a b) (θ : Θ) (x : X) :
    P θ (x - P θ x) = 0 := by
  rw [map_sub, h.idem, sub_self]

/-- `B_u(θ) ⋯ B_u(θ+(k-1)ω) (I-P(θ+kω)) = A⁻¹(θ) ⋯ A⁻¹(θ+(k-1)ω) (I - P(θ+kω))`. -/
theorem cocycle_Bu_apply (h : IsHyperbolic τ A P C a b) (θ : Θ) (k : ℕ) (x : X) :
    cocycle τ (Bu τ A P) θ k (x - P (τ^[k] θ) x)
      = bwd τ A (τ^[k] θ) k (x - P (τ^[k] θ) x) := by
  induction k generalizing x with
  | zero => simp [cocycle, bwd]
  | succ k ih =>
    have e1 : τ^[k + 1] θ = τ (τ^[k] θ) := Function.iterate_succ_apply' _ _ _
    rw [e1]
    have hPw := h.P_compl (τ (τ^[k] θ)) x
    have hBu : Bu τ A P (τ^[k] θ) (x - P (τ (τ^[k] θ)) x)
        = (A (τ^[k] θ)).symm (x - P (τ (τ^[k] θ)) x) := by rw [Bu_apply, hPw, sub_zero]
    have hPv : P (τ^[k] θ) ((A (τ^[k] θ)).symm (x - P (τ (τ^[k] θ)) x)) = 0 := by
      rw [h.inv_symm, hPw, map_zero]
    have hih := ih ((A (τ^[k] θ)).symm (x - P (τ (τ^[k] θ)) x))
    rw [hPv, sub_zero] at hih
    calc cocycle τ (Bu τ A P) θ (k + 1) (x - P (τ (τ^[k] θ)) x)
        = cocycle τ (Bu τ A P) θ k (Bu τ A P (τ^[k] θ) (x - P (τ (τ^[k] θ)) x)) := rfl
      _ = bwd τ A (τ^[k] θ) k ((A (τ^[k] θ)).symm (x - P (τ (τ^[k] θ)) x)) := by
          rw [hBu, hih]
      _ = bwd τ A (τ.symm (τ (τ^[k] θ))) k
            ((A (τ.symm (τ (τ^[k] θ)))).symm (x - P (τ (τ^[k] θ)) x)) := by
          rw [Equiv.symm_apply_apply]
      _ = bwd τ A (τ (τ^[k] θ)) (k + 1) (x - P (τ (τ^[k] θ)) x) := rfl

theorem cocycle_Bu_succ (h : IsHyperbolic τ A P C a b) (θ : Θ) (k : ℕ) :
    cocycle τ (Bu τ A P) θ (k + 1)
      = (bwd τ A (τ^[k + 1] θ) (k + 1)).comp (1 - P (τ^[k + 1] θ)) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, one_sub_apply', ← cocycle_Bu_apply h]
  have e1 : τ^[k + 1] θ = τ (τ^[k] θ) := Function.iterate_succ_apply' _ _ _
  rw [e1]
  show cocycle τ (Bu τ A P) θ k (Bu τ A P (τ^[k] θ) x)
    = cocycle τ (Bu τ A P) θ k (Bu τ A P (τ^[k] θ) (x - P (τ (τ^[k] θ)) x))
  rw [Bu_apply, Bu_apply, h.P_compl, sub_zero]

theorem IsHyperbolic.norm_P_le (h : IsHyperbolic τ A P C a b) (θ : Θ) : ‖P θ‖ ≤ C := by
  have := h.stable θ 0
  simpa [fwd] using this

theorem IsHyperbolic.norm_cocycle_Bs_le (h : IsHyperbolic τ A P C a b) (ha0 : 0 ≤ a) (θ : Θ)
    (k : ℕ) : ‖cocycle τ.symm (Bs τ A P) θ k‖ ≤ max C 1 * a ^ k := by
  cases k with
  | zero =>
    simp only [cocycle, pow_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
  | succ k =>
    rw [cocycle_Bs_succ h]
    exact (h.stable _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ha0 _))

theorem IsHyperbolic.norm_cocycle_Bu_le (h : IsHyperbolic τ A P C a b) (hb0 : 0 ≤ b) (θ : Θ)
    (k : ℕ) : ‖cocycle τ (Bu τ A P) θ k‖ ≤ max C 1 * b ^ k := by
  cases k with
  | zero =>
    simp only [cocycle, pow_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
  | succ k =>
    rw [cocycle_Bu_succ h]
    exact (h.unstable _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hb0 _))

/-- **Lemma 3 (bounded-solution part, invertible `A`).** If the cocycle has a dichotomy with
rates `a < 1` (forward, on `rng P`) and `b < 1` (backward, on `ker P`), then for every bounded
`η` the equation `x(θ+ω) = A(θ) x(θ) + η(θ)` has a unique bounded solution.

This statement has no norm bound and needs `A(θ)` invertible. The bound `‖x‖ ≤ c ‖η‖` with the
paper's constant, linearity in `η` and the non-invertible case are in `Lemma3.lean`
(`lemma3_with_bound`, `lemma3_general`, `lemma3Sol_add`, `lemma3Sol_smul`). Analyticity of the
solution is not formalised anywhere. -/
theorem lemma3 [CompleteSpace X] (h : IsHyperbolic τ A P C a b) (ha0 : 0 ≤ a) (ha : a < 1)
    (hb0 : 0 ≤ b) (hb : b < 1) {η : Θ → X} {M : ℝ} (hη : ∀ θ, ‖η θ‖ ≤ M) :
    ∃! x : Θ → X, (∃ M', ∀ θ, ‖x θ‖ ≤ M') ∧ ∀ θ, x (τ θ) = A θ (x θ) + η θ := by
  have hBs := h.norm_cocycle_Bs_le ha0
  have hBu := h.norm_cocycle_Bu_le hb0
  have hC1 : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  -- the stable part
  have hηs : ∀ θ, ‖P θ (η (τ.symm θ))‖ ≤ C * M := fun θ =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (h.norm_P_le θ) (hη _) (norm_nonneg _)
        ((norm_nonneg _).trans (h.norm_P_le θ)))
  obtain ⟨us, hus, Ms, husb⟩ : ∃ us : Θ → X,
      (∀ θ, us θ - Bs τ A P θ (us (τ.symm θ)) = P θ (η (τ.symm θ))) ∧ ∃ Ms, ∀ θ, ‖us θ‖ ≤ Ms :=
    ⟨_, seriesSol_spec ha0 ha hBs hηs, _, seriesSol_bound ha0 ha hBs hηs⟩
  -- the unstable part
  have hηu : ∀ θ, ‖-(Bu τ A P θ (η θ))‖ ≤ max C 1 * b * M := fun θ => by
    rw [norm_neg]
    have h1 : ‖Bu τ A P θ‖ ≤ max C 1 * b := by simpa [cocycle] using hBu θ 1
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul h1 (hη _) (norm_nonneg _) (mul_nonneg hC1 hb0))
  obtain ⟨uu, huu, Mu, huub⟩ : ∃ uu : Θ → X,
      (∀ θ, uu θ - Bu τ A P θ (uu (τ θ)) = -(Bu τ A P θ (η θ))) ∧ ∃ Mu, ∀ θ, ‖uu θ‖ ≤ Mu :=
    ⟨_, seriesSol_spec hb0 hb hBu hηu, _, seriesSol_bound hb0 hb hBu hηu⟩
  -- `u_s ∈ rng P`, `u_u ∈ ker P`
  have hPs : ∀ θ, P θ (us θ) = us θ := by
    intro θ
    have e : us θ = P θ (η (τ.symm θ) + A (τ.symm θ) (us (τ.symm θ))) := by
      rw [map_add, ← h.inv', ← Bs_apply]
      exact sub_eq_iff_eq_add.mp (hus θ)
    rw [e, h.idem]
  have hPBu : ∀ θ y, P θ (Bu τ A P θ y) = 0 := by
    intro θ y
    rw [Bu_apply, h.inv_symm, map_sub, h.idem, sub_self, map_zero]
  have hPu : ∀ θ, P θ (uu θ) = 0 := by
    intro θ
    rw [sub_eq_iff_eq_add.mp (huu θ), map_add, map_neg, hPBu, hPBu, neg_zero, add_zero]
  have hABu : ∀ θ y, A θ (Bu τ A P θ y) = y - P (τ θ) y := by
    intro θ y
    rw [Bu_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun θ => us θ + uu θ, ⟨⟨Ms + Mu, fun θ =>
    (norm_add_le _ _).trans (add_le_add (husb θ) (huub θ))⟩, ?_⟩, ?_⟩
  · intro θ
    have S1 : us (τ θ) = P (τ θ) (η θ) + A θ (us θ) := by
      have := hus (τ θ)
      rw [Bs_apply, Equiv.symm_apply_apply, hPs] at this
      exact sub_eq_iff_eq_add.mp this
    have U1 : A θ (uu θ) = uu (τ θ) - η θ + P (τ θ) (η θ) := by
      rw [sub_eq_iff_eq_add.mp (huu θ), map_add, map_neg, hABu, hABu, hPu]
      abel
    show us (τ θ) + uu (τ θ) = A θ (us θ + uu θ) + η θ
    rw [map_add, S1, U1]
    abel
  · rintro y ⟨⟨M', hM'⟩, hy⟩
    funext θ
    -- the difference solves the homogeneous equation
    set d : Θ → X := fun θ => y θ - (us θ + uu θ) with hd_def
    have hdb : ∀ θ, ‖d θ‖ ≤ M' + (Ms + Mu) := fun θ =>
      (norm_sub_le _ _).trans (add_le_add (hM' θ)
        ((norm_add_le _ _).trans (add_le_add (husb θ) (huub θ))))
    have hx : ∀ θ, us (τ θ) + uu (τ θ) = A θ (us θ + uu θ) + η θ := by
      intro θ
      have S1 : us (τ θ) = P (τ θ) (η θ) + A θ (us θ) := by
        have := hus (τ θ)
        rw [Bs_apply, Equiv.symm_apply_apply, hPs] at this
        exact sub_eq_iff_eq_add.mp this
      have U1 : A θ (uu θ) = uu (τ θ) - η θ + P (τ θ) (η θ) := by
        rw [sub_eq_iff_eq_add.mp (huu θ), map_add, map_neg, hABu, hABu, hPu]
        abel
      rw [map_add, S1, U1]
      abel
    have hd : ∀ θ, d (τ θ) = A θ (d θ) := by
      intro θ
      show y (τ θ) - (us (τ θ) + uu (τ θ)) = A θ (y θ - (us θ + uu θ))
      rw [hy, hx, map_sub]
      abel
    have hd' : ∀ θ, d θ = A (τ.symm θ) (d (τ.symm θ)) := by
      intro θ
      have := hd (τ.symm θ)
      rwa [Equiv.apply_symm_apply] at this
    -- stable component vanishes
    have hPd : ∀ θ, P θ (d θ) = 0 := by
      refine homogeneous_eq_zero (τ := τ.symm) (B := Bs τ A P) (v := fun θ => P θ (d θ))
        (M := C * (M' + (Ms + Mu))) ha0 ha hBs ?_ ?_
      · intro θ
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (h.norm_P_le θ) (hdb θ) (norm_nonneg _)
            ((norm_nonneg _).trans (h.norm_P_le θ)))
      · intro θ
        show P θ (d θ) = Bs τ A P θ (P (τ.symm θ) (d (τ.symm θ)))
        rw [Bs_apply, h.idem, h.inv', ← hd']
    -- unstable component vanishes
    have hd0 : ∀ θ, d θ = 0 := by
      refine homogeneous_eq_zero (τ := τ) (B := Bu τ A P) (v := d) hb0 hb hBu hdb ?_
      intro θ
      rw [Bu_apply, hPd, sub_zero, hd, ContinuousLinearEquiv.symm_apply_apply]
    exact sub_eq_zero.mp (hd0 θ)

end Lemma3

end Dichotomy

end QPFoliation
