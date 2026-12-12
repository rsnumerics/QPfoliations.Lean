import QPFoliation.Dichotomy
import QPFoliation.AdaptedNorms

/-!
# Lemma 3 in full generality (bounded-solution part)

Compared with `lemma3` in `Dichotomy.lean` this file

* drops the invertibility of `A(θ)`: as in the Remark after Definition 1, `A(θ)` only has to be
  invertible as a map `ker P(θ) → ker P(θ+ω)`. This is encoded by a family `N θ` which plays the
  role of `A(θ)⁻¹ (I - P(θ+ω))` (`IsDichotomyGen`);
* gives the explicit constant `c = C (1/(1-a) + b/(1-b))` in `sup |x| ≤ c sup |η|`
  (`a = α₋`, `b = 1/α₊` in the notation of the proof of Lemma 3);
* proves that the solution depends linearly on `η`.

Analyticity of the solution (the remaining claim of Lemma 3) is **not** formalised.
-/

namespace QPFoliation

open Filter Topology

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exponential dichotomy with rates `a` (forward, on `rng P`) and `b` (backward, on `ker P`) for
a cocycle `A` that need **not** be invertible. `N θ` is the inverse of the restriction
`A(θ) : ker P(θ) → ker P(θ+ω)`, extended by zero to `rng P(θ+ω)`; in the paper's notation
`N θ = A(θ)⁻¹ (I - P(θ+ω))`. Then
`cocycle τ N θ k ∘ (1 - P(θ+kω)) = A⁻¹(θ) ⋯ A⁻¹(θ+(k-1)ω) (I - P(θ+kω))`,
which is the second product of Definition 1 evaluated at the point `θ + kω`. -/
structure IsDichotomyGen (τ : Θ ≃ Θ) (A : Θ → X →L[ℝ] X) (P N : Θ → X →L[ℝ] X) (C a b : ℝ) :
    Prop where
  idem : ∀ θ x, P θ (P θ x) = P θ x
  inv : ∀ θ x, P (τ θ) (A θ x) = A θ (P θ x)
  right_inv : ∀ θ y, A θ (N θ y) = y - P (τ θ) y
  left_inv : ∀ θ x, N θ (A θ x) = x - P θ x
  N_P : ∀ θ y, N θ (P (τ θ) y) = 0
  stable : ∀ θ k, ‖(propagator τ A θ k).comp (P θ)‖ ≤ C * a ^ k
  unstable : ∀ θ k, ‖(cocycle τ N θ k).comp (1 - P (τ^[k] θ))‖ ≤ C * b ^ k

/-- Stable transfer map `B_s(θ) = A(θ-ω) P(θ-ω)` (no invertibility needed). -/
def BsL (τ : Θ ≃ Θ) (A : Θ → X →L[ℝ] X) (P : Θ → X →L[ℝ] X) (θ : Θ) : X →L[ℝ] X :=
  (A (τ.symm θ)).comp (P (τ.symm θ))

section

variable {τ : Θ ≃ Θ} {A : Θ → X →L[ℝ] X} {P N : Θ → X →L[ℝ] X} {C a b : ℝ}

theorem BsL_apply (θ : Θ) (y : X) : BsL τ A P θ y = A (τ.symm θ) (P (τ.symm θ) y) := rfl

namespace IsDichotomyGen

theorem inv' (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (y : X) :
    A (τ.symm θ) (P (τ.symm θ) y) = P θ (A (τ.symm θ) y) := by
  have := h.inv (τ.symm θ) y
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- `N θ = N θ (I - P(θ+ω))`. -/
theorem N_compl (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (y : X) :
    N θ (y - P (τ θ) y) = N θ y := by
  rw [map_sub, h.N_P, sub_zero]

/-- `N θ` maps into `ker P(θ)`. -/
theorem P_N (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (y : X) : P θ (N θ y) = 0 := by
  have h1 := h.left_inv θ (N θ y)
  rw [h.right_inv, h.N_compl] at h1
  have : N θ y - (N θ y - P θ (N θ y)) = 0 := by rw [← h1, sub_self]
  simpa using this

theorem norm_P_le (h : IsDichotomyGen τ A P N C a b) (θ : Θ) : ‖P θ‖ ≤ C := by
  have := h.stable θ 0
  simpa [propagator] using this

theorem C_nonneg (h : IsDichotomyGen τ A P N C a b) [Nonempty Θ] : 0 ≤ C :=
  (norm_nonneg _).trans (h.norm_P_le (Classical.arbitrary Θ))

/-- `B_s(θ) ⋯ B_s(θ-(k-1)ω) P(θ-kω) = Φ(θ-kω,k) P(θ-kω)`. -/
theorem cocycle_BsL_apply (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) (x : X) :
    cocycle τ.symm (BsL τ A P) θ k (P (τ.symm^[k] θ) x)
      = propagator τ A (τ.symm^[k] θ) k (P (τ.symm^[k] θ) x) := by
  induction k generalizing x with
  | zero => simp [cocycle, propagator]
  | succ k ih =>
    have e1 : τ.symm^[k + 1] θ = τ.symm (τ.symm^[k] θ) := Function.iterate_succ_apply' _ _ _
    rw [e1]
    have hA : A (τ.symm (τ.symm^[k] θ)) (P (τ.symm (τ.symm^[k] θ)) x)
        = P (τ.symm^[k] θ) (A (τ.symm (τ.symm^[k] θ)) x) := h.inv' _ x
    have hBs : BsL τ A P (τ.symm^[k] θ) (P (τ.symm (τ.symm^[k] θ)) x)
        = P (τ.symm^[k] θ) (A (τ.symm (τ.symm^[k] θ)) x) := by
      rw [BsL_apply, h.idem, hA]
    calc cocycle τ.symm (BsL τ A P) θ (k + 1) (P (τ.symm (τ.symm^[k] θ)) x)
        = cocycle τ.symm (BsL τ A P) θ k
            (BsL τ A P (τ.symm^[k] θ) (P (τ.symm (τ.symm^[k] θ)) x)) := rfl
      _ = propagator τ A (τ.symm^[k] θ) k
            (A (τ.symm (τ.symm^[k] θ)) (P (τ.symm (τ.symm^[k] θ)) x)) := by rw [hBs, ih, ← hA]
      _ = propagator τ A (τ (τ.symm (τ.symm^[k] θ))) k
            (A (τ.symm (τ.symm^[k] θ)) (P (τ.symm (τ.symm^[k] θ)) x)) := by
          rw [Equiv.apply_symm_apply]
      _ = propagator τ A (τ.symm (τ.symm^[k] θ)) (k + 1) (P (τ.symm (τ.symm^[k] θ)) x) := rfl

theorem cocycle_BsL_succ (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) :
    cocycle τ.symm (BsL τ A P) θ (k + 1)
      = (propagator τ A (τ.symm^[k + 1] θ) (k + 1)).comp (P (τ.symm^[k + 1] θ)) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ← h.cocycle_BsL_apply]
  have e1 : τ.symm^[k + 1] θ = τ.symm (τ.symm^[k] θ) := Function.iterate_succ_apply' _ _ _
  rw [e1]
  show cocycle τ.symm (BsL τ A P) θ k (BsL τ A P (τ.symm^[k] θ) x)
    = cocycle τ.symm (BsL τ A P) θ k
        (BsL τ A P (τ.symm^[k] θ) (P (τ.symm (τ.symm^[k] θ)) x))
  rw [BsL_apply, BsL_apply, h.idem]

/-- For `k ≥ 1` the factor `I - P(θ+kω)` is redundant. -/
theorem cocycle_N_succ (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) :
    cocycle τ N θ (k + 1) = (cocycle τ N θ (k + 1)).comp (1 - P (τ^[k + 1] θ)) := by
  ext x
  have e1 : τ^[k + 1] θ = τ (τ^[k] θ) := Function.iterate_succ_apply' _ _ _
  rw [ContinuousLinearMap.comp_apply, e1]
  show cocycle τ N θ k (N (τ^[k] θ) x)
    = cocycle τ N θ k (N (τ^[k] θ) ((1 - P (τ (τ^[k] θ))) x))
  rw [one_sub_apply', h.N_compl]

theorem norm_cocycle_BsL_le (h : IsDichotomyGen τ A P N C a b) (ha0 : 0 ≤ a) (θ : Θ) (k : ℕ) :
    ‖cocycle τ.symm (BsL τ A P) θ k‖ ≤ max C 1 * a ^ k := by
  cases k with
  | zero =>
    simp only [cocycle, pow_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
  | succ k =>
    rw [h.cocycle_BsL_succ]
    exact (h.stable _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ha0 _))

theorem norm_cocycle_N_le (h : IsDichotomyGen τ A P N C a b) (hb0 : 0 ≤ b) (θ : Θ) (k : ℕ) :
    ‖cocycle τ N θ k‖ ≤ max C 1 * b ^ k := by
  cases k with
  | zero =>
    simp only [cocycle, pow_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
  | succ k =>
    rw [h.cocycle_N_succ]
    exact (h.unstable _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hb0 _))

end IsDichotomyGen

/-- The stable part `x_s` of the solution in the proof of Lemma 3:
`x_s(θ) = ∑_{s ≥ 1} Φ(θ-(s-1)ω, s-1) P(θ-(s-1)ω) η(θ-sω)`. -/
noncomputable def lemma3Stable (τ : Θ ≃ Θ) (A : Θ → X →L[ℝ] X) (P : Θ → X →L[ℝ] X)
    (η : Θ → X) (θ : Θ) : X :=
  seriesSol τ.symm (BsL τ A P) (fun θ => P θ (η (τ.symm θ))) θ

/-- The unstable part `x_u` of the solution in the proof of Lemma 3:
`x_u(θ) = -∑_{s ≥ 0} A⁻¹(θ) ⋯ A⁻¹(θ+sω) (I - P(θ+(s+1)ω)) η(θ+sω)`. -/
noncomputable def lemma3Unstable (τ : Θ ≃ Θ) (N : Θ → X →L[ℝ] X) (η : Θ → X) (θ : Θ) : X :=
  seriesSol τ N (fun θ => -(N θ (η θ))) θ

/-- The bounded solution of `x(θ+ω) = A(θ) x(θ) + η(θ)` constructed in the proof of Lemma 3. -/
noncomputable def lemma3Sol (τ : Θ ≃ Θ) (A : Θ → X →L[ℝ] X) (P N : Θ → X →L[ℝ] X)
    (η : Θ → X) (θ : Θ) : X :=
  lemma3Stable τ A P η θ + lemma3Unstable τ N η θ

/-- The constant of Lemma 3: `c = C (1/(1-a) + b/(1-b))`. It depends only on the dichotomy
constants of `A`. -/
noncomputable def lemma3Const (C a b : ℝ) : ℝ := C * ((1 - a)⁻¹ + b * (1 - b)⁻¹)

variable [CompleteSpace X]

section Bounds

variable (h : IsDichotomyGen τ A P N C a b) (ha0 : 0 ≤ a) (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1)
  {η : Θ → X} {M : ℝ} (hη : ∀ θ, ‖η θ‖ ≤ M)

include h ha0 ha hη in
omit [CompleteSpace X] in
/-- `|x_s(θ)| ≤ C/(1-a) sup|η|` (the `s`-th term is bounded by `C α₋^{s-1} |η|`). -/
theorem lemma3Stable_bound (θ : Θ) : ‖lemma3Stable τ A P η θ‖ ≤ C * M * (1 - a)⁻¹ := by
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one ha0 ha).mul_left (C * M)) fun k => ?_
  show ‖cocycle τ.symm (BsL τ A P) θ k (P (τ.symm^[k] θ) (η (τ.symm (τ.symm^[k] θ))))‖ ≤ _
  rw [h.cocycle_BsL_apply]
  have h1 := ((propagator τ A (τ.symm^[k] θ) k).comp (P (τ.symm^[k] θ))).le_opNorm
    (η (τ.symm (τ.symm^[k] θ)))
  rw [ContinuousLinearMap.comp_apply] at h1
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.norm_P_le θ)
  calc _ ≤ ‖(propagator τ A (τ.symm^[k] θ) k).comp (P (τ.symm^[k] θ))‖
        * ‖η (τ.symm (τ.symm^[k] θ))‖ := h1
    _ ≤ (C * a ^ k) * M := mul_le_mul (h.stable _ _) (hη _) (norm_nonneg _)
        (mul_nonneg hC (pow_nonneg ha0 _))
    _ = C * M * a ^ k := by ring

include h hb0 hb hη in
omit [CompleteSpace X] in
/-- `|x_u(θ)| ≤ C b/(1-b) sup|η|` (the `s`-th term is bounded by `C α₊^{-(s+1)} |η|`). -/
theorem lemma3Unstable_bound (θ : Θ) :
    ‖lemma3Unstable τ N η θ‖ ≤ C * M * (b * (1 - b)⁻¹) := by
  have hsum : HasSum (fun k : ℕ => C * M * b * b ^ k) (C * M * (b * (1 - b)⁻¹)) := by
    have := (hasSum_geometric_of_lt_one hb0 hb).mul_left (C * M * b)
    convert this using 1
    ring
  refine tsum_of_norm_bounded hsum fun k => ?_
  show ‖cocycle τ N θ k (-(N (τ^[k] θ) (η (τ^[k] θ))))‖ ≤ _
  have e : cocycle τ N θ k (-(N (τ^[k] θ) (η (τ^[k] θ))))
      = -(((cocycle τ N θ (k + 1)).comp (1 - P (τ^[k + 1] θ))) (η (τ^[k] θ))) := by
    rw [← h.cocycle_N_succ, map_neg]
    rfl
  rw [e, norm_neg]
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.norm_P_le θ)
  calc _ ≤ ‖(cocycle τ N θ (k + 1)).comp (1 - P (τ^[k + 1] θ))‖ * ‖η (τ^[k] θ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * b ^ (k + 1)) * M := mul_le_mul (h.unstable _ _) (hη _) (norm_nonneg _)
        (mul_nonneg hC (pow_nonneg hb0 _))
    _ = C * M * b * b ^ k := by ring

include h ha0 ha hb0 hb hη in
omit [CompleteSpace X] in
/-- **Lemma 3, the bound** `sup |x| ≤ c sup |η|` with `c = C (1/(1-a) + b/(1-b))`. -/
theorem lemma3Sol_bound (θ : Θ) : ‖lemma3Sol τ A P N η θ‖ ≤ lemma3Const C a b * M := by
  have h1 := lemma3Stable_bound h ha0 ha hη θ
  have h2 := lemma3Unstable_bound h hb0 hb hη θ
  calc ‖lemma3Sol τ A P N η θ‖ ≤ ‖lemma3Stable τ A P η θ‖ + ‖lemma3Unstable τ N η θ‖ :=
        norm_add_le _ _
    _ ≤ C * M * (1 - a)⁻¹ + C * M * (b * (1 - b)⁻¹) := add_le_add h1 h2
    _ = lemma3Const C a b * M := by unfold lemma3Const; ring

include h ha0 ha hb0 hb hη in
/-- **Lemma 3, existence:** `lemma3Sol` solves `x(θ+ω) = A(θ) x(θ) + η(θ)`. -/
theorem lemma3Sol_spec (θ : Θ) :
    lemma3Sol τ A P N η (τ θ) = A θ (lemma3Sol τ A P N η θ) + η θ := by
  have hBs := h.norm_cocycle_BsL_le ha0
  have hBu := h.norm_cocycle_N_le hb0
  have hC1 : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have hηs : ∀ θ, ‖P θ (η (τ.symm θ))‖ ≤ C * M := fun θ =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (h.norm_P_le θ) (hη _) (norm_nonneg _)
        ((norm_nonneg _).trans (h.norm_P_le θ)))
  have hηu : ∀ θ, ‖-(N θ (η θ))‖ ≤ max C 1 * b * M := fun θ => by
    rw [norm_neg]
    have h1 : ‖N θ‖ ≤ max C 1 * b := by simpa [cocycle] using hBu θ 1
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul h1 (hη _) (norm_nonneg _) (mul_nonneg hC1 hb0))
  set us := lemma3Stable τ A P η with hus_def
  set uu := lemma3Unstable τ N η with huu_def
  have hus : ∀ θ, us θ - BsL τ A P θ (us (τ.symm θ)) = P θ (η (τ.symm θ)) :=
    seriesSol_spec ha0 ha hBs hηs
  have huu : ∀ θ, uu θ - N θ (uu (τ θ)) = -(N θ (η θ)) := seriesSol_spec hb0 hb hBu hηu
  have hPs : ∀ θ, P θ (us θ) = us θ := by
    intro θ
    have e : us θ = P θ (η (τ.symm θ) + A (τ.symm θ) (us (τ.symm θ))) := by
      rw [map_add, ← h.inv', ← BsL_apply]
      exact sub_eq_iff_eq_add.mp (hus θ)
    rw [e, h.idem]
  have hPu : ∀ θ, P θ (uu θ) = 0 := by
    intro θ
    rw [sub_eq_iff_eq_add.mp (huu θ), map_add, map_neg, h.P_N, h.P_N, neg_zero, add_zero]
  have S1 : us (τ θ) = P (τ θ) (η θ) + A θ (us θ) := by
    have := hus (τ θ)
    rw [BsL_apply, Equiv.symm_apply_apply, hPs] at this
    exact sub_eq_iff_eq_add.mp this
  have hPu' : P (τ θ) (uu (τ θ)) = 0 := hPu (τ θ)
  have U1 : A θ (uu θ) = uu (τ θ) - η θ + P (τ θ) (η θ) := by
    rw [sub_eq_iff_eq_add.mp (huu θ), map_add, map_neg, h.right_inv, h.right_inv, hPu']
    abel
  show us (τ θ) + uu (τ θ) = A θ (us θ + uu θ) + η θ
  rw [map_add, S1, U1]
  abel

include h ha0 ha hb0 hb in
omit [CompleteSpace X] in
/-- **Lemma 3, uniqueness (homogeneous part):** a bounded solution of `d(θ+ω) = A(θ) d(θ)`
vanishes. -/
theorem lemma3_homogeneous {d : Θ → X} {M' : ℝ} (hdb : ∀ θ, ‖d θ‖ ≤ M')
    (hd : ∀ θ, d (τ θ) = A θ (d θ)) (θ : Θ) : d θ = 0 := by
  have hBs := h.norm_cocycle_BsL_le ha0
  have hBu := h.norm_cocycle_N_le hb0
  have hd' : ∀ θ, d θ = A (τ.symm θ) (d (τ.symm θ)) := by
    intro θ
    have := hd (τ.symm θ)
    rwa [Equiv.apply_symm_apply] at this
  have hPd : ∀ θ, P θ (d θ) = 0 := by
    refine homogeneous_eq_zero (τ := τ.symm) (B := BsL τ A P) (v := fun θ => P θ (d θ))
      (M := C * M') ha0 ha hBs ?_ ?_
    · intro θ
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (h.norm_P_le θ) (hdb θ) (norm_nonneg _)
          ((norm_nonneg _).trans (h.norm_P_le θ)))
    · intro θ
      show P θ (d θ) = BsL τ A P θ (P (τ.symm θ) (d (τ.symm θ)))
      rw [BsL_apply, h.idem, h.inv', ← hd']
  refine homogeneous_eq_zero (τ := τ) (B := N) (v := d) hb0 hb hBu hdb ?_ θ
  intro θ
  rw [hd, h.left_inv, hPd, sub_zero]

include h ha0 ha hb0 hb hη in
/-- **Lemma 3, uniqueness:** every bounded solution equals `lemma3Sol`. -/
theorem lemma3Sol_unique {y : Θ → X} {M' : ℝ} (hyb : ∀ θ, ‖y θ‖ ≤ M')
    (hy : ∀ θ, y (τ θ) = A θ (y θ) + η θ) : y = lemma3Sol τ A P N η := by
  funext θ
  have hb' := lemma3Sol_bound h ha0 ha hb0 hb hη
  have hs := lemma3Sol_spec h ha0 ha hb0 hb hη
  have := lemma3_homogeneous h ha0 ha hb0 hb (d := fun θ => y θ - lemma3Sol τ A P N η θ)
    (M' := M' + lemma3Const C a b * M)
    (fun θ => (norm_sub_le _ _).trans (add_le_add (hyb θ) (hb' θ)))
    (fun θ => by
      show y (τ θ) - lemma3Sol τ A P N η (τ θ) = A θ (y θ - lemma3Sol τ A P N η θ)
      rw [hy, hs, map_sub]; abel) θ
  exact sub_eq_zero.mp this

include h ha0 ha hb0 hb hη in
/-- **Lemma 3 (bounded-solution part, `A` not necessarily invertible).** If the cocycle has a
dichotomy with rates `a < 1` (forward on `rng P`) and `b < 1` (backward on `ker P`), then for
every bounded `η` the equation `x(θ+ω) = A(θ) x(θ) + η(θ)` has a unique bounded solution, and it
satisfies `sup |x| ≤ c sup |η|` with `c = C (1/(1-a) + b/(1-b))`. -/
theorem lemma3_general :
    ∃! x : Θ → X, (∃ M', ∀ θ, ‖x θ‖ ≤ M') ∧ ∀ θ, x (τ θ) = A θ (x θ) + η θ :=
  ⟨lemma3Sol τ A P N η, ⟨⟨_, lemma3Sol_bound h ha0 ha hb0 hb hη⟩,
    lemma3Sol_spec h ha0 ha hb0 hb hη⟩,
    fun _ ⟨⟨_, hyb⟩, hy⟩ => lemma3Sol_unique h ha0 ha hb0 hb hη hyb hy⟩

include h ha0 ha hb0 hb hη in
/-- The bound of Lemma 3 for *any* bounded solution. -/
theorem lemma3_bound_of_solution {y : Θ → X} {M' : ℝ} (hyb : ∀ θ, ‖y θ‖ ≤ M')
    (hy : ∀ θ, y (τ θ) = A θ (y θ) + η θ) (θ : Θ) : ‖y θ‖ ≤ lemma3Const C a b * M := by
  rw [lemma3Sol_unique h ha0 ha hb0 hb hη hyb hy]
  exact lemma3Sol_bound h ha0 ha hb0 hb hη θ

include h ha0 ha hb0 hb in
/-- **Lemma 3, linear dependence on `η` (additivity)**, for bounded `η₁`, `η₂`. -/
theorem lemma3Sol_add {η₁ η₂ : Θ → X} {M₁ M₂ : ℝ} (h₁ : ∀ θ, ‖η₁ θ‖ ≤ M₁)
    (h₂ : ∀ θ, ‖η₂ θ‖ ≤ M₂) :
    lemma3Sol τ A P N (fun θ => η₁ θ + η₂ θ)
      = fun θ => lemma3Sol τ A P N η₁ θ + lemma3Sol τ A P N η₂ θ := by
  have h12 : ∀ θ, ‖η₁ θ + η₂ θ‖ ≤ M₁ + M₂ := fun θ =>
    (norm_add_le _ _).trans (add_le_add (h₁ θ) (h₂ θ))
  symm
  refine lemma3Sol_unique h ha0 ha hb0 hb h12
    (M' := lemma3Const C a b * M₁ + lemma3Const C a b * M₂) (fun θ => ?_) (fun θ => ?_)
  · exact (norm_add_le _ _).trans (add_le_add (lemma3Sol_bound h ha0 ha hb0 hb h₁ θ)
      (lemma3Sol_bound h ha0 ha hb0 hb h₂ θ))
  · show lemma3Sol τ A P N η₁ (τ θ) + lemma3Sol τ A P N η₂ (τ θ) = _
    rw [lemma3Sol_spec h ha0 ha hb0 hb h₁, lemma3Sol_spec h ha0 ha hb0 hb h₂, map_add]
    abel

include h ha0 ha hb0 hb hη in
/-- **Lemma 3, linear dependence on `η` (homogeneity)**, for bounded `η`. -/
theorem lemma3Sol_smul (c : ℝ) :
    lemma3Sol τ A P N (fun θ => c • η θ) = fun θ => c • lemma3Sol τ A P N η θ := by
  have hc : ∀ θ, ‖c • η θ‖ ≤ |c| * M := fun θ => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hη θ) (abs_nonneg c)
  symm
  refine lemma3Sol_unique h ha0 ha hb0 hb hc (M' := |c| * (lemma3Const C a b * M))
    (fun θ => ?_) (fun θ => ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (lemma3Sol_bound h ha0 ha hb0 hb hη θ) (abs_nonneg c)
  · show c • lemma3Sol τ A P N η (τ θ) = _
    rw [lemma3Sol_spec h ha0 ha hb0 hb hη, map_smul, smul_add]

end Bounds

end

/-! ### Relation to the invertible case and a non-invertible example -/

section Invertible

variable {τ : Θ ≃ Θ} {A : Θ → X ≃L[ℝ] X} {P : Θ → X →L[ℝ] X} {C a b : ℝ}

theorem fwd_eq_propagator_coe (θ : Θ) (k : ℕ) :
    fwd τ A θ k = propagator τ (fun θ => (A θ : X →L[ℝ] X)) θ k := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih => rw [fwd, propagator, ih]

/-- For invertible `A` the dichotomy `IsHyperbolic` of `Dichotomy.lean` is the special case
`N θ = A(θ)⁻¹ (I - P(θ+ω))` of `IsDichotomyGen`. -/
theorem IsHyperbolic.toGen (h : IsHyperbolic τ A P C a b) :
    IsDichotomyGen τ (fun θ => (A θ : X →L[ℝ] X)) P (Bu τ A P) C a b where
  idem := h.idem
  inv := h.inv
  right_inv θ y := by
    show A θ (Bu τ A P θ y) = _
    rw [Bu_apply, ContinuousLinearEquiv.apply_symm_apply]
  left_inv θ x := by
    show Bu τ A P θ (A θ x) = _
    rw [Bu_apply, h.inv, ← map_sub, ContinuousLinearEquiv.symm_apply_apply]
  N_P θ y := by rw [Bu_apply, h.idem, sub_self, map_zero]
  stable θ k := by rw [← fwd_eq_propagator_coe]; exact h.stable θ k
  unstable θ k := by
    have e : (cocycle τ (Bu τ A P) θ k).comp (1 - P (τ^[k] θ))
        = (bwd τ A (τ^[k] θ) k).comp (1 - P (τ^[k] θ)) := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, one_sub_apply']
      exact cocycle_Bu_apply h θ k x
    rw [e]
    exact h.unstable _ _

/-- **Lemma 3 for invertible `A`, with the bound**: the unique bounded solution satisfies
`sup |x| ≤ C (1/(1-a) + b/(1-b)) sup |η|`. -/
theorem lemma3_with_bound [CompleteSpace X] (h : IsHyperbolic τ A P C a b) (ha0 : 0 ≤ a)
    (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1) {η : Θ → X} {M : ℝ} (hη : ∀ θ, ‖η θ‖ ≤ M) :
    ∃ x : Θ → X, (∀ θ, ‖x θ‖ ≤ lemma3Const C a b * M) ∧ (∀ θ, x (τ θ) = A θ (x θ) + η θ) ∧
      ∀ y : Θ → X, (∃ M', ∀ θ, ‖y θ‖ ≤ M') → (∀ θ, y (τ θ) = A θ (y θ) + η θ) → y = x :=
  ⟨_, lemma3Sol_bound h.toGen ha0 ha hb0 hb hη, lemma3Sol_spec h.toGen ha0 ha hb0 hb hη,
    fun _ ⟨_, hyb⟩ hy => lemma3Sol_unique h.toGen ha0 ha hb0 hb hη hyb hy⟩

end Invertible

section Example

/-- The Remark after Definition 1: "this allows us to have `A(θ) P(θ) = 0` and arbitrarily small
`α`". For `A ≡ 0`, `P ≡ I`, `N ≡ 0` the generalised dichotomy holds with forward rate `a = 0`
(and any backward rate `b ≥ 0`), although `A` is not invertible. -/
theorem isDichotomyGen_zero (τ : Θ ≃ Θ) {b : ℝ} (hb0 : 0 ≤ b) :
    IsDichotomyGen τ (fun _ => (0 : X →L[ℝ] X)) (fun _ => ContinuousLinearMap.id ℝ X)
      (fun _ => 0) 1 0 b where
  idem _ _ := rfl
  inv _ _ := by simp
  right_inv _ _ := by simp
  left_inv _ _ := by simp
  N_P _ _ := by simp
  stable θ k := by
    cases k with
    | zero => simpa [propagator] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)
    | succ k => simp [propagator]
  unstable θ k := by
    have : (1 : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X = 0 := sub_self _
    simp [this, pow_nonneg hb0]

end Example

end QPFoliation
