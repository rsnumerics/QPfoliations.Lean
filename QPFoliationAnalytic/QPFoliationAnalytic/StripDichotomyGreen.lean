import QPFoliationAnalytic.StripDichotomySeq
import QPFoliation.Lemma3

/-!
# Lemma C.1, part 2: the sequence operator of a dichotomy and its Green function

* `IsDichotomyGen.comap`: a dichotomy can be pulled back along an equivariant map (used for the
  orbit map `k ↦ θ + kω`);
* `IsDichotomyGen.stable_of_bounded_forward`, `IsDichotomyGen.unstable_of_bounded_backward`:
  bounded forward orbits lie in `rng P`, bounded backward orbits in `ker P`;
* for a bounded sequence `a : ℤ → L(X)` with a hyperbolic dichotomy, `S(a) x = (x_{k+1} - a_k x_k)`
  is invertible on `ℓ^∞(ℤ, X)` with `|x| ≤ μ |S(a) x|` (`seqGood_of_dichotomy`, from Lemma 3), and
  the solution of `S(a) x = v δ_{-1}` has `x_0 = P_0 v`, `x_{-1} = -N_{-1} v` (`green_values`);
* `SeqGood.perturb`: invertibility with a bound is stable under small perturbations.
-/

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

section Comap

variable {Θ Θ' X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem propagator_comap {τ : Θ → Θ} {τ' : Θ' → Θ'} (φ : Θ' → Θ)
    (hφ : ∀ θ, φ (τ' θ) = τ (φ θ)) (A : Θ → X →L[ℝ] X) (θ : Θ') (k : ℕ) :
    propagator τ' (fun θ => A (φ θ)) θ k = propagator τ A (φ θ) k := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih =>
    show (propagator τ' (fun θ => A (φ θ)) (τ' θ) k).comp (A (φ θ))
      = (propagator τ A (τ (φ θ)) k).comp (A (φ θ))
    rw [ih, hφ]

theorem iterate_comap {τ : Θ → Θ} {τ' : Θ' → Θ'} (φ : Θ' → Θ)
    (hφ : ∀ θ, φ (τ' θ) = τ (φ θ)) (θ : Θ') (k : ℕ) : φ (τ'^[k] θ) = τ^[k] (φ θ) := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hφ]

theorem cocycle_comap {τ : Θ → Θ} {τ' : Θ' → Θ'} (φ : Θ' → Θ)
    (hφ : ∀ θ, φ (τ' θ) = τ (φ θ)) (N : Θ → X →L[ℝ] X) (θ : Θ') (k : ℕ) :
    cocycle τ' (fun θ => N (φ θ)) θ k = cocycle τ N (φ θ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (cocycle τ' (fun θ => N (φ θ)) θ k).comp (N (φ (τ'^[k] θ)))
      = (cocycle τ N (φ θ) k).comp (N (τ^[k] (φ θ)))
    rw [ih, iterate_comap φ hφ]

/-- A dichotomy can be pulled back along an equivariant map. -/
theorem IsDichotomyGen.comap {τ : Θ ≃ Θ} {A P N : Θ → X →L[ℝ] X} {C a b : ℝ}
    (h : IsDichotomyGen τ A P N C a b) (τ' : Θ' ≃ Θ') (φ : Θ' → Θ)
    (hφ : ∀ θ, φ (τ' θ) = τ (φ θ)) :
    IsDichotomyGen τ' (fun θ => A (φ θ)) (fun θ => P (φ θ)) (fun θ => N (φ θ)) C a b where
  idem θ x := h.idem (φ θ) x
  inv θ x := by show P (φ (τ' θ)) _ = _; rw [hφ]; exact h.inv (φ θ) x
  right_inv θ y := by show _ = y - P (φ (τ' θ)) y; rw [hφ]; exact h.right_inv (φ θ) y
  left_inv θ x := h.left_inv (φ θ) x
  N_P θ y := by show N (φ θ) (P (φ (τ' θ)) y) = 0; rw [hφ]; exact h.N_P (φ θ) y
  stable θ k := by
    have := propagator_comap (τ := τ) (τ' := τ') φ hφ A θ k
    rw [this]; exact h.stable (φ θ) k
  unstable θ k := by
    have h1 := cocycle_comap (τ := τ) (τ' := τ') φ hφ N θ k
    have h2 := iterate_comap (τ := τ) (τ' := τ') φ hφ θ k
    show ‖(cocycle τ' (fun θ => N (φ θ)) θ k).comp (1 - P (φ (τ'^[k] θ)))‖ ≤ _
    rw [h1, h2]; exact h.unstable (φ θ) k

variable {τ : Θ ≃ Θ} {A P N : Θ → X →L[ℝ] X} {C a b : ℝ}

/-- A bounded forward orbit starts in `rng P`. -/
theorem IsDichotomyGen.stable_of_bounded_forward (h : IsDichotomyGen τ A P N C a b)
    (hb0 : 0 ≤ b) (hb : b < 1) {θ : Θ} {y : ℕ → X} {M' : ℝ}
    (hy : ∀ n, y (n + 1) = A (τ^[n] θ) (y n)) (hM : ∀ n, ‖y n‖ ≤ M') : P θ (y 0) = y 0 := by
  have key : ∀ n, cocycle τ N θ n (y n - P (τ^[n] θ) (y n)) = y 0 - P θ (y 0) := by
    intro n
    induction n with
    | zero => simp [cocycle]
    | succ n ih =>
      rw [cocycle, ContinuousLinearMap.comp_apply, hy n, Function.iterate_succ_apply',
        h.N_compl, h.left_inv]
      exact ih
  have hle : ∀ n, ‖y 0 - P θ (y 0)‖ ≤ C * M' * b ^ n := by
    intro n
    rw [← key n]
    have e : cocycle τ N θ n (y n - P (τ^[n] θ) (y n))
        = ((cocycle τ N θ n).comp (1 - P (τ^[n] θ))) (y n) := by simp
    rw [e]
    calc ‖((cocycle τ N θ n).comp (1 - P (τ^[n] θ))) (y n)‖
        ≤ ‖(cocycle τ N θ n).comp (1 - P (τ^[n] θ))‖ * ‖y n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * b ^ n) * M' := mul_le_mul (h.unstable θ n) (hM n) (norm_nonneg _)
          ((norm_nonneg _).trans (h.unstable θ n))
      _ = C * M' * b ^ n := by ring
  have hlim : Tendsto (fun n : ℕ => C * M' * b ^ n) atTop (𝓝 (C * M' * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb).const_mul _
  rw [mul_zero] at hlim
  have := norm_le_zero_iff.mp (ge_of_tendsto' hlim hle)
  exact (sub_eq_zero.mp this).symm

/-- A bounded backward orbit ends in `ker P`. Here `z n` sits over `θ - nω`. -/
theorem IsDichotomyGen.unstable_of_bounded_backward (h : IsDichotomyGen τ A P N C a b)
    (ha0 : 0 ≤ a) (ha : a < 1) {θ : Θ} {z : ℕ → X} {M' : ℝ}
    (hz : ∀ n, z n = A (τ.symm^[n + 1] θ) (z (n + 1))) (hM : ∀ n, ‖z n‖ ≤ M') :
    P θ (z 0) = 0 := by
  have key : ∀ n, P θ (z 0)
      = propagator τ A (τ.symm^[n] θ) n (P (τ.symm^[n] θ) (z n)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : τ (τ.symm^[n + 1] θ) = τ.symm^[n] θ := by
        rw [Function.iterate_succ_apply', Equiv.apply_symm_apply]
      show _ = (propagator τ A (τ (τ.symm^[n + 1] θ)) n) (A (τ.symm^[n + 1] θ)
        (P (τ.symm^[n + 1] θ) (z (n + 1))))
      rw [← h.inv, e, ← hz n]
      exact ih
  have hle : ∀ n, ‖P θ (z 0)‖ ≤ C * M' * a ^ n := by
    intro n
    rw [key n]
    calc ‖propagator τ A (τ.symm^[n] θ) n (P (τ.symm^[n] θ) (z n))‖
        = ‖((propagator τ A (τ.symm^[n] θ) n).comp (P (τ.symm^[n] θ))) (z n)‖ := rfl
      _ ≤ ‖(propagator τ A (τ.symm^[n] θ) n).comp (P (τ.symm^[n] θ))‖ * ‖z n‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * a ^ n) * M' := mul_le_mul (h.stable (τ.symm^[n] θ) n) (hM n) (norm_nonneg _)
          ((norm_nonneg _).trans (h.stable (τ.symm^[n] θ) n))
      _ = C * M' * a ^ n := by ring
  have hlim : Tendsto (fun n : ℕ => C * M' * a ^ n) atTop (𝓝 (C * M' * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha).const_mul _
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim hle)

theorem lemma3Const_nonneg {C a b : ℝ} (hC : 0 ≤ C) (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1) :
    0 ≤ lemma3Const C a b := by
  unfold lemma3Const
  have h1 : 0 ≤ (1 - a)⁻¹ := inv_nonneg.mpr (by linarith)
  have h2 : 0 ≤ (1 - b)⁻¹ := inv_nonneg.mpr (by linarith)
  positivity

end Comap

/-! ## Invertibility with a bound -/

section Good

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- `T` is invertible and `|x| ≤ K |T x|`. -/
def SeqGood (T : B →L[ℂ] B) (K : ℝ) : Prop := IsUnit T ∧ ∀ x, ‖x‖ ≤ K * ‖T x‖

omit [CompleteSpace B] in
theorem SeqGood.apply_inverse {T : B →L[ℂ] B} {K : ℝ} (h : SeqGood T K) (y : B) :
    T (Ring.inverse T y) = y := by
  have := Ring.mul_inverse_cancel T h.1
  exact congrArg (fun L : B →L[ℂ] B => L y) this

omit [CompleteSpace B] in
theorem SeqGood.inverse_apply {T : B →L[ℂ] B} {K : ℝ} (h : SeqGood T K) (y : B) :
    Ring.inverse T (T y) = y := by
  have := Ring.inverse_mul_cancel T h.1
  exact congrArg (fun L : B →L[ℂ] B => L y) this

omit [CompleteSpace B] in
theorem SeqGood.norm_inverse_apply_le {T : B →L[ℂ] B} {K : ℝ} (h : SeqGood T K) (y : B) :
    ‖Ring.inverse T y‖ ≤ K * ‖y‖ := by
  have := h.2 (Ring.inverse T y)
  rwa [h.apply_inverse] at this

omit [CompleteSpace B] in
theorem SeqGood.norm_inverse_le {T : B →L[ℂ] B} {K : ℝ} (h : SeqGood T K) (hK : 0 ≤ K) :
    ‖Ring.inverse T‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ hK h.norm_inverse_apply_le

/-- Stability of `SeqGood` under perturbations of size `ε` with `K ε ≤ 1/2`. -/
theorem SeqGood.perturb {T T' : B →L[ℂ] B} {K ε : ℝ} (h : SeqGood T K) (hK : 0 ≤ K)
    (hε : ‖T' - T‖ ≤ ε) (hKε : K * ε ≤ 1 / 2) : SeqGood T' (2 * K) := by
  have hbound : ∀ x, ‖x‖ ≤ 2 * K * ‖T' x‖ := by
    intro x
    have h1 := h.2 x
    have h2 : ‖T x‖ ≤ ‖T' x‖ + ε * ‖x‖ := by
      have e : T x = T' x - (T' - T) x := by simp
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ((T' - T).le_of_opNorm_le hε x))
    have h3 : K * ‖T x‖ ≤ K * ‖T' x‖ + K * ε * ‖x‖ := by
      calc K * ‖T x‖ ≤ K * (‖T' x‖ + ε * ‖x‖) := mul_le_mul_of_nonneg_left h2 hK
        _ = K * ‖T' x‖ + K * ε * ‖x‖ := by ring
    have h4 : K * ε * ‖x‖ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hKε (norm_nonneg _)
    linarith
  refine ⟨?_, hbound⟩
  obtain ⟨u, rfl⟩ := h.1
  have hinv : ‖((u⁻¹ : (B →L[ℂ] B)ˣ) : B →L[ℂ] B)‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun y => ?_
    have := h.2 (((u⁻¹ : (B →L[ℂ] B)ˣ) : B →L[ℂ] B) y)
    have e : (u : B →L[ℂ] B) (((u⁻¹ : (B →L[ℂ] B)ˣ) : B →L[ℂ] B) y) = y := by
      exact DFunLike.congr_fun (Units.mul_inv u) y
    rwa [e] at this
  set t : B →L[ℂ] B := ((u⁻¹ : (B →L[ℂ] B)ˣ) : B →L[ℂ] B) * ((u : B →L[ℂ] B) - T') with ht
  have htn : ‖t‖ < 1 := by
    have h5 : ‖(u : B →L[ℂ] B) - T'‖ ≤ ε := by rw [← norm_neg]; simpa using hε
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
    calc ‖t‖ ≤ ‖((u⁻¹ : (B →L[ℂ] B)ˣ) : B →L[ℂ] B)‖ * ‖(u : B →L[ℂ] B) - T'‖ := norm_mul_le _ _
      _ ≤ K * ε := mul_le_mul hinv h5 (norm_nonneg _) hK
      _ < 1 := by linarith
  have e : T' = (u : B →L[ℂ] B) * (1 - t) := by
    rw [ht, mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel]
  rw [e]
  exact u.isUnit.mul (isUnit_one_sub_of_norm_lt_one htn)

end Good

/-! ## The sequence operator of a hyperbolic dichotomy on `ℤ` -/

section Sequence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The shift `k ↦ k + 1` on `ℤ`. -/
def tauZ : ℤ ≃ ℤ := Equiv.addRight 1

@[simp] theorem tauZ_apply (k : ℤ) : tauZ k = k + 1 := rfl

theorem tauZ_iterate (n : ℕ) (k : ℤ) : tauZ^[n] k = k + n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, tauZ_apply]; push_cast; ring

theorem tauZ_symm_iterate (n : ℕ) (k : ℤ) : tauZ.symm^[n] k = k - n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    have : tauZ.symm k = k - 1 := by
      rw [Equiv.symm_apply_eq, tauZ_apply]; ring
    rw [this]; push_cast; ring

variable {a : ℤ → X →L[ℂ] X} {M : ℝ} {P N : ℤ → X →L[ℝ] X} {C α β : ℝ}

/-- For a bounded sequence of operators with a hyperbolic dichotomy the operator
`S(a) x = (x_{k+1} - a_k x_k)` is invertible on `ℓ^∞(ℤ, X)` and `|x| ≤ μ |S(a) x|` with the
constant `μ` of Lemma 3. -/
theorem seqGood_of_dichotomy (hM : ∀ k, ‖a k‖ ≤ M)
    (h : IsDichotomyGen tauZ (fun k => (a k).restrictScalars ℝ) P N C α β)
    (hα0 : 0 ≤ α) (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    SeqGood (seqOp (lpOfFun a : BSeq (X →L[ℂ] X))) (lemma3Const C α β) := by
  have hak : ∀ k, (lpOfFun a : BSeq (X →L[ℂ] X)) k = a k := fun k => lpOfFun_apply hM k
  have hμ : 0 ≤ lemma3Const C α β := lemma3Const_nonneg h.C_nonneg hα hβ0 hβ
  have hbound : ∀ x : BSeq X, ‖x‖ ≤ lemma3Const C α β * ‖seqOp (lpOfFun a) x‖ := by
    intro x
    refine lp.norm_le_of_forall_le (mul_nonneg hμ (norm_nonneg _)) fun k => ?_
    refine lemma3_bound_of_solution h hα0 hα hβ0 hβ
      (η := fun k => seqOp (lpOfFun a) x k) (M := ‖seqOp (lpOfFun a) x‖)
      (fun k => lp.norm_apply_le_norm (by simp) _ k)
      (y := fun k => x k) (M' := ‖x‖) (fun k => lp.norm_apply_le_norm (by simp) _ k)
      (fun k => ?_) k
    show x (k + 1) = a k (x k) + seqOp (lpOfFun a) x k
    rw [seqOp_apply, hak]; abel
  refine ⟨ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨?_, ?_⟩, hbound⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have := hbound x
    rw [hx, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  · intro η
    have hη : ∀ k : ℤ, ‖(fun k => η k) k‖ ≤ ‖η‖ := fun k => lp.norm_apply_le_norm (by simp) _ k
    have hb := lemma3Sol_bound h hα0 hα hβ0 hβ hη
    have hs := lemma3Sol_spec h hα0 hα hβ0 hβ hη
    refine ⟨lpOfFun (lemma3Sol tauZ (fun k => (a k).restrictScalars ℝ) P N fun k => η k), ?_⟩
    refine lp_ext_iff.mpr fun k => ?_
    rw [seqOp_apply, hak, lpOfFun_apply hb, lpOfFun_apply hb]
    have := hs k
    rw [tauZ_apply] at this
    rw [this]
    simp

omit [CompleteSpace X] in
/-- **Green function values.** If `S(a) x = v δ_{-1}` then `x_0 = P_0 v` and `x_{-1} = -N_{-1} v`. -/
theorem green_values (hM : ∀ k, ‖a k‖ ≤ M)
    (h : IsDichotomyGen tauZ (fun k => (a k).restrictScalars ℝ) P N C α β)
    (hα0 : 0 ≤ α) (hα : α < 1) (hβ0 : 0 ≤ β) (hβ : β < 1) {x : BSeq X} {v : X}
    (hx : seqOp (lpOfFun a : BSeq (X →L[ℂ] X)) x = seqSingle (-1) v) :
    x 0 = P 0 v ∧ x (-1) = -(N (-1) v) := by
  have hak : ∀ k, (lpOfFun a : BSeq (X →L[ℂ] X)) k = a k := fun k => lpOfFun_apply hM k
  have heq : ∀ k : ℤ, x (k + 1) - a k (x k) = seqSingle (-1) v k := by
    intro k
    have := congrArg (fun y : BSeq X => y k) hx
    simpa [seqOp_apply, hak] using this
  have heq0 : ∀ k : ℤ, k ≠ -1 → x (k + 1) = a k (x k) := by
    intro k hk
    have := heq k
    rw [seqSingle_apply_ne hk, sub_eq_zero] at this
    exact this
  have hxb : ∀ k : ℤ, ‖x k‖ ≤ ‖x‖ := fun k => lp.norm_apply_le_norm (by simp) _ k
  -- forward orbit from `x 0`
  have h1 : P 0 (x 0) = x 0 := by
    refine h.stable_of_bounded_forward hβ0 hβ (θ := 0) (y := fun n : ℕ => x n) (M' := ‖x‖)
      (fun n => ?_) (fun n => hxb _)
    rw [tauZ_iterate, zero_add]
    have := heq0 (n : ℤ) (by omega)
    push_cast
    exact this
  -- backward orbit from `x (-1)`
  have h2 : P (-1) (x (-1)) = 0 := by
    have := h.unstable_of_bounded_backward hα0 hα (θ := -1) (z := fun n : ℕ => x (-1 - n))
      (M' := ‖x‖) (fun n => ?_) (fun n => hxb _)
    · simpa using this
    · rw [tauZ_symm_iterate]
      have := heq0 (-1 - ((n + 1 : ℕ) : ℤ)) (by push_cast; omega)
      have e : (-1 - ((n + 1 : ℕ) : ℤ)) + 1 = -1 - (n : ℤ) := by push_cast; ring
      rw [e] at this
      exact this
  have h3 : x 0 - a (-1) (x (-1)) = v := by
    have := heq (-1)
    rw [seqSingle_apply_self] at this
    simpa using this
  have hinv := h.inv (-1) (x (-1))
  rw [tauZ_apply] at hinv
  have e0 : ((-1 : ℤ) + 1) = 0 := by norm_num
  rw [e0, h2, map_zero] at hinv
  have hPv : P 0 v = x 0 := by
    rw [← h3, map_sub, h1]
    have : P 0 (a (-1) (x (-1))) = 0 := hinv
    rw [this, sub_zero]
  refine ⟨hPv.symm, ?_⟩
  have hl := h.left_inv (-1) (x (-1))
  rw [h2, sub_zero] at hl
  have hA : (a (-1)) (x (-1)) = x 0 - v := by rw [← h3]; abel
  have hNP := h.N_P (-1) v
  rw [tauZ_apply, e0] at hNP
  have : N (-1) ((a (-1)) (x (-1))) = x (-1) := hl
  rw [hA, map_sub, ← hPv, hNP, zero_sub] at this
  exact this.symm

end Sequence

end QPFoliation
