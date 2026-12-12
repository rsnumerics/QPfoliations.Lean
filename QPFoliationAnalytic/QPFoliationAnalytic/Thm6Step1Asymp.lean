import Mathlib
import QPFoliationAnalytic.Thm6InfraTaylor
import QPFoliationAnalytic.Thm6Schwarz

/-!
# Theorem 7, Step 1: asymptotic bookkeeping

Reusable lemmas on orders of vanishing at `x = 0` (pointwise in `θ`), used in the order-by-order
construction of the polynomial approximate solution (`Thm6Step1.lean`).
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Filter Topology Set Metric Asymptotics

section Asymp

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A map with `f 0 = 0` that is differentiable at `0` is `O(‖x‖)`. -/
theorem isBigO_norm_of_hasFDerivAt {f : X → Y} {L : X →L[ℂ] Y} (hf : HasFDerivAt f L 0)
    (h0 : f 0 = 0) : f =O[𝓝 0] fun x : X => ‖x‖ := by
  have h := hf.isBigO_sub
  simp only [h0, sub_zero] at h
  exact h.norm_right

/-- A continuous linear map is `O(‖x‖)`. -/
theorem isBigO_norm_clm (L : X →L[ℂ] Y) : (fun x => L x) =O[𝓝 0] fun x : X => ‖x‖ :=
  (L.isBigO_id (𝓝 0)).norm_right

/-- `‖x‖^n = O(‖x‖)` for `1 ≤ n`. -/
theorem isBigO_norm_pow_one {n : ℕ} (h : 1 ≤ n) :
    (fun x : X => ‖x‖ ^ n) =O[𝓝 0] fun x : X => ‖x‖ := by
  simpa using isBigO_norm_pow_of_le (X := X) h

/-- **Perturbation of a homogeneous term.** If `a, b = O(‖x‖)` and `a - b = O(‖x‖^p)`, then
`m(a,…,a) - m(b,…,b) = O(‖x‖^{k+p})` for a `(k+1)`-linear map `m`. -/
theorem isBigO_cmm_diag_sub {k p : ℕ}
    (m : ContinuousMultilinearMap ℂ (fun _ : Fin (k + 1) => Z) Y) {a b : X → Z}
    (ha : a =O[𝓝 0] fun x : X => ‖x‖) (hb : b =O[𝓝 0] fun x : X => ‖x‖)
    (hab : (fun x => a x - b x) =O[𝓝 0] fun x : X => ‖x‖ ^ p) :
    (fun x => m (fun _ => a x) - m (fun _ => b x)) =O[𝓝 0] fun x : X => ‖x‖ ^ (k + p) := by
  have h1 : (fun x => max ‖a x‖ ‖b x‖) =O[𝓝 0] fun x : X => ‖x‖ := by
    refine (isBigO_of_le _ fun x => ?_).trans (ha.norm_left.add hb.norm_left)
    rw [Real.norm_of_nonneg (le_max_of_le_left (norm_nonneg _)),
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h2 := ((h1.pow k).mul hab.norm_left).const_mul_left (‖m‖ * ((k : ℝ) + 1))
  have h3 : (fun x => m (fun _ => a x) - m (fun _ => b x)) =O[𝓝 0]
      fun x => ‖m‖ * ((k : ℝ) + 1) * (max ‖a x‖ ‖b x‖ ^ k * ‖a x - b x‖) := by
    refine isBigO_of_le _ fun x => ?_
    have h := m.norm_image_sub_le (fun _ => a x) (fun _ => b x)
    haveI : Nonempty (Fin (k + 1)) := ⟨0⟩
    have e1 := pi_norm_const (ι := Fin (k + 1)) (a x)
    have e2 := pi_norm_const (ι := Fin (k + 1)) (b x)
    have e3 := pi_norm_const (ι := Fin (k + 1)) (a x - b x)
    have e0 : ((fun _ : Fin (k + 1) => a x) - fun _ : Fin (k + 1) => b x)
        = fun _ : Fin (k + 1) => a x - b x := rfl
    rw [e0, e1, e2, e3] at h
    simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    refine h.trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  refine (h3.trans h2).congr_right fun x => ?_
  rw [pow_add]

/-- A holomorphic map with `f 0 = 0` agrees with its linear part up to `O(‖x‖²)`. -/
theorem isBigO_sub_linear_sq [CompleteSpace Y] {f : X → Y} {L : X →L[ℂ] Y} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (h0 : f 0 = 0) (hL : HasFDerivAt f L 0) :
    (fun x => f x - L x) =O[𝓝 0] fun x : X => ‖x‖ ^ 2 := by
  set g : X → Y := fun x => f x - L x with hg
  have hgd : DifferentiableOn ℂ g (ball 0 r) := hf.sub L.differentiable.differentiableOn
  have hg' : HasFDerivAt g (0 : X →L[ℂ] Y) 0 := by
    have h := hL.sub L.hasFDerivAt
    rw [sub_self] at h
    exact h
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hO : (fun x => (fun (x : X) (_ : ℂ) => g x) x (0 : ℂ)) =O[𝓝 0] fun x : X => ‖x‖ ^ 1 := by
    simpa using isBigO_norm_of_hasFDerivAt hg' hg0
  have h := taylorCoeff_isBigO (G := fun (x : X) (_ : ℂ) => g x) (θ := (0 : ℂ)) (j := 1) hr hgd hO
  refine h.congr_left fun x => ?_
  simp [taylorCoeff, iteratedFDeriv_one_apply, hg'.fderiv]

/-- `(f, z) ↦ f(z,…,z)` is differentiable. -/
theorem differentiable_cmm_diag' (j : ℕ) : Differentiable ℂ
    (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Y × Z => q.1 fun _ => q.2) := by
  induction j with
  | zero =>
    have e : (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin 0 => Z) Y × Z => q.1 fun _ => q.2)
        = fun q => ContinuousMultilinearMap.apply ℂ (fun _ : Fin 0 => Z) Y (fun _ => 0) q.1 := by
      funext q
      show q.1 _ = q.1 _
      congr 1
      exact Subsingleton.elim _ _
    rw [e]
    exact (ContinuousLinearMap.differentiable _).comp differentiable_fst
  | succ j ih =>
    let e : ContinuousMultilinearMap ℂ (fun _ : Fin (j + 1) => Z) Y →L[ℂ]
        (Z →L[ℂ] ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Y) :=
      (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (j + 1) => Z)
        Y).toContinuousLinearEquiv.toContinuousLinearMap
    have h1 : Differentiable ℂ (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin (j + 1) => Z) Y × Z
        => (e q.1) q.2) :=
      (e.differentiable.comp differentiable_fst).clm_apply differentiable_snd
    have h2 := ih.comp (h1.prodMk differentiable_snd)
    have e2 : (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin (j + 1) => Z) Y × Z =>
        q.1 fun _ => q.2) = (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Y × Z =>
          q.1 fun _ => q.2) ∘ fun q => ((e q.1) q.2, q.2) := by
      funext q
      show q.1 _ = (q.1.curryLeft q.2) fun _ => q.2
      rw [ContinuousMultilinearMap.curryLeft_apply]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [e2]
    exact h2

end Asymp

end QPFoliation
