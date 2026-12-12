import Mathlib
import QPFoliation.Superposition
import TauCeti.Analysis.Complex.UniformLimit
import PaperLib.Analysis.BanachHolomorphic.Analyticity

/-!
# Lemma C.1, part 1: holomorphic maps into `ℓ^∞` and the sequence operators

Tools for the elementary proof of Lemma C.1 (analytic dichotomies on a strip):

* `holo_taylor_bound`: a uniform second order Taylor estimate for a bounded holomorphic map on a
  ball of a complex normed space (Cauchy estimates);
* `lpPiL`: a uniformly bounded family of operators `G → Y` as one operator `G → ℓ^∞(ι, Y)`;
* `hasFDerivAt_lpOfFun`: a uniformly bounded family of holomorphic maps is holomorphic as a map
  into `ℓ^∞`;
* `seqShift`, `seqMul`, `seqOp`: the operators `(x_k) ↦ (x_{k+1})`, `(x_k) ↦ (a_k x_k)` and
  `S(a) x = (x_{k+1} - a_k x_k)` on `ℓ^∞(ℤ, X)`.
-/

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

section Taylor

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Uniform Taylor estimate.** If `f` is holomorphic and bounded by `M` on `ball c r`, then
`|f(c+h) - f(c) - Df(c)h| ≤ 16 M / r² |h|²` for `|h| < r/2`. The constant depends on `M` and `r`
only. -/
theorem holo_taylor_bound {f : E → Y} {c : E} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball c r)) (hM : ∀ y ∈ ball c r, ‖f y‖ ≤ M) {h : E}
    (hh : ‖h‖ < r / 2) :
    ‖f (c + h) - f c - fderiv ℂ f c h‖ ≤ 16 * M / r ^ 2 * ‖h‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_ball_self hr))
  have hr2 : 0 < r / 2 := half_pos hr
  set g : E → E →L[ℂ] Y := fderiv ℂ f with hg
  have hsub : ball c (r / 2) ⊆ ball c r := ball_subset_ball (by linarith)
  have hgd : DifferentiableOn ℂ g (ball c r) := by
    have hc : ContDiffOn ℂ 2 f (ball c r) := hd.contDiffOn_of_completeSpace isOpen_ball
    exact (hc.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hgb : ∀ z ∈ ball c (r / 2), ‖g z‖ ≤ 4 * M / r := by
    intro z hz
    have hzs : ball z (r / 2) ⊆ ball c r := by
      intro y hy
      rw [mem_ball] at hy hz ⊢
      linarith [dist_triangle y z c]
    have := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hd.mono hzs) hr2
      (fun y hy => hM y (hzs hy))
    calc ‖g z‖ ≤ 2 * M / (r / 2) := this
      _ = 4 * M / r := by field_simp; ring
  have hlip : ∀ z ∈ ball c (r / 2), ‖g z - g c‖ ≤ 16 * M / r ^ 2 * ‖z - c‖ := by
    intro z hz
    have hmaps : MapsTo g (ball c (r / 2)) (closedBall (g c) (8 * M / r)) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm]
      calc ‖g y - g c‖ ≤ ‖g y‖ + ‖g c‖ := norm_sub_le _ _
        _ ≤ 4 * M / r + 4 * M / r := add_le_add (hgb y hy) (hgb c (mem_ball_self hr2))
        _ = 8 * M / r := by ring
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hgd.mono hsub) hmaps hz
    rw [dist_eq_norm, dist_eq_norm] at this
    calc ‖g z - g c‖ ≤ 8 * M / r / (r / 2) * ‖z - c‖ := this
      _ = 16 * M / r ^ 2 * ‖z - c‖ := by field_simp; ring
  -- mean value inequality on the closed ball of radius `‖h‖`
  have hs : closedBall c ‖h‖ ⊆ ball c (r / 2) := closedBall_subset_ball hh
  have key := (convex_closedBall c ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := g) (φ := g c) (C := 16 * M / r ^ 2 * ‖h‖)
    (fun x hx => ((hd.differentiableAt
      (isOpen_ball.mem_nhds (hsub (hs hx)))).hasFDerivAt).hasFDerivWithinAt)
    (fun x hx => by
      refine (hlip x (hs hx)).trans ?_
      have hx' : ‖x - c‖ ≤ ‖h‖ := by simpa [dist_eq_norm] using hx
      exact mul_le_mul_of_nonneg_left hx' (by positivity))
    (mem_closedBall_self (norm_nonneg _))
    (show c + h ∈ closedBall c ‖h‖ by simp [dist_eq_norm])
  simpa [pow_two, mul_assoc] using key

end Taylor

section LpPi

variable {ι G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A uniformly bounded family of operators `T i : G → Y` as a single operator into `ℓ^∞(ι, Y)`
(it is `0` if the family is not uniformly bounded). -/
noncomputable def lpPiL (T : ι → G →L[ℂ] Y) : G →L[ℂ] lp (fun _ : ι => Y) ∞ :=
  open Classical in
  if h : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖T i‖ ≤ K then
    LinearMap.mkContinuous
      { toFun := fun g => lpOfFun fun i => T i g
        map_add' := fun g g' => by
          have hb : ∀ (g : G) (i : ι), ‖T i g‖ ≤ h.choose * ‖g‖ := fun g i =>
            (T i).le_of_opNorm_le (h.choose_spec.2 i) g
          refine lp_ext_iff.mpr fun i => ?_
          have e4 : ((lpOfFun fun i => T i g) + (lpOfFun fun i => T i g') : lp (fun _ : ι => Y) ∞) i
              = (lpOfFun fun i => T i g : lp (fun _ : ι => Y) ∞) i
                + (lpOfFun fun i => T i g' : lp (fun _ : ι => Y) ∞) i := rfl
          rw [e4, lpOfFun_apply (hb (g + g')), lpOfFun_apply (hb g), lpOfFun_apply (hb g'),
            map_add]
        map_smul' := fun c g => by
          have hb : ∀ (g : G) (i : ι), ‖T i g‖ ≤ h.choose * ‖g‖ := fun g i =>
            (T i).le_of_opNorm_le (h.choose_spec.2 i) g
          refine lp_ext_iff.mpr fun i => ?_
          have e4 : (c • (lpOfFun fun i => T i g : lp (fun _ : ι => Y) ∞)) i
              = c • (lpOfFun fun i => T i g : lp (fun _ : ι => Y) ∞) i := rfl
          rw [RingHom.id_apply, e4, lpOfFun_apply (hb (c • g)), lpOfFun_apply (hb g), map_smul] }
      h.choose (fun g => norm_lpOfFun_le (mul_nonneg h.choose_spec.1 (norm_nonneg _))
        (fun i => (T i).le_of_opNorm_le (h.choose_spec.2 i) g))
  else 0

variable {T : ι → G →L[ℂ] Y} {K : ℝ}

theorem lpPiL_apply (hK : ∀ i, ‖T i‖ ≤ K) (g : G) (i : ι) : lpPiL T g i = T i g := by
  have hK' : ∀ i, ‖T i‖ ≤ max K 0 := fun i => (hK i).trans (le_max_left _ _)
  have h : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖T i‖ ≤ K := ⟨max K 0, le_max_right _ _, hK'⟩
  have e : lpPiL T g = lpOfFun fun i => T i g := by
    simp only [lpPiL, h, ↓reduceDIte]
    rfl
  rw [e]
  exact lpOfFun_apply (fun i => (T i).le_of_opNorm_le (hK i) g) i

theorem norm_lpPiL_le (hK0 : 0 ≤ K) (hK : ∀ i, ‖T i‖ ≤ K) : ‖lpPiL T‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ hK0 fun g =>
    lp.norm_le_of_forall_le (mul_nonneg hK0 (norm_nonneg _)) fun i => by
      rw [lpPiL_apply hK]
      exact (T i).le_of_opNorm_le (hK i) g

end LpPi

section LpHolo

variable {ι E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **A uniformly bounded family of holomorphic maps is holomorphic into `ℓ^∞`.** -/
theorem hasFDerivAt_lpOfFun {f : ι → E → Y} {c : E} {r M : ℝ} (hr : 0 < r)
    (hd : ∀ i, DifferentiableOn ℂ (f i) (ball c r)) (hM : ∀ i, ∀ y ∈ ball c r, ‖f i y‖ ≤ M) :
    HasFDerivAt (fun θ => (lpOfFun fun i => f i θ : lp (fun _ : ι => Y) ∞))
      (lpPiL fun i => fderiv ℂ (f i) c) c := by
  have hr2 : 0 < r / 2 := half_pos hr
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have h0 : ∀ g : lp (fun _ : ι => Y) ∞, g = 0 := fun g => lp_ext_iff.mpr fun i => isEmptyElim i
    have h1 : (fun θ => (lpOfFun fun i => f i θ : lp (fun _ : ι => Y) ∞)) = fun _ => 0 :=
      funext fun θ => h0 _
    have h2 : (lpPiL fun i => fderiv ℂ (f i) c : E →L[ℂ] lp (fun _ : ι => Y) ∞) = 0 :=
      ContinuousLinearMap.ext fun g => h0 _
    rw [h1, h2]
    exact hasFDerivAt_const _ _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i₀ c (mem_ball_self hr))
  have hD : ∀ i, ‖fderiv ℂ (f i) c‖ ≤ 2 * M / r := fun i =>
    TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hd i) hr (hM i)
  set Kc : ℝ := 16 * M / r ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hpos : 0 < min (r / 2) (ε / (Kc + 1)) := lt_min hr2 (by positivity)
  filter_upwards [ball_mem_nhds (0 : E) hpos] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ < r / 2 := hh.trans_le (min_le_left _ _)
  have hh2 : ‖h‖ < ε / (Kc + 1) := hh.trans_le (min_le_right _ _)
  have hmem : c + h ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  have hKh : Kc * ‖h‖ ^ 2 ≤ ε * ‖h‖ := by
    have h3 : (Kc + 1) * ‖h‖ ≤ ε := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < Kc + 1)).mp hh2
      linarith
    have h4 : Kc * ‖h‖ ≤ ε := by nlinarith [norm_nonneg h]
    calc Kc * ‖h‖ ^ 2 = (Kc * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  refine (lp.norm_le_of_forall_le (by positivity) fun i => ?_).trans hKh
  have e : ((lpOfFun fun i => f i (c + h) : lp (fun _ : ι => Y) ∞)
        - (lpOfFun fun i => f i c) - (lpPiL fun i => fderiv ℂ (f i) c) h) i
      = f i (c + h) - f i c - fderiv ℂ (f i) c h := by
    have e1 := lpOfFun_apply (f := fun i => f i (c + h)) (fun i => hM i _ hmem) i
    have e2 := lpOfFun_apply (f := fun i => f i c) (fun i => hM i _ (mem_ball_self hr)) i
    have e3 := lpPiL_apply hD h i
    rw [← e1, ← e2, ← e3]; rfl
  rw [e]
  exact holo_taylor_bound hr (hd i) (hM i) hh1

end LpHolo

section SeqOps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Bounded two-sided sequences in `X`. -/
abbrev BSeq (X : Type*) [NormedAddCommGroup X] := lp (fun _ : ℤ => X) ∞

/-- Evaluation `x ↦ x_k`. -/
noncomputable def seqEval (k : ℤ) : BSeq X →L[ℂ] X := lp.evalCLM ℂ (fun _ : ℤ => X) ∞ k

@[simp] theorem seqEval_apply (k : ℤ) (x : BSeq X) : seqEval k x = x k := rfl

theorem norm_seqEval_le (k : ℤ) : ‖(seqEval k : BSeq X →L[ℂ] X)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact lp.norm_apply_le_norm (by simp) x k

/-- The sequence with `v` at index `k` and `0` elsewhere. -/
noncomputable def seqSingle (k : ℤ) : X →L[ℂ] BSeq X :=
  LinearMap.mkContinuous (lp.lsingle (𝕜 := ℂ) (E := fun _ : ℤ => X) ∞ k) 1 fun v => by
    rw [one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun j => ?_
    show ‖(lp.single ∞ k v : lp (fun _ : ℤ => X) ∞) j‖ ≤ ‖v‖
    rw [lp.single_apply]
    by_cases hj : j = k
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]

theorem seqSingle_apply_self (k : ℤ) (v : X) : seqSingle k v k = v := by
  show (lp.single ∞ k v : lp (fun _ : ℤ => X) ∞) k = v
  rw [lp.single_apply]; simp

theorem seqSingle_apply_ne {k j : ℤ} (h : j ≠ k) (v : X) : seqSingle k v j = 0 := by
  show (lp.single ∞ k v : lp (fun _ : ℤ => X) ∞) j = 0
  rw [lp.single_apply]; simp [Pi.single_eq_of_ne h]

theorem norm_seqSingle_le (k : ℤ) : ‖(seqSingle k : X →L[ℂ] BSeq X)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The shift `(x_k) ↦ (x_{k+1})`. -/
noncomputable def seqShift : BSeq X →L[ℂ] BSeq X := lpPiL fun k : ℤ => seqEval (k + 1)

theorem seqShift_apply (x : BSeq X) (k : ℤ) : seqShift x k = x (k + 1) :=
  lpPiL_apply (fun k => norm_seqEval_le (k + 1)) x k

/-- Multiplication by a bounded sequence of operators, `(x_k) ↦ (a_k x_k)`. -/
noncomputable def seqMulFun (a : BSeq (X →L[ℂ] X)) (x : BSeq X) : BSeq X :=
  lpOfFun fun k => a k (x k)

theorem seqMulFun_bound (a : BSeq (X →L[ℂ] X)) (x : BSeq X) (k : ℤ) :
    ‖a k (x k)‖ ≤ ‖a‖ * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (lp.norm_apply_le_norm (by simp) a k) (lp.norm_apply_le_norm (by simp) x k)
      (norm_nonneg _) (norm_nonneg _))

theorem seqMulFun_apply (a : BSeq (X →L[ℂ] X)) (x : BSeq X) (k : ℤ) :
    seqMulFun a x k = a k (x k) :=
  lpOfFun_apply (seqMulFun_bound a x) k

/-- `seqMul a x = (a_k x_k)`, as a bounded bilinear map. -/
noncomputable def seqMul : BSeq (X →L[ℂ] X) →L[ℂ] BSeq X →L[ℂ] BSeq X :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ seqMulFun
      (fun a a' x => lp_ext_iff.mpr fun k => by
        show seqMulFun (a + a') x k = seqMulFun a x k + seqMulFun a' x k
        simp only [seqMulFun_apply]; rfl)
      (fun c a x => lp_ext_iff.mpr fun k => by
        show seqMulFun (c • a) x k = c • seqMulFun a x k
        simp only [seqMulFun_apply]; rfl)
      (fun a x x' => lp_ext_iff.mpr fun k => by
        show seqMulFun a (x + x') k = seqMulFun a x k + seqMulFun a x' k
        simp only [seqMulFun_apply]
        exact map_add (a k) (x k) (x' k))
      (fun c a x => lp_ext_iff.mpr fun k => by
        show seqMulFun a (c • x) k = c • seqMulFun a x k
        simp only [seqMulFun_apply]
        exact map_smul (a k) c (x k)))
    1 (fun a x => by
      rw [one_mul]
      exact norm_lpOfFun_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (seqMulFun_bound a x))

theorem seqMul_apply (a : BSeq (X →L[ℂ] X)) (x : BSeq X) (k : ℤ) :
    seqMul a x k = a k (x k) :=
  seqMulFun_apply a x k

theorem norm_seqMul_le (a : BSeq (X →L[ℂ] X)) : ‖seqMul a‖ ≤ ‖a‖ := by
  have := (seqMul (X := X)).le_of_opNorm_le
    (LinearMap.mkContinuous₂_norm_le _ zero_le_one _) a
  simpa using this

/-- The operator `S(a) x = (x_{k+1} - a_k x_k)_k` on bounded sequences. -/
noncomputable def seqOp (a : BSeq (X →L[ℂ] X)) : BSeq X →L[ℂ] BSeq X := seqShift - seqMul a

theorem seqOp_apply (a : BSeq (X →L[ℂ] X)) (x : BSeq X) (k : ℤ) :
    seqOp a x k = x (k + 1) - a k (x k) := by
  show (seqShift x - seqMul a x) k = _
  rw [← seqShift_apply x k, ← seqMul_apply a x k]; rfl

theorem norm_seqOp_sub_le (a a' : BSeq (X →L[ℂ] X)) : ‖seqOp a - seqOp a'‖ ≤ ‖a - a'‖ := by
  have : seqOp a - seqOp a' = -seqMul (a - a') := by
    simp only [seqOp, map_sub]; abel
  rw [this, norm_neg]
  exact norm_seqMul_le _

end SeqOps

end QPFoliation
