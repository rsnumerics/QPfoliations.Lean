import Mathlib
import TauCeti.Analysis.Complex.UniformLimit
import PaperLib.Analysis.BanachHolomorphic.Analyticity
import QPFoliationAnalytic.Thm6InfraBlocks

/-!
# Theorem 7 infrastructure (b): Taylor coefficients with holomorphic dependence on `θ`

* `isBigO_multilinear_diag`, `multilinear_diag_eq_zero_of_isBigO`, `isBigO_norm_pow_of_le`:
  bookkeeping for homogeneous terms;
* `taylorCoeff G j θ = (1/j!) D₁^j G(0,θ)` with `taylorCoeff_isBigO` (remainder),
  `taylorCoeff_differentiableOn` (holomorphy in `θ`), `taylorCoeff_bound` (Cauchy estimate);
* `Thm6Hyp.Λ_holo`: the blocks `Λ_i` are holomorphic on `S`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace QPFoliation

open Filter Topology Set Metric Asymptotics

section Homog

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- `‖x‖^n = O(‖x‖^m)` at `0` for `m ≤ n`. -/
theorem isBigO_norm_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (fun x : X => ‖x‖ ^ n) =O[𝓝 0] fun x : X => ‖x‖ ^ m := by
  refine IsBigO.of_bound 1 ?_
  have h1 : ∀ᶠ x : X in 𝓝 0, ‖x‖ < 1 := by
    have : Tendsto (fun x : X => ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : X))
    exact this.eventually (gt_mem_nhds one_pos)
  filter_upwards [h1] with x hx
  rw [one_mul, norm_pow, norm_pow, norm_norm]
  exact pow_le_pow_of_le_one (norm_nonneg _) hx.le h

/-- A homogeneous term of degree `j` is `O(‖x‖^j)`. -/
theorem isBigO_multilinear_diag {j : ℕ} (c : ContinuousMultilinearMap ℂ (fun _ : Fin j => X) Y) :
    (fun x => c fun _ => x) =O[𝓝 0] fun x : X => ‖x‖ ^ j := by
  refine IsBigO.of_bound ‖c‖ (Eventually.of_forall fun x => ?_)
  have := c.le_opNorm fun _ => x
  simpa using this

/-- A homogeneous term of degree `j` that is `O(‖x‖^{j+1})` vanishes identically. -/
theorem multilinear_diag_eq_zero_of_isBigO {j : ℕ}
    (c : ContinuousMultilinearMap ℂ (fun _ : Fin j => X) Y)
    (h : (fun x => c fun _ => x) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1)) (x : X) :
    (c fun _ => x) = 0 := by
  obtain ⟨C, hC⟩ := h.bound
  have ht : Tendsto (fun t : ℝ => (t : ℂ) • x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (t : ℂ) • x) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) • x)) :=
      ((Complex.continuous_ofReal.smul continuous_const).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev := ht.eventually hC
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖c fun _ => x‖ ≤ C * t * ‖x‖ ^ (j + 1) := by
    filter_upwards [hev, self_mem_nhdsWithin] with t h1 h2
    have h2 : 0 < t := h2
    have e1 : (c fun _ => (t : ℂ) • x) = (t : ℂ) ^ j • c fun _ => x := by
      rw [c.map_smul_univ (fun _ => (t : ℂ)) fun _ => x]; simp
    rw [e1, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h2.le, norm_pow,
      norm_norm, norm_smul, Complex.norm_real, Real.norm_of_nonneg h2.le] at h1
    have h3 : t ^ j * ‖c fun _ => x‖ ≤ t ^ j * (C * t * ‖x‖ ^ (j + 1)) := by
      calc t ^ j * ‖c fun _ => x‖ ≤ C * (t * ‖x‖) ^ (j + 1) := h1
        _ = t ^ j * (C * t * ‖x‖ ^ (j + 1)) := by ring
    exact le_of_mul_le_mul_left h3 (pow_pos h2 j)
  have hlim : Tendsto (fun t : ℝ => C * t * ‖x‖ ^ (j + 1)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => C * t * ‖x‖ ^ (j + 1)) (𝓝 0) (𝓝 (C * 0 * ‖x‖ ^ (j + 1))) :=
      (Continuous.tendsto (by fun_prop) 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim hle)

/-- A polynomial of degree `< j` that is `O(‖x‖^j)` vanishes identically. -/
theorem partialSum_eq_zero_of_isBigO (p : FormalMultilinearSeries ℂ X Y) :
    ∀ j : ℕ, ((fun x => p.partialSum j x) =O[𝓝 0] fun x : X => ‖x‖ ^ j) →
      ∀ x, p.partialSum j x = 0 := by
  intro j
  induction j with
  | zero => intro _ x; simp [FormalMultilinearSeries.partialSum]
  | succ j ih =>
    intro h x
    have hsplit : ∀ x, p.partialSum (j + 1) x = p.partialSum j x + p j fun _ => x :=
      fun x => Finset.sum_range_succ _ _
    have h1 : (fun x => p.partialSum j x) =O[𝓝 0] fun x : X => ‖x‖ ^ j := by
      have := (h.trans (isBigO_norm_pow_of_le (X := X) (Nat.le_succ j))).sub
        (isBigO_multilinear_diag (p j))
      refine this.congr_left fun x => ?_
      rw [hsplit]; abel
    have h0 := ih h1
    have h2 : (fun x => p j fun _ => x) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1) :=
      h.congr_left fun x => by rw [hsplit, h0 x, zero_add]
    rw [hsplit, h0 x, zero_add]
    exact multilinear_diag_eq_zero_of_isBigO _ h2 x

end Homog

section Taylor

variable {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- The `j`-th Taylor coefficient in `x` at `x = 0`: `(1/j!) D₁^j G(0,θ)`. -/
noncomputable def taylorCoeff (G : X → E → Y) (j : ℕ) (θ : E) :
    ContinuousMultilinearMap ℂ (fun _ : Fin j => X) Y :=
  ((j.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ j (fun x => G x θ) 0

/-- **Taylor remainder.** If `G(·,θ)` is holomorphic near `0` and `O(‖x‖^j)`, then
`G(x,θ) - e(θ) x^{⊗j} = O(‖x‖^{j+1})` with `e = taylorCoeff G j`. -/
theorem taylorCoeff_isBigO {G : X → E → Y} {j : ℕ} {θ : E} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ (fun x => G x θ) (ball 0 r))
    (hO : (fun x => G x θ) =O[𝓝 0] fun x : X => ‖x‖ ^ j) :
    (fun x => G x θ - taylorCoeff G j θ fun _ => x) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1) := by
  have han : AnalyticAt ℂ (fun x => G x θ) 0 :=
    (hG.analyticOnNhd_of_completeSpace isOpen_ball) 0 (mem_ball_self hr)
  obtain ⟨p, ρ, hp⟩ := han
  have hdiag : ∀ x, (taylorCoeff G j θ fun _ => x) = p j fun _ => x := fun x => by
    unfold taylorCoeff
    rw [ContinuousMultilinearMap.smul_apply, ← hp.factorial_smul x j,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hrem := hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (j + 1)
  simp only [zero_add] at hrem
  have hsplit : ∀ x, p.partialSum (j + 1) x = p.partialSum j x + p j fun _ => x :=
    fun x => Finset.sum_range_succ _ _
  have hps : (fun x => p.partialSum j x) =O[𝓝 0] fun x : X => ‖x‖ ^ j := by
    have := (hO.sub (hrem.trans (isBigO_norm_pow_of_le (X := X) (Nat.le_succ j)))).sub
      (isBigO_multilinear_diag (p j))
    refine this.congr_left fun x => ?_
    rw [hsplit]; abel
  have h0 := partialSum_eq_zero_of_isBigO p j hps
  refine hrem.congr_left fun x => ?_
  rw [hsplit, h0 x, zero_add, hdiag]

/-- Cauchy estimates for all derivatives, with a constant that depends only on the order. -/
theorem exists_cauchy_const (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : X → Y) (c : X) (r M : ℝ), 0 < r →
      DifferentiableOn ℂ f (ball c r) → (∀ y ∈ ball c r, ‖f y‖ ≤ M) →
      ‖iteratedFDeriv ℂ k f c‖ ≤ K * M / r ^ k := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun f c r M hr _ hM => ?_⟩
    simpa using hM c (mem_ball_self hr)
  | succ k ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    refine ⟨4 * 2 ^ k * K, by positivity, fun f c r M hr hf hM => ?_⟩
    have hr2 : 0 < r / 2 := half_pos hr
    have han : AnalyticOnNhd ℂ f (ball c r) := hf.analyticOnNhd_of_completeSpace isOpen_ball
    have hsub : ball c (r / 2) ⊆ ball c r := ball_subset_ball (by linarith)
    have hd : DifferentiableOn ℂ (iteratedFDeriv ℂ k f) (ball c (r / 2)) :=
      ((han.iteratedFDeriv k).differentiableOn).mono hsub
    have hb : ∀ y ∈ ball c (r / 2), ‖iteratedFDeriv ℂ k f y‖ ≤ K * M / (r / 2) ^ k := by
      intro y hy
      have hsub' : ball y (r / 2) ⊆ ball c r := fun z hz => by
        rw [mem_ball] at hz hy ⊢
        calc dist z c ≤ dist z y + dist y c := dist_triangle _ _ _
          _ < r / 2 + r / 2 := add_lt_add hz hy
          _ = r := by ring
      exact hK f y (r / 2) M hr2 (hf.mono hsub') fun z hz => hM z (hsub' hz)
    have := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hd hr2 hb
    rw [norm_fderiv_iteratedFDeriv] at this
    refine this.trans (le_of_eq ?_)
    have e : (r / 2) ^ k = r ^ k / 2 ^ k := div_pow r 2 k
    rw [e]
    field_simp
    ring

/-- The partial derivative in `x` of a jointly holomorphic map is jointly holomorphic. -/
theorem differentiableOn_fderiv_left {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℂ Y']
    [CompleteSpace Y'] {g : X × E → Y'} {W : Set (X × E)} (hW : IsOpen W)
    (hg : DifferentiableOn ℂ g W) :
    DifferentiableOn ℂ (fun p : X × E => fderiv ℂ (fun x => g (x, p.2)) p.1) W := by
  have han := hg.analyticOnNhd_of_completeSpace hW
  have hd : DifferentiableOn ℂ (fderiv ℂ g) W := han.fderiv.differentiableOn
  have key : ∀ p ∈ W, fderiv ℂ (fun x => g (x, p.2)) p.1
      = (fderiv ℂ g p).comp (ContinuousLinearMap.inl ℂ X E) := by
    intro p hp
    have h1 : HasFDerivAt g (fderiv ℂ g p) (p.1, p.2) :=
      ((hg p hp).differentiableAt (hW.mem_nhds hp)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : X => (x, p.2)) (ContinuousLinearMap.inl ℂ X E) p.1 :=
      hasFDerivAt_prodMk_left p.1 p.2
    exact (h1.comp p.1 h2).fderiv
  exact (((ContinuousLinearMap.compL ℂ X (X × E) Y').flip
    (ContinuousLinearMap.inl ℂ X E)).differentiable.comp_differentiableOn hd).congr key

/-- All partial derivatives in `x` of a jointly holomorphic map are jointly holomorphic. -/
theorem differentiableOn_iteratedFDeriv_left {g : X × E → Y} {W : Set (X × E)} (hW : IsOpen W)
    (hg : DifferentiableOn ℂ g W) (k : ℕ) :
    DifferentiableOn ℂ (fun p : X × E => iteratedFDeriv ℂ k (fun x => g (x, p.2)) p.1) W := by
  induction k with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℂ X Y).symm.toContinuousLinearEquiv.differentiable
      ).comp_differentiableOn hg
  | succ k ih =>
    exact ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) => X)
      Y).symm.toContinuousLinearEquiv.differentiable).comp_differentiableOn
        (differentiableOn_fderiv_left hW ih)

variable {S : Set E} {G : X → E → Y} {r M : ℝ}

/-- The Taylor coefficients are holomorphic in `θ`. -/
theorem taylorCoeff_differentiableOn (hS : IsOpen S) (hr : 0 < r)
    (hG : DifferentiableOn ℂ (fun p : X × E => G p.1 p.2) (ball 0 r ×ˢ S)) (j : ℕ) :
    DifferentiableOn ℂ (taylorCoeff G j) S := by
  have hK := differentiableOn_iteratedFDeriv_left (isOpen_ball.prod hS) hG j
  have hmap : MapsTo (fun θ : E => ((0 : X), θ)) S (ball 0 r ×ˢ S) :=
    fun θ hθ => ⟨mem_ball_self hr, hθ⟩
  have hin : DifferentiableOn ℂ (fun θ : E => ((0 : X), θ)) S :=
    ((differentiable_const _).prodMk differentiable_id).differentiableOn
  show DifferentiableOn ℂ
    (fun θ => ((j.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ j (fun x => G x θ) 0) S
  exact (hK.comp hin hmap).const_smul ((j.factorial : ℂ)⁻¹)

/-- `G(·,θ)` is holomorphic on the ball. -/
theorem differentiableOn_slice (hG : DifferentiableOn ℂ (fun p : X × E => G p.1 p.2)
    (ball 0 r ×ˢ S)) {θ : E} (hθ : θ ∈ S) : DifferentiableOn ℂ (fun x => G x θ) (ball 0 r) :=
  hG.comp (f := fun x : X => (x, θ))
    ((differentiable_id.prodMk (differentiable_const _)).differentiableOn)
    fun x hx => ⟨hx, hθ⟩

/-- The Taylor coefficients are bounded on `S` (Cauchy estimate). -/
theorem taylorCoeff_bound (hr : 0 < r)
    (hG : DifferentiableOn ℂ (fun p : X × E => G p.1 p.2) (ball 0 r ×ˢ S))
    (hM : ∀ θ ∈ S, ∀ x, ‖x‖ < r → ‖G x θ‖ ≤ M) (j : ℕ) :
    ∃ M', ∀ θ ∈ S, ‖taylorCoeff G j θ‖ ≤ M' := by
  obtain ⟨K, hK0, hK⟩ := exists_cauchy_const (X := X) (Y := Y) j
  refine ⟨‖((j.factorial : ℂ)⁻¹)‖ * (K * M / r ^ j), fun θ hθ => ?_⟩
  unfold taylorCoeff
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hK _ 0 r M hr (differentiableOn_slice hG hθ)
    fun y hy => hM θ hθ y (by simpa using hy)) (norm_nonneg _)

end Taylor

section LamHolo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

/-- The blocks `Λ_i` of the linearisation are holomorphic on `S`
(so the hypothesis `hΛ` of `homological_holo`/`order_solver` follows from `Thm6Hyp`). -/
theorem Thm6Hyp.Λ_holo [∀ i, CompleteSpace (Xb i)]
    (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) (i : ι) : DifferentiableOn ℂ (Λ i) S := by
  have hK := differentiableOn_fderiv_left (isOpen_ball.prod H.isOpen) H.F_holo
  have hmap : MapsTo (fun θ : E => ((0 : ∀ i, Xb i), θ)) S (ball 0 r ×ˢ S) :=
    fun θ hθ => ⟨mem_ball_self H.r_pos, hθ⟩
  have hin : DifferentiableOn ℂ (fun θ : E => ((0 : ∀ i, Xb i), θ)) S :=
    ((differentiable_const _).prodMk differentiable_id).differentiableOn
  have h1 : DifferentiableOn ℂ (fun θ : E => fderiv ℂ (fun x => F x θ) 0) S :=
    hK.comp hin hmap
  set T : ((∀ i, Xb i) →L[ℂ] (∀ i, Xb i)) →L[ℂ] (Xb i →L[ℂ] Xb i) :=
    (ContinuousLinearMap.compL ℂ (Xb i) (∀ i, Xb i) (Xb i) (ContinuousLinearMap.proj i)).comp
      ((ContinuousLinearMap.compL ℂ (Xb i) (∀ i, Xb i) (∀ i, Xb i)).flip
        (ContinuousLinearMap.single ℂ Xb i)) with hT
  refine (T.differentiable.comp_differentiableOn h1).congr fun θ hθ => ?_
  rw [Function.comp_apply, (H.F_deriv θ hθ).fderiv]
  ext y
  simp [hT, blockDiag]

end LamHolo

end QPFoliation
