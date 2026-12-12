import QPFoliationAnalytic.StripDichotomyGreen

/-!
# Lemma C.1, part 3: complex strips and the identity principle

A *conjugation* `conj` on the complex normed space `E` of phases plays the role of
`θ ↦ θ̄` on `ℂ^d`. With `dev θ = (θ - conj θ)/2 = i Im θ`, the strip is
`strip conj δ = {θ | |dev θ| < δ}` and the real points are the fixed points of `conj`.

* `eq_zero_on_strip`: a holomorphic function on a strip that vanishes at the real points vanishes
  on the strip (one-variable identity theorem along `t ↦ Re θ + t · dev θ`).
-/

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

section Conj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An antilinear isometric involution of a complex normed space. -/
structure IsConj (conj : E → E) : Prop where
  map_add : ∀ x y, conj (x + y) = conj x + conj y
  map_smul : ∀ (c : ℂ) x, conj (c • x) = (starRingEnd ℂ c) • conj x
  invol : ∀ x, conj (conj x) = x
  norm_map : ∀ x, ‖conj x‖ = ‖x‖

/-- `dev θ = (θ - θ̄)/2`, the imaginary part of `θ` times `i`. -/
noncomputable def dev (conj : E → E) (θ : E) : E := (2⁻¹ : ℂ) • (θ - conj θ)

/-- The real part `(θ + θ̄)/2`. -/
noncomputable def rePart (conj : E → E) (θ : E) : E := θ - dev conj θ

/-- The complex strip `{θ | |Im θ| < δ}`. -/
def strip (conj : E → E) (δ : ℝ) : Set E := {θ | ‖dev conj θ‖ < δ}

variable {conj : E → E}

namespace IsConj

variable (hc : IsConj conj)
include hc

theorem map_zero : conj 0 = 0 := by
  have := hc.map_smul 0 0
  simpa using this

theorem map_neg (x : E) : conj (-x) = -conj x := by
  have := hc.map_smul (-1) x
  simpa using this

theorem map_sub (x y : E) : conj (x - y) = conj x - conj y := by
  rw [sub_eq_add_neg, hc.map_add, hc.map_neg, ← sub_eq_add_neg]

theorem map_zsmul (k : ℤ) (x : E) : conj (k • x) = k • conj x := by
  have := hc.map_smul (k : ℂ) x
  rw [map_intCast] at this
  rwa [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul] at this

theorem dev_add (x y : E) : dev conj (x + y) = dev conj x + dev conj y := by
  simp only [dev, hc.map_add]
  rw [← smul_add]; congr 1; abel

theorem dev_sub (x y : E) : dev conj (x - y) = dev conj x - dev conj y := by
  simp only [dev, hc.map_sub]
  rw [← smul_sub]; congr 1; abel

omit hc in
theorem dev_of_real {a : E} (ha : conj a = a) : dev conj a = 0 := by
  simp [dev, ha]

omit hc in
theorem two_smul_dev (x : E) : (2 : ℂ) • dev conj x = x - conj x := by
  simp [dev, smul_smul]

omit hc in
theorem real_of_dev {a : E} (ha : dev conj a = 0) : conj a = a := by
  have := two_smul_dev (conj := conj) a
  rw [ha, smul_zero] at this
  exact (sub_eq_zero.mp this.symm).symm

theorem dev_add_real (x : E) {a : E} (ha : conj a = a) : dev conj (x + a) = dev conj x := by
  rw [hc.dev_add, dev_of_real ha, add_zero]

theorem dev_add_zsmul (x : E) {ω : E} (hω : conj ω = ω) (k : ℤ) :
    dev conj (x + k • ω) = dev conj x :=
  hc.dev_add_real x (by rw [hc.map_zsmul, hω])

theorem norm_dev_le (x : E) : ‖dev conj x‖ ≤ ‖x‖ := by
  have h1 : ‖x - conj x‖ ≤ ‖x‖ + ‖x‖ := by
    simpa [hc.norm_map] using norm_sub_le x (conj x)
  have h2 : ‖dev conj x‖ = 2⁻¹ * ‖x - conj x‖ := by
    simp [dev, norm_smul]
  rw [h2]; linarith

theorem conj_dev (x : E) : conj (dev conj x) = -dev conj x := by
  have h2c : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by
    rw [map_inv₀, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  simp only [dev, hc.map_smul, hc.map_sub, hc.invol, h2c]
  rw [← smul_neg]
  simp

theorem conj_rePart (x : E) : conj (rePart conj x) = rePart conj x := by
  have h := two_smul_dev (conj := conj) x
  have h2 : conj x = x - (2 : ℂ) • dev conj x := by rw [h]; abel
  rw [rePart, hc.map_sub, hc.conj_dev, h2, two_smul]
  abel

theorem dev_rePart (x : E) : dev conj (rePart conj x) = 0 :=
  dev_of_real (hc.conj_rePart x)

omit hc in
theorem rePart_add_dev (x : E) : rePart conj x + dev conj x = x := by
  simp [rePart]

/-- `|dev θ'| ≤ |dev θ| + |θ' - θ|`. -/
theorem norm_dev_le_add (x y : E) : ‖dev conj y‖ ≤ ‖dev conj x‖ + ‖y - x‖ := by
  have : dev conj y = dev conj x + dev conj (y - x) := by rw [hc.dev_sub]; abel
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hc.norm_dev_le _))

theorem ball_subset_strip {x : E} {δ r : ℝ} (h : ‖dev conj x‖ + r ≤ δ) :
    ball x r ⊆ strip conj δ := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have := hc.norm_dev_le_add x y
  show ‖dev conj y‖ < δ
  linarith

theorem isOpen_strip (δ : ℝ) : IsOpen (strip conj δ) := by
  rw [Metric.isOpen_iff]
  intro x hx
  exact ⟨δ - ‖dev conj x‖, sub_pos.mpr hx, hc.ball_subset_strip (by linarith)⟩

theorem add_zsmul_mem_strip {x ω : E} {δ : ℝ} (hx : x ∈ strip conj δ) (hω : conj ω = ω)
    (k : ℤ) : x + k • ω ∈ strip conj δ := by
  show ‖dev conj (x + k • ω)‖ < δ
  rw [hc.dev_add_zsmul x hω k]; exact hx

theorem add_mem_strip {x ω : E} {δ : ℝ} (hx : x ∈ strip conj δ) (hω : conj ω = ω) :
    x + ω ∈ strip conj δ := by
  show ‖dev conj (x + ω)‖ < δ
  rw [hc.dev_add_real x hω]; exact hx

theorem sub_mem_strip {x ω : E} {δ : ℝ} (hx : x ∈ strip conj δ) (hω : conj ω = ω) :
    x - ω ∈ strip conj δ := by
  show ‖dev conj (x - ω)‖ < δ
  rw [hc.dev_sub, dev_of_real hω, sub_zero]; exact hx

omit hc in
theorem real_mem_strip {x : E} {δ : ℝ} (hδ : 0 < δ) (hx : conj x = x) : x ∈ strip conj δ := by
  show ‖dev conj x‖ < δ
  rw [dev_of_real hx, norm_zero]; exact hδ

theorem rePart_mem_strip (x : E) {δ : ℝ} (hδ : 0 < δ) : rePart conj x ∈ strip conj δ :=
  IsConj.real_mem_strip hδ (hc.conj_rePart x)

/-- `dev (Re θ + t · dev θ) = Re t · dev θ`. -/
theorem dev_line (x : E) (t : ℂ) :
    dev conj (rePart conj x + t • dev conj x) = (t.re : ℂ) • dev conj x := by
  rw [hc.dev_add, hc.dev_rePart, zero_add]
  simp only [dev, hc.map_smul, hc.map_sub, hc.invol]
  have h1 : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by
    rw [map_inv₀, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  rw [h1]
  have h2 : ((t.re : ℝ) : ℂ) = 2⁻¹ * (t + (starRingEnd ℂ) t) := by
    rw [Complex.add_conj]; push_cast; ring
  rw [h2]
  module

end IsConj

/-- **Identity principle on a strip.** A holomorphic function on `strip conj δ` that vanishes at
the real points vanishes on the whole strip. -/
theorem eq_zero_on_strip {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (hc : IsConj conj) {F : E → G} {δ : ℝ} (hF : DifferentiableOn ℂ F (strip conj δ))
    (h0 : ∀ θ, conj θ = θ → F θ = 0) {θ : E} (hθ : θ ∈ strip conj δ) : F θ = 0 := by
  set d := dev conj θ with hd
  set a := rePart conj θ with ha
  have hδd : ‖d‖ < δ := hθ
  set U : Set ℂ := {t | t.re * ‖d‖ < δ} ∩ {t | -δ < t.re * ‖d‖} with hU
  have hlin : IsLinearMap ℝ fun t : ℂ => t.re * ‖d‖ :=
    ⟨fun x y => by simp [add_mul], fun c x => by simp [mul_assoc]⟩
  have hUconv : Convex ℝ U :=
    (convex_halfSpace_lt hlin δ).inter (convex_halfSpace_gt hlin (-δ))
  have hUopen : IsOpen U :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  have hmaps : ∀ t ∈ U, a + t • d ∈ strip conj δ := by
    intro t ht
    show ‖dev conj (a + t • d)‖ < δ
    rw [hc.dev_line, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t.re| * ‖d‖ = |t.re * ‖d‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg d)]
    rw [h1, abs_lt]
    exact ⟨ht.2, ht.1⟩
  set h : ℂ → G := fun t => F (a + t • d) with hh
  have hhd : DifferentiableOn ℂ h U := by
    intro t ht
    have h1 : DifferentiableAt ℂ F (a + t • d) :=
      hF.differentiableAt ((hc.isOpen_strip δ).mem_nhds (hmaps t ht))
    have h2 : DifferentiableAt ℂ (fun t : ℂ => a + t • d) t := by fun_prop
    exact (h1.comp t h2).differentiableWithinAt
  have hhan : AnalyticOnNhd ℂ h U := hhd.analyticOnNhd hUopen
  have hδ : 0 < δ := (norm_nonneg d).trans_lt hδd
  have h0U : (0 : ℂ) ∈ U := by simp [hU, hδ]
  have h1U : (1 : ℂ) ∈ U := by
    simp only [hU, mem_inter_iff, Set.mem_ofPred_eq, Complex.one_re, one_mul]
    exact ⟨hδd, by linarith [norm_nonneg d]⟩
  have hzero : ∀ t : ℂ, t.re = 0 → h t = 0 := by
    intro t ht
    apply h0
    apply IsConj.real_of_dev
    rw [hc.dev_line, ht]; simp
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), h t = 0 := by
    rw [frequently_iff]
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.mp hV
    refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, hεV ⟨?_, ?_⟩, hzero _ (by simp)⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero,
        Complex.I_ne_zero, or_false]
      positivity
  have := hhan.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconv.isPreconnected h0U hfreq h1U
  have e : a + d = θ := IsConj.rePart_add_dev θ
  simpa [hh, e] using this

end Conj

end QPFoliation
