import Mathlib

/-!
# Small statements from Sections 3 and 4 (numerical implementation)
-/

namespace QPFoliation

open Real

/-- Section 3.2: if `|λ_{i₀}| ≠ |λ_{i₁}⋯λ_{i_j}|` the divisors
`λ_{i₀} - λ_{i₁}⋯λ_{i_j} e^{iqω}` are bounded away from zero uniformly in `q`. -/
theorem divisor_lower_bound (a b : ℂ) (t : ℝ) :
    |‖a‖ - ‖b‖| ≤ ‖a - b * Complex.exp (t * Complex.I)‖ := by
  have h := abs_norm_sub_norm_le a (b * Complex.exp (t * Complex.I))
  rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h

/-- Section 3.1, "Why this recipe": if `W⁺ Λ = A W` and `c(θ+ω) = μ c(θ)` (for `c = e^{imθ}`,
`μ = e^{imω}`), then `c W` satisfies the same equation with `Λ` replaced by `μ⁻¹ Λ`, i.e. by
`e^{-imω} Λ`. -/
theorem phase_shift_bundle {n r : Type*} [Fintype n] [Fintype r]
    {A : Matrix n n ℂ} {W Wp : Matrix n r ℂ} {Lam : Matrix r r ℂ} {c μ : ℂ} (hμ : μ ≠ 0)
    (h : Wp * Lam = A * W) : ((μ * c) • Wp) * (μ⁻¹ • Lam) = A * (c • W) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, h, smul_smul]
  congr 1
  field_simp

/-- Section 3.4: the classical damping ratio `ζ_c = δ/√(δ²+ϖ²)` equals `ζ/√(1+ζ²)` with
`ζ = δ/ϖ`. -/
theorem classical_damping_ratio (δ ϖ : ℝ) (hϖ : 0 < ϖ) :
    δ / √(δ ^ 2 + ϖ ^ 2) = (δ / ϖ) / √(1 + (δ / ϖ) ^ 2) := by
  have h : √(δ ^ 2 + ϖ ^ 2) = ϖ * √(1 + (δ / ϖ) ^ 2) := by
    rw [← Real.sqrt_sq hϖ.le, ← Real.sqrt_mul (sq_nonneg ϖ), Real.sqrt_sq hϖ.le]
    congr 1
    field_simp
    ring
  have hpos : 0 < √(1 + (δ / ϖ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [h]
  field_simp

/-- "the two differ by 0.02 % at ζ = 0.02": the relative difference `1 - ζ_c/ζ = 1 - 1/√(1+ζ²)`
lies between 0.019 % and 0.021 %. -/
theorem damping_difference_small :
    (0.00019 : ℝ) < 1 - 1 / √(1 + 0.02 ^ 2) ∧ 1 - 1 / √(1 + 0.02 ^ 2) < (0.00021 : ℝ) := by
  have h1 : (1.000195 : ℝ) < √(1 + 0.02 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(1 + 0.02 ^ 2) < (1.000205 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : 1 / √(1 + 0.02 ^ 2) < 1 / (1.000195 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) h1
  have h4 : 1 / (1.000205 : ℝ) < 1 / √(1 + 0.02 ^ 2) :=
    one_div_lt_one_div_of_lt (by linarith) h2
  constructor
  · have : (1 : ℝ) / 1.000195 < 1 - 0.00019 := by norm_num
    linarith
  · have : (1 : ℝ) - 0.00021 < 1 / 1.000205 := by norm_num
    linarith

/-- "and by 2 % at ζ = 0.2": the relative difference lies between 1.9 % and 2 %. -/
theorem damping_difference_large :
    (0.019 : ℝ) < 1 - 1 / √(1 + 0.2 ^ 2) ∧ 1 - 1 / √(1 + 0.2 ^ 2) < (0.02 : ℝ) := by
  have h1 : (1.0197 : ℝ) < √(1 + 0.2 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(1 + 0.2 ^ 2) < (1.02 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : 1 / √(1 + 0.2 ^ 2) < 1 / (1.0197 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) h1
  have h4 : 1 / (1.02 : ℝ) < 1 / √(1 + 0.2 ^ 2) :=
    one_div_lt_one_div_of_lt (by linarith) h2
  constructor
  · have : (1 : ℝ) / 1.0197 < 1 - 0.019 := by norm_num
    linarith
  · have : (1 : ℝ) - 0.02 < 1 / 1.02 := by norm_num
    linarith

end QPFoliation
