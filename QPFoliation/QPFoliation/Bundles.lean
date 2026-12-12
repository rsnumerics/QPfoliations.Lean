import Mathlib

/-!
# Projections, frames and block-diagonalisation (Section 1.1, Proposition 4)

`P`, `W`, `U`, `A`, `Λ` are real matrices. A superscript `⁺` in the paper (evaluation at `θ + ω`)
is written with a suffix `p`.
-/

namespace QPFoliation

open Matrix

section Factorisation

variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- Section 1.1: if `W` has orthonormal columns and `P = W U₀` then necessarily `U₀ = Wᵀ P`. -/
theorem U_eq_of_factor {P : Matrix n n ℝ} {W : Matrix n r ℝ} {U₀ : Matrix r n ℝ}
    (hW : Wᵀ * W = 1) (hfac : P = W * U₀) : Wᵀ * P = U₀ := by
  rw [hfac, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- Section 1.1: `U W = Wᵀ P W = Wᵀ W = I_r`. -/
theorem U_mul_W {P : Matrix n n ℝ} {W : Matrix n r ℝ} (hW : Wᵀ * W = 1) (hPW : P * W = W) :
    (Wᵀ * P) * W = 1 := by
  rw [Matrix.mul_assoc, hPW, hW]

/-- Section 1.1: `W U = P` (an `n × n` matrix), when the columns of `W` span `rng P`. -/
theorem W_mul_U {P : Matrix n n ℝ} {W : Matrix n r ℝ} {U₀ : Matrix r n ℝ}
    (hW : Wᵀ * W = 1) (hfac : P = W * U₀) : W * (Wᵀ * P) = P := by
  rw [U_eq_of_factor hW hfac, hfac]

variable {rp : Type*} [Fintype rp] [DecidableEq rp]

/-- Equation (ED-left-invariance): `U⁺ A = Λ U` with `Λ = U⁺ A W`. -/
theorem left_invariance {P Pp A : Matrix n n ℝ} {W : Matrix n r ℝ} {U : Matrix r n ℝ}
    {Wp : Matrix n rp ℝ} {Up : Matrix rp n ℝ}
    (hP : P = W * U) (hPp : Pp = Wp * Up) (hUWp : Up * Wp = 1) (hinv : Pp * A = A * P) :
    Up * A = (Up * A * W) * U := by
  calc Up * A = Up * Wp * Up * A := by rw [hUWp, Matrix.one_mul]
    _ = Up * (Pp * A) := by rw [hPp]; simp only [Matrix.mul_assoc]
    _ = Up * (A * (W * U)) := by rw [hinv, hP]
    _ = (Up * A * W) * U := by simp only [Matrix.mul_assoc]

/-- Equation (ED-right-invariance): `W⁺ Λ = A W` with `Λ = U⁺ A W`. -/
theorem right_invariance {P Pp A : Matrix n n ℝ} {W : Matrix n r ℝ} {U : Matrix r n ℝ}
    {Wp : Matrix n rp ℝ} {Up : Matrix rp n ℝ}
    (hP : P = W * U) (hPp : Pp = Wp * Up) (hUW : U * W = 1) (hinv : Pp * A = A * P) :
    Wp * (Up * A * W) = A * W := by
  calc Wp * (Up * A * W) = (Wp * Up * A) * W := by simp only [Matrix.mul_assoc]
    _ = (A * (W * U)) * W := by rw [← hPp, hinv, hP]
    _ = A * W * (U * W) := by simp only [Matrix.mul_assoc]
    _ = A * W := by rw [hUW, Matrix.mul_one]

end Factorisation

section SpectralProjections

variable {R : Type*} [Ring R]

/-- The spectral projections `P_i = P_i^{ED} - P_{i-1}^{ED}` (with `Q i = P_i^{ED}`, `Q 0 = 0`)
are mutually orthogonal idempotents, **provided** the dichotomy projections satisfy
`Q i * Q k = Q (min i k)`, i.e. both the ranges *and the kernels* are nested. -/
theorem spectral_proj_mul {Q : ℕ → R} (hQ : ∀ i k, Q i * Q k = Q (min i k)) (i k : ℕ) :
    (Q (i + 1) - Q i) * (Q (k + 1) - Q k) = if i = k then Q (i + 1) - Q i else 0 := by
  simp only [sub_mul, mul_sub, hQ]
  rcases lt_trichotomy i k with h | h | h
  · have h1 : min (i + 1) (k + 1) = i + 1 := by omega
    have h2 : min (i + 1) k = i + 1 := by omega
    have h3 : min i (k + 1) = i := by omega
    have h4 : min i k = i := by omega
    rw [h1, h2, h3, h4, if_neg h.ne]; abel
  · subst h
    have h2 : min (i + 1) i = i := by omega
    have h3 : min i (i + 1) = i := by omega
    simp [h2, h3]
  · have h1 : min (i + 1) (k + 1) = k + 1 := by omega
    have h2 : min (i + 1) k = k := by omega
    have h3 : min i (k + 1) = k + 1 := by omega
    have h4 : min i k = k := by omega
    rw [h1, h2, h3, h4, if_neg h.ne']; abel

/-- The spectral projections sum to the identity: `∑ P_i = P_m^{ED} = I`. -/
theorem spectral_proj_sum {Q : ℕ → R} (m : ℕ) (h0 : Q 0 = 0) (hm : Q m = 1) :
    ∑ i ∈ Finset.range m, (Q (i + 1) - Q i) = 1 := by
  rw [Finset.sum_range_sub, h0, hm, sub_zero]

/-- If `P` is an invariant projection, so is `I - P`. -/
theorem invariant_compl {P Pp A : R} (h : Pp * A = A * P) : (1 - Pp) * A = A * (1 - P) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, h]

/-- Differences of invariant projections are invariant. -/
theorem invariant_sub {Q₁ Q₁p Q₂ Q₂p A : R} (h₁ : Q₁p * A = A * Q₁) (h₂ : Q₂p * A = A * Q₂) :
    (Q₂p - Q₁p) * A = A * (Q₂ - Q₁) := by
  rw [sub_mul, mul_sub, h₁, h₂]

/-- **Counterexample.** The inclusion of the ranges (ED-inclusions) alone does *not* imply that
`P₂^{ED} - P₁^{ED}` is a projection: here `Q₁`, `Q₂` are idempotent, `rng Q₁ ⊂ rng Q₂`
(`Q₂ Q₁ = Q₁`), but `Q₂ - Q₁` is not idempotent. The nesting of the kernels is needed as well. -/
theorem range_inclusion_not_enough :
    ∃ Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℤ, Q₁ * Q₁ = Q₁ ∧ Q₂ * Q₂ = Q₂ ∧ Q₂ * Q₁ = Q₁ ∧
      (Q₂ - Q₁) * (Q₂ - Q₁) ≠ Q₂ - Q₁ := by
  refine ⟨!![1, 0, 0; 0, 0, 0; 0, 0, 0], !![1, 0, -1; 0, 1, 0; 0, 0, 0], ?_, ?_, ?_, ?_⟩ <;> decide

end SpectralProjections

section BlockDiagonalisation

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
variable {r : ι → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]

/-- Hypotheses of Proposition 4 at one point `θ` of the torus (`p` = evaluation at `θ + ω`). -/
structure Frame (P : ι → Matrix n n ℝ) (W : ∀ i, Matrix n (r i) ℝ) : Prop where
  /-- `P_i P_k = δ_ik P_i` -/
  orth : ∀ i k, P i * P k = if i = k then P i else 0
  /-- `∑ P_i = I` -/
  sum : ∑ i, P i = 1
  /-- orthonormal columns -/
  orthonormal : ∀ i, (W i)ᵀ * W i = 1
  /-- the columns of `W_i` lie in `rng P_i` -/
  range : ∀ i, P i * W i = W i
  /-- the columns of `W_i` span `rng P_i` -/
  span : ∀ i, ∃ U₀ : Matrix (r i) n ℝ, P i = W i * U₀

variable {P Pp : ι → Matrix n n ℝ} {W Wp : ∀ i, Matrix n (r i) ℝ}

/-- `U_i = W_iᵀ P_i`. -/
def Frame.U (_ : Frame P W) (i : ι) : Matrix (r i) n ℝ := (W i)ᵀ * P i

/-- Proposition 4: `U_i W_i = I`. -/
theorem Frame.U_mul_W_self (h : Frame P W) (i : ι) : h.U i * W i = 1 :=
  QPFoliation.U_mul_W (h.orthonormal i) (h.range i)

/-- Proposition 4: `U_i W_k = 0` for `i ≠ k`. -/
theorem Frame.U_mul_W_ne (h : Frame P W) {i k : ι} (hik : i ≠ k) : h.U i * W k = 0 := by
  unfold Frame.U
  rw [← h.range k, Matrix.mul_assoc, ← Matrix.mul_assoc (P i), h.orth, if_neg hik]
  simp

/-- Proposition 4: `W_i U_i = P_i`. -/
theorem Frame.W_mul_U (h : Frame P W) (i : ι) : W i * h.U i = P i := by
  obtain ⟨U₀, hU₀⟩ := h.span i
  exact QPFoliation.W_mul_U (h.orthonormal i) hU₀

/-- Proposition 4: `∑ W_i U_i = I`. -/
theorem Frame.sum_W_mul_U (h : Frame P W) : ∑ i, W i * h.U i = 1 := by
  simp only [h.W_mul_U, h.sum]

/-- Proposition 4: the off-diagonal blocks `U_i(θ+ω) A(θ) W_k(θ)` vanish for `i ≠ k`. -/
theorem Frame.offdiag (h : Frame P W) (hp : Frame Pp Wp) {A : Matrix n n ℝ}
    (hinv : ∀ i, Pp i * A = A * P i) {i k : ι} (hik : i ≠ k) : hp.U i * A * W k = 0 := by
  unfold Frame.U
  rw [← h.range k]
  calc (Wp i)ᵀ * Pp i * A * (P k * W k) = (Wp i)ᵀ * (Pp i * A) * P k * W k := by
        simp only [Matrix.mul_assoc]
    _ = (Wp i)ᵀ * A * (P i * P k) * W k := by rw [hinv]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h.orth, if_neg hik]; simp

/-- Proposition 4: in the coordinates `y_i = U_i x` the system is block diagonal,
`U_i(θ+ω) A(θ) = Λ_i(θ) U_i(θ)`. -/
theorem Frame.left_invariance (h : Frame P W) (hp : Frame Pp Wp) {A : Matrix n n ℝ}
    (hinv : ∀ i, Pp i * A = A * P i) (i : ι) : hp.U i * A = (hp.U i * A * W i) * h.U i :=
  QPFoliation.left_invariance (h.W_mul_U i).symm (hp.W_mul_U i).symm (hp.U_mul_W_self i) (hinv i)

/-- Proposition 4: `W_i(θ+ω) Λ_i(θ) = A(θ) W_i(θ)`. -/
theorem Frame.right_invariance (h : Frame P W) (hp : Frame Pp Wp) {A : Matrix n n ℝ}
    (hinv : ∀ i, Pp i * A = A * P i) (i : ι) : Wp i * (hp.U i * A * W i) = A * W i :=
  QPFoliation.right_invariance (h.W_mul_U i).symm (hp.W_mul_U i).symm (h.U_mul_W_self i) (hinv i)

/-- Proposition 4: `A = ∑ W_i(θ+ω) Λ_i U_i`, i.e. `Ã = diag(Λ_i)` is `A` in the new frame. -/
theorem Frame.block_decomposition (h : Frame P W) (hp : Frame Pp Wp) {A : Matrix n n ℝ}
    (hinv : ∀ i, Pp i * A = A * P i) :
    A = ∑ i, Wp i * (hp.U i * A * W i) * h.U i := by
  have : ∀ i, Wp i * (hp.U i * A * W i) * h.U i = A * P i := by
    intro i
    rw [h.right_invariance hp hinv i, Matrix.mul_assoc, h.W_mul_U]
  simp only [this]
  rw [← Matrix.mul_sum, h.sum, Matrix.mul_one]

end BlockDiagonalisation

end QPFoliation
