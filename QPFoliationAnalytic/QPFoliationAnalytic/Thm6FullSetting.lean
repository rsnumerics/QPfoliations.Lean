import QPFoliationAnalytic.Prop4Main
import QPFoliationAnalytic.Thm6OrigSetting

/-!
# Theorem 7 from the spectral projections: setting

`Thm6ProjHyp` states the hypotheses of Theorem 7 at the level of the spectral projections
`P_i` of section 3 of the paper: the hypotheses of Proposition 4 (`Prop4Hyp`: holomorphic
projections, invariance, frames as in (H2)), the invariant torus, and the growth bounds of the
linearised system on the spectral bundles `rng P_i` at the real phases. The frames `W_i` and the
blocks `Λ_i` are *constructed* by Proposition 4; they are not part of the hypotheses.
-/

namespace QPFoliation

open Set Metric Filter Topology Matrix

/-- The continuous linear map of a matrix. -/
noncomputable def matCLM {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix a b ℂ) : (b → ℂ) →L[ℂ] (a → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `A(θ+(k-1)ω) ⋯ A(θ+ω) A(θ)`. -/
def matProp (ω : E) (A : E → Matrix n n ℂ) (θ : E) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => A (θ + (k : ℂ) • ω) * matProp ω A θ k

/-- `N(θ-kω) ⋯ N(θ-2ω) N(θ-ω)`: `k` backward steps ending at `θ - kω`. -/
def matBack (ω : E) (N : E → Matrix n n ℂ) (θ : E) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => N (θ - ((k : ℂ) + 1) • ω) * matBack ω N θ k

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

/-- Hypotheses of Theorem 7 in terms of the spectral projections. -/
structure Thm6ProjHyp (conj : E → E) (ω : E) (F : (n → ℂ) → E → (n → ℂ)) (K : E → (n → ℂ))
    (A : E → Matrix n n ℂ) (P : ι → E → Matrix n n ℂ) (V : ∀ i, E → Matrix n (Fin (d i)) ℂ)
    (α β : ι → ℝ) (I : Finset ι) (amin bm r MF δ₀ : ℝ) : Prop where
  /-- the hypotheses of Proposition 4, including (H2) -/
  prop4 : Prop4Hyp conj ω δ₀ A P V
  r_pos : 0 < r
  /-- the torus `K` is holomorphic on the strip -/
  K_holo : DifferentiableOn ℂ K (strip conj δ₀)
  K_bound : ∀ θ ∈ strip conj δ₀, ‖K θ‖ ≤ MF
  /-- `F` is holomorphic and bounded on a complex neighbourhood of the torus -/
  F_holo : ∀ θ ∈ strip conj δ₀, ∀ x, ‖x - K θ‖ < r →
    DifferentiableAt ℂ (fun p : (n → ℂ) × E => F p.1 p.2) (x, θ)
  F_bound : ∀ θ ∈ strip conj δ₀, ∀ x, ‖x - K θ‖ < r → ‖F x θ‖ ≤ MF
  /-- the torus is invariant (real phases), eq. (TOR-geometry) -/
  K_inv : ∀ θ, conj θ = θ → F (K θ) θ = K (θ + ω)
  /-- `A(θ) = D₁F(K(θ),θ)` (real phases), eq. (ED-linsys) -/
  F_deriv : ∀ θ, conj θ = θ → HasFDerivAt (fun x => F x θ) (matCLM (A θ)) (K θ)
  α_nonneg : ∀ i, 0 ≤ α i
  α_le_β : ∀ i, α i ≤ β i
  β_le : ∀ i, β i ≤ bm
  bm_lt_one : bm < 1
  amin_pos : 0 < amin
  amin_le : ∀ i ∈ I, amin ≤ α i
  amin_attained : ∃ i ∈ I, α i = amin
  I_proper : ∃ i, i ∉ I
  /-- forward growth on `rng P_i` is at most `β_i` (real phases, uniform constants) -/
  straight : ∀ i, ∀ β', β i < β' → ∃ C, ∀ θ, conj θ = θ → ∀ k a b,
    ‖(matProp ω A θ k * P i θ) a b‖ ≤ C * β' ^ k
  /-- if `α_i > 0`, `A` is invertible along `rng P_i` with inverse `N`, and backward growth on
  `rng P_i` is at most `α_i⁻¹` (real phases, uniform constants) -/
  inverse : ∀ i, 0 < α i → ∃ N : E → Matrix n n ℂ,
    (∀ θ, conj θ = θ → N θ * A θ * P i θ = P i θ ∧
      A θ * N θ * P i (θ + ω) = P i (θ + ω) ∧
      P i θ * N θ * P i (θ + ω) = N θ * P i (θ + ω)) ∧
    ∀ α', 0 < α' → α' < α i → ∃ C, ∀ θ, conj θ = θ → ∀ k a b,
      ‖(matBack ω N θ k * P i θ) a b‖ ≤ C * (α' ^ k)⁻¹
  nonres : ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ beth amin bm → ∀ i0 ∈ I, ∀ i : Fin j → ι,
    (∃ s, i s ∉ I) → NonResonant α β i0 i

/-- Componentwise complex conjugation on `a → ℂ`, a real-linear isometry. -/
noncomputable def conjVec (a : Type*) [Fintype a] : (a → ℂ) ≃ₗᵢ[ℝ] (a → ℂ) :=
  { LinearEquiv.piCongrRight (fun _ : a => Complex.conjLIE.toLinearEquiv) with
    norm_map' := fun x => by
      have h : ∀ i, ‖(LinearEquiv.piCongrRight
          (fun _ : a => Complex.conjLIE.toLinearEquiv) x) i‖ = ‖x i‖ := fun i => by
        simp
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
          (h i).trans_le (norm_le_pi_norm x i)
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
          (h i).symm.trans_le (norm_le_pi_norm _ i) }

theorem conjVec_apply {a : Type*} [Fintype a] (x : a → ℂ) (i : a) :
    conjVec a x i = starRingEnd ℂ (x i) := rfl

/-- **Realness of the data** (the paper's real analytic `F`, `K`, `A`, `P_i`): `F` commutes with
complex conjugation of the state and of the phase on the `r`-neighbourhood of the torus, and `K`,
`A`, `P_i` are real at the real phases. -/
def ProjReal (conj : E → E) (δ₀ r : ℝ) (F : (n → ℂ) → E → (n → ℂ)) (K : E → (n → ℂ))
    (A : E → Matrix n n ℂ) (P : ι → E → Matrix n n ℂ) : Prop :=
  (∀ θ ∈ strip conj δ₀, ∀ x, ‖x - K θ‖ < r → F (conjVec n x) (conj θ) = conjVec n (F x θ)) ∧
  (∀ θ, conj θ = θ → ∀ a, starRingEnd ℂ (K θ a) = K θ a) ∧
  (∀ θ, conj θ = θ → ∀ a b, starRingEnd ℂ (A θ a b) = A θ a b) ∧
  (∀ i θ, conj θ = θ → ∀ a b, starRingEnd ℂ (P i θ a b) = P i θ a b)

/-- **Periodicity of the data** with a real period `p` (the paper's functions on the torus
`𝕋^d`, `p ∈ 2π ℤ^d`): `F` is periodic on the strip, and `K`, `A`, `P_i`, `V_i` are periodic at
the real phases (hence on the strip, by the identity principle). -/
def ProjPeriodic (conj : E → E) (δ₀ : ℝ) (F : (n → ℂ) → E → (n → ℂ)) (K : E → (n → ℂ))
    (A : E → Matrix n n ℂ) (P : ι → E → Matrix n n ℂ) (V : ∀ i, E → Matrix n (Fin (d i)) ℂ)
    (p : E) : Prop :=
  (∀ θ ∈ strip conj δ₀, ∀ x, F x (θ + p) = F x θ) ∧
  (∀ θ, conj θ = θ → K (θ + p) = K θ) ∧ (∀ θ, conj θ = θ → A (θ + p) = A θ) ∧
  (∀ i θ, conj θ = θ → P i (θ + p) = P i θ) ∧ (∀ i θ, conj θ = θ → V i (θ + p) = V i θ)

/-- **Theorem 7 with the frames constructed by Proposition 4 (target statement).**
There are a strip width `δ`, frames `W_i` satisfying the conclusions of Proposition 4 on the
strip, and a foliation `U`, `R` as in Theorem 7 with respect to the frame `y ↦ Σ_i W_i(θ) y_i`
and the blocks `Λ_i = U_i(θ+ω) A(θ) W_i(θ)`; `R` is in the simplest form for the rates `α`, `β`.
If the data are real (`ProjReal`) or periodic (`ProjPeriodic`), complex conjugation, resp. the
shift by the period, is a symmetry `Thm6OrigSym` of the data in the frame `Wq`, so that `U` and
`R` are real, resp. periodic, by the symmetry clause of `Thm6OrigStatement`. -/
def Thm6FullStatement (conj : E → E) (ω : E) (F : (n → ℂ) → E → (n → ℂ)) (K : E → (n → ℂ))
    (A : E → Matrix n n ℂ) (P : ι → E → Matrix n n ℂ) (V : ∀ i, E → Matrix n (Fin (d i)) ℂ)
    (α β : ι → ℝ) (I : Finset ι) (σ : ℕ) (δ₀ r : ℝ) : Prop :=
  ∃ (δ : ℝ) (W : ∀ i, E → Matrix n (Fin (d i)) ℂ)
    (Wq : E → (∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ)),
    0 < δ ∧ δ ≤ δ₀ ∧ Prop4Concl conj ω δ A P V W ∧
    (∀ θ ∈ strip conj δ, ∀ y, Wq θ y = ∑ i, W i θ *ᵥ y i) ∧
    Thm6OrigStatement (Xb := fun i => Fin (d i) → ℂ) conj ω F K Wq
      (fun i θ => matCLM (prop4Lam ω A P W i θ)) α β I σ δ r ∧
    (ProjReal conj δ₀ r F K A P →
      Thm6OrigSym (Xb := fun i => Fin (d i) → ℂ) conj ω δ F K Wq
        (fun i θ => matCLM (prop4Lam ω A P W i θ)) r conj (starRingEnd ℂ) (conjVec n)
        (fun i => conjVec (Fin (d i)))) ∧
    (∀ p, conj p = p → ProjPeriodic conj δ₀ F K A P V p →
      Thm6OrigSym (Xb := fun i => Fin (d i) → ℂ) conj ω δ F K Wq
        (fun i θ => matCLM (prop4Lam ω A P W i θ)) r (· + p) (RingHom.id ℂ)
        (LinearIsometryEquiv.refl ℝ _) (fun i => LinearIsometryEquiv.refl ℝ _))

end

end QPFoliation
