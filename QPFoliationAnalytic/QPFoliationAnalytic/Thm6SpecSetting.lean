import QPFoliationAnalytic.Thm6FullSetting
import QPFoliationAnalytic.Thm6SpecAlg
import QPFoliationAnalytic.StripDichotomyMain

/-!
# Theorem 7 from the dichotomy spectrum: setting

`Thm6SpecHyp` states the hypotheses of Theorem 7 as in section 3 of the paper, with all the
dynamical information given at the **real** phases only.

* The blocks (spectral intervals `[α_i, β_i]`) are indexed by `i : Fin m` in increasing order,
  `β_i < α_{i+1}`.
* The resolvent intervals (gaps) are indexed by `g : Fin (m+1)`: the gap `i.castSucc` lies below
  the block `i` and the gap `i.succ` above it. So gap `0` is `(0, α_0)`, which is absent when
  `α_0 = 0`, and the gap `Fin.last m` is `(β_{m-1}, ∞)`.
* `Q g` is the dichotomy projection `P_g^{ED}` of the gap `g`, with `Q 0 = 0` and
  `Q (Fin.last m) = I`, and `Nd g` is the inverse of `A` along `ker Q g` (extended by zero).
  For every forward rate `a` above the lower end of the gap and every backward rate `b = 1/α'`
  with `α'` below the upper end of the gap there is an exponential dichotomy with these
  projections (`dich`): the projection does not depend on the rate inside the gap.
* The spectral projections are `P_i = Q i.succ - Q i.castSucc` and `V i` are the frames of (H2).
-/

namespace QPFoliation

open Set Metric Filter Topology Matrix

section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real-linear continuous map of a complex matrix. -/
noncomputable def specR (M : Matrix n n ℂ) : (n → ℂ) →L[ℝ] (n → ℂ) :=
  (matCLM M).restrictScalars ℝ

@[simp] theorem matCLM_apply {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix a b ℂ) (x : b → ℂ) : matCLM M x = M *ᵥ x := rfl

@[simp] theorem specR_apply (M : Matrix n n ℂ) (x : n → ℂ) : specR M x = M *ᵥ x := rfl

theorem specR_mul (M N : Matrix n n ℂ) : specR (M * N) = (specR M).comp (specR N) := by
  ext x : 1
  simp [Matrix.mulVec_mulVec]

theorem specR_one : specR (1 : Matrix n n ℂ) = ContinuousLinearMap.id ℝ (n → ℂ) := by
  ext x : 1
  simp

theorem specR_one_sub (M : Matrix n n ℂ) : specR (1 - M) = 1 - specR M := by
  ext x : 1
  simp [Matrix.sub_mulVec]

theorem specR_sub (M N : Matrix n n ℂ) : specR (M - N) = specR M - specR N := by
  ext x : 1
  simp [Matrix.sub_mulVec]

theorem spec_mat_ext {M N : Matrix n n ℂ} (h : ∀ x : n → ℂ, M *ᵥ x = N *ᵥ x) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

theorem spec_entry_le (M : Matrix n n ℂ) (a b : n) : ‖M a b‖ ≤ ‖specR M‖ := by
  have h1 : M a b = (specR M (Pi.single b 1)) a := by simp
  have h2 : ‖(Pi.single b (1 : ℂ) : n → ℂ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases h : i = b
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  calc ‖M a b‖ = ‖(specR M (Pi.single b 1)) a‖ := by rw [h1]
    _ ≤ ‖specR M (Pi.single b 1)‖ := norm_le_pi_norm _ a
    _ ≤ ‖specR M‖ * ‖(Pi.single b (1 : ℂ) : n → ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖specR M‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖specR M‖ := mul_one _

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {m : ℕ} {d : Fin m → ℕ}

/-- Hypotheses of Theorem 7 in terms of the dichotomy spectrum, at the real phases. -/
structure Thm6SpecHyp (conj : E → E) (ω : E) (F : (n → ℂ) → E → (n → ℂ)) (K : E → (n → ℂ))
    (A : E → Matrix n n ℂ) (Q Nd : Fin (m + 1) → E → Matrix n n ℂ)
    (V : ∀ i : Fin m, E → Matrix n (Fin (d i)) ℂ)
    (α β : Fin m → ℝ) (I : Finset (Fin m)) (amin bm r MF δ₀ : ℝ) : Prop where
  isConj : IsConj conj
  omega : conj ω = ω
  δ₀_pos : 0 < δ₀
  /-- the linearisation `A` is holomorphic and bounded on the strip -/
  A_hol : Prop4Hol (strip conj δ₀) A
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
  /-- the spectral intervals are ordered: `β_i < α_{i+1}` -/
  gap : ∀ i j : Fin m, i.succ = j.castSucc → β i < α j
  /-- `P_0^{ED} = 0` and `P_m^{ED} = I` (real phases) -/
  Q_zero : ∀ θ, conj θ = θ → Q 0 θ = 0
  Q_last : ∀ θ, conj θ = θ → Q (Fin.last m) θ = 1
  /-- exponential dichotomies at the real phases for all rates in the resolvent intervals, with
  projections that do not depend on the rate; the lowest gap is only present if `α_0 > 0` -/
  dich : ∀ g : Fin (m + 1), (∀ i : Fin m, g = i.castSucc → 0 < α i) →
    ∀ a b : ℝ, 0 < a → 0 < b → (∀ i : Fin m, g = i.succ → β i < a) →
      (∀ i : Fin m, g = i.castSucc → 1 < b * α i) →
      ∃ C, IsDichotomyGen (realShift isConj omega)
        (fun θ : realPts conj => specR (A θ)) (fun θ : realPts conj => specR (Q g θ))
        (fun θ : realPts conj => specR (Nd g θ)) C a b
  /-- (H2): holomorphic bounded frames, … -/
  V_hol : ∀ i, Prop4Hol (strip conj δ₀) (V i)
  /-- … real at the real phases, … -/
  V_real : ∀ i θ, conj θ = θ → ∀ a b, star (V i θ a b) = V i θ a b
  /-- … with columns in `rng P_i`, … -/
  PV : ∀ i θ, conj θ = θ → (Q i.succ θ - Q i.castSucc θ) * V i θ = V i θ
  /-- … spanning `rng P_i`, … -/
  V_range : ∀ i θ, conj θ = θ →
    ∃ L : Matrix (Fin (d i)) n ℂ, Q i.succ θ - Q i.castSucc θ = V i θ * L
  /-- … and uniformly linearly independent (in the paper: compactness of the torus). -/
  V_indep : ∀ i, ∃ M : ℝ, ∀ θ, conj θ = θ → ∀ c : Fin (d i) → ℂ, ‖c‖ ≤ M * ‖V i θ *ᵥ c‖
  nonres : ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ beth amin bm → ∀ i0 ∈ I, ∀ i : Fin j → Fin m,
    (∃ s, i s ∉ I) → NonResonant α β i0 i

end

end QPFoliation
