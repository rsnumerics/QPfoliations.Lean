import QPFoliationAnalytic.StripDichotomyBounds

/-!
# Lemma C.1: analytic dichotomies on a strip

`StripHyp.strip_dichotomy` is the formal version of Lemma C.1 of the paper, proved by the
elementary route that the revised paper also follows (Lemma 3, a Neumann perturbation, the
identity theorem and the Schwarz lemma):

Let `A` be holomorphic and bounded on the strip of width `δ₀`, and let `(P, N)` be an exponential
dichotomy of `A` over the real points with forward rate `a` on `rng P` and backward rate `b` on
`ker P` (in the notation of Definition 1, `a = α₋` and `b = 1/α₊`). Then for all `a' > a`,
`b' > b` with `a' b' ≤ 1` there are `δ > 0`, `C'` and **holomorphic** `P'`, `N'` on the strip of
width `δ` which agree with `P`, `N` at the real points and form a dichotomy of `A` over the strip
with rates `a'`, `b'`.

Differences from the statement in the paper: the rates on the strip are `a' > a`, `b' > b`
(arbitrarily close, `δ` depends on them), not literally "the same exponents"; uniformity over the
real torus (the constant `C` and the bound `M` on a strip) is a hypothesis, in the paper it
follows from compactness; the phases are an arbitrary complex normed space with a conjugation
(`ℂ^d` is `isConj_pi`), periodicity is not used.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

section Scale

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem IsDichotomyGen.of_eq {τ : Θ ≃ Θ} {A A' P P' N N' : Θ → X →L[ℝ] X} {C a a' b b' : ℝ}
    (h : IsDichotomyGen τ A P N C a b) (hA : A = A') (hP : P = P') (hN : N = N')
    (ha : a = a') (hb : b = b') : IsDichotomyGen τ A' P' N' C a' b' := by
  subst hA hP hN ha hb; exact h

theorem propagator_smul (τ : Θ → Θ) (A : Θ → X →L[ℝ] X) (c : ℝ) (θ : Θ) (k : ℕ) :
    propagator τ (fun θ => c • A θ) θ k = c ^ k • propagator τ A θ k := by
  induction k generalizing θ with
  | zero => simp [propagator]
  | succ k ih =>
    show (propagator τ (fun θ => c • A θ) (τ θ) k).comp (c • A θ)
      = c ^ (k + 1) • (propagator τ A (τ θ) k).comp (A θ)
    rw [ih]
    ext x
    simp [pow_succ, smul_smul, mul_comm]

theorem cocycle_smul (τ : Θ → Θ) (N : Θ → X →L[ℝ] X) (c : ℝ) (θ : Θ) (k : ℕ) :
    cocycle τ (fun θ => c • N θ) θ k = c ^ k • cocycle τ N θ k := by
  induction k with
  | zero => simp [cocycle]
  | succ k ih =>
    show (cocycle τ (fun θ => c • N θ) θ k).comp (c • N (τ^[k] θ))
      = c ^ (k + 1) • (cocycle τ N θ k).comp (N (τ^[k] θ))
    rw [ih]
    ext x
    simp [pow_succ, smul_smul, mul_comm]

/-- Rescaling: a dichotomy of `A` with rates `(a, b)` is a dichotomy of `c⁻¹ A` with rates
`(a / c, c b)`. -/
theorem IsDichotomyGen.scale {τ : Θ ≃ Θ} {A P N : Θ → X →L[ℝ] X} {C a b : ℝ}
    (h : IsDichotomyGen τ A P N C a b) {c : ℝ} (hc : 0 < c) :
    IsDichotomyGen τ (fun θ => c⁻¹ • A θ) P (fun θ => c • N θ) C (a / c) (c * b) where
  idem := h.idem
  inv θ x := by simp [h.inv]
  right_inv θ y := by simp [smul_smul, hc.ne', h.right_inv]
  left_inv θ x := by simp [smul_smul, hc.ne', h.left_inv]
  N_P θ y := by simp [h.N_P]
  stable θ k := by
    rw [propagator_smul, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_pow, div_eq_mul_inv, ← inv_pow]
    calc (c⁻¹) ^ k * ‖(propagator τ A θ k).comp (P θ)‖ ≤ (c⁻¹) ^ k * (C * a ^ k) :=
          mul_le_mul_of_nonneg_left (h.stable θ k) (by positivity)
      _ = C * (a ^ k * c⁻¹ ^ k) := by ring
  unstable θ k := by
    rw [cocycle_smul, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_pow]
    calc c ^ k * ‖(cocycle τ N θ k).comp (1 - P (τ^[k] θ))‖ ≤ c ^ k * (C * b ^ k) :=
          mul_le_mul_of_nonneg_left (h.unstable θ k) (by positivity)
      _ = C * (c ^ k * b ^ k) := by ring

end Scale

section Main

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {conj : E → E} {ω : E} {A : E → X →L[ℂ] X} {δ₀ M : ℝ}

omit [CompleteSpace X] in
theorem restrictScalars_ofReal_smul (c : ℝ) (L : X →L[ℂ] X) :
    ((c : ℂ) • L).restrictScalars ℝ = c • L.restrictScalars ℝ := by
  ext v
  simp

/-- **Lemma C.1 (analytic dichotomies on a strip).** See the module docstring. -/
theorem StripHyp.strip_dichotomy (H : StripHyp conj ω A δ₀ M)
    {P N : realPts conj → X →L[ℝ] X} {C a b : ℝ}
    (hD : IsDichotomyGen (realShift H.isConj H.omega) (fun θ => (A θ).restrictScalars ℝ)
      P N C a b)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) {a' b' : ℝ} (haa : a < a') (hbb : b < b')
    (hab : a' * b' ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ (C' : ℝ) (P' N' : E → X →L[ℂ] X),
      (∀ θ ∈ strip conj δ, DifferentiableAt ℂ P' θ ∧ DifferentiableAt ℂ N' θ) ∧
      (∀ (θ : E) (hθ : conj θ = θ) (v : X), P' θ v = P ⟨θ, hθ⟩ v ∧ N' θ v = N ⟨θ, hθ⟩ v) ∧
      IsDichotomyGen (stripShift H.isConj H.omega δ) (fun θ => (A θ).restrictScalars ℝ)
        (fun θ => (P' θ).restrictScalars ℝ) (fun θ => (N' θ).restrictScalars ℝ) C' a' b' := by
  have hc : 0 < a' := ha0.trans_lt haa
  have hb' : 0 < b' := hb0.trans_lt hbb
  set At : E → X →L[ℂ] X := fun θ => ((a' : ℂ)⁻¹) • A θ with hAt
  have hM := H.M_nonneg
  have Ht : StripHyp conj ω At δ₀ (a'⁻¹ * M) :=
    { isConj := H.isConj
      omega := H.omega
      δ₀_pos := H.δ₀_pos
      holo := fun θ hθ => (H.holo θ hθ).const_smul ((a' : ℂ)⁻¹)
      bound := fun θ hθ => by
        rw [hAt, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left (H.bound θ hθ) (by positivity) }
  have hAtR : ∀ θ : E, (At θ).restrictScalars ℝ = a'⁻¹ • (A θ).restrictScalars ℝ := fun θ => by
    rw [hAt, ← Complex.ofReal_inv]; exact restrictScalars_ofReal_smul _ _
  have hDt : IsDichotomyGen (realShift Ht.isConj Ht.omega)
      (fun θ => (At θ).restrictScalars ℝ) P (fun θ => a' • N θ) C (a / a') (a' * b) :=
    (hD.scale hc).of_eq (funext fun θ => (hAtR θ).symm) rfl rfl rfl rfl
  have h1 : a / a' < 1 := (div_lt_one hc).mpr haa
  have h2 : a' * b < 1 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hbb hc) hab
  obtain ⟨δ, hδ, hδle, C', hdiff, hdich⟩ :=
    Ht.strip_dichotomy_hyperbolic hDt (div_nonneg ha0 hc.le) h1 (mul_nonneg hc.le hb0) h2
      (a' := 1) (b' := a' * b') h1 le_rfl (mul_lt_mul_of_pos_left hbb hc) hab
  refine ⟨δ, hδ, hδle, C', Pext At ω, fun θ => ((a' : ℂ)⁻¹) • Next At ω θ,
    fun θ hθ => ⟨(hdiff θ hθ).1, (hdiff θ hθ).2.const_smul ((a' : ℂ)⁻¹)⟩, fun θ hθ v => ⟨?_, ?_⟩, ?_⟩
  · exact Ht.Pext_real hDt (div_nonneg ha0 hc.le) h1 (mul_nonneg hc.le hb0) h2 hθ v
  · have := Ht.Next_real hDt (div_nonneg ha0 hc.le) h1 (mul_nonneg hc.le hb0) h2 hθ v
    show ((a' : ℂ)⁻¹) • Next At ω θ v = N ⟨θ, hθ⟩ v
    rw [this, smul_apply, ← Complex.ofReal_inv, Complex.coe_smul, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  · refine (hdich.scale (inv_pos.mpr hc)).of_eq (funext fun θ => ?_) rfl (funext fun θ => ?_)
      (by rw [one_div, inv_inv]) (by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
    · rw [hAtR, smul_smul, inv_inv, mul_inv_cancel₀ hc.ne', one_smul]
    · rw [← Complex.ofReal_inv]; exact (restrictScalars_ofReal_smul _ _).symm

end Main

/-! ## The standard strip in `ℂ^d` -/

section Pi

variable {d : ℕ}

/-- Componentwise complex conjugation on `ℂ^d`. -/
def piConj (θ : Fin d → ℂ) : Fin d → ℂ := fun i => (starRingEnd ℂ) (θ i)

theorem isConj_pi : IsConj (piConj (d := d)) where
  map_add x y := by ext i; simp [piConj]
  map_smul c x := by ext i; simp [piConj]
  invol x := by ext i; simp [piConj]
  norm_map x := by simp [piConj, Pi.norm_def]

/-- `strip piConj δ` is the strip `Γ_δ = {θ ∈ ℂ^d : |Im θ_i| < δ}` of the paper. -/
theorem mem_strip_pi {δ : ℝ} (hδ : 0 < δ) (θ : Fin d → ℂ) :
    θ ∈ strip (piConj (d := d)) δ ↔ ∀ i, |(θ i).im| < δ := by
  show ‖dev piConj θ‖ < δ ↔ _
  rw [pi_norm_lt_iff hδ]
  refine forall_congr' fun i => ?_
  have e : dev piConj θ i = ((θ i).im : ℂ) * Complex.I := by
    simp only [dev, piConj, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.sub_conj]
    push_cast; ring
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The real points of `ℂ^d` are the vectors with real entries. -/
theorem mem_realPts_pi (θ : Fin d → ℂ) :
    θ ∈ realPts (piConj (d := d)) ↔ ∀ i, (θ i).im = 0 := by
  show piConj θ = θ ↔ _
  rw [funext_iff]
  exact forall_congr' fun i => Complex.conj_eq_iff_im

end Pi

/-! ## Consistency of the hypotheses -/

section Consistent

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem propagator_const_id {Θ : Type*} (τ : Θ → Θ) (θ : Θ) (k : ℕ) :
    propagator τ (fun _ : Θ => ContinuousLinearMap.id ℝ X) θ k = ContinuousLinearMap.id ℝ X := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih =>
    show (propagator τ (fun _ : Θ => ContinuousLinearMap.id ℝ X) (τ θ) k).comp
      (ContinuousLinearMap.id ℝ X) = _
    rw [ih]; rfl

/-- The hypotheses of `StripHyp.strip_dichotomy` are satisfiable: the contraction `A ≡ ½ I` on the
standard strip of `ℂ^d`, with `P ≡ I`, `N ≡ 0`, so that the theorem is not vacuous. -/
theorem stripHyp_consistent (ω : Fin d → ℂ) (hω : piConj ω = ω) :
    ∃ H : StripHyp (X := X) (piConj (d := d)) ω
        (fun _ => ((2⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ X) 1 1,
      IsDichotomyGen (realShift H.isConj H.omega)
        (fun θ => (((2⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ X).restrictScalars ℝ)
        (fun _ => ContinuousLinearMap.id ℝ X) (fun _ => (2 : ℝ) • (0 : X →L[ℝ] X)) 1 (1 / 2)
        (2 * 0) := by
  have H : StripHyp (X := X) (piConj (d := d)) ω
      (fun _ => ((2⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ X) 1 1 :=
    { isConj := isConj_pi
      omega := hω
      δ₀_pos := zero_lt_one
      holo := differentiableOn_const _
      bound := fun θ _ => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X)
        nlinarith }
  refine ⟨H, ?_⟩
  have h0 : IsDichotomyGen (realShift H.isConj H.omega)
      (fun _ => ContinuousLinearMap.id ℝ X) (fun _ => ContinuousLinearMap.id ℝ X)
      (fun _ => (0 : X →L[ℝ] X)) 1 1 0 :=
    { idem := fun _ _ => rfl
      inv := fun _ _ => rfl
      right_inv := fun _ y => by simp
      left_inv := fun _ x => by simp
      N_P := fun _ _ => rfl
      stable := fun _ _ => by
        rw [propagator_const_id]
        simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)
      unstable := fun _ k => by
        have : (1 : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X = 0 := sub_self _
        rw [this, ContinuousLinearMap.comp_zero, norm_zero]
        positivity }
  refine (h0.scale (c := 2) zero_lt_two).of_eq (funext fun θ => ?_) rfl rfl (by norm_num) rfl
  rw [restrictScalars_ofReal_smul]; rfl

end Consistent

end QPFoliation
