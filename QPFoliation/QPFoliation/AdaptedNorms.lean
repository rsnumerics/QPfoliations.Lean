import Mathlib

/-!
# Adapted norms (Lemma C.2)

`|x|_θ = max_{0 ≤ k ≤ K} β̃^{-k} |Φ(θ,k) x|`, with `K + 1 = k₀`.
The second norm of the lemma, on `Z`, is the same construction for the cocycle
`R¹(θ-ω)⁻¹` over the inverse rotation with `β̃ = α̃⁻¹` (see `adaptedNorm_inverse_contraction`).
-/

namespace QPFoliation

variable {𝕜 Θ X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `Φ(θ,k)`, defined by `Φ(θ,0) = I`, `Φ(θ,k+1) = Φ(θ+ω,k) A(θ)`. -/
def propagator (τ : Θ → Θ) (A : Θ → X →L[𝕜] X) : Θ → ℕ → X →L[𝕜] X
  | _, 0 => ContinuousLinearMap.id 𝕜 X
  | θ, k + 1 => (propagator τ A (τ θ) k).comp (A θ)

/-- The adapted norm of Lemma C.2, with `k₀ = K + 1`. -/
noncomputable def adaptedNorm (τ : Θ → Θ) (A : Θ → X →L[𝕜] X) (bt : ℝ) (K : ℕ) (θ : Θ) (x : X) :
    ℝ :=
  (Finset.range (K + 1)).sup' ⟨0, by simp⟩ fun k => (bt ^ k)⁻¹ * ‖propagator τ A θ k x‖

variable {τ : Θ → Θ} {A : Θ → X →L[𝕜] X} {bt b' C : ℝ} {K : ℕ}

/-- `|x| ≤ |x|_θ` (the term `k = 0`). -/
theorem norm_le_adaptedNorm (θ : Θ) (x : X) : ‖x‖ ≤ adaptedNorm τ A bt K θ x := by
  have := Finset.le_sup' (fun k => (bt ^ k)⁻¹ * ‖propagator τ A θ k x‖)
    (show 0 ∈ Finset.range (K + 1) by simp)
  simpa [adaptedNorm, propagator] using this

theorem term_le (hb' : 0 ≤ b') (hbt : 0 < bt) (hΦ : ∀ θ k, ‖propagator τ A θ k‖ ≤ C * b' ^ k)
    (θ : Θ) (x : X) (k : ℕ) :
    (bt ^ k)⁻¹ * ‖propagator τ A θ k x‖ ≤ C * (b' / bt) ^ k * ‖x‖ := by
  have h1 : ‖propagator τ A θ k x‖ ≤ C * b' ^ k * ‖x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hΦ θ k) (norm_nonneg _))
  calc (bt ^ k)⁻¹ * ‖propagator τ A θ k x‖ ≤ (bt ^ k)⁻¹ * (C * b' ^ k * ‖x‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_pos hbt k).le)
    _ = C * (b' / bt) ^ k * ‖x‖ := by rw [div_pow]; field_simp

/-- `|x|_θ ≤ C |x|`. -/
theorem adaptedNorm_le (hb' : 0 ≤ b') (hbt : 0 < bt) (hlt : b' ≤ bt)
    (hΦ : ∀ θ k, ‖propagator τ A θ k‖ ≤ C * b' ^ k) (θ : Θ) (x : X) :
    adaptedNorm τ A bt K θ x ≤ C * ‖x‖ := by
  have hC : 0 ≤ C := by
    have := hΦ θ 0; simp only [pow_zero, mul_one] at this; exact (norm_nonneg _).trans this
  refine Finset.sup'_le _ _ fun k _ => (term_le hb' hbt hΦ θ x k).trans ?_
  have : (b' / bt) ^ k ≤ 1 := pow_le_one₀ (div_nonneg hb' hbt.le) ((div_le_one hbt).mpr hlt)
  have h2 : C * (b' / bt) ^ k ≤ C := by nlinarith
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- **Lemma C.2, first inequality:** `|A(θ)x|_{θ+ω} ≤ β̃ |x|_θ`, provided
`C (β'/β̃)^{k₀} ≤ 1`. -/
theorem adaptedNorm_contraction (hb' : 0 ≤ b') (hbt : 0 < bt)
    (hΦ : ∀ θ k, ‖propagator τ A θ k‖ ≤ C * b' ^ k) (hK : C * (b' / bt) ^ (K + 1) ≤ 1)
    (θ : Θ) (x : X) :
    adaptedNorm τ A bt K (τ θ) (A θ x) ≤ bt * adaptedNorm τ A bt K θ x := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hrec : propagator τ A (τ θ) k (A θ x) = propagator τ A θ (k + 1) x := rfl
  rw [hrec]
  have hstep : (bt ^ k)⁻¹ * ‖propagator τ A θ (k + 1) x‖
      = bt * ((bt ^ (k + 1))⁻¹ * ‖propagator τ A θ (k + 1) x‖) := by
    rw [pow_succ]; field_simp
  rw [hstep]
  refine mul_le_mul_of_nonneg_left ?_ hbt.le
  by_cases hkK : k + 1 ∈ Finset.range (K + 1)
  · exact Finset.le_sup' (fun k => (bt ^ k)⁻¹ * ‖propagator τ A θ k x‖) hkK
  · have hk' : k = K := by
      simp only [Finset.mem_range] at hk hkK; omega
    subst hk'
    calc (bt ^ (k + 1))⁻¹ * ‖propagator τ A θ (k + 1) x‖
        ≤ C * (b' / bt) ^ (k + 1) * ‖x‖ := term_le hb' hbt hΦ θ x (k + 1)
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
      _ = ‖x‖ := one_mul _
      _ ≤ adaptedNorm τ A bt k θ x := norm_le_adaptedNorm θ x

/-- The choice of `k₀` in the proof of Lemma C.2 (note `k₀ ≥ 1`). -/
theorem exists_k0 (hb' : 0 ≤ b') (hlt : b' < bt) (C : ℝ) :
    ∃ K : ℕ, C * (b' / bt) ^ (K + 1) ≤ 1 := by
  have hbt : 0 < bt := lt_of_le_of_lt hb' hlt
  have hr : b' / bt < 1 := (div_lt_one hbt).mpr hlt
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb' hbt.le) hr).const_mul C
  rw [mul_zero] at hlim
  obtain ⟨K, hK⟩ := (hlim.eventually (Iio_mem_nhds zero_lt_one)).exists
  refine ⟨K, ?_⟩
  have h1 : (b' / bt) ^ (K + 1) ≤ (b' / bt) ^ K :=
    pow_le_pow_of_le_one (div_nonneg hb' hbt.le) hr.le (Nat.le_succ K)
  rcases le_total 0 C with hC | hC
  · exact (mul_le_mul_of_nonneg_left h1 hC).trans (le_of_lt hK)
  · have : C * (b' / bt) ^ (K + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC (pow_nonneg (div_nonneg hb' hbt.le) _)
    linarith

/-- The adapted norm satisfies the triangle inequality. -/
theorem adaptedNorm_add_le (hbt : 0 < bt) (θ : Θ) (x y : X) :
    adaptedNorm τ A bt K θ (x + y) ≤ adaptedNorm τ A bt K θ x + adaptedNorm τ A bt K θ y := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hx := Finset.le_sup' (fun k => (bt ^ k)⁻¹ * ‖propagator τ A θ k x‖) hk
  have hy := Finset.le_sup' (fun k => (bt ^ k)⁻¹ * ‖propagator τ A θ k y‖) hk
  have hpos : 0 ≤ (bt ^ k)⁻¹ := inv_nonneg.mpr (pow_pos hbt k).le
  calc (bt ^ k)⁻¹ * ‖propagator τ A θ k (x + y)‖
      ≤ (bt ^ k)⁻¹ * (‖propagator τ A θ k x‖ + ‖propagator τ A θ k y‖) := by
        rw [map_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hpos
    _ = (bt ^ k)⁻¹ * ‖propagator τ A θ k x‖ + (bt ^ k)⁻¹ * ‖propagator τ A θ k y‖ := mul_add _ _ _
    _ ≤ _ := add_le_add hx hy

/-- The adapted norm is absolutely homogeneous (one inequality; the other follows by applying
it to `c⁻¹`). -/
theorem adaptedNorm_smul_le (hbt : 0 < bt) (θ : Θ) (c : 𝕜) (x : X) :
    adaptedNorm τ A bt K θ (c • x) ≤ ‖c‖ * adaptedNorm τ A bt K θ x := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hx := Finset.le_sup' (fun k => (bt ^ k)⁻¹ * ‖propagator τ A θ k x‖) hk
  rw [map_smul, norm_smul]
  calc (bt ^ k)⁻¹ * (‖c‖ * ‖propagator τ A θ k x‖)
      = ‖c‖ * ((bt ^ k)⁻¹ * ‖propagator τ A θ k x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- **Lemma C.2, second inequality:** `|R¹(θ)⁻¹ w|_θ ≤ α̃⁻¹ |w|_{θ+ω}`. Here `Rinv θ = R¹(θ)⁻¹`,
the norm on `Z` is the adapted norm of the cocycle `θ ↦ R¹(θ-ω)⁻¹` over the inverse rotation,
whose propagator is `Ψ(θ,k) = R¹(θ-kω)⁻¹ ⋯ R¹(θ-ω)⁻¹`, and `bt = α̃⁻¹`, `b' = α'⁻¹`. -/
theorem adaptedNorm_inverse_contraction (τ : Θ ≃ Θ) (Rinv : Θ → X →L[𝕜] X) (hb' : 0 ≤ b')
    (hbt : 0 < bt)
    (hΨ : ∀ θ k, ‖propagator τ.symm (fun θ => Rinv (τ.symm θ)) θ k‖ ≤ C * b' ^ k)
    (hK : C * (b' / bt) ^ (K + 1) ≤ 1) (θ : Θ) (w : X) :
    adaptedNorm τ.symm (fun θ => Rinv (τ.symm θ)) bt K θ (Rinv θ w)
      ≤ bt * adaptedNorm τ.symm (fun θ => Rinv (τ.symm θ)) bt K (τ θ) w := by
  have := adaptedNorm_contraction (τ := τ.symm) (A := fun θ => Rinv (τ.symm θ)) hb' hbt hΨ hK
    (τ θ) w
  simpa using this

end QPFoliation
