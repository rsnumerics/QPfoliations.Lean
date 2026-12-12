import QPFoliationAnalytic.StripDichotomyStrip

/-!
# Schwarz reflection on a strip

A holomorphic function on `strip conj δ` that is real at the real phases satisfies
`f (conj θ) = conj (f θ)` on the whole strip (`strip_reflect`). This is how realness of the data
at the real phases (in the paper: real analytic functions on the torus) becomes a symmetry of
their holomorphic extensions. The proof shows that `θ ↦ conj (f (conj θ))` is holomorphic
(`hasFDerivAt_conj_conj`) and applies the identity principle `eq_zero_on_strip`.
-/

namespace QPFoliation

open Set Filter Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {conj : E → E}

namespace IsConj

variable (hc : IsConj conj)
include hc

theorem continuous : Continuous conj := by
  refine (AddMonoidHomClass.isometry_of_norm
    (⟨⟨conj, hc.map_zero⟩, hc.map_add⟩ : E →+ E) hc.norm_map).continuous

theorem dev_conj (θ : E) : dev conj (conj θ) = -dev conj θ := by
  unfold dev
  rw [hc.invol, ← smul_neg, neg_sub]

theorem conj_mem_strip {θ : E} {δ : ℝ} (hθ : θ ∈ strip conj δ) : conj θ ∈ strip conj δ := by
  show ‖dev conj (conj θ)‖ < δ
  rw [hc.dev_conj, norm_neg]
  exact hθ

end IsConj

/-- The derivative of `θ ↦ conj (f (conj θ))` for `f : E → ℂ` with derivative `L` at `conj θ`:
`h ↦ conj (L (conj h))`, a complex-linear map. -/
noncomputable def conjCLM (hc : IsConj conj) (L : E →L[ℂ] ℂ) : E →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h => starRingEnd ℂ (L (conj h))
      map_add' := fun x y => by rw [hc.map_add, map_add, map_add]
      map_smul' := fun c x => by
        rw [hc.map_smul, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul,
          Complex.conj_conj] }
    ‖L‖ fun h => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.norm_conj]
      exact (L.le_opNorm _).trans_eq (by rw [hc.norm_map])

theorem conjCLM_apply (hc : IsConj conj) (L : E →L[ℂ] ℂ) (h : E) :
    conjCLM hc L h = starRingEnd ℂ (L (conj h)) := rfl

/-- `θ ↦ conj (f (conj θ))` is holomorphic where `f` is holomorphic at `conj θ`. -/
theorem hasFDerivAt_conj_conj (hc : IsConj conj) {f : E → ℂ} {L : E →L[ℂ] ℂ} {θ : E}
    (hf : HasFDerivAt f L (conj θ)) :
    HasFDerivAt (fun θ => starRingEnd ℂ (f (conj θ))) (conjCLM hc L) θ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  have ht : Tendsto conj (𝓝 0) (𝓝 0) := by
    have := hc.continuous.tendsto 0
    rwa [hc.map_zero] at this
  have h2 := hf.comp_tendsto ht
  rw [← isLittleO_norm_left, ← isLittleO_norm_right] at h2 ⊢
  refine h2.congr (fun h => ?_) (fun h => ?_)
  · simp only [Function.comp_apply, conjCLM_apply, hc.map_add]
    rw [← map_sub, ← map_sub, Complex.norm_conj]
  · simp only [Function.comp_apply, hc.norm_map]

/-- **Schwarz reflection.** A function holomorphic on a strip and real at the real phases
satisfies `f (conj θ) = conj (f θ)` on the strip. -/
theorem strip_reflect (hc : IsConj conj) {δ : ℝ} {f : E → ℂ}
    (hf : DifferentiableOn ℂ f (strip conj δ))
    (hr : ∀ θ, conj θ = θ → θ ∈ strip conj δ → starRingEnd ℂ (f θ) = f θ) {θ : E}
    (hθ : θ ∈ strip conj δ) : f (conj θ) = starRingEnd ℂ (f θ) := by
  have hg : DifferentiableOn ℂ (fun θ => starRingEnd ℂ (f (conj θ))) (strip conj δ) :=
    fun θ hθ => by
      have hθ' := hc.conj_mem_strip hθ
      have hd := (hf _ hθ').differentiableAt ((hc.isOpen_strip δ).mem_nhds hθ')
      exact (hasFDerivAt_conj_conj hc hd.hasFDerivAt).differentiableAt.differentiableWithinAt
  have key := eq_zero_on_strip hc (F := fun θ => starRingEnd ℂ (f (conj θ)) - f θ) (hg.sub hf)
    (fun θ' h' => by
      by_cases hm : θ' ∈ strip conj δ
      · simp only [h', hr θ' h' hm, sub_self]
      · -- `θ'` real but not in the strip: only possible for `δ ≤ 0`, then the strip is empty
        exact absurd hθ (by
          intro hθ
          exact hm (by
            show ‖dev conj θ'‖ < δ
            rw [IsConj.dev_of_real h', norm_zero]
            exact (norm_nonneg (dev conj θ)).trans_lt hθ))) (hc.conj_mem_strip hθ)
  simp only [hc.invol, sub_eq_zero] at key
  rw [← key]

end QPFoliation
