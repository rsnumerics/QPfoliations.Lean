import QPFoliationAnalytic.StripDichotomyStrip

/-!
# Lemma C.1, part 4: holomorphic extension of the dichotomy projections

For an analytic cocycle `A` that is bounded on `strip conj δ₀` and has a hyperbolic dichotomy
(`P`, `N`) over the real points, the Green function formulas

`Pext θ v = (S_θ⁻¹ (v δ_{-1}))_0`, `Next θ v = -(S_{θ+ω}⁻¹ (v δ_{-1}))_{-1}`,

where `S_θ x = (x_{k+1} - A(θ+kω) x_k)_k` on `ℓ^∞(ℤ, X)`, define holomorphic maps on a thinner
strip which agree with `P`, `N` at the real points.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

section Ext

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The real points of the phase space. -/
def realPts (conj : E → E) : Set E := {θ | conj θ = θ}

/-- The rotation `θ ↦ θ + ω` on a set that is invariant under it. -/
def shiftOn (ω : E) (s : Set E) (h₁ : ∀ θ ∈ s, θ + ω ∈ s) (h₂ : ∀ θ ∈ s, θ - ω ∈ s) : s ≃ s where
  toFun θ := ⟨θ + ω, h₁ θ θ.2⟩
  invFun θ := ⟨θ - ω, h₂ θ θ.2⟩
  left_inv θ := Subtype.ext (by simp)
  right_inv θ := Subtype.ext (by simp)

/-- The rotation on the real points. -/
def realShift {conj : E → E} (hc : IsConj conj) {ω : E} (hω : conj ω = ω) :
    realPts conj ≃ realPts conj :=
  shiftOn ω (realPts conj)
    (fun θ hθ => by show conj (θ + ω) = θ + ω; rw [hc.map_add, hθ, hω])
    (fun θ hθ => by show conj (θ - ω) = θ - ω; rw [hc.map_sub, hθ, hω])

/-- The rotation on a strip. -/
def stripShift {conj : E → E} (hc : IsConj conj) {ω : E} (hω : conj ω = ω) (δ : ℝ) :
    strip conj δ ≃ strip conj δ :=
  shiftOn ω (strip conj δ) (fun _ hθ => hc.add_mem_strip hθ hω)
    (fun _ hθ => hc.sub_mem_strip hθ hω)

/-- Standing hypotheses on the cocycle: `A` is holomorphic and bounded by `M` on the strip of
width `δ₀`, and the rotation vector `ω` is real. -/
structure StripHyp (conj : E → E) (ω : E) (A : E → X →L[ℂ] X) (δ₀ M : ℝ) : Prop where
  isConj : IsConj conj
  omega : conj ω = ω
  δ₀_pos : 0 < δ₀
  holo : DifferentiableOn ℂ A (strip conj δ₀)
  bound : ∀ θ ∈ strip conj δ₀, ‖A θ‖ ≤ M

/-- The sequence `(A(θ + kω))_{k ∈ ℤ}` of the cocycle along the orbit of `θ`. -/
noncomputable def orbitSeq (A : E → X →L[ℂ] X) (ω θ : E) : BSeq (X →L[ℂ] X) :=
  lpOfFun fun k : ℤ => A (θ + k • ω)

/-- `S_θ x = (x_{k+1} - A(θ+kω) x_k)_k` on bounded sequences. -/
noncomputable def stripOp (A : E → X →L[ℂ] X) (ω θ : E) : BSeq X →L[ℂ] BSeq X :=
  seqOp (orbitSeq A ω θ)

/-- Green function formula for the projection: `Pext θ v = (S_θ⁻¹ (v δ_{-1}))_0`. -/
noncomputable def Pext (A : E → X →L[ℂ] X) (ω θ : E) : X →L[ℂ] X :=
  (seqEval 0).comp ((Ring.inverse (stripOp A ω θ)).comp (seqSingle (-1)))

/-- Green function formula for `N θ = A(θ)⁻¹ (I - P(θ+ω))`:
`Next θ v = -(S_{θ+ω}⁻¹ (v δ_{-1}))_{-1}`. -/
noncomputable def Next (A : E → X →L[ℂ] X) (ω θ : E) : X →L[ℂ] X :=
  -((seqEval (-1)).comp ((Ring.inverse (stripOp A ω (θ + ω))).comp (seqSingle (-1))))

/-- The width of the thinner strip. -/
noncomputable def thinWidth (δ₀ M μ : ℝ) : ℝ := δ₀ / (4 * (M + 1) * (μ + 1))

variable {conj : E → E} {ω : E} {A : E → X →L[ℂ] X} {δ₀ M : ℝ}

namespace StripHyp

variable (H : StripHyp conj ω A δ₀ M)
include H

omit [CompleteSpace X] in
theorem M_nonneg : 0 ≤ M :=
  (norm_nonneg _).trans (H.bound 0 (IsConj.real_mem_strip H.δ₀_pos H.isConj.map_zero))

omit [CompleteSpace X] in
theorem orbitSeq_apply {θ : E} (hθ : θ ∈ strip conj δ₀) (k : ℤ) :
    orbitSeq A ω θ k = A (θ + k • ω) :=
  lpOfFun_apply (fun k => H.bound _ (H.isConj.add_zsmul_mem_strip hθ H.omega k)) k

theorem differentiableAt_orbitSeq {θ : E} (hθ : θ ∈ strip conj δ₀) :
    DifferentiableAt ℂ (orbitSeq A ω) θ := by
  have hr : 0 < δ₀ - ‖dev conj θ‖ := sub_pos.mpr hθ
  have hball : ∀ k : ℤ, ∀ y ∈ ball θ (δ₀ - ‖dev conj θ‖), y + k • ω ∈ strip conj δ₀ :=
    fun k y hy => H.isConj.add_zsmul_mem_strip
      (H.isConj.ball_subset_strip (by linarith) hy) H.omega k
  refine (hasFDerivAt_lpOfFun (f := fun (k : ℤ) (θ : E) => A (θ + k • ω)) hr
    (fun k y hy => ?_) (fun k y hy => H.bound _ (hball k y hy))).differentiableAt
  have h1 : DifferentiableAt ℂ A (y + k • ω) :=
    H.holo.differentiableAt ((H.isConj.isOpen_strip δ₀).mem_nhds (hball k y hy))
  have h2 : DifferentiableAt ℂ (fun y : E => y + k • ω) y := by fun_prop
  exact (h1.comp y h2).differentiableWithinAt

theorem norm_orbitSeq_sub_le {θ : E} (hθ : θ ∈ strip conj δ₀) :
    ‖orbitSeq A ω θ - orbitSeq A ω (rePart conj θ)‖ ≤ 2 * M / δ₀ * ‖dev conj θ‖ := by
  have hre : rePart conj θ ∈ strip conj δ₀ := H.isConj.rePart_mem_strip θ H.δ₀_pos
  have hM := H.M_nonneg
  have hδ := H.δ₀_pos
  refine lp.norm_le_of_forall_le (by positivity) fun k => ?_
  have e : (orbitSeq A ω θ - orbitSeq A ω (rePart conj θ)) k
      = A (θ + k • ω) - A (rePart conj θ + k • ω) := by
    rw [← H.orbitSeq_apply hθ k, ← H.orbitSeq_apply hre k]; rfl
  rw [e]
  set c := rePart conj θ + k • ω with hcdef
  have hc : conj c = c := by
    rw [hcdef, H.isConj.map_add, H.isConj.conj_rePart, H.isConj.map_zsmul, H.omega]
  have hsub : ball c δ₀ ⊆ strip conj δ₀ :=
    H.isConj.ball_subset_strip (by rw [IsConj.dev_of_real hc, norm_zero, zero_add])
  have hmaps : MapsTo A (ball c δ₀) (closedBall (A c) (2 * M)) := fun y hy => by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖A y - A c‖ ≤ ‖A y‖ + ‖A c‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (H.bound y (hsub hy)) (H.bound c (hsub (mem_ball_self hδ)))
      _ = 2 * M := by ring
  have e2 : θ + k • ω - c = dev conj θ := by rw [hcdef, rePart]; abel
  have hz : θ + k • ω ∈ ball c δ₀ := by
    rw [mem_ball, dist_eq_norm, e2]; exact hθ
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (H.holo.mono hsub) hmaps hz
  rwa [dist_eq_norm, dist_eq_norm, e2] at this

theorem differentiableAt_stripOp {θ : E} (hθ : θ ∈ strip conj δ₀) :
    DifferentiableAt ℂ (stripOp A ω) θ := by
  show DifferentiableAt ℂ (fun θ => seqShift - seqMul (orbitSeq A ω θ)) θ
  exact (differentiableAt_const _).sub
    ((seqMul (X := X)).differentiableAt.comp θ (H.differentiableAt_orbitSeq hθ))

theorem norm_stripOp_sub_le {θ : E} (hθ : θ ∈ strip conj δ₀) :
    ‖stripOp A ω θ - stripOp A ω (rePart conj θ)‖ ≤ 2 * M / δ₀ * ‖dev conj θ‖ :=
  (norm_seqOp_sub_le _ _).trans (H.norm_orbitSeq_sub_le hθ)

section Dichotomy

variable {P N : realPts conj → X →L[ℝ] X} {C a b : ℝ}
  (hD : IsDichotomyGen (realShift H.isConj H.omega) (fun θ => (A θ).restrictScalars ℝ) P N C a b)
  (ha0 : 0 ≤ a) (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1)
include hD ha0 ha hb0 hb

/-- At a real point `S_θ` is invertible with the bound of Lemma 3, and the Green function gives
back `P` and `N`. -/
theorem real_point {θ : E} (hθ : conj θ = θ) :
    SeqGood (stripOp A ω θ) (lemma3Const C a b) ∧
      (∀ v, Ring.inverse (stripOp A ω θ) (seqSingle (-1) v) 0 = P ⟨θ, hθ⟩ v) ∧
      ∀ (hθ' : conj (θ - ω) = θ - ω) (v : X),
        Ring.inverse (stripOp A ω θ) (seqSingle (-1) v) (-1) = -(N ⟨θ - ω, hθ'⟩ v) := by
  have hmem : ∀ k : ℤ, conj (θ + k • ω) = θ + k • ω := fun k => by
    rw [H.isConj.map_add, hθ, H.isConj.map_zsmul, H.omega]
  set φ : ℤ → realPts conj := fun k => ⟨θ + k • ω, hmem k⟩ with hφdef
  have hφ : ∀ k, φ (tauZ k) = realShift H.isConj H.omega (φ k) := fun k =>
    Subtype.ext (by
      show θ + (k + 1) • ω = θ + k • ω + ω
      rw [add_smul, one_smul, add_assoc])
  have hZ := hD.comap tauZ φ hφ
  have hMk : ∀ k : ℤ, ‖A (θ + k • ω)‖ ≤ M := fun k =>
    H.bound _ (IsConj.real_mem_strip H.δ₀_pos (hmem k))
  have hgood : SeqGood (stripOp A ω θ) (lemma3Const C a b) :=
    seqGood_of_dichotomy (a := fun k : ℤ => A (θ + k • ω)) hMk hZ ha0 ha hb0 hb
  have hgv : ∀ v, _ := fun v => green_values (a := fun k : ℤ => A (θ + k • ω)) hMk hZ ha0 ha hb0 hb
    (x := Ring.inverse (stripOp A ω θ) (seqSingle (-1) v)) (v := v) (hgood.apply_inverse _)
  refine ⟨hgood, fun v => ?_, fun hθ' v => ?_⟩
  · have e : φ 0 = ⟨θ, hθ⟩ := Subtype.ext (by simp [hφdef])
    rw [(hgv v).1, e]
  · have e : φ (-1) = ⟨θ - ω, hθ'⟩ := Subtype.ext (by simp [hφdef, sub_eq_add_neg])
    rw [(hgv v).2, e]

theorem Pext_real {θ : E} (hθ : conj θ = θ) (v : X) : Pext A ω θ v = P ⟨θ, hθ⟩ v :=
  (H.real_point hD ha0 ha hb0 hb hθ).2.1 v

theorem Next_real {θ : E} (hθ : conj θ = θ) (v : X) : Next A ω θ v = N ⟨θ, hθ⟩ v := by
  have hθω : conj (θ + ω) = θ + ω := by rw [H.isConj.map_add, hθ, H.omega]
  have hθ' : conj (θ + ω - ω) = θ + ω - ω := by rw [add_sub_cancel_right]; exact hθ
  have := (H.real_point hD ha0 ha hb0 hb hθω).2.2 hθ' v
  have e : (⟨θ + ω - ω, hθ'⟩ : realPts conj) = ⟨θ, hθ⟩ := Subtype.ext (by simp)
  rw [e] at this
  show -(Ring.inverse (stripOp A ω (θ + ω)) (seqSingle (-1) v) (-1)) = _
  rw [this, neg_neg]

theorem mu_nonneg : 0 ≤ lemma3Const C a b := by
  have : Nonempty (realPts conj) := ⟨⟨0, H.isConj.map_zero⟩⟩
  exact lemma3Const_nonneg hD.C_nonneg ha hb0 hb

theorem thinWidth_pos : 0 < thinWidth δ₀ M (lemma3Const C a b) := by
  have := H.M_nonneg
  have := H.mu_nonneg hD ha0 ha hb0 hb
  have := H.δ₀_pos
  unfold thinWidth; positivity

theorem thinWidth_le : thinWidth δ₀ M (lemma3Const C a b) ≤ δ₀ := by
  have h1 := H.M_nonneg
  have h2 := H.mu_nonneg hD ha0 ha hb0 hb
  have h3 := H.δ₀_pos
  unfold thinWidth
  apply div_le_self h3.le
  nlinarith

/-- On the thin strip `S_θ` is invertible with `|x| ≤ 2μ |S_θ x|`. -/
theorem seqGood_strip {θ : E} (hθ : θ ∈ strip conj (thinWidth δ₀ M (lemma3Const C a b))) :
    SeqGood (stripOp A ω θ) (2 * lemma3Const C a b) := by
  have h1 := H.M_nonneg
  have h2 := H.mu_nonneg hD ha0 ha hb0 hb
  have h3 := H.δ₀_pos
  have hθ0 : θ ∈ strip conj δ₀ := lt_of_lt_of_le hθ (H.thinWidth_le hD ha0 ha hb0 hb)
  have hreal := (H.real_point hD ha0 ha hb0 hb (H.isConj.conj_rePart θ)).1
  refine hreal.perturb h2 (H.norm_stripOp_sub_le hθ0) ?_
  have hw : ‖dev conj θ‖ * (4 * (M + 1) * (lemma3Const C a b + 1)) < δ₀ := by
    have : ‖dev conj θ‖ < δ₀ / (4 * (M + 1) * (lemma3Const C a b + 1)) := hθ
    exact (lt_div_iff₀ (by positivity)).mp this
  have e : lemma3Const C a b * (2 * M / δ₀ * ‖dev conj θ‖)
      = (2 * lemma3Const C a b * M * ‖dev conj θ‖) / δ₀ := by field_simp
  rw [e, div_le_iff₀ h3]
  nlinarith [norm_nonneg (dev conj θ), mul_nonneg h1 h2,
    mul_nonneg (norm_nonneg (dev conj θ)) h1, mul_nonneg (norm_nonneg (dev conj θ)) h2,
    mul_nonneg (mul_nonneg (norm_nonneg (dev conj θ)) h1) h2]

theorem differentiableAt_Pext {θ : E}
    (hθ : θ ∈ strip conj (thinWidth δ₀ M (lemma3Const C a b))) :
    DifferentiableAt ℂ (Pext A ω) θ := by
  have hθ0 : θ ∈ strip conj δ₀ := lt_of_lt_of_le hθ (H.thinWidth_le hD ha0 ha hb0 hb)
  have h1 := H.differentiableAt_stripOp hθ0
  have h2 : DifferentiableAt ℂ (fun θ => Ring.inverse (stripOp A ω θ)) θ :=
    h1.inverse (H.seqGood_strip hD ha0 ha hb0 hb hθ).1
  exact (differentiableAt_const _).clm_comp (h2.clm_comp (differentiableAt_const _))

theorem differentiableAt_Next {θ : E}
    (hθ : θ ∈ strip conj (thinWidth δ₀ M (lemma3Const C a b))) :
    DifferentiableAt ℂ (Next A ω) θ := by
  have hθω := H.isConj.add_mem_strip hθ H.omega
  have hθ0 : θ + ω ∈ strip conj δ₀ := lt_of_lt_of_le hθω (H.thinWidth_le hD ha0 ha hb0 hb)
  have h1 : DifferentiableAt ℂ (fun θ => stripOp A ω (θ + ω)) θ :=
    DifferentiableAt.comp θ (g := stripOp A ω) (f := fun θ : E => θ + ω)
      (H.differentiableAt_stripOp hθ0) (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun θ => Ring.inverse (stripOp A ω (θ + ω))) θ :=
    h1.inverse (H.seqGood_strip hD ha0 ha hb0 hb hθω).1
  exact ((differentiableAt_const _).clm_comp (h2.clm_comp (differentiableAt_const _))).neg

theorem norm_Pext_le {θ : E} (hθ : θ ∈ strip conj (thinWidth δ₀ M (lemma3Const C a b))) :
    ‖Pext A ω θ‖ ≤ 2 * lemma3Const C a b := by
  have h2 := H.mu_nonneg hD ha0 ha hb0 hb
  have hg := (H.seqGood_strip hD ha0 ha hb0 hb hθ).norm_inverse_le (by positivity)
  calc ‖Pext A ω θ‖ ≤ ‖(seqEval 0 : BSeq X →L[ℂ] X)‖
        * (‖Ring.inverse (stripOp A ω θ)‖ * ‖(seqSingle (-1) : X →L[ℂ] BSeq X)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (2 * lemma3Const C a b * 1) :=
        mul_le_mul (norm_seqEval_le 0)
          (mul_le_mul hg (norm_seqSingle_le _) (norm_nonneg _) (by positivity))
          (by positivity) zero_le_one
    _ = 2 * lemma3Const C a b := by ring

theorem norm_Next_le {θ : E} (hθ : θ ∈ strip conj (thinWidth δ₀ M (lemma3Const C a b))) :
    ‖Next A ω θ‖ ≤ 2 * lemma3Const C a b := by
  have h2 := H.mu_nonneg hD ha0 ha hb0 hb
  have hθω := H.isConj.add_mem_strip hθ H.omega
  have hg := (H.seqGood_strip hD ha0 ha hb0 hb hθω).norm_inverse_le (by positivity)
  rw [Next, norm_neg]
  calc _ ≤ ‖(seqEval (-1) : BSeq X →L[ℂ] X)‖
        * (‖Ring.inverse (stripOp A ω (θ + ω))‖ * ‖(seqSingle (-1) : X →L[ℂ] BSeq X)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (2 * lemma3Const C a b * 1) :=
        mul_le_mul (norm_seqEval_le (-1))
          (mul_le_mul hg (norm_seqSingle_le _) (norm_nonneg _) (by positivity))
          (by positivity) zero_le_one
    _ = 2 * lemma3Const C a b := by ring

end Dichotomy

end StripHyp

end Ext

end QPFoliation
