import QPFoliationAnalytic.Thm8Strip

/-!
# Schwarz reflection near the approximate torus

Realness of the data at the real points (the paper's real analytic `F` and `K₀`) becomes a
symmetry of their holomorphic extensions:

* `K₀ (θ̄) = J (K₀ θ)` on the strip (`Thm8Hyp.K₀_reflect`, identity principle on the strip);
* `F (J x) θ̄ = J (F x θ)` on the `r_F`-neighbourhood of the approximate torus
  (`Thm8Hyp.F_reflect`).

Here `J` is a conjugation of the state space (`IsConj J`, complex conjugation of `X_ℂ` in the
paper). The second statement uses an identity principle on a convex set (`eq_zero_of_convex`)
near a real point, and then the identity theorem on the neighbourhood, which is connected.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Metric Filter Topology Asymptotics

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {conj : E → E}

/-- The real part of a vector is not longer than the vector. -/
theorem IsConj.norm_rePart_le (hc : IsConj conj) (y : E) : ‖rePart conj y‖ ≤ ‖y‖ := by
  have e : rePart conj y = (2⁻¹ : ℂ) • (y + conj y) := by unfold rePart dev; module
  rw [e, norm_smul]
  have h2 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
  rw [h2]
  have := norm_add_le y (conj y)
  rw [hc.norm_map] at this
  linarith

theorem IsConj.rePart_sub_real (hc : IsConj conj) (y : E) {a : E} (ha : conj a = a) :
    rePart conj y - a = rePart conj (y - a) := by
  unfold rePart; rw [hc.dev_sub, dev_of_real ha, sub_zero]; abel

/-- **Identity principle on a convex set.** A function holomorphic on an open convex set `V`
that vanishes at the real points of `V` vanishes at every `θ ∈ V` whose real part is in `V`. -/
theorem eq_zero_of_convex {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (hc : IsConj conj) {F : E → G} {V : Set E} (hV : IsOpen V) (hconv : Convex ℝ V)
    (hF : DifferentiableOn ℂ F V) (h0 : ∀ θ ∈ V, conj θ = θ → F θ = 0) {θ : E} (hθ : θ ∈ V)
    (hre : rePart conj θ ∈ V) : F θ = 0 := by
  set d := dev conj θ with hd
  set a := rePart conj θ with ha
  set T : Set ℂ := (fun t : ℂ => t • d) ⁻¹' ((fun x => a + x) ⁻¹' V) with hT
  have hlin : IsLinearMap ℝ fun t : ℂ => t • d :=
    ⟨fun x y => add_smul x y d, fun c x => smul_assoc c x d⟩
  have hTconv : Convex ℝ T := (hconv.translate_preimage_right a).is_linear_preimage hlin
  have hcont : Continuous fun t : ℂ => a + t • d := by fun_prop
  have hTopen : IsOpen T := hV.preimage hcont
  have h0T : (0 : ℂ) ∈ T := by simpa [hT] using hre
  have h1T : (1 : ℂ) ∈ T := by
    simpa [hT, ha, hd, IsConj.rePart_add_dev] using hθ
  set h : ℂ → G := fun t => F (a + t • d) with hh
  have hhd : DifferentiableOn ℂ h T := by
    intro t ht
    have h1 : DifferentiableAt ℂ F (a + t • d) := hF.differentiableAt (hV.mem_nhds ht)
    have h2 : DifferentiableAt ℂ (fun t : ℂ => a + t • d) t := by fun_prop
    exact (h1.comp t h2).differentiableWithinAt
  have hhan : AnalyticOnNhd ℂ h T := hhd.analyticOnNhd hTopen
  have hzero : ∀ t ∈ T, t.re = 0 → h t = 0 := by
    intro t htT ht
    refine h0 _ htT (IsConj.real_of_dev ?_)
    rw [hc.dev_line, ht]; simp
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), h t = 0 := by
    rw [frequently_iff]
    intro W hW
    obtain ⟨ε1, hε1, hW1⟩ := Metric.mem_nhdsWithin_iff.mp hW
    obtain ⟨ε2, hε2, hT2⟩ := Metric.isOpen_iff.mp hTopen 0 h0T
    set s : ℝ := min ε1 ε2 / 2 with hs
    have hs0 : 0 < s := by positivity
    have hnorm : ‖((s : ℝ) : ℂ) * Complex.I‖ = s := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs0]
    have hm1 : ((s : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) ε1 := by
      rw [mem_ball_zero_iff, hnorm]; linarith [min_le_left ε1 ε2]
    have hm2 : ((s : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) ε2 := by
      rw [mem_ball_zero_iff, hnorm]; linarith [min_le_right ε1 ε2]
    have hne : ((s : ℝ) : ℂ) * Complex.I ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false]
      exact hs0.ne'
    exact ⟨_, hW1 ⟨hm1, hne⟩, hzero _ (hT2 hm2) (by simp)⟩
  have := hhan.eqOn_zero_of_preconnected_of_frequently_eq_zero hTconv.isPreconnected h0T hfreq
    h1T
  have e : a + d = θ := IsConj.rePart_add_dev θ
  simpa [hh, e] using this

/-- A ball centred at a real point contains the real parts of its points. -/
theorem IsConj.rePart_mem_ball (hc : IsConj conj) {a θ : E} {ρ : ℝ} (ha : conj a = a)
    (hθ : θ ∈ ball a ρ) : rePart conj θ ∈ ball a ρ := by
  rw [mem_ball, dist_eq_norm] at hθ ⊢
  rw [hc.rePart_sub_real θ ha]
  exact (hc.norm_rePart_le _).trans_lt hθ

/-- The strip is convex. -/
theorem IsConj.convex_strip (hc : IsConj conj) (δ : ℝ) : Convex ℝ (strip conj δ) := by
  have hlin : IsLinearMap ℝ (dev conj) := by
    refine ⟨hc.dev_add, fun c x => ?_⟩
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    unfold dev
    rw [hc.map_smul, Complex.conj_ofReal]
    module
  have : strip conj δ = dev conj ⁻¹' ball 0 δ := by
    ext θ; simp [strip, mem_ball_zero_iff]
  rw [this]
  exact (convex_ball 0 δ).is_linear_preimage hlin

/-- The product of two conjugations is a conjugation. -/
theorem IsConj.prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {J : X → X}
    (hJ : IsConj J) (hc : IsConj conj) : IsConj (fun p : X × E => (J p.1, conj p.2)) where
  map_add x y := by simp [hJ.map_add, hc.map_add]
  map_smul c x := by simp [hJ.map_smul, hc.map_smul]
  invol x := by simp [hJ.invol, hc.invol]
  norm_map x := by simp [Prod.norm_def, hJ.norm_map, hc.norm_map]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {J : X → X}

/-- The derivative of `θ ↦ J (f (conj θ))`: `h ↦ J (L (conj h))`, a complex-linear map. -/
noncomputable def conjCLM' (hJ : IsConj J) (hc : IsConj conj) (L : E →L[ℂ] X) : E →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun h => J (L (conj h))
      map_add' := fun x y => by rw [hc.map_add, map_add, hJ.map_add]
      map_smul' := fun c x => by
        rw [hc.map_smul, map_smul, hJ.map_smul, RingHom.id_apply, Complex.conj_conj] }
    ‖L‖ fun h => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hJ.norm_map]
      exact (L.le_opNorm _).trans_eq (by rw [hc.norm_map])

/-- `θ ↦ J (f (conj θ))` is holomorphic where `f` is holomorphic at `conj θ`. -/
theorem hasFDerivAt_conj_conj' (hJ : IsConj J) (hc : IsConj conj) {f : E → X}
    {L : E →L[ℂ] X} {θ : E} (hf : HasFDerivAt f L (conj θ)) :
    HasFDerivAt (fun θ => J (f (conj θ))) (conjCLM' hJ hc L) θ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  have ht : Tendsto conj (𝓝 0) (𝓝 0) := by
    have := hc.continuous.tendsto 0
    rwa [hc.map_zero] at this
  have h2 := hf.comp_tendsto ht
  rw [← isLittleO_norm_left, ← isLittleO_norm_right] at h2 ⊢
  refine h2.congr (fun h => ?_) (fun h => ?_)
  · show ‖f (conj θ + conj h) - f (conj θ) - L (conj h)‖ =
      ‖J (f (conj (θ + h))) - J (f (conj θ)) - J (L (conj h))‖
    rw [hc.map_add, ← hJ.map_sub, ← hJ.map_sub, hJ.norm_map]
  · simp only [Function.comp_apply, hc.norm_map]

theorem differentiableOn_conj_conj [CompleteSpace X] (hJ : IsConj J) (hc : IsConj conj)
    {f : E → X} {V : Set E} (hV : IsOpen V) (hf : DifferentiableOn ℂ f V)
    (hVc : ∀ θ ∈ V, conj θ ∈ V) : DifferentiableOn ℂ (fun θ => J (f (conj θ))) V :=
  fun θ hθ => (hasFDerivAt_conj_conj' hJ hc
    ((hf _ (hVc θ hθ)).differentiableAt (hV.mem_nhds (hVc θ hθ))).hasFDerivAt
    ).differentiableAt.differentiableWithinAt

end General

section Tube

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {conj : E → E} {F : X → E → X} {K₀ : E → X} {δ rF : ℝ} {J : X → X}

/-- **Schwarz reflection on a tube.** Let `K₀` be holomorphic on the strip and `F` jointly
holomorphic on the `r_F`-neighbourhood `{(x, θ) : θ ∈ Γ_δ, ‖x - K₀(θ)‖ < r_F}`. If `K₀` and `F`
are real at the real points, then `F (J x) θ̄ = J (F x θ)` on that neighbourhood. -/
theorem reflect_tube (hc : IsConj conj) (hJ : IsConj J) (hδ : 0 < δ) (hrF : 0 < rF)
    (hK : DifferentiableOn ℂ K₀ (strip conj δ))
    (hFd : ∀ θ ∈ strip conj δ, ∀ x, ‖x - K₀ θ‖ < rF →
      DifferentiableAt ℂ (fun p : X × E => F p.1 p.2) (x, θ))
    (hK₀r : ∀ θ, conj θ = θ → J (K₀ θ) = K₀ θ)
    (hFr : ∀ x θ, J x = x → conj θ = θ → J (F x θ) = F x θ) {x : X} {θ : E}
    (hθ : θ ∈ strip conj δ) (hx : ‖x - K₀ θ‖ < rF) : F (J x) (conj θ) = J (F x θ) := by
  have K₀_reflect : ∀ {θ}, θ ∈ strip conj δ → K₀ (conj θ) = J (K₀ θ) := fun {θ} hθ => by
    have hg := differentiableOn_conj_conj hJ hc (hc.isOpen_strip δ) hK
      fun θ hθ => hc.conj_mem_strip hθ
    have key := eq_zero_on_strip hc (F := fun θ => J (K₀ (conj θ)) - K₀ θ)
      (hg.sub hK) (fun θ' h' => by simp only [h', hK₀r θ' h', sub_self])
      (hc.conj_mem_strip hθ)
    simp only [hc.invol, sub_eq_zero] at key
    rw [← key]
  have mem_nbhd : ∀ {p : X × E}, p ∈ Thm8Hyp.nbhd K₀ conj δ rF ↔
      p.2 ∈ strip conj δ ∧ ‖p.1 - K₀ p.2‖ < rF := by
    intro p; simp [Thm8Hyp.nbhd]
  have isOpen_nbhd : IsOpen (Thm8Hyp.nbhd K₀ conj δ rF) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ ((hc.isOpen_strip δ).preimage continuous_snd)
      isOpen_ball
    exact continuousOn_fst.sub (hK.continuousOn.comp continuousOn_snd fun p hp => hp)
  have F_differentiableOn : DifferentiableOn ℂ (fun p : X × E => F p.1 p.2)
      (Thm8Hyp.nbhd K₀ conj δ rF) := fun p hp => by
    rw [mem_nbhd] at hp
    exact (hFd p.2 hp.1 p.1 hp.2).differentiableWithinAt
  have hcp := hJ.prod hc
  set V := Thm8Hyp.nbhd K₀ conj δ rF with hVdef
  have hVo : IsOpen V := isOpen_nbhd
  -- `V` is invariant under the conjugation
  have hVc : ∀ p ∈ V, (J p.1, conj p.2) ∈ V := fun p hp => by
    rw [hVdef, mem_nbhd] at hp; rw [hVdef, mem_nbhd]
    refine ⟨hc.conj_mem_strip hp.1, ?_⟩
    simp only
    rw [K₀_reflect hp.1, ← hJ.map_sub, hJ.norm_map]
    exact hp.2
  -- `G p = J (F (J x) θ̄) - F x θ` is holomorphic on `V`
  set G : X × E → X := fun p => J (F (J p.1) (conj p.2)) - F p.1 p.2 with hG
  have hGd : DifferentiableOn ℂ G V :=
    (differentiableOn_conj_conj hJ hcp (f := fun p : X × E => F p.1 p.2) hVo
      F_differentiableOn hVc).sub F_differentiableOn
  have hGan : AnalyticOnNhd ℂ G V := hGd.analyticOnNhd_of_completeSpace hVo
  -- `V` is connected
  have hVpc : IsPreconnected V := by
    have hpc : IsPreconnected (strip conj δ ×ˢ ball (0 : X) rF) :=
      (hc.convex_strip δ).isPreconnected.prod (convex_ball 0 rF).isPreconnected
    have him : (fun q : E × X => (K₀ q.1 + q.2, q.1)) '' (strip conj δ ×ˢ ball (0 : X) rF) = V := by
      ext p
      rw [hVdef, mem_nbhd]
      simp only [mem_image, mem_prod, Prod.exists, mem_ball_zero_iff]
      constructor
      · rintro ⟨θ, y, ⟨hθ, hy⟩, rfl⟩
        exact ⟨hθ, by simpa using hy⟩
      · rintro ⟨hθ, hy⟩
        exact ⟨p.2, p.1 - K₀ p.2, ⟨hθ, hy⟩, by simp⟩
    rw [← him]
    refine hpc.image _ (ContinuousOn.prodMk ?_ continuousOn_fst)
    exact (hK.continuousOn.comp continuousOn_fst
      fun q (hq : q ∈ strip conj δ ×ˢ ball (0 : X) rF) => hq.1).add continuousOn_snd
  -- `G` vanishes near the real point `(K₀ 0, 0)`
  have h00 : conj 0 = 0 := hc.map_zero
  set p₀ : X × E := (K₀ 0, 0)
  have hp₀ : p₀ ∈ V := mem_nbhd.mpr ⟨IsConj.real_mem_strip hδ h00,
    show ‖K₀ 0 - K₀ 0‖ < rF by simpa using hrF⟩
  have hp₀r : (J p₀.1, conj p₀.2) = p₀ := by simp [p₀, hK₀r 0 h00, h00]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hVo p₀ hp₀
  have hev : G =ᶠ[𝓝 p₀] 0 := by
    filter_upwards [ball_mem_nhds p₀ hρ] with q hq
    refine eq_zero_of_convex hcp isOpen_ball (convex_ball p₀ ρ) (hGd.mono hball)
      (fun q' _ hq' => ?_) hq (hcp.rePart_mem_ball hp₀r hq)
    have h1 : J q'.1 = q'.1 := congrArg Prod.fst hq'
    have h2 : conj q'.2 = q'.2 := congrArg Prod.snd hq'
    simp only [hG, h1, h2, hFr q'.1 q'.2 h1 h2, sub_self]
  have hp : (x, θ) ∈ V := mem_nbhd.mpr ⟨hθ, hx⟩
  have := hGan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVpc hp₀ hev hp
  simp only [hG, Pi.zero_apply, sub_eq_zero] at this
  rw [← this, hJ.invol]

end Tube

namespace Thm8Hyp

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {conj : E → E} {ω : E} {F : X → E → X} {K₀ : E → X} {δ rF MF : ℝ}
  {P N : realPts conj → X →L[ℝ] X} {J : X → X}

variable (H : Thm8Hyp conj ω F K₀ δ rF MF P N) (hJ : IsConj J)
include H hJ

/-- **Reflection of `K₀`.** If `K₀` is real at the real phases, `K₀ (θ̄) = J (K₀ θ)` on the
strip. -/
theorem K₀_reflect (hK₀r : ∀ θ, conj θ = θ → J (K₀ θ) = K₀ θ) {θ : E}
    (hθ : θ ∈ strip conj δ) : K₀ (conj θ) = J (K₀ θ) := by
  have hg := differentiableOn_conj_conj hJ H.isConj (H.isConj.isOpen_strip δ) H.K₀_holo
    fun θ hθ => H.isConj.conj_mem_strip hθ
  have key := eq_zero_on_strip H.isConj (F := fun θ => J (K₀ (conj θ)) - K₀ θ)
    (hg.sub H.K₀_holo) (fun θ' h' => by simp only [h', hK₀r θ' h', sub_self])
    (H.isConj.conj_mem_strip hθ)
  simp only [H.isConj.invol, sub_eq_zero] at key
  rw [← key]

/-- **Reflection of `F`.** If `K₀` and `F` are real at the real points, then
`F (J x) θ̄ = J (F x θ)` on the `r_F`-neighbourhood of the approximate torus. -/
theorem F_reflect (hK₀r : ∀ θ, conj θ = θ → J (K₀ θ) = K₀ θ)
    (hFr : ∀ x θ, J x = x → conj θ = θ → J (F x θ) = F x θ) {x : X} {θ : E}
    (hθ : θ ∈ strip conj δ) (hx : ‖x - K₀ θ‖ < rF) : F (J x) (conj θ) = J (F x θ) :=
  reflect_tube H.isConj hJ H.δ_pos H.rF_pos H.K₀_holo H.F_holo hK₀r hFr hθ hx

end Thm8Hyp

end QPFoliation
