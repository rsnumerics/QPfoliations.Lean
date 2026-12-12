import QPFoliationAnalytic.Thm6OrigForward

/-!
# Theorem 7: reduction to normalised coordinates, backward direction

A solution `(Ũ, R)` of the invariance equation for `normF ω F K W` in the normalised coordinates
gives the solution `U(x,θ) = Ũ(W(θ)⁻¹ (x - K(θ)), θ)` in the original coordinates, and the
uniqueness statement transfers along the chart `y ↦ K(θ) + W(θ) y` (the uniform ball
`‖y‖ < ρU` becomes the uniform tube `‖x - K(θ)‖ < ρU / max MW 1`).
-/

namespace QPFoliation

set_option linter.unusedSectionVars false

open Set Metric Filter Topology Asymptotics

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
  [∀ i, CompleteSpace (Xb i)]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {conj : E → E} {ω : E} {F : X → E → X} {K : E → X} {A : E → X →L[ℂ] X}
  {W : E → (∀ i, Xb i) ≃L[ℂ] X} {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ}
  {I : Finset ι} {amin bm r MF MW δ₀ : ℝ}

namespace Thm6OrigHyp

variable (H : Thm6OrigHyp conj ω F K A W Λ Λinv α β I amin bm r MF MW δ₀)
include H

/-- `normF(0,θ) = 0` on the whole strip (identity principle). -/
theorem normF_zero {θ : E} (hθ : θ ∈ strip conj δ₀) : normF ω F K W 0 θ = 0 := by
  refine eq_zero_on_strip H.isConj (F := fun θ => normF ω F K W 0 θ) ?_
    (fun θ hθ => H.normF_zero_real hθ) hθ
  intro θ hθ
  have h := H.normF_diffAt hθ (y := 0) (by simpa using H.r_pos)
  exact (DifferentiableAt.comp θ (g := fun p : (∀ i, Xb i) × E => normF ω F K W p.1 p.2)
    (f := fun θ : E => ((0 : ∀ i, Xb i), θ)) h
    ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt

/-- Linear bound for `normF` on the strip (Schwarz lemma). -/
theorem normF_lin : ∃ L : ℝ, 0 ≤ L ∧ ∀ θ ∈ strip conj δ₀, ∀ y : ∀ i, Xb i,
    ‖y‖ < r / max MW 1 → ‖normF ω F K W y θ‖ ≤ L * ‖y‖ := by
  have hm : (0 : ℝ) < max MW 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr : 0 < r / max MW 1 := div_pos H.r_pos hm
  have hMt : 0 ≤ max MW 1 * (MF + MF) :=
    mul_nonneg hm.le (add_nonneg H.MF_nonneg H.MF_nonneg)
  refine ⟨max MW 1 * (MF + MF) / (r / max MW 1), div_nonneg hMt hr.le, ?_⟩
  intro θ hθ y hy
  have hdAt : ∀ θ ∈ strip conj δ₀, ∀ y : ∀ i, Xb i, ‖y‖ < r / max MW 1 →
      DifferentiableAt ℂ (fun y => normF ω F K W y θ) y := by
    intro θ hθ y hy
    exact DifferentiableAt.comp y (g := fun p : (∀ i, Xb i) × E => normF ω F K W p.1 p.2)
      (f := fun y : (∀ i, Xb i) => (y, θ)) (H.normF_diffAt hθ (H.W_apply_lt hθ hy))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have h := schwarz_order_param (G := normF ω F K W) (S := strip conj δ₀)
    (r := r / max MW 1) (M := max MW 1 * (MF + MF)) (j := 1)
    (fun θ hθ y hy => (hdAt θ hθ y (by simpa using hy)).differentiableWithinAt)
    (fun θ hθ y hy => H.normF_bound hθ (H.W_apply_lt hθ hy))
    (fun θ hθ => by
      have h0 := (hdAt θ hθ 0 (by simpa using hr)).isBigO_sub
      simp only [H.normF_zero hθ, sub_zero] at h0
      simpa using h0.norm_right) hθ hy
  calc ‖normF ω F K W y θ‖ ≤ max MW 1 * (MF + MF) * (‖y‖ / (r / max MW 1)) ^ 1 := h
    _ = max MW 1 * (MF + MF) / (r / max MW 1) * ‖y‖ := by rw [pow_one]; ring

/-- **Reduction, backward direction (existence).** -/
theorem sol_of_norm {δ : ℝ} (hδ : δ ≤ δ₀) {σ : ℕ} {ρt ρt' MU : ℝ}
    {Ut : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (hS : Thm6Sol (strip conj δ) ω (normF ω F K W) Λ I σ ρt ρt' MU Ut c) :
    ∃ ρ ρ' : ℝ, (∀ θ ∈ strip conj δ, ∀ x, ‖x - K θ‖ < ρ' → ‖(W θ).symm (x - K θ)‖ < ρt') ∧
      Thm6OrigSol (strip conj δ) ω F K W Λ I σ ρ ρ' MU
      (fun x θ => Ut ((W θ).symm (x - K θ)) θ) c := by
  have hm : (0 : ℝ) < max MW 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : strip conj δ ⊆ strip conj δ₀ := orig_strip_mono hδ
  obtain ⟨L, hL, hlin⟩ := H.normF_lin
  have hρt' : 0 < ρt' := lt_of_lt_of_le hS.ρ_pos hS.ρ_le
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = max MW 1 := ⟨_, rfl⟩
  rw [← hmdef] at hm
  have hρ'pos : 0 < ρt' / m := div_pos hρt' hm
  have hc0 : 0 < m * m * (L + 1) := by positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min (ρt / m) (ρt' / m))
      (min (r / m / m) (ρt' / m / (m * m * (L + 1)))) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by
    rw [hρdef]
    exact lt_min (lt_min (div_pos hS.ρ_pos hm) hρ'pos)
      (lt_min (div_pos (div_pos H.r_pos hm) hm) (div_pos hρ'pos hc0))
  have hρ1 : ρ * m ≤ ρt := (le_div_iff₀ hm).mp
    (hρdef ▸ (min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ ρt' / m := hρdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ * m ≤ r / m := (le_div_iff₀ hm).mp
    (hρdef ▸ (min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ * (m * m * (L + 1)) ≤ ρt' / m := (le_div_iff₀ hc0).mp
    (hρdef ▸ (min_le_right _ _).trans (min_le_right _ _))
  -- the normalised coordinate of a point
  have hy_le : ∀ θ ∈ strip conj δ, ∀ x : X, ‖(W θ).symm (x - K θ)‖ ≤ m * ‖x - K θ‖ :=
    fun θ hθ x => hmdef ▸ H.norm_Wsymm_apply_le (hsub hθ) _
  have hy_lt' : ∀ θ ∈ strip conj δ, ∀ x : X, ‖x - K θ‖ < ρt' / m →
      ‖(W θ).symm (x - K θ)‖ < ρt' := by
    intro θ hθ x hx
    calc ‖(W θ).symm (x - K θ)‖ ≤ m * ‖x - K θ‖ := hy_le θ hθ x
      _ < m * (ρt' / m) := mul_lt_mul_of_pos_left hx hm
      _ = ρt' := by field_simp
  have hy_lt : ∀ θ ∈ strip conj δ, ∀ x : X, ‖x - K θ‖ < ρ →
      ‖(W θ).symm (x - K θ)‖ < ρ * m := by
    intro θ hθ x hx
    calc ‖(W θ).symm (x - K θ)‖ ≤ m * ‖x - K θ‖ := hy_le θ hθ x
      _ < m * ρ := mul_lt_mul_of_pos_left hx hm
      _ = ρ * m := mul_comm _ _
  have hchart : ∀ (θ : E) (x : X), K θ + W θ ((W θ).symm (x - K θ)) = x := by
    intro θ x; simp
  refine ⟨ρ, ρt' / m, hy_lt', ?_⟩
  exact
    { ρ_pos := hρpos
      ρ_le := hρ2
      U_holo := by
        intro θ hθ x hx
        have hmem : ((W θ).symm (x - K θ), θ) ∈ ball (0 : ∀ i, Xb i) ρt' ×ˢ strip conj δ :=
          ⟨mem_ball_zero_iff.mpr (hy_lt' θ hθ x hx), hθ⟩
        have hUt : DifferentiableAt ℂ (fun q : (∀ i, Xb i) × E => Ut q.1 q.2)
            ((W θ).symm (x - K θ), θ) :=
          (hS.U_holo _ hmem).differentiableAt
            ((isOpen_ball.prod (H.isConj.isOpen_strip δ)).mem_nhds hmem)
        exact DifferentiableAt.comp (x, θ) (g := fun q : (∀ i, Xb i) × E => Ut q.1 q.2)
          (f := fun p : X × E => ((W p.2).symm (p.1 - K p.2), p.2)) hUt
          ((H.invChart_diffAt (hsub hθ) x).prodMk differentiableAt_snd)
      U_bound := fun θ hθ x hx => hS.U_bound θ hθ _ (hy_lt' θ hθ x hx)
      c_holo := hS.c_holo
      c_bound := hS.c_bound
      c_one := hS.c_one
      U_zero := fun θ hθ => by simpa using hS.U_zero θ hθ
      U_deriv := by
        intro θ hθ
        have h1 : HasFDerivAt (fun x : X => (W θ).symm (x - K θ))
            ((W θ).symm : X →L[ℂ] (∀ i, Xb i)) (K θ) := by
          have := (((W θ).symm : X →L[ℂ] (∀ i, Xb i)).hasFDerivAt (x := K θ)).sub_const
            ((W θ).symm (K θ))
          refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
          simp [map_sub]
        have h2 : HasFDerivAt (fun y => Ut y θ) (leafProj Xb I) ((W θ).symm (K θ - K θ)) := by
          simpa using hS.U_deriv θ hθ
        exact h2.comp (K θ) h1
      maps := by
        intro θ hθ x hx
        have hy := hy_lt θ hθ x hx
        have hθω : θ + ω ∈ strip conj δ₀ := H.add_mem (hsub hθ)
        have key : F x θ - K (θ + ω)
            = W (θ + ω) (normF ω F K W ((W θ).symm (x - K θ)) θ) := by
          simp [normF]
        have hF := hlin θ (hsub hθ) ((W θ).symm (x - K θ)) (hmdef ▸ hy.trans_le hρ3)
        rw [key]
        calc ‖W (θ + ω) (normF ω F K W ((W θ).symm (x - K θ)) θ)‖
            ≤ m * ‖normF ω F K W ((W θ).symm (x - K θ)) θ‖ := hmdef ▸ H.norm_W_apply_le hθω _
          _ ≤ m * (L * ‖(W θ).symm (x - K θ)‖) := mul_le_mul_of_nonneg_left hF hm.le
          _ ≤ m * ((L + 1) * (m * ‖x - K θ‖)) := by
              have := hy_le θ hθ x
              have h0 : 0 ≤ ‖(W θ).symm (x - K θ)‖ := norm_nonneg _
              gcongr
              linarith
          _ = ‖x - K θ‖ * (m * m * (L + 1)) := by ring
          _ < ρ * (m * m * (L + 1)) := mul_lt_mul_of_pos_right hx hc0
          _ ≤ ρt' / m := hρ4
      invariance := by
        intro θ hθ x hx
        have hinv := hS.invariance θ hθ ((W θ).symm (x - K θ))
          ((hy_lt θ hθ x hx).trans_le hρ1)
        show polyR σ c (Ut ((W θ).symm (x - K θ)) θ) θ
          = Ut ((W (θ + ω)).symm (F x θ - K (θ + ω))) (θ + ω)
        rw [hinv]
        simp only [normF]
        rw [hchart] }

/-- **Reduction, backward direction (uniqueness).** -/
theorem unique_of_norm {δ : ℝ} (hδ : δ ≤ δ₀) {Ut : (∀ i, Xb i) → E → LeafSp Xb I}
    (hU : Thm6Unique (strip conj δ) ω (normF ω F K W) I Ut) :
    Thm6OrigUnique (strip conj δ) ω F K W I (fun x θ => Ut ((W θ).symm (x - K θ)) θ) := by
  intro U' R' M r' B' hr' hU'd hU'b hR'd hR'b hU'0 hinv hder hMb
  have hm : (0 : ℝ) < max MW 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : strip conj δ ⊆ strip conj δ₀ := orig_strip_mono hδ
  have hle : r' / max MW 1 ≤ r' := div_le_self hr'.le (le_max_right _ _)
  have a1 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => U' (K p.2 + W p.2 p.1) p.2)
      (ball 0 (r' / max MW 1) ×ˢ strip conj δ) := by
    rintro ⟨y, θ⟩ ⟨hy, hθ⟩
    have hW : ‖W θ y‖ < r' := H.W_apply_lt (hsub hθ) (by simpa using hy)
    exact (DifferentiableAt.comp (y, θ) (g := fun q : X × E => U' q.1 q.2)
      (f := fun p : (∀ i, Xb i) × E => (K p.2 + W p.2 p.1, p.2))
      (hU'd θ hθ _ (by simpa using hW))
      ((H.chart_diffAt (hsub hθ) y).prodMk differentiableAt_snd)).differentiableWithinAt
  have a2 : ∀ θ ∈ strip conj δ, ∀ y : ∀ i, Xb i, ‖y‖ < r' / max MW 1 →
      ‖U' (K θ + W θ y) θ‖ ≤ B' := fun θ hθ y hy =>
    hU'b θ hθ _ (by simpa using H.W_apply_lt (hsub hθ) hy)
  have a3 : DifferentiableOn ℂ (fun p : LeafSp Xb I × E => R' p.1 p.2)
      (ball 0 (r' / max MW 1) ×ˢ strip conj δ) :=
    hR'd.mono (prod_mono (ball_subset_ball hle) subset_rfl)
  have a4 : ∀ θ ∈ strip conj δ, ∀ z : LeafSp Xb I, ‖z‖ < r' / max MW 1 → ‖R' z θ‖ ≤ B' :=
    fun θ hθ z hz => hR'b θ hθ z (hz.trans_le hle)
  have a5 : ∀ θ ∈ strip conj δ, U' (K θ + W θ 0) θ = 0 := fun θ hθ => by
    simpa using hU'0 θ hθ
  have a6 : ∀ θ ∈ strip conj δ, ∀ᶠ y in 𝓝 (0 : ∀ i, Xb i),
      R' (U' (K θ + W θ y) θ) θ
        = U' (K (θ + ω) + W (θ + ω) (normF ω F K W y θ)) (θ + ω) := by
    intro θ hθ
    have hc : ContinuousAt (fun y : ∀ i, Xb i => K θ + W θ y) 0 := by fun_prop
    have ht : Tendsto (fun y : ∀ i, Xb i => K θ + W θ y) (𝓝 0) (𝓝 (K θ)) := by
      simpa using hc.tendsto
    filter_upwards [ht.eventually (hinv θ hθ)] with y hy
    simpa [normF] using hy
  have a7 : ∀ θ ∈ strip conj δ, HasFDerivAt (fun y : ∀ i, Xb i => U' (K θ + W θ y) θ)
      ((M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).comp (leafProj Xb I)) 0 := by
    intro θ hθ
    have h1 : HasFDerivAt (fun y : ∀ i, Xb i => K θ + W θ y)
        (W θ : (∀ i, Xb i) →L[ℂ] X) 0 :=
      ((W θ : (∀ i, Xb i) →L[ℂ] X).hasFDerivAt).const_add (K θ)
    have h2 : HasFDerivAt (fun x => U' x θ)
        ((M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).comp
          ((leafProj Xb I).comp ((W θ).symm : X →L[ℂ] (∀ i, Xb i)))) (K θ + W θ 0) := by
      simpa using hder θ hθ
    have h3 := h2.comp 0 h1
    have e : ((M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).comp
          ((leafProj Xb I).comp ((W θ).symm : X →L[ℂ] (∀ i, Xb i)))).comp
        (W θ : (∀ i, Xb i) →L[ℂ] X)
        = (M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).comp (leafProj Xb I) :=
      ContinuousLinearMap.ext fun v => by simp
    rw [← e]
    exact h3
  obtain ⟨ρU, ρT, ρI, T, Tinv, hρU, hρT, hρI, hTh, hTb, hT0, hTih, hTis, hTil, hconj, hlev⟩ :=
    hU (fun y θ => U' (K θ + W θ y) θ) R' M (r' / max MW 1) B' (div_pos hr' hm)
      a1 a2 a3 a4 a5 a6 a7 hMb
  -- the normalised coordinate of a point of the tube `‖x - K θ‖ < ρU / max MW 1`
  have hy : ∀ θ ∈ strip conj δ, ∀ x : X, ‖x - K θ‖ < ρU / max MW 1 →
      ‖(W θ).symm (x - K θ)‖ < ρU := by
    intro θ hθ x hx
    calc ‖(W θ).symm (x - K θ)‖ ≤ max MW 1 * ‖x - K θ‖ := H.norm_Wsymm_apply_le (hsub hθ) _
      _ < max MW 1 * (ρU / max MW 1) := mul_lt_mul_of_pos_left hx hm
      _ = ρU := by field_simp
  have hchart : ∀ (θ : E) (x : X), K θ + W θ ((W θ).symm (x - K θ)) = x := by
    intro θ x; simp
  refine ⟨ρU / max MW 1, ρT, ρI, T, Tinv, div_pos hρU hm, hρT, hρI, hTh, hTb, hT0, hTih, hTis,
    hTil, ?_, ?_⟩
  · intro θ hθ x hx
    have := hconj θ hθ _ (hy θ hθ x hx)
    simp only [hchart] at this
    exact this
  · intro θ hθ x y hx hy'
    have := hlev θ hθ _ _ (hy θ hθ x hx) (hy θ hθ y hy')
    simp only [hchart] at this
    exact this

end Thm6OrigHyp

end

end QPFoliation
