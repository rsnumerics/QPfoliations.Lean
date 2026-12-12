import QPFoliationAnalytic.Thm6Main
import QPFoliationAnalytic.Thm6RealRates
import QPFoliationAnalytic.Thm6RealStrip

/-!
# Theorem 7 from real-phase hypotheses (Lemma C.1 wired in)

`theorem6_real`: in normalised coordinates, assume analyticity on a strip of width `δ₀` and the
dynamical hypotheses (exponential bounds, invertibility of the blocks with `α_i > 0`,
`F(0,θ) = 0`, `D₁F(0,θ) = diag Λ_i(θ)`) at the **real** phases only. Then the conclusion of
Theorem 7 holds on a strip of some width `0 < δ ≤ δ₀`.

Proof: choose `ε` by `real_rates_exist`; extend the bounds and the inverses block by block to a
thin strip with rates `α_i (1 - ε)`, `β_i + ε` (`real_block_strip`); extend the two identities by
the identity principle (`eq_zero_on_strip`); apply `theorem6`.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Metric Filter Topology

/-- A common strip width for finitely many blocks. -/
theorem real_common_width {ι : Type*} [Fintype ι] {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {Q : ι → ℝ → Prop}
    (hQ : ∀ i, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ Q i δ)
    (hmono : ∀ i δ δ', Q i δ → 0 < δ' → δ' ≤ δ → Q i δ') :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ i, Q i δ := by
  choose d hd0 hdδ hdQ using hQ
  rcases isEmpty_or_nonempty ι with he | hne
  · exact ⟨δ₀, hδ₀, le_rfl, fun i => isEmptyElim i⟩
  · have hne' : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    have hpos : 0 < Finset.univ.inf' hne' d := by
      rw [Finset.lt_inf'_iff]; exact fun i _ => hd0 i
    refine ⟨Finset.univ.inf' hne' d, hpos, ?_, fun i => ?_⟩
    · obtain ⟨i⟩ := hne
      exact (Finset.inf'_le d (Finset.mem_univ i)).trans (hdδ i)
    · exact hmono i _ _ (hdQ i) hpos (Finset.inf'_le d (Finset.mem_univ i))

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable [∀ i, CompleteSpace (Xb i)]
variable {conj : E → E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF δ₀ : ℝ}

/-- `F(0,θ) = 0` on the strip, by the identity principle. -/
theorem real_F_zero_strip (H : Thm6RealHyp conj ω F Λ Λinv α β I amin bm r MF δ₀) :
    ∀ θ ∈ strip conj δ₀, F 0 θ = 0 := by
  intro θ hθ
  have hd : DifferentiableOn ℂ (fun θ => F 0 θ) (strip conj δ₀) :=
    H.F_holo.comp (f := fun θ : E => ((0 : ∀ i, Xb i), θ)) (by fun_prop)
      (fun θ hθ => ⟨mem_ball_self H.r_pos, hθ⟩)
  exact eq_zero_on_strip H.isConj hd H.F_zero hθ

/-- `D₁F(0,θ) = diag Λ_i(θ)` on the strip, by the identity principle. -/
theorem real_F_deriv_strip (H : Thm6RealHyp conj ω F Λ Λinv α β I amin bm r MF δ₀) :
    ∀ θ ∈ strip conj δ₀, HasFDerivAt (fun x => F x θ) (blockDiag fun i => Λ i θ) 0 := by
  intro θ hθ
  have hW : IsOpen (ball (0 : ∀ i, Xb i) r ×ˢ strip conj δ₀) :=
    isOpen_ball.prod (H.isConj.isOpen_strip δ₀)
  have hmem : ((0 : ∀ i, Xb i), θ) ∈ ball (0 : ∀ i, Xb i) r ×ˢ strip conj δ₀ :=
    ⟨mem_ball_self H.r_pos, hθ⟩
  have hda : DifferentiableAt ℂ (fun p : (∀ i, Xb i) × E => F p.1 p.2) (0, θ) :=
    (H.F_holo _ hmem).differentiableAt (hW.mem_nhds hmem)
  have hdx : DifferentiableAt ℂ (fun x => F x θ) 0 :=
    hda.comp (0 : ∀ i, Xb i) (f := fun x : ∀ i, Xb i => (x, θ)) (by fun_prop)
  have hfd : DifferentiableOn ℂ (fun θ => fderiv ℂ (fun x => F x θ) 0) (strip conj δ₀) :=
    (differentiableOn_fderiv_left hW H.F_holo).comp (f := fun θ : E => ((0 : ∀ i, Xb i), θ))
      (by fun_prop) (fun θ hθ => ⟨mem_ball_self H.r_pos, hθ⟩)
  have heq : fderiv ℂ (fun x => F x θ) 0 = blockDiag fun i => Λ i θ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hG : DifferentiableOn ℂ
        (fun θ => fderiv ℂ (fun x => F x θ) 0 v - blockDiag (fun i => Λ i θ) v)
        (strip conj δ₀) := by
      refine (hfd.clm_apply (differentiableOn_const v)).sub ?_
      rw [differentiableOn_pi]
      intro j
      exact (H.Λ_holo j).clm_apply (differentiableOn_const (v j))
    have h0 := eq_zero_on_strip H.isConj hG
      (fun θ hθ => by simp only [(H.F_deriv θ hθ).fderiv, sub_self]) hθ
    exact sub_eq_zero.mp h0
  rw [← heq]
  exact hdx.hasFDerivAt

/-- **Theorem 7 from real-phase hypotheses.** With the exponential bounds, the invertibility of
the blocks and the normal form of `F` assumed at the real phases only, the conclusion of
Theorem 7 holds on a strip of some width `0 < δ ≤ δ₀`, with the same `σ = ⌊ℶ⌋`. The simplest
form of `R` refers to the original rates `α`, `β`. -/
theorem theorem6_real (H : Thm6RealHyp conj ω F Λ Λinv α β I amin bm r MF δ₀) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ Thm6Statement (strip conj δ) ω F Λ α β I ⌊beth amin bm⌋₊ r := by
  obtain ⟨ε, hε0, hε1, hbε, hfloor, hnr, hint⟩ := real_rates_exist H.amin_pos H.amin_le H.α_le_β
    H.β_le H.bm_lt_one H.amin_attained H.nonres
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨δ, hδ0, hδδ, hQ⟩ := real_common_width (ι := ι) H.δ₀_pos
    (Q := fun i δ =>
      (∃ C, 0 ≤ C ∧ ∀ θ ∈ strip conj δ, ∀ k,
        ‖propagator (fun θ : E => θ + ω) (Λ i) θ k‖ ≤ C * (β i + ε) ^ k) ∧
      (0 < α i → (∀ θ ∈ strip conj δ, IsUnit (Λ i θ)) ∧
        ∃ C, 0 ≤ C ∧ ∀ θ ∈ strip conj δ, ∀ k,
          ‖propagator (fun θ : E => θ - ω) (fun θ => Ring.inverse (Λ i (θ - ω))) θ k‖
            ≤ C * ((α i * (1 - ε)) ^ k)⁻¹))
    (fun i => by
      obtain ⟨M, hM⟩ := H.Λ_bound i
      exact real_block_strip H.isConj H.omega (J := Λinv i) (a := α i) (b := β i) H.δ₀_pos
        (H.Λ_holo i) hM ((H.α_nonneg i).trans (H.α_le_β i)) hε0 hε1 (H.straight i)
        (H.Λinv_left i) (H.Λinv_right i) (H.inverse i))
    (by
      rintro i δ δ' ⟨⟨C, hC0, hC⟩, h2⟩ - hle
      refine ⟨⟨C, hC0, fun θ hθ => hC θ (real_strip_mono hle hθ)⟩, fun ha => ?_⟩
      obtain ⟨hu, C2, hC20, hC2⟩ := h2 ha
      exact ⟨fun θ hθ => hu θ (real_strip_mono hle hθ), C2, hC20,
        fun θ hθ => hC2 θ (real_strip_mono hle hθ)⟩)
  have hα' : ∀ i, 0 < α i * (1 - ε) → 0 < α i := fun i h =>
    (mul_pos_iff_of_pos_right h1ε).mp h
  have hsubδ : strip conj δ ⊆ strip conj δ₀ := real_strip_mono hδδ
  have HH : Thm6Hyp (strip conj δ) ω F Λ (fun i θ => Ring.inverse (Λ i θ))
      (fun i => α i * (1 - ε)) (fun i => β i + ε) I (amin * (1 - ε)) (bm + ε) r MF :=
    { isOpen := H.isConj.isOpen_strip δ
      shift := fun θ => ⟨fun h => H.isConj.add_mem_strip h H.omega, fun h => by
        have := H.isConj.sub_mem_strip h H.omega
        rwa [add_sub_cancel_right] at this⟩
      r_pos := H.r_pos
      F_holo := H.F_holo.mono (prod_mono Subset.rfl hsubδ)
      F_bound := fun θ hθ => H.F_bound θ (hsubδ hθ)
      F_zero := fun θ hθ => real_F_zero_strip H θ (hsubδ hθ)
      F_deriv := fun θ hθ => real_F_deriv_strip H θ (hsubδ hθ)
      α_nonneg := fun i => mul_nonneg (H.α_nonneg i) h1ε.le
      α_le_β := fun i => by
        change α i * (1 - ε) ≤ β i + ε
        nlinarith [H.α_nonneg i, H.α_le_β i]
      β_le := fun i => by
        change β i + ε ≤ bm + ε
        linarith [H.β_le i]
      bm_lt_one := hbε
      amin_pos := mul_pos H.amin_pos h1ε
      amin_le := fun i hi => mul_le_mul_of_nonneg_right (H.amin_le i hi) h1ε.le
      amin_attained := by
        obtain ⟨i, hi, h⟩ := H.amin_attained
        exact ⟨i, hi, congrArg (· * (1 - ε)) h⟩
      I_proper := H.I_proper
      straight := fun i β' hβ' => by
        obtain ⟨C, hC0, hC⟩ := (hQ i).1
        have hb0 : 0 ≤ β i + ε := by linarith [H.α_nonneg i, H.α_le_β i]
        exact ⟨C, fun θ hθ k => (hC θ hθ k).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hβ'.le k) hC0)⟩
      Λinv_left := fun i hi θ hθ => Ring.inverse_mul_cancel _ (((hQ i).2 (hα' i hi)).1 θ hθ)
      Λinv_right := fun i hi θ hθ => Ring.mul_inverse_cancel _ (((hQ i).2 (hα' i hi)).1 θ hθ)
      Λinv_holo := fun i hi θ hθ =>
        (differentiableAt_inverse (𝕜 := ℂ)
          (((hQ i).2 (hα' i hi)).1 θ hθ)).comp_differentiableWithinAt θ
          ((H.Λ_holo i).mono hsubδ θ hθ)
      inverse := fun i hi a' ha'0 ha' => by
        obtain ⟨-, C, hC0, hC⟩ := (hQ i).2 (hα' i hi)
        exact ⟨C, fun θ hθ k => (hC θ hθ k).trans
          (mul_le_mul_of_nonneg_left
            (inv_anti₀ (pow_pos ha'0 k) (pow_le_pow_left₀ ha'0.le ha'.le k)) hC0)⟩
      nonres := hnr }
  refine ⟨δ, hδ0, hδδ, ?_⟩
  have h6 := theorem6 HH
  rw [hfloor] at h6
  obtain ⟨ρ, ρ', MU, U, c, hsol, hR, hsym, hU⟩ := h6
  exact ⟨ρ, ρ', MU, U, c, hsol,
    fun j h2 hj θ hθ i0 i hnr0 m => hR j h2 hj θ hθ i0 i (hint j h2 hj i0 i0.2 _ hnr0) m, hsym, hU⟩

end

end QPFoliation
