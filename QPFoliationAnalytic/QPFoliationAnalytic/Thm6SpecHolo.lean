import QPFoliationAnalytic.Thm6SpecReal

/-!
# Theorem 7 from the dichotomy spectrum: holomorphic projections

Lemma C.1 (`StripHyp.strip_dichotomy`) extends every dichotomy projection `Q g` from the real
phases to a holomorphic bounded function on a strip. With the real-phase results of
`Thm6SpecReal.lean` this gives the projection-level hypotheses `Thm6ProjHyp` of Theorem 7 on a
thinner strip (`Thm6SpecHyp.toProj`).
-/

namespace QPFoliation

open Set Matrix

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `M ↦ matCLM M` as a continuous linear map on `n → n → ℂ`. -/
noncomputable def specL : (n → n → ℂ) →L[ℂ] ((n → ℂ) →L[ℂ] (n → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => matCLM (M : Matrix n n ℂ)
      map_add' := fun M N => by
        ext x i
        show ∑ j, (M i j + N i j) * x j = ∑ j, M i j * x j + ∑ j, N i j * x j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext x i
        show ∑ j, (c * M i j) * x j = c * ∑ j, M i j * x j
        rw [Finset.mul_sum]
        simp [mul_assoc] }

theorem specL_apply (M : Matrix n n ℂ) : specL (M : n → n → ℂ) = matCLM M := rfl

theorem spec_matCLM_holo {S : Set E} {A : E → Matrix n n ℂ} (h : Prop4Hol S A) :
    DifferentiableOn ℂ (fun θ => matCLM (A θ)) S ∧ ∃ M : ℝ, ∀ θ ∈ S, ‖matCLM (A θ)‖ ≤ M := by
  obtain ⟨B, hB⟩ := h.2
  constructor
  · have h1 : DifferentiableOn ℂ (fun θ => (A θ : n → n → ℂ)) S :=
      differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => h.1 i j
    exact (specL (n := n)).differentiable.comp_differentiableOn h1
  · refine ⟨‖(specL (n := n))‖ * max B 0, fun θ hθ => ?_⟩
    show ‖specL (show n → n → ℂ from A θ)‖ ≤ _
    refine (ContinuousLinearMap.le_opNorm (specL (n := n)) (show n → n → ℂ from A θ)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun j =>
        (hB θ hθ i j).trans (le_max_left _ _)

theorem spec_norm_single_le (b : n) : ‖(Pi.single b (1 : ℂ) : n → ℂ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  by_cases h : i = b
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

end

section Hyp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {m : ℕ} {d : Fin m → ℕ}
variable {conj : E → E} {ω : E} {F : (n → ℂ) → E → (n → ℂ)} {K : E → (n → ℂ)}
  {A : E → Matrix n n ℂ} {Q Nd : Fin (m + 1) → E → Matrix n n ℂ}
  {V : ∀ i : Fin m, E → Matrix n (Fin (d i)) ℂ}
  {α β : Fin m → ℝ} {I : Finset (Fin m)} {amin bm r MF δ₀ : ℝ}

namespace Thm6SpecHyp

variable (H : Thm6SpecHyp conj ω F K A Q Nd V α β I amin bm r MF δ₀)
include H

theorem exists_rates (j : Fin m) :
    ∃ a b a' b' : ℝ, β j < a ∧ 0 < b ∧ (∀ i' : Fin m, j.succ = i'.castSucc → 1 < b * α i') ∧
      a < a' ∧ b < b' ∧ a' * b' ≤ 1 := by
  have hlo := H.β_nonneg j
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℝ, β j < u ∧ ∀ i' : Fin m, j.succ = i'.castSucc → u ≤ α i' := by
    by_cases h : ∃ i' : Fin m, j.succ = i'.castSucc
    · obtain ⟨i', hi'⟩ := h
      refine ⟨α i', H.gap j i' hi', fun i'' h'' => ?_⟩
      obtain rfl := Fin.castSucc_inj.mp (hi'.symm.trans h'')
      exact le_rfl
    · exact ⟨β j + 4, by linarith, fun i' hi' => absurd ⟨i', hi'⟩ h⟩
  have h3 : 0 < β j + 3 * (u - β j) / 4 := by linarith
  have h2 : 0 < β j + (u - β j) / 2 := by linarith
  refine ⟨β j + (u - β j) / 4, 1 / (β j + 3 * (u - β j) / 4), β j + (u - β j) / 2,
    1 / (β j + (u - β j) / 2), by linarith, by positivity, fun i' hi' => ?_, by linarith, ?_, ?_⟩
  · rw [one_div, inv_mul_eq_div, one_lt_div h3]
    have := hu' i' hi'; linarith
  · exact one_div_lt_one_div_of_lt h2 (by linarith)
  · rw [mul_one_div_cancel h2.ne']

/-- Lemma C.1 applied to the gap above the block `j`. -/
theorem ext_succ (j : Fin m) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ Qe : E → Matrix n n ℂ,
      Prop4Hol (strip conj δ) Qe ∧ ∀ θ, conj θ = θ → Qe θ = Q j.succ θ := by
  obtain ⟨a, b, a', b', ha, hb, hb', haa, hbb, hab⟩ := H.exists_rates j
  obtain ⟨C, hD⟩ := H.dich_succ j ha hb hb'
  obtain ⟨hAd, M, hAM⟩ := spec_matCLM_holo H.A_hol
  have HS : StripHyp conj ω (fun θ => matCLM (A θ)) δ₀ M :=
    ⟨H.isConj, H.omega, H.δ₀_pos, hAd, hAM⟩
  obtain ⟨δ, hδ, hδ₀, C', P', N', hdiff, hagree, hDs⟩ :=
    HS.strip_dichotomy (P := fun θ : realPts conj => specR (Q j.succ θ))
      (N := fun θ : realPts conj => specR (Nd j.succ θ)) hD
      ((H.β_nonneg j).trans ha.le) hb.le haa hbb hab
  refine ⟨δ, hδ, hδ₀, fun θ => Matrix.of fun i k => P' θ (Pi.single k 1) i, ⟨fun i k => ?_, ?_⟩,
    fun θ hθ => ?_⟩
  · intro θ hθ
    have h1 : DifferentiableAt ℂ (fun θ => P' θ (Pi.single k 1)) θ :=
      (hdiff θ hθ).1.clm_apply (differentiableAt_const _)
    exact (differentiableAt_pi.1 h1 i).differentiableWithinAt
  · refine ⟨C', fun θ hθ i k => ?_⟩
    have h1 : ‖P' θ‖ ≤ C' := by
      have := hDs.norm_P_le ⟨θ, hθ⟩
      simpa using this
    calc ‖P' θ (Pi.single k 1) i‖ ≤ ‖P' θ (Pi.single k 1)‖ := norm_le_pi_norm _ i
      _ ≤ ‖P' θ‖ * ‖(Pi.single k (1 : ℂ) : n → ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C' * 1 := mul_le_mul h1 (spec_norm_single_le k) (norm_nonneg _)
          ((norm_nonneg _).trans h1)
      _ = C' := mul_one _
  · ext i k
    have := (hagree θ hθ (Pi.single k 1)).1
    show P' θ (Pi.single k 1) i = Q j.succ θ i k
    rw [this]
    simp

theorem ext_all (g : Fin (m + 1)) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ Qe : E → Matrix n n ℂ,
      Prop4Hol (strip conj δ) Qe ∧ ∀ θ, conj θ = θ → Qe θ = Q g θ := by
  induction g using Fin.cases with
  | zero =>
    exact ⟨δ₀, H.δ₀_pos, le_rfl, fun _ => 0, Prop4Hol.const 0, fun θ hθ => (H.Q_zero θ hθ).symm⟩
  | succ j => exact H.ext_succ j

/-- The holomorphic extensions of all dichotomy projections on a common strip. -/
theorem ext_common :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ Qe : Fin (m + 1) → E → Matrix n n ℂ,
      ∀ g, Prop4Hol (strip conj δ) (Qe g) ∧ ∀ θ, conj θ = θ → Qe g θ = Q g θ := by
  obtain ⟨δ, hδ, hδ₀, h⟩ := real_common_width (ι := Fin (m + 1)) H.δ₀_pos
    (Q := fun g δ => ∃ Qe : E → Matrix n n ℂ,
      Prop4Hol (strip conj δ) Qe ∧ ∀ θ, conj θ = θ → Qe θ = Q g θ)
    H.ext_all (fun g δ δ' ⟨Qe, h1, h2⟩ _ hle => ⟨Qe, h1.mono (real_strip_mono hle), h2⟩)
  choose Qe hQe using h
  exact ⟨δ, hδ, hδ₀, Qe, hQe⟩

/-- **From the dichotomy spectrum to the spectral projections.** The spectral projections
`P_i = P_i^{ED} - P_{i-1}^{ED}` extend holomorphically to a strip and satisfy the
projection-level hypotheses of Theorem 7 there. -/
theorem toProj :
    ∃ (δ : ℝ) (P : Fin m → E → Matrix n n ℂ), 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ i θ, conj θ = θ → P i θ = Q i.succ θ - Q i.castSucc θ) ∧
      Thm6ProjHyp conj ω F K A P V α β I amin bm r MF δ := by
  obtain ⟨δ, hδ, hδ₀, Qe, hQe⟩ := H.ext_common
  have hsub : strip conj δ ⊆ strip conj δ₀ := real_strip_mono hδ₀
  have hP : ∀ (i : Fin m) (θ : E), conj θ = θ →
      Qe i.succ θ - Qe i.castSucc θ = Q i.succ θ - Q i.castSucc θ := fun i θ hθ => by
    rw [(hQe i.succ).2 θ hθ, (hQe i.castSucc).2 θ hθ]
  have hr : ∀ {θ : E}, conj θ = θ → conj (θ + ω) = θ + ω := fun hθ =>
    spec_real_add H.isConj H.omega hθ
  refine ⟨δ, fun i θ => Qe i.succ θ - Qe i.castSucc θ, hδ, hδ₀, hP, ?_⟩
  exact
  { prop4 :=
      { isConj := H.isConj
        omega := H.omega
        δ₀_pos := hδ
        A_hol := H.A_hol.mono hsub
        P_hol := fun i => (hQe i.succ).1.sub (hQe i.castSucc).1
        V_hol := fun i => (H.V_hol i).mono hsub
        P_mul := fun θ hθ i k => by
          simp only [hP _ θ hθ]; exact H.P_mul hθ i k
        P_sum := fun θ hθ => by
          simp only [hP _ θ hθ]; exact H.P_sum hθ
        P_inv := fun θ hθ i => by
          simp only [hP _ θ hθ, hP _ _ (hr hθ)]; exact H.P_inv hθ i
        V_real := H.V_real
        PV := fun i θ hθ => by simp only [hP _ θ hθ]; exact H.PV i θ hθ
        V_range := fun i θ hθ => by simp only [hP _ θ hθ]; exact H.V_range i θ hθ
        V_indep := H.V_indep }
    r_pos := H.r_pos
    K_holo := H.K_holo.mono hsub
    K_bound := fun θ hθ => H.K_bound θ (hsub hθ)
    F_holo := fun θ hθ => H.F_holo θ (hsub hθ)
    F_bound := fun θ hθ => H.F_bound θ (hsub hθ)
    K_inv := H.K_inv
    F_deriv := H.F_deriv
    α_nonneg := H.α_nonneg
    α_le_β := H.α_le_β
    β_le := H.β_le
    bm_lt_one := H.bm_lt_one
    amin_pos := H.amin_pos
    amin_le := H.amin_le
    amin_attained := H.amin_attained
    I_proper := H.I_proper
    straight := fun i β' hβ' => by
      obtain ⟨C, hC⟩ := H.straight i β' hβ'
      exact ⟨C, fun θ hθ k a b => by simp only [hP _ θ hθ]; exact hC θ hθ k a b⟩
    inverse := fun i hα => by
      obtain ⟨hN, hB⟩ := H.inverse i hα
      refine ⟨Nd i.castSucc, fun θ hθ => ?_, fun α' h0 h1 => ?_⟩
      · simp only [hP _ θ hθ, hP _ _ (hr hθ)]
        exact hN θ hθ
      · obtain ⟨C, hC⟩ := hB α' h0 h1
        exact ⟨C, fun θ hθ k a b => by simp only [hP _ θ hθ]; exact hC θ hθ k a b⟩
    nonres := H.nonres }

end Thm6SpecHyp

end Hyp

end QPFoliation
