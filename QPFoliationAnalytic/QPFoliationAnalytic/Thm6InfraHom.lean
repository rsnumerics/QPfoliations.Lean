import Mathlib
import QPFoliation.Homological
import QPFoliationAnalytic.AnalyticLemma3
import QPFoliationAnalytic.Thm6Setting

/-!
# Theorem 7 infrastructure (d): the homological equation, holomorphic version

For one index tuple `(i₀; i₁,…,i_j)` the equation of Step 1 is
`u(θ+ω) ∘ (Λ_{i₁}(θ) ⊗ ⋯ ⊗ Λ_{i_j}(θ)) - Λ_{i₀}(θ) ∘ u(θ) = Γ(θ)`, `θ ∈ S`.

* `homological_holo`: under the hypotheses of `Thm6Hyp`, `0 < α_{i₀}` and the non-resonance
  condition for the tuple, a bounded holomorphic `Γ` gives a bounded holomorphic solution `u`;
* `homological_unique`: a bounded solution of the homogeneous equation vanishes on `S`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace QPFoliation

open Filter Topology Set

/-! ## The operator `u ↦ L ∘ u ∘ (M_s)` over `ℂ` -/

section BopC

variable {κ : Type*} [Fintype κ] {Ef : κ → Type*} {G : Type*}
  [∀ s, NormedAddCommGroup (Ef s)] [∀ s, NormedSpace ℂ (Ef s)]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- `BopC L M u = L ∘ u ∘ (M_1 ⊗ ⋯ ⊗ M_j)` on complex multilinear maps. -/
noncomputable def BopC (L : G →L[ℂ] G) (M : ∀ s, Ef s →L[ℂ] Ef s) :
    ContinuousMultilinearMap ℂ Ef G →L[ℂ] ContinuousMultilinearMap ℂ Ef G :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℂ Ef G G L).comp
    (ContinuousMultilinearMap.compContinuousLinearMapL M)

@[simp]
theorem BopC_apply (L : G →L[ℂ] G) (M : ∀ s, Ef s →L[ℂ] Ef s)
    (u : ContinuousMultilinearMap ℂ Ef G) (m : ∀ s, Ef s) :
    BopC L M u m = L (u fun s => M s (m s)) := rfl

theorem BopC_eq (L : G →L[ℂ] G) (M : ∀ s, Ef s →L[ℂ] Ef s)
    (u : ContinuousMultilinearMap ℂ Ef G) :
    BopC L M u = L.compContinuousMultilinearMap (u.compContinuousLinearMap M) := rfl

theorem norm_BopC_le (L : G →L[ℂ] G) (M : ∀ s, Ef s →L[ℂ] Ef s) :
    ‖BopC L M‖ ≤ ‖L‖ * ∏ s, ‖M s‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [BopC_eq]
  calc ‖L.compContinuousMultilinearMap (u.compContinuousLinearMap M)‖
      ≤ ‖L‖ * ‖u.compContinuousLinearMap M‖ := L.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖L‖ * (‖u‖ * ∏ s, ‖M s‖) :=
        mul_le_mul_of_nonneg_left (u.norm_compContinuousLinearMap_le M) (norm_nonneg _)
    _ = ‖L‖ * (∏ s, ‖M s‖) * ‖u‖ := by ring

theorem BopC_comp (L L' : G →L[ℂ] G) (M M' : ∀ s, Ef s →L[ℂ] Ef s) :
    (BopC L M).comp (BopC L' M') = BopC (L.comp L') fun s => (M' s).comp (M s) := by
  ext u m
  simp

theorem BopC_id :
    BopC (ContinuousLinearMap.id ℂ G) (fun s => ContinuousLinearMap.id ℂ (Ef s))
      = ContinuousLinearMap.id ℂ (ContinuousMultilinearMap ℂ Ef G) := by
  ext u m
  simp

variable {Θ : Type*}

/-- `cocycleC τ L θ k = L(θ) L(τθ) ⋯ L(τ^{k-1}θ)` (complex-linear version of `cocycle`). -/
def cocycleC {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (τ : Θ → Θ) (L : Θ → G →L[ℂ] G) (θ : Θ) : ℕ → G →L[ℂ] G
  | 0 => ContinuousLinearMap.id ℂ G
  | k + 1 => (cocycleC τ L θ k).comp (L (τ^[k] θ))

theorem cocycle_BopC (τ : Θ → Θ) (L : Θ → G →L[ℂ] G) (M : ∀ s, Θ → Ef s →L[ℂ] Ef s) (θ : Θ)
    (k : ℕ) :
    cocycle τ (fun θ => (BopC (L θ) fun s => M s θ).restrictScalars ℝ) θ k
      = (BopC (cocycleC τ L θ k) fun s => propagator τ (M s) θ k).restrictScalars ℝ := by
  induction k with
  | zero =>
    simp only [cocycle, cocycleC, propagator]
    rw [BopC_id]; rfl
  | succ k ih =>
    rw [cocycle, ih, cocycleC]
    ext u m
    simp [propagator_succ']

theorem norm_cocycle_BopC_le {τ : Θ → Θ} {L : Θ → G →L[ℂ] G} {M : ∀ s, Θ → Ef s →L[ℂ] Ef s}
    {C0 a : ℝ} {C b : κ → ℝ} (hL : ∀ θ k, ‖cocycleC τ L θ k‖ ≤ C0 * a ^ k)
    (hM : ∀ s θ k, ‖propagator τ (M s) θ k‖ ≤ C s * b s ^ k) (θ : Θ) (k : ℕ) :
    ‖cocycle τ (fun θ => (BopC (L θ) fun s => M s θ).restrictScalars ℝ) θ k‖
      ≤ (C0 * ∏ s, C s) * (a * ∏ s, b s) ^ k := by
  rw [cocycle_BopC, ContinuousLinearMap.norm_restrictScalars]
  have h1 : ∏ s, ‖propagator τ (M s) θ k‖ ≤ ∏ s, C s * b s ^ k :=
    Finset.prod_le_prod₀ (fun s _ => norm_nonneg _) fun s _ => hM s θ k
  calc ‖BopC (cocycleC τ L θ k) fun s => propagator τ (M s) θ k‖
      ≤ ‖cocycleC τ L θ k‖ * ∏ s, ‖propagator τ (M s) θ k‖ := norm_BopC_le _ _
    _ ≤ (C0 * a ^ k) * ∏ s, C s * b s ^ k :=
        mul_le_mul (hL θ k) h1 (Finset.prod_nonneg fun s _ => norm_nonneg _)
          ((norm_nonneg _).trans (hL θ k))
    _ = (C0 * ∏ s, C s) * (a * ∏ s, b s) ^ k := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]; ring

/-- Semiconjugate base maps give the same propagator. -/
theorem propagator_semiconj {Θ' X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : Θ → Θ) (τ' : Θ' → Θ') (c : Θ → Θ') (hc : ∀ θ, c (τ θ) = τ' (c θ))
    (A : Θ' → X →L[ℂ] X) (θ : Θ) (k : ℕ) :
    propagator τ (fun θ => A (c θ)) θ k = propagator τ' A (c θ) k := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih => rw [propagator, propagator, ih, hc]

/-- `L(θ) L(τθ) ⋯ L(τ^{k-1}θ)` is a propagator for the inverse base map, based at `τ^k θ`. -/
theorem cocycleC_eq_propagator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (τ : Θ ≃ Θ) (L : Θ → X →L[ℂ] X) (θ : Θ) (k : ℕ) :
    cocycleC τ L θ k = propagator τ.symm (fun θ => L (τ.symm θ)) (τ^[k] θ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cocycleC, ih, propagator, Function.iterate_succ_apply', Equiv.symm_apply_apply]

end BopC

/-! ## Holomorphy of the operator family -/

section Holo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {κ : Type*} [Fintype κ] {Ef : κ → Type*} {G : Type*}
  [∀ s, NormedAddCommGroup (Ef s)] [∀ s, NormedSpace ℂ (Ef s)]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem differentiableOn_compCLM {S : Set E} {M : ∀ s, E → Ef s →L[ℂ] Ef s}
    (hM : ∀ s, DifferentiableOn ℂ (M s) S) :
    DifferentiableOn ℂ (fun θ => (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun s => M s θ) : ContinuousMultilinearMap ℂ Ef G →L[ℂ] ContinuousMultilinearMap ℂ Ef G))
      S := by
  have h1 : DifferentiableOn ℂ (fun θ => fun s => M s θ) S := differentiableOn_pi.mpr hM
  classical
  intro θ hθ
  exact (((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ Ef Ef
    G).hasFDerivAt _).differentiableAt.comp_differentiableWithinAt θ (h1 θ hθ))

theorem differentiableOn_BopC {S : Set E} {L : E → G →L[ℂ] G} {M : ∀ s, E → Ef s →L[ℂ] Ef s}
    (hL : DifferentiableOn ℂ L S) (hM : ∀ s, DifferentiableOn ℂ (M s) S) :
    DifferentiableOn ℂ (fun θ => BopC (L θ) fun s => M s θ) S := by
  unfold BopC
  exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℂ Ef G
    G).differentiable.comp_differentiableOn hL).clm_comp (differentiableOn_compCLM hM)

end Holo

/-! ## The homological equation on `S` -/

section Homological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

namespace Thm6Hyp

variable (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF)
include H

/-- The rotation on `S`. -/
abbrev rot : S ≃ S := shiftEquiv ω S H.shift

theorem prop_fwdM (i : ι) (θ : S) (k : ℕ) :
    propagator H.rot (fun θ : S => Λ i θ) θ k = propagator (fun θ => θ + ω) (Λ i) θ k :=
  propagator_semiconj H.rot (fun θ => θ + ω) (fun θ : S => (θ : E)) (fun _ => rfl) (Λ i) θ k

theorem prop_bwdM (i : ι) (θ : S) (k : ℕ) :
    propagator H.rot.symm (fun θ : S => Λinv i ((θ : E) - ω)) θ k
      = propagator (fun θ => θ - ω) (fun θ => Λinv i (θ - ω)) θ k :=
  propagator_semiconj H.rot.symm (fun θ => θ - ω) (fun θ : S => (θ : E)) (fun _ => rfl)
    (fun θ => Λinv i (θ - ω)) θ k

theorem coc_fwdL (i : ι) (θ : S) (k : ℕ) :
    cocycleC H.rot (fun θ : S => Λinv i θ) θ k
      = propagator (fun θ => θ - ω) (fun θ => Λinv i (θ - ω)) ((H.rot^[k] θ : S) : E) k := by
  rw [cocycleC_eq_propagator]
  exact H.prop_bwdM i _ k

theorem coc_bwdL (i : ι) (θ : S) (k : ℕ) :
    cocycleC H.rot.symm (fun θ : S => Λ i ((θ : E) - ω)) θ k
      = propagator (fun θ => θ + ω) (Λ i) ((H.rot.symm^[k] θ : S) : E) k := by
  rw [cocycleC_eq_propagator, ← H.prop_fwdM]
  congr 1
  funext θ'
  simp

theorem iter_mem (θ : S) (k : ℕ) : ((H.rot^[k] θ : S) : E) ∈ S := (H.rot^[k] θ).2

/-- Contraction data for the forward iteration (upper end of the resonance interval `< 1`). -/
theorem fwd_data {j : ℕ} (i0 : ι) (i : Fin j → ι) (hα0 : 0 < α i0)
    (hup : resUpper α β i0 i < 1) :
    ∃ (C q : ℝ), 0 ≤ q ∧ q < 1 ∧ (∀ θ : S, ‖Λinv i0 θ‖ ≤ C) ∧ ∀ (θ : S) (k : ℕ),
      ‖cocycle H.rot (fun θ : S => (BopC (Λinv i0 θ) fun s => Λ (i s) θ).restrictScalars ℝ) θ k‖
        ≤ C * q ^ k := by
  unfold resUpper at hup
  obtain ⟨at', bt, hat0, hata, hbt, hbt0, hq⟩ :=
    exists_tilde_upper (b := fun s => β (i s)) hα0
      (fun s => (H.α_nonneg _).trans (H.α_le_β _)) hup
  obtain ⟨C0, hC0⟩ := H.inverse i0 hα0 at' hat0 hata
  choose C hC using fun s => H.straight (i s) (bt s) (hbt s)
  have hL : ∀ (θ : S) (k : ℕ), ‖cocycleC H.rot (fun θ : S => Λinv i0 θ) θ k‖
      ≤ C0 * (at'⁻¹) ^ k := fun θ k => by
    rw [H.coc_fwdL, inv_pow]; exact hC0 _ (H.iter_mem θ k) k
  have hM : ∀ s (θ : S) (k : ℕ), ‖propagator H.rot (fun θ : S => Λ (i s) θ) θ k‖
      ≤ C s * bt s ^ k := fun s θ k => by
    rw [H.prop_fwdM]; exact hC s θ θ.2 k
  have hq0 : 0 ≤ at'⁻¹ * ∏ s, bt s :=
    mul_nonneg (inv_nonneg.mpr hat0.le) (Finset.prod_nonneg fun s _ => hbt0 s)
  exact ⟨max (C0 * ∏ s, C s) (C0 * at'⁻¹), _, hq0, hq, fun θ => by
    have := hL θ 1
    simp only [cocycleC, Function.iterate_zero, id_eq, pow_one] at this
    rw [ContinuousLinearMap.id_comp] at this
    exact this.trans (le_max_right _ _), fun θ k =>
    (norm_cocycle_BopC_le hL hM θ k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0 _))⟩

/-- Contraction data for the inverse iteration (lower end of the resonance interval `> 1`). -/
theorem bwd_data {j : ℕ} (i0 : ι) (i : Fin j → ι) (hα0 : 0 < α i0)
    (hlow : 1 < resLower α β i0 i) :
    ∃ (C q : ℝ) (D : Fin j → ℝ), 0 ≤ q ∧ q < 1 ∧ (∀ s, 0 < α (i s)) ∧
      (∀ s (θ : S), ‖Λinv (i s) ((θ : E) - ω)‖ ≤ D s) ∧ ∀ (θ : S) (k : ℕ),
      ‖cocycle H.rot.symm (fun θ : S => (BopC (Λ i0 ((θ : E) - ω))
          fun s => Λinv (i s) ((θ : E) - ω)).restrictScalars ℝ) θ k‖ ≤ C * q ^ k := by
  unfold resLower at hlow
  have hpos : ∀ s, 0 < α (i s) := fun s => by
    rcases (H.α_nonneg (i s)).eq_or_lt with h | h
    · exfalso
      have : ∏ s, α (i s) = 0 := Finset.prod_eq_zero (Finset.mem_univ s) h.symm
      rw [this, mul_zero] at hlow
      linarith
    · exact h
  obtain ⟨bt0, at', hb0, hbt0, hat0, hata, hq⟩ :=
    exists_tilde_lower (b0 := β i0) (a := fun s => α (i s)) hpos hlow
  obtain ⟨C0, hC0⟩ := H.straight i0 bt0 hb0
  choose C hC using fun s => H.inverse (i s) (hpos s) (at' s) (hat0 s) (hata s)
  have hL : ∀ (θ : S) (k : ℕ), ‖cocycleC H.rot.symm (fun θ : S => Λ i0 ((θ : E) - ω)) θ k‖
      ≤ C0 * bt0 ^ k := fun θ k => by
    rw [H.coc_bwdL]; exact hC0 _ (H.rot.symm^[k] θ).2 k
  have hM : ∀ s (θ : S) (k : ℕ),
      ‖propagator H.rot.symm (fun θ : S => Λinv (i s) ((θ : E) - ω)) θ k‖
      ≤ C s * ((at' s)⁻¹) ^ k := fun s θ k => by
    rw [H.prop_bwdM, inv_pow]; exact hC s θ θ.2 k
  have hq0 : 0 ≤ bt0 * ∏ s, (at' s)⁻¹ :=
    mul_nonneg hbt0 (Finset.prod_nonneg fun s _ => inv_nonneg.mpr (hat0 s).le)
  refine ⟨_, _, fun s => C s * (at' s)⁻¹, hq0, hq, hpos, fun s θ => ?_,
    fun θ k => norm_cocycle_BopC_le hL hM θ k⟩
  have := hM s θ 1
  simp only [propagator, pow_one] at this
  rw [ContinuousLinearMap.id_comp] at this
  exact this

variable [∀ i, CompleteSpace (Xb i)]

/-- **Homological equation, holomorphic version.** For a tuple `(i₀; i₁,…,i_j)` with
`0 < α_{i₀}` that satisfies the non-resonance condition, and `Γ` holomorphic and bounded on `S`,
there is a holomorphic bounded `u` with
`u(θ+ω) ∘ (Λ_{i₁}(θ) ⊗ ⋯ ⊗ Λ_{i_j}(θ)) - Λ_{i₀}(θ) ∘ u(θ) = Γ(θ)` on `S`. -/
theorem homological_holo (hΛ : ∀ i, DifferentiableOn ℂ (Λ i) S) {j : ℕ} (i0 : ι)
    (i : Fin j → ι) (hα0 : 0 < α i0) (hnr : NonResonant α β i0 i)
    {Γ : E → ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0)}
    (hΓ : DifferentiableOn ℂ Γ S) {MΓ : ℝ} (hΓb : ∀ θ ∈ S, ‖Γ θ‖ ≤ MΓ) :
    ∃ u : E → ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0),
      DifferentiableOn ℂ u S ∧ (∃ M, ∀ θ ∈ S, ‖u θ‖ ≤ M) ∧
      ∀ θ ∈ S, (u (θ + ω)).compContinuousLinearMap (fun s => Λ (i s) θ)
        - (Λ i0 θ).compContinuousMultilinearMap (u θ) = Γ θ := by
  have hsub : MapsTo (fun θ : E => θ - ω) S S := fun θ hθ => (H.shift _).mpr (by simpa using hθ)
  have hsubd : DifferentiableOn ℂ (fun θ : E => θ - ω) S :=
    (differentiable_id.sub_const ω).differentiableOn
  have haddd : DifferentiableOn ℂ (fun θ : E => θ + ω) S :=
    (differentiable_id.add_const ω).differentiableOn
  rcases (nonResonant_iff i0 i).mp hnr with hup | hlow
  · -- forward iteration
    obtain ⟨C, q, hq0, hq, hLb, hBd⟩ := H.fwd_data i0 i hα0 hup
    set Bc : E → ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) :=
      fun θ => BopC (Λinv i0 θ) fun s => Λ (i s) θ with hBc
    set ηc : E → ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) :=
      fun θ => -((Λinv i0 θ).compContinuousMultilinearMap (Γ θ)) with hηc
    have hB : DifferentiableOn ℂ Bc S :=
      differentiableOn_BopC (H.Λinv_holo i0 hα0) fun s => hΛ (i s)
    have hη : DifferentiableOn ℂ ηc S :=
      (((ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun s => Xb (i s)) (Xb i0)
        (Xb i0)).differentiable.comp_differentiableOn (H.Λinv_holo i0 hα0)).clm_apply hΓ).neg
    have hηb : ∀ θ : S, ‖ηc θ‖ ≤ C * max MΓ 0 := fun θ => by
      rw [hηc]; simp only [norm_neg]
      exact ((Λinv i0 θ).norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul (hLb θ) ((hΓb θ θ.2).trans (le_max_left _ _)) (norm_nonneg _)
          ((norm_nonneg _).trans (hLb θ)))
    set u0 := seriesSol H.rot (fun θ : S => (Bc θ).restrictScalars ℝ) (fun θ : S => ηc θ)
      with hu0
    have hol : HolOn S u0 :=
      seriesSol_holOn H.isOpen H.rot (σ := fun θ => θ + ω) (fun _ => rfl) haddd hB hη hq0 hq
        hBd hηb
    refine ⟨ext0 S u0, hol, ⟨C * (C * max MΓ 0) * (1 - q)⁻¹, fun θ hθ => ?_⟩, fun θ hθ => ?_⟩
    · rw [ext0_of_mem S u0 hθ]
      exact seriesSol_bound hq0 hq hBd hηb ⟨θ, hθ⟩
    · have hθ' : θ + ω ∈ S := (H.shift θ).mp hθ
      rw [ext0_of_mem S u0 hθ, ext0_of_mem S u0 hθ']
      have hs := seriesSol_spec hq0 hq hBd hηb (⟨θ, hθ⟩ : S)
      rw [← hu0] at hs
      ext m
      have hs' := congrArg (fun v : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) =>
        Λ i0 θ (v m)) hs
      have hR := fun y => congrArg (fun T : Xb i0 →L[ℂ] Xb i0 => T y) (H.Λinv_right i0 hα0 θ hθ)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hR
      simp only [hBc, hηc, ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.neg_apply,
        ContinuousLinearMap.coe_restrictScalars', BopC_apply,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, map_sub,
        map_neg, hR] at hs'
      simp only [ContinuousMultilinearMap.sub_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
      have e : H.rot ⟨θ, hθ⟩ = ⟨θ + ω, hθ'⟩ := rfl
      rw [e] at hs'
      rw [← neg_sub, hs', neg_neg]
  · -- inverse iteration
    obtain ⟨C, q, D, hq0, hq, hpos, hDb, hBd⟩ := H.bwd_data i0 i hα0 hlow
    set Bc : E → ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) :=
      fun θ => BopC (Λ i0 (θ - ω)) fun s => Λinv (i s) (θ - ω) with hBc
    set ηc : E → ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) :=
      fun θ => (Γ (θ - ω)).compContinuousLinearMap fun s => Λinv (i s) (θ - ω) with hηc
    have hΛs : DifferentiableOn ℂ (fun θ => Λ i0 (θ - ω)) S := (hΛ i0).comp hsubd hsub
    have hΛis : ∀ s, DifferentiableOn ℂ (fun θ => Λinv (i s) (θ - ω)) S :=
      fun s => (H.Λinv_holo (i s) (hpos s)).comp hsubd hsub
    have hB : DifferentiableOn ℂ Bc S := differentiableOn_BopC hΛs hΛis
    have hη : DifferentiableOn ℂ ηc S :=
      (differentiableOn_compCLM hΛis).clm_apply (hΓ.comp hsubd hsub)
    have hηb : ∀ θ : S, ‖ηc θ‖ ≤ max MΓ 0 * ∏ s, D s := fun θ => by
      rw [hηc]
      refine ((Γ ((θ : E) - ω)).norm_compContinuousLinearMap_le _).trans ?_
      exact mul_le_mul ((hΓb _ (hsub θ.2)).trans (le_max_left _ _))
        (Finset.prod_le_prod₀ (fun s _ => norm_nonneg _) fun s _ => hDb s θ)
        (Finset.prod_nonneg fun s _ => norm_nonneg _) (le_max_right _ _)
    set u0 := seriesSol H.rot.symm (fun θ : S => (Bc θ).restrictScalars ℝ) (fun θ : S => ηc θ)
      with hu0
    have hol : HolOn S u0 :=
      seriesSol_holOn H.isOpen H.rot.symm (σ := fun θ => θ - ω) (fun _ => rfl) hsubd hB hη hq0 hq
        hBd hηb
    refine ⟨ext0 S u0, hol, ⟨C * (max MΓ 0 * ∏ s, D s) * (1 - q)⁻¹, fun θ hθ => ?_⟩,
      fun θ hθ => ?_⟩
    · rw [ext0_of_mem S u0 hθ]
      exact seriesSol_bound hq0 hq hBd hηb ⟨θ, hθ⟩
    · have hθ' : θ + ω ∈ S := (H.shift θ).mp hθ
      rw [ext0_of_mem S u0 hθ, ext0_of_mem S u0 hθ']
      have hs := seriesSol_spec hq0 hq hBd hηb (⟨θ + ω, hθ'⟩ : S)
      rw [← hu0] at hs
      have e : H.rot.symm ⟨θ + ω, hθ'⟩ = ⟨θ, hθ⟩ := by
        apply Subtype.ext; simp
      rw [e] at hs
      ext m
      have hs' := congrArg (fun v : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) =>
        v fun s => Λ (i s) θ (m s)) hs
      have hLft := fun s y => congrArg (fun T : Xb (i s) →L[ℂ] Xb (i s) => T y)
        (H.Λinv_left (i s) (hpos s) θ hθ)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hLft
      simp only [hBc, hηc, ContinuousMultilinearMap.sub_apply,
        ContinuousLinearMap.coe_restrictScalars', BopC_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, add_sub_cancel_right, hLft]
        at hs'
      simpa using hs'

/-- **Uniqueness for the homogeneous homological equation.** A bounded solution of
`v(θ+ω) ∘ (Λ_{i₁}(θ) ⊗ ⋯ ⊗ Λ_{i_j}(θ)) = Λ_{i₀}(θ) ∘ v(θ)` on `S` vanishes on `S`
(no regularity of `v` is needed). -/
theorem homological_unique {j : ℕ} (i0 : ι) (i : Fin j → ι) (hα0 : 0 < α i0)
    (hnr : NonResonant α β i0 i)
    {v : E → ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0)} {M : ℝ}
    (hv : ∀ θ ∈ S, ‖v θ‖ ≤ M)
    (h : ∀ θ ∈ S, (v (θ + ω)).compContinuousLinearMap (fun s => Λ (i s) θ)
      = (Λ i0 θ).compContinuousMultilinearMap (v θ)) :
    ∀ θ ∈ S, v θ = 0 := by
  intro θ hθ
  rcases (nonResonant_iff i0 i).mp hnr with hup | hlow
  · obtain ⟨C, q, hq0, hq, hLb, hBd⟩ := H.fwd_data i0 i hα0 hup
    refine homogeneous_eq_zero (v := fun θ : S => v θ) hq0 hq hBd (fun θ => hv θ θ.2)
      (fun θ => ?_) ⟨θ, hθ⟩
    ext m
    have h1 := congrArg (fun w : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) =>
      Λinv i0 θ (w m)) (h θ θ.2)
    have hL := fun y => congrArg (fun T : Xb i0 →L[ℂ] Xb i0 => T y) (H.Λinv_left i0 hα0 θ θ.2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hL
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hL] at h1
    simp only [ContinuousLinearMap.coe_restrictScalars', BopC_apply]
    exact h1.symm
  · obtain ⟨C, q, D, hq0, hq, hpos, hDb, hBd⟩ := H.bwd_data i0 i hα0 hlow
    refine homogeneous_eq_zero (v := fun θ : S => v θ) hq0 hq hBd (fun θ => hv θ θ.2)
      (fun θ => ?_) ⟨θ, hθ⟩
    have hm : (θ : E) - ω ∈ S := (H.shift _).mpr (by simp)
    ext m
    have h1 := congrArg (fun w : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) =>
      w fun s => Λinv (i s) ((θ : E) - ω) (m s)) (h _ hm)
    have hR := fun s y => congrArg (fun T : Xb (i s) →L[ℂ] Xb (i s) => T y)
      (H.Λinv_right (i s) (hpos s) _ hm)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hR
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hR,
      sub_add_cancel] at h1
    simp only [ContinuousLinearMap.coe_restrictScalars', BopC_apply]
    exact h1

end Thm6Hyp

end Homological

end QPFoliation
