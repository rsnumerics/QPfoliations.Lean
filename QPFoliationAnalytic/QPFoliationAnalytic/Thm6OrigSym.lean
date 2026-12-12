import QPFoliationAnalytic.Thm6OrigSetting

/-!
# Symmetries in the original coordinates

`Thm6OrigSym` (defined in `Thm6OrigSetting.lean`) is a symmetry of the data of Theorem 7 in the original coordinates: a phase map `γ`
that preserves every strip and commutes with the rotation, an involutive ring homomorphism `φ`,
a `φ`-semilinear isometry `JX` of the state space and `φ`-semilinear isometries `J i` of the
blocks, such that `F`, the torus `K`, the frame `W` and the blocks `Λ i` are equivariant.
`Thm6OrigSym.toSym` shows that it induces a symmetry of the normalised map `normF ω F K W`, and
`Thm6OrigSym.concl_of_norm` transports the equivariance of a normalised solution back to the
original coordinates.
-/

namespace QPFoliation

open Set

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

variable {conj : E → E} {ω : E} {δ₀ : ℝ} {F : X → E → X} {K : E → X}
  {W : E → (∀ i, Xb i) ≃L[ℂ] X} {Λ : ∀ i, E → Xb i →L[ℂ] Xb i} {γ : E → E} {φ : ℂ →+* ℂ}
  {JX : X ≃ₗᵢ[ℝ] X} {J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i} {rS : ℝ}

theorem sym_strip_mono {δ δ' : ℝ} (h : δ' ≤ δ) : strip conj δ' ⊆ strip conj δ :=
  fun _ hθ => lt_of_lt_of_le hθ h

namespace Thm6OrigSym

variable (H : Thm6OrigSym conj ω δ₀ F K W Λ rS γ φ JX J)
include H

theorem Wsymm_sym {θ : E} (hθ : θ ∈ strip conj δ₀) (x : X) :
    (W (γ θ)).symm (JX x) = symJ J ((W θ).symm x) := by
  have h := H.W_sym θ hθ ((W θ).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [← h, ContinuousLinearEquiv.symm_apply_apply]

/-- The symmetry of the normalised map `normF ω F K W`. -/
theorem toSym (hc : IsConj conj) (hω : conj ω = ω) {δ : ℝ} (hδ : δ ≤ δ₀) {MW : ℝ}
    (hW : ∀ θ ∈ strip conj δ₀, ‖(W θ : (∀ i, Xb i) →L[ℂ] X)‖ ≤ MW) :
    Thm6Sym (strip conj δ) ω (normF ω F K W) Λ (rS / max MW 1) γ φ J where
  φ_invol := H.φ_invol
  J_smul := H.J_smul
  γ_mem := fun θ hθ => H.γ_strip δ θ hθ
  γ_add := H.γ_add
  F_sym := fun θ hθ y hy => by
    have hθ₀ : θ ∈ strip conj δ₀ := sym_strip_mono hδ hθ
    have hθω : θ + ω ∈ strip conj δ₀ := hc.add_mem_strip hθ₀ hω
    have hM : (0 : ℝ) < max MW 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hWy : ‖K θ + W θ y - K θ‖ < rS := by
      rw [add_sub_cancel_left]
      calc ‖W θ y‖ ≤ ‖(W θ : (∀ i, Xb i) →L[ℂ] X)‖ * ‖y‖ :=
            (W θ : (∀ i, Xb i) →L[ℂ] X).le_opNorm y
        _ ≤ max MW 1 * ‖y‖ :=
            mul_le_mul_of_nonneg_right ((hW θ hθ₀).trans (le_max_left _ _)) (norm_nonneg _)
        _ < max MW 1 * (rS / max MW 1) := mul_lt_mul_of_pos_left hy hM
        _ = rS := by field_simp
    unfold normF
    rw [← H.γ_add, H.W_sym θ hθ₀, H.K_sym θ hθ₀, H.K_sym _ hθω, ← map_add,
      H.F_sym θ hθ₀ _ hWy, ← map_sub, H.Wsymm_sym hθω]
  Λ_sym := fun i θ hθ y => H.Λ_sym i θ (sym_strip_mono hδ hθ) y

/-- **Transport of the equivariance** from the normalised coordinates to the original ones. -/
theorem concl_of_norm {I : Finset ι} {δ ρ' ρt' : ℝ} (hδ : δ ≤ δ₀)
    {Ut : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (hy : ∀ θ ∈ strip conj δ, ∀ x, ‖x - K θ‖ < ρ' → ‖(W θ).symm (x - K θ)‖ < ρt')
    (hU : Thm6SymConcl (strip conj δ) I ρt' γ J Ut c) :
    Thm6OrigSymConcl (strip conj δ) K I ρ' γ JX J (fun x θ => Ut ((W θ).symm (x - K θ)) θ) c := by
  refine ⟨fun θ hθ x hx => ?_, hU.2⟩
  have hθ₀ : θ ∈ strip conj δ₀ := sym_strip_mono hδ hθ
  show Ut ((W (γ θ)).symm (JX x - K (γ θ))) (γ θ) = _
  rw [H.K_sym θ hθ₀, ← map_sub, H.Wsymm_sym hθ₀]
  have h := hy θ hθ x hx
  rw [hU.1 θ hθ _ h]

end Thm6OrigSym

end

end QPFoliation
