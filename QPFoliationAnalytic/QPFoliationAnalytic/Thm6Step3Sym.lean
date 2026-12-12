import QPFoliationAnalytic.Thm6Step3Norms
import QPFoliationAnalytic.Thm6Sym

/-!
# Step 3 of Theorem 7: the ingredients of Step 3 commute with the symmetries

For a symmetry `(γ, φ, J)` of the data (`Thm6Sym`):

* the propagators, hence the adapted norms of Lemma C.2, are equivariant along invariant
  orbits (`propagator_sym`, `adaptedNorm_sym`); in the setting of Theorem 7 this gives
  `|J x|_{γθ} = |x|_θ` on the state space (`stNorm_sym`) and `|J z|_{γθ} = |z|_θ` on the leaf
  space (`lfNorm_sym`, through the equivariance `Thm6Hyp.Λinv_sym` of the inverses
  `Λ_i⁻¹`, `i ∈ I`);
* the local inverse `R(·,θ)⁻¹` of an equivariant `R = polyR σ c` is equivariant
  (`LeafMapHyp.lgInv_polyR_sym`).

These are used in `thm6_step3` to show, by the uniqueness of the Newton–Kantorovich fixed
point, that the exact solution inherits the symmetries of the approximate one.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace QPFoliation

open Set

/-! ## Propagators and adapted norms -/

section Generic

variable {𝕜 Θ X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {τ γ : Θ → Θ} {A : Θ → X →L[𝕜] X} {S : Set Θ} {T : X → X}

/-- If `γ` commutes with `τ` and `A(γθ) T = T A(θ)` on a `τ`-invariant set, the propagators are
intertwined by `T`. -/
theorem propagator_sym (hS : ∀ θ ∈ S, τ θ ∈ S) (hγτ : ∀ θ ∈ S, γ (τ θ) = τ (γ θ))
    (hA : ∀ θ ∈ S, ∀ x, A (γ θ) (T x) = T (A θ x)) :
    ∀ (k : ℕ), ∀ θ ∈ S, ∀ x, propagator τ A (γ θ) k (T x) = T (propagator τ A θ k x) := by
  intro k
  induction k with
  | zero => intro θ _ x; rfl
  | succ k ih =>
    intro θ hθ x
    show propagator τ A (τ (γ θ)) k (A (γ θ) (T x)) = T (propagator τ A (τ θ) k (A θ x))
    rw [hA θ hθ, ← hγτ θ hθ, ih (τ θ) (hS θ hθ)]

/-- The adapted norm is invariant under an isometry `T` intertwining the cocycle. -/
theorem adaptedNorm_sym (hS : ∀ θ ∈ S, τ θ ∈ S) (hγτ : ∀ θ ∈ S, γ (τ θ) = τ (γ θ))
    (hA : ∀ θ ∈ S, ∀ x, A (γ θ) (T x) = T (A θ x)) (hT : ∀ x, ‖T x‖ = ‖x‖) (bt : ℝ) (K : ℕ)
    {θ : Θ} (hθ : θ ∈ S) (x : X) :
    adaptedNorm τ A bt K (γ θ) (T x) = adaptedNorm τ A bt K θ x := by
  unfold adaptedNorm
  congr 1
  funext k
  rw [propagator_sym hS hγτ hA k θ hθ x, hT]

end Generic

/-! ## The setting of Theorem 7 -/

section Setting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
  [∀ i, CompleteSpace (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}
  {γ : E → E} {φ : ℂ →+* ℂ} {J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i}

namespace Thm6Hyp

variable (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) (Hs : Thm6Sym S ω F Λ r γ φ J)
include H Hs

/-- The inverses `Λ_i⁻¹`, `i ∈ I`, are equivariant. -/
theorem Λinv_sym {i : ι} (hi : i ∈ I) {θ : E} (hθ : θ ∈ S) (y : Xb i) :
    Λinv i (γ θ) (J i y) = J i (Λinv i θ y) := by
  have hα : 0 < α i := H.amin_pos.trans_le (H.amin_le i hi)
  have h1 := congrArg (fun T : Xb i →L[ℂ] Xb i => T (J i (Λinv i θ y)))
    (H.Λinv_left i hα (γ θ) (Hs.γ_mem θ hθ))
  have h2 := congrArg (fun T : Xb i →L[ℂ] Xb i => T y) (H.Λinv_right i hα θ hθ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [Hs.Λ_sym i θ hθ, h2] at h1
  exact h1

/-- **Equivariance of the adapted norm on the state space**: `|J x|_{γθ} = |x|_θ`. -/
theorem stNorm_sym (bt : ℝ) (K : ℕ) {θ : E} (hθ : θ ∈ S) (x : ∀ i, Xb i) :
    stNorm ω Λ bt K (γ θ) (symJ J x) = stNorm ω Λ bt K θ x :=
  adaptedNorm_sym (τ := fun θ => θ + ω) (A := stA Λ) (T := symJ J) (fun _ hθ => H.shift' hθ)
    (fun θ _ => Hs.γ_add θ) (fun _ hθ x => Hs.blockDiag_sym hθ x) norm_symJ bt K hθ x

/-- The cocycle `θ ↦ R¹(θ-ω)⁻¹` is equivariant. -/
theorem lfB_sym {θ : E} (hθ : θ ∈ S) (z : LeafSp Xb I) :
    lfB ω Λinv I (γ θ) (symJI I J z) = symJI I J (lfB ω Λinv I θ z) := by
  unfold lfB
  rw [← Hs.γ_sub]
  funext i
  simp [leafDiag, H.Λinv_sym Hs i.2 (H.shift_sub hθ)]

/-- **Equivariance of the adapted norm on the leaf space**: `|J z|_{γθ} = |z|_θ`. -/
theorem lfNorm_sym (αt : ℝ) (K : ℕ) {θ : E} (hθ : θ ∈ S) (z : LeafSp Xb I) :
    lfNorm ω Λinv I αt K (γ θ) (symJI I J z) = lfNorm ω Λinv I αt K θ z :=
  adaptedNorm_sym (τ := fun θ => θ - ω) (A := lfB ω Λinv I) (T := symJI I J)
    (fun _ hθ => H.shift_sub hθ) (fun θ _ => Hs.γ_sub θ) (fun _ hθ z => H.lfB_sym Hs hθ z)
    norm_symJI αt⁻¹ K hθ z

end Thm6Hyp

/-! ## The local inverse of `R` -/

/-- **Equivariance of `R(·,θ)⁻¹`**: if the coefficients of `R = polyR σ c` are equivariant at
`θ`, then `R(·,γθ)⁻¹ ∘ J = J ∘ R(·,θ)⁻¹` (on the whole leaf space: both sides are `0` when there
is no preimage in the ball of radius `lgRin`). -/
theorem LeafMapHyp.lgInv_polyR_sym {σ : ℕ}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    {L Li : E → LeafSp Xb I →L[ℂ] LeafSp Xb I} {MR CLi : ℝ}
    (HL : LeafMapHyp S (polyR σ c) L Li MR CLi) (hγ : ∀ θ ∈ S, γ θ ∈ S) {θ : E} (hθ : θ ∈ S)
    (hc : ∀ j, ∀ m : Fin j → LeafSp Xb I,
      c j (γ θ) (fun s => symJI I J (m s)) = symJI I J (c j θ m)) (u : LeafSp Xb I) :
    lgInv (polyR σ c) (lgRin MR CLi) (symJI I J u) (γ θ)
      = symJI I J (lgInv (polyR σ c) (lgRin MR CLi) u θ) := by
  by_cases h : ∃ z, ‖z‖ < lgRin MR CLi ∧ polyR σ c z θ = u
  · obtain ⟨z, hz, hzu⟩ := h
    rw [HL.lgInv_eq hθ hz hzu]
    exact HL.lgInv_eq (hγ θ hθ) (by rwa [norm_symJI]) (by rw [polyR_sym hc, hzu])
  · have h' : ¬ ∃ z, ‖z‖ < lgRin MR CLi ∧ polyR σ c z (γ θ) = symJI I J u := by
      rintro ⟨z', hz', hzu'⟩
      refine h ⟨symJI I (fun i => (J i).symm) z', by rwa [norm_symJI], ?_⟩
      apply symJI_injective (I := I) (J := J)
      rw [← polyR_sym hc, symJI_symm', hzu']
    unfold lgInv
    rw [dif_neg h, dif_neg h', symJI_zero]

end Setting

end QPFoliation
