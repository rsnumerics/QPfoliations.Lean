import Mathlib
import QPFoliation.Dichotomy
import QPFoliation.AdaptedNorms
import QPFoliation.SpectralQuotient

/-!
# The homological equation on multilinear maps (Theorem 7, Step 1; external part of Step 4)

For one index tuple `(i₀; i₁,…,i_j)` the unknown `U^j_{i₀ i₁ ⋯ i_j}(θ)` is a continuous multilinear
map `E_1 × ⋯ × E_j → G` (`G` is the fibre of the block `i₀`, `E_s` the fibre of the block `i_s`;
the index set of the arguments is an arbitrary finite type `ι`). The operator of the paper is
`B(θ) u = Λ_{i₀}(θ)⁻¹ ∘ u ∘ (Λ_{i₁}(θ) ⊗ ⋯ ⊗ Λ_{i_j}(θ))`.

What is proved here:
* `cocycle_Bop`: eq. (FOIL-B-fw-iter);
* `norm_cocycle_Bop_le`: the bound `C_{i₀}⋯C_{i_j} (α̃⁻¹ β̃₁ ⋯ β̃_j)^k` after it;
* `homological_forward`, `homological_inverse`: unique bounded solvability of
  (FOIL-poly-decomp-ext) by the forward resp. the inverse iteration;
* `homological_of_nonResonant`: the same under the non-resonance condition
  (FOIL-non-resonance-1), where the exponential bounds (ED-straight-bound) and
  (ED-inverse-bound) are **hypotheses** (they come from the Sacker–Sell theory, which is not
  formalised);
* `external_component_zero`: the homogeneous equation of Step 4 has only the zero bounded
  solution.

Only *bounded* solutions are treated; analyticity in `θ` is not formalised.
-/

namespace QPFoliation

open Filter Topology

/-! ## Index bookkeeping for the products of Definition 1 -/

section Products

variable {𝕜 Θ X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `Φ(θ,k+1) = A(θ+kω) Φ(θ,k)`. -/
theorem propagator_succ' (τ : Θ → Θ) (A : Θ → X →L[𝕜] X) (θ : Θ) (k : ℕ) :
    propagator τ A θ (k + 1) = (A (τ^[k] θ)).comp (propagator τ A θ k) := by
  induction k generalizing θ with
  | zero => ext x; simp [propagator]
  | succ k ih =>
    calc propagator τ A θ (k + 1 + 1) = (propagator τ A (τ θ) (k + 1)).comp (A θ) := rfl
      _ = ((A (τ^[k] (τ θ))).comp (propagator τ A (τ θ) k)).comp (A θ) := by rw [ih]
      _ = (A (τ^[k + 1] θ)).comp (propagator τ A θ (k + 1)) := rfl

end Products

section RealProducts

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `fwd` (Dichotomy.lean) is the `propagator` (AdaptedNorms.lean) of the underlying maps. -/
theorem fwd_eq_propagator (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) (θ : Θ) (k : ℕ) :
    fwd τ A θ k = propagator τ (fun θ => (A θ : X →L[ℝ] X)) θ k := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih => rw [fwd, propagator, ih]

/-- `A⁻¹(θ) A⁻¹(θ+ω) ⋯ A⁻¹(θ+(k-1)ω)` is the backward product of Definition 1 based at `θ+kω`. -/
theorem cocycle_symm_eq_bwd (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) (θ : Θ) (k : ℕ) :
    cocycle τ (fun θ => ((A θ).symm : X →L[ℝ] X)) θ k = bwd τ A (τ^[k] θ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : τ.symm (τ^[k + 1] θ) = τ^[k] θ := by
      rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
    calc cocycle τ (fun θ => ((A θ).symm : X →L[ℝ] X)) θ (k + 1)
        = (bwd τ A (τ^[k] θ) k).comp ((A (τ^[k] θ)).symm : X →L[ℝ] X) := by rw [cocycle, ih]
      _ = (bwd τ A (τ.symm (τ^[k + 1] θ)) k).comp
            ((A (τ.symm (τ^[k + 1] θ))).symm : X →L[ℝ] X) := by rw [e]
      _ = bwd τ A (τ^[k + 1] θ) (k + 1) := rfl

/-- `A(θ-ω) A(θ-2ω) ⋯ A(θ-kω) = Φ(θ-kω,k)`. -/
theorem cocycle_symm_shift_eq_fwd (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) (θ : Θ) (k : ℕ) :
    cocycle τ.symm (fun θ => (A (τ.symm θ) : X →L[ℝ] X)) θ k = fwd τ A (τ.symm^[k] θ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : τ (τ.symm^[k + 1] θ) = τ.symm^[k] θ := by
      rw [Function.iterate_succ_apply', Equiv.apply_symm_apply]
    calc cocycle τ.symm (fun θ => (A (τ.symm θ) : X →L[ℝ] X)) θ (k + 1)
        = (fwd τ A (τ.symm^[k] θ) k).comp (A (τ.symm (τ.symm^[k] θ)) : X →L[ℝ] X) := by
          rw [cocycle, ih]
      _ = (fwd τ A (τ (τ.symm^[k + 1] θ)) k).comp (A (τ.symm^[k + 1] θ) : X →L[ℝ] X) := by
          rw [e, Function.iterate_succ_apply']
      _ = fwd τ A (τ.symm^[k + 1] θ) (k + 1) := rfl

/-- The propagator of `θ ↦ A(θ-ω)⁻¹` over the inverse rotation is the backward product
`A⁻¹(θ-kω) ⋯ A⁻¹(θ-ω)` of Definition 1. -/
theorem propagator_symm_eq_bwd (τ : Θ ≃ Θ) (A : Θ → X ≃L[ℝ] X) (θ : Θ) (k : ℕ) :
    propagator τ.symm (fun θ => ((A (τ.symm θ)).symm : X →L[ℝ] X)) θ k = bwd τ A θ k := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih => rw [propagator, bwd, ih]

end RealProducts

/-! ## The operator `B` -/

section Bop

variable {ι : Type*} [Fintype ι] {E : ι → Type*} {G : Type*}
  [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `Bop L M u = L ∘ u ∘ (M_1 ⊗ ⋯ ⊗ M_j)` as a bounded operator on the space of continuous
multilinear maps. With `L = Λ_{i₀}(θ)⁻¹`, `M_s = Λ_{i_s}(θ)` this is `B(θ)` of Step 1; with
`L = Λ_{i₀}(θ)`, `M_s = Λ_{i_s}(θ)⁻¹` it is `B(θ)⁻¹`. -/
noncomputable def Bop (L : G →L[ℝ] G) (M : ∀ s, E s →L[ℝ] E s) :
    ContinuousMultilinearMap ℝ E G →L[ℝ] ContinuousMultilinearMap ℝ E G :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ E G G L).comp
    (ContinuousMultilinearMap.compContinuousLinearMapL M)

omit [Fintype ι] in
@[simp]
theorem Bop_apply (L : G →L[ℝ] G) (M : ∀ s, E s →L[ℝ] E s) (u : ContinuousMultilinearMap ℝ E G)
    (m : ∀ s, E s) : Bop L M u m = L (u fun s => M s (m s)) := rfl

omit [Fintype ι] in
theorem Bop_eq (L : G →L[ℝ] G) (M : ∀ s, E s →L[ℝ] E s) (u : ContinuousMultilinearMap ℝ E G) :
    Bop L M u = L.compContinuousMultilinearMap (u.compContinuousLinearMap M) := rfl

/-- `‖L ∘ u ∘ (M_s)‖ ≤ ‖L‖ ‖M_1‖ ⋯ ‖M_j‖ ‖u‖` ("the properties of tensor products"). -/
theorem norm_Bop_le (L : G →L[ℝ] G) (M : ∀ s, E s →L[ℝ] E s) :
    ‖Bop L M‖ ≤ ‖L‖ * ∏ s, ‖M s‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [Bop_eq]
  calc ‖L.compContinuousMultilinearMap (u.compContinuousLinearMap M)‖
      ≤ ‖L‖ * ‖u.compContinuousLinearMap M‖ := L.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖L‖ * (‖u‖ * ∏ s, ‖M s‖) :=
        mul_le_mul_of_nonneg_left (u.norm_compContinuousLinearMap_le M) (norm_nonneg _)
    _ = ‖L‖ * (∏ s, ‖M s‖) * ‖u‖ := by ring

omit [Fintype ι] in
theorem Bop_comp (L L' : G →L[ℝ] G) (M M' : ∀ s, E s →L[ℝ] E s) :
    (Bop L M).comp (Bop L' M') = Bop (L.comp L') fun s => (M' s).comp (M s) := by
  ext u m
  simp

omit [Fintype ι] in
theorem Bop_id :
    Bop (ContinuousLinearMap.id ℝ G) (fun s => ContinuousLinearMap.id ℝ (E s))
      = ContinuousLinearMap.id ℝ (ContinuousMultilinearMap ℝ E G) := by
  ext u m
  simp

variable {Θ : Type*}

/-- **Equation (FOIL-B-fw-iter).** For `B(θ) = Bop (L θ) (M_s θ)`,
`B(θ) B(θ+ω) ⋯ B(θ+(k-1)ω) = Bop (L(θ) ⋯ L(θ+(k-1)ω)) (M_s(θ+(k-1)ω) ⋯ M_s(θ))`. -/
theorem cocycle_Bop (τ : Θ → Θ) (L : Θ → G →L[ℝ] G) (M : ∀ s, Θ → E s →L[ℝ] E s) (θ : Θ)
    (k : ℕ) :
    cocycle τ (fun θ => Bop (L θ) fun s => M s θ) θ k
      = Bop (cocycle τ L θ k) fun s => propagator τ (M s) θ k := by
  induction k with
  | zero => simp only [cocycle, propagator]; exact Bop_id.symm
  | succ k ih =>
    rw [cocycle, ih, Bop_comp]
    simp only [cocycle, propagator_succ']

/-- **The cocycle bound of Step 1.** If `‖L(θ)⋯L(θ+(k-1)ω)‖ ≤ C₀ a^k` and
`‖M_s(θ+(k-1)ω)⋯M_s(θ)‖ ≤ C_s b_s^k` then
`‖B(θ)⋯B(θ+(k-1)ω)‖ ≤ C₀ C_1 ⋯ C_j (a b_1 ⋯ b_j)^k`. -/
theorem norm_cocycle_Bop_le {τ : Θ → Θ} {L : Θ → G →L[ℝ] G} {M : ∀ s, Θ → E s →L[ℝ] E s}
    {C0 a : ℝ} {C b : ι → ℝ} (hL : ∀ θ k, ‖cocycle τ L θ k‖ ≤ C0 * a ^ k)
    (hM : ∀ s θ k, ‖propagator τ (M s) θ k‖ ≤ C s * b s ^ k) (θ : Θ) (k : ℕ) :
    ‖cocycle τ (fun θ => Bop (L θ) fun s => M s θ) θ k‖
      ≤ (C0 * ∏ s, C s) * (a * ∏ s, b s) ^ k := by
  rw [cocycle_Bop]
  have h1 : ∏ s, ‖propagator τ (M s) θ k‖ ≤ ∏ s, C s * b s ^ k :=
    Finset.prod_le_prod₀ (fun s _ => norm_nonneg _) fun s _ => hM s θ k
  calc ‖Bop (cocycle τ L θ k) fun s => propagator τ (M s) θ k‖
      ≤ ‖cocycle τ L θ k‖ * ∏ s, ‖propagator τ (M s) θ k‖ := norm_Bop_le _ _
    _ ≤ (C0 * a ^ k) * ∏ s, C s * b s ^ k :=
        mul_le_mul (hL θ k) h1 (Finset.prod_nonneg fun s _ => norm_nonneg _)
          ((norm_nonneg _).trans (hL θ k))
    _ = (C0 * ∏ s, C s) * (a * ∏ s, b s) ^ k := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]; ring

end Bop

/-! ## Solving the homological equation -/

section Solve

variable {ι : Type*} [Fintype ι] {E : ι → Type*} {G : Type*}
  [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
variable {Θ : Type*}

/-- **Step 1, forward iteration** (alternative `α_{i₀}⁻¹ β_{i₁} ⋯ β_{i_j} < 1`).
Assume
* (ED-inverse-bound) for the block `i₀`: `‖Λ₀⁻¹(θ-kω) ⋯ Λ₀⁻¹(θ-ω)‖ ≤ C₀ α̃^{-k}`,
* (ED-straight-bound) for the blocks `i_s`: `‖Λ_s(θ+(k-1)ω) ⋯ Λ_s(θ)‖ ≤ C_s β̃_s^k`,
* `α̃⁻¹ β̃_1 ⋯ β̃_j < 1`.
Then for every bounded `Γ` the equation (FOIL-poly-decomp-ext)
`Λ₀(θ) u(θ) - u(θ+ω) [Λ_1(θ) ⊗ ⋯ ⊗ Λ_j(θ)] = Γ(θ)` has a unique bounded solution `u`.
(The `Λ_s` need not be invertible.) -/
theorem homological_forward (τ : Θ ≃ Θ) (Λ0 : Θ → G ≃L[ℝ] G) (Λ : ∀ s, Θ → E s →L[ℝ] E s)
    {C0 αt : ℝ} {C βt : ι → ℝ} (hαt : 0 < αt) (hβt : ∀ s, 0 ≤ βt s)
    (h0 : ∀ θ k, ‖bwd τ Λ0 θ k‖ ≤ C0 * (αt ^ k)⁻¹)
    (hs : ∀ s θ k, ‖propagator τ (Λ s) θ k‖ ≤ C s * βt s ^ k)
    (hq : αt⁻¹ * ∏ s, βt s < 1)
    {Γ : Θ → ContinuousMultilinearMap ℝ E G} {MΓ : ℝ} (hΓ : ∀ θ, ‖Γ θ‖ ≤ MΓ) :
    ∃! u : Θ → ContinuousMultilinearMap ℝ E G, (∃ M', ∀ θ, ‖u θ‖ ≤ M') ∧
      ∀ θ, (Λ0 θ : G →L[ℝ] G).compContinuousMultilinearMap (u θ)
        - (u (τ θ)).compContinuousLinearMap (fun s => Λ s θ) = Γ θ := by
  set Linv : Θ → G →L[ℝ] G := fun θ => ((Λ0 θ).symm : G →L[ℝ] G) with hLinv
  have hL : ∀ θ k, ‖cocycle τ Linv θ k‖ ≤ C0 * αt⁻¹ ^ k := by
    intro θ k
    rw [hLinv, cocycle_symm_eq_bwd, inv_pow]
    exact h0 _ k
  have hB := norm_cocycle_Bop_le (τ := τ) (L := Linv) (M := Λ) hL hs
  have hq0 : 0 ≤ αt⁻¹ * ∏ s, βt s :=
    mul_nonneg (inv_pos.mpr hαt).le (Finset.prod_nonneg fun s _ => hβt s)
  have hLinv1 : ∀ θ, ‖Linv θ‖ ≤ C0 * αt⁻¹ := by
    intro θ
    have := hL θ 1
    simpa [cocycle] using this
  have hη : ∀ θ, ‖(Linv θ).compContinuousMultilinearMap (Γ θ)‖ ≤ C0 * αt⁻¹ * MΓ := fun θ =>
    ((Linv θ).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul (hLinv1 θ) (hΓ θ) (norm_nonneg _) ((norm_nonneg _).trans (hLinv1 θ)))
  have key := existsUnique_bounded_solution (τ := τ)
    (B := fun θ => Bop (Linv θ) fun s => Λ s θ) hq0 hq hB hη
  refine (existsUnique_congr fun u => and_congr Iff.rfl (forall_congr' fun θ => ?_)).mp key
  simp only [ContinuousMultilinearMap.ext_iff]
  refine forall_congr' fun m => ?_
  constructor
  · intro h
    have := congrArg (Λ0 θ) h
    simpa [hLinv] using this
  · intro h
    have := congrArg (Λ0 θ).symm h
    simpa [hLinv] using this

/-- **Step 1, inverse iteration** (alternative `β_{i₀}⁻¹ α_{i₁} ⋯ α_{i_j} > 1`). Here all
`Λ_s` are invertible. Assume
* (ED-straight-bound) for the block `i₀`: `‖Λ₀(θ+(k-1)ω) ⋯ Λ₀(θ)‖ ≤ C₀ β̃₀^k`,
* (ED-inverse-bound) for the blocks `i_s`: `‖Λ_s⁻¹(θ-kω) ⋯ Λ_s⁻¹(θ-ω)‖ ≤ C_s α̃_s^{-k}`,
* `β̃₀ α̃_1⁻¹ ⋯ α̃_j⁻¹ < 1` (i.e. `β̃₀⁻¹ α̃_1 ⋯ α̃_j > 1`).
Then for every bounded `Γ` the equation (FOIL-poly-decomp-ext) has a unique bounded solution.
The proof solves `u(θ) - B⁻¹(θ-ω) u(θ-ω) = -B⁻¹(θ-ω) η(θ-ω)`, cf. (FOIL-hom-bw-iter-id). -/
theorem homological_inverse (τ : Θ ≃ Θ) (Λ0 : Θ → G ≃L[ℝ] G) (Λ : ∀ s, Θ → E s ≃L[ℝ] E s)
    {C0 βt0 : ℝ} {C αt : ι → ℝ} (hβt0 : 0 ≤ βt0) (hαt : ∀ s, 0 < αt s)
    (h0 : ∀ θ k, ‖fwd τ Λ0 θ k‖ ≤ C0 * βt0 ^ k)
    (hs : ∀ s θ k, ‖bwd τ (Λ s) θ k‖ ≤ C s * (αt s ^ k)⁻¹)
    (hq : βt0 * ∏ s, (αt s)⁻¹ < 1)
    {Γ : Θ → ContinuousMultilinearMap ℝ E G} {MΓ : ℝ} (hΓ : ∀ θ, ‖Γ θ‖ ≤ MΓ) :
    ∃! u : Θ → ContinuousMultilinearMap ℝ E G, (∃ M', ∀ θ, ‖u θ‖ ≤ M') ∧
      ∀ θ, (Λ0 θ : G →L[ℝ] G).compContinuousMultilinearMap (u θ)
        - (u (τ θ)).compContinuousLinearMap (fun s => (Λ s θ : E s →L[ℝ] E s)) = Γ θ := by
  set L : Θ → G →L[ℝ] G := fun θ => (Λ0 (τ.symm θ) : G →L[ℝ] G) with hLdef
  set M : ∀ s, Θ → E s →L[ℝ] E s := fun s θ => ((Λ s (τ.symm θ)).symm : E s →L[ℝ] E s)
    with hMdef
  have hL : ∀ θ k, ‖cocycle τ.symm L θ k‖ ≤ C0 * βt0 ^ k := by
    intro θ k
    rw [hLdef, cocycle_symm_shift_eq_fwd]
    exact h0 _ k
  have hM : ∀ s θ k, ‖propagator τ.symm (M s) θ k‖ ≤ C s * (αt s)⁻¹ ^ k := by
    intro s θ k
    rw [hMdef, propagator_symm_eq_bwd, inv_pow]
    exact hs s θ k
  have hB := norm_cocycle_Bop_le (τ := τ.symm) (L := L) (M := M) hL hM
  have hq0 : 0 ≤ βt0 * ∏ s, (αt s)⁻¹ :=
    mul_nonneg hβt0 (Finset.prod_nonneg fun s _ => (inv_pos.mpr (hαt s)).le)
  have hM1 : ∀ s θ, ‖M s θ‖ ≤ C s * (αt s)⁻¹ := by
    intro s θ
    have := hM s θ 1
    simpa [propagator] using this
  set η : Θ → ContinuousMultilinearMap ℝ E G :=
    fun θ => -((Γ (τ.symm θ)).compContinuousLinearMap fun s => M s θ) with hηdef
  have hη : ∀ θ, ‖η θ‖ ≤ max MΓ 0 * ∏ s, C s * (αt s)⁻¹ := by
    intro θ
    rw [hηdef, norm_neg]
    refine ((Γ (τ.symm θ)).norm_compContinuousLinearMap_le _).trans ?_
    exact mul_le_mul ((hΓ _).trans (le_max_left _ _))
      (Finset.prod_le_prod₀ (fun s _ => norm_nonneg _) fun s _ => hM1 s θ)
      (Finset.prod_nonneg fun s _ => norm_nonneg _) (le_max_right _ _)
  have key := existsUnique_bounded_solution (τ := τ.symm)
    (B := fun θ => Bop (L θ) fun s => M s θ) hq0 hq hB hη
  refine (existsUnique_congr fun u => and_congr Iff.rfl ?_).mp key
  rw [τ.surjective.forall]
  refine forall_congr' fun θ => ?_
  simp only [ContinuousMultilinearMap.ext_iff]
  constructor
  · intro h m
    have := h fun s => Λ s θ (m s)
    simp only [hηdef, hLdef, hMdef, sub_apply, Bop_apply,
      neg_apply, Equiv.symm_apply_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] at this
    simp only [sub_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe]
    rw [← neg_inj, ← this]
    abel
  · intro h m
    have := h fun s => (Λ s θ).symm (m s)
    simp only [sub_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at this
    simp only [hηdef, hLdef, hMdef, sub_apply, Bop_apply,
      neg_apply, Equiv.symm_apply_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe]
    rw [← this]
    abel

end Solve

/-! ## The choice of `α̃`, `β̃` -/

section Tilde

variable {ι : Type*} [Fintype ι]

/-- If `a⁻¹ b_1 ⋯ b_j < 1` there are `α̃ ∈ (0,a)` and `β̃_s > b_s` with
`α̃⁻¹ β̃_1 ⋯ β̃_j < 1`. -/
theorem exists_tilde_upper {a : ℝ} {b : ι → ℝ} (ha : 0 < a) (hb : ∀ s, 0 ≤ b s)
    (h : a⁻¹ * ∏ s, b s < 1) :
    ∃ (at' : ℝ) (bt : ι → ℝ), 0 < at' ∧ at' < a ∧ (∀ s, b s < bt s) ∧ (∀ s, 0 ≤ bt s) ∧
      at'⁻¹ * ∏ s, bt s < 1 := by
  set f : ℝ → ℝ := fun δ => (a * (1 - δ))⁻¹ * ∏ s, (b s + δ) with hf
  have hcont : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => a * (1 - δ)) 0 := by fun_prop
    refine ContinuousAt.mul (h1.inv₀ (by simpa using ha.ne')) ?_
    exact (continuous_finsetProd _ fun s _ => by fun_prop).continuousAt
  have hf0 : f 0 < 1 := by simpa [hf] using h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds hf0))
  set δ := min ε 1 / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ < 1 := by
    have : min ε 1 ≤ 1 := min_le_right _ _
    rw [hδ]; linarith
  have hδε : δ < ε := by
    have : min ε 1 ≤ ε := min_le_left _ _
    rw [hδ]; linarith
  have hfδ : f δ < 1 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδε)
  refine ⟨a * (1 - δ), fun s => b s + δ, by nlinarith, by nlinarith, fun s => by linarith,
    fun s => by linarith [hb s], hfδ⟩

/-- If `b₀⁻¹ a_1 ⋯ a_j > 1` with all `a_s > 0` there are `β̃₀ > b₀` and `α̃_s ∈ (0,a_s)` with
`β̃₀ α̃_1⁻¹ ⋯ α̃_j⁻¹ < 1`. -/
theorem exists_tilde_lower {b0 : ℝ} {a : ι → ℝ} (ha : ∀ s, 0 < a s)
    (h : 1 < b0⁻¹ * ∏ s, a s) :
    ∃ (bt0 : ℝ) (at' : ι → ℝ), b0 < bt0 ∧ 0 ≤ bt0 ∧ (∀ s, 0 < at' s) ∧ (∀ s, at' s < a s) ∧
      bt0 * ∏ s, (at' s)⁻¹ < 1 := by
  have hprod : 0 < ∏ s, a s := Finset.prod_pos fun s _ => ha s
  have hb0 : 0 < b0 := by
    by_contra hneg
    have : b0⁻¹ ≤ 0 := inv_nonpos.mpr (not_lt.mp hneg)
    nlinarith
  set g : ℝ → ℝ := fun δ => (b0 + δ) * (∏ s, a s * (1 - δ))⁻¹ with hg
  have hcont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => ∏ s, a s * (1 - δ)) 0 :=
      (continuous_finsetProd _ fun s _ => by fun_prop).continuousAt
    have h2 : ContinuousAt (fun δ : ℝ => b0 + δ) 0 := by fun_prop
    exact h2.mul (h1.inv₀ (by simpa using hprod.ne'))
  have hg0 : g 0 < 1 := by
    simp only [hg, add_zero, sub_zero, mul_one]
    rw [← div_eq_mul_inv, div_lt_one hprod]
    rwa [← div_eq_inv_mul, lt_div_iff₀ hb0, one_mul] at h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds hg0))
  set δ := min ε 1 / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ < 1 := by
    have : min ε 1 ≤ 1 := min_le_right _ _
    rw [hδ]; linarith
  have hδε : δ < ε := by
    have : min ε 1 ≤ ε := min_le_left _ _
    rw [hδ]; linarith
  have hgδ : g δ < 1 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδε)
  refine ⟨b0 + δ, fun s => a s * (1 - δ), by linarith, by linarith,
    fun s => mul_pos (ha s) (by linarith), fun s => by nlinarith [ha s], ?_⟩
  rw [Finset.prod_inv_distrib]
  exact hgδ

end Tilde

/-! ## Non-resonance implies solvability -/

section NonResonance

variable {ι' : Type*} {j : ℕ} {E : Fin j → Type*} {G : Type*}
  [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℝ (E s)]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
variable {Θ : Type*}

/-- **Step 1: the non-resonance condition (FOIL-non-resonance-1) implies unique bounded
solvability of (FOIL-poly-decomp-ext).**

`α β : ι' → ℝ` are the ends of the spectral intervals, `i₀` and `i : Fin j → ι'` the index tuple,
`Λ₀` the (invertible) block `Λ_{i₀}` and `Λ s` the block `Λ_{i_s}`.

**Assumed, not proved** (these are the consequences (ED-straight-bound), (ED-inverse-bound) of the
Sacker–Sell spectral theory, stated exactly as in the paper):
* `hstraight0`, `hstraight`: for every `β' > β_i` there is `C` with
  `‖Λ_i(θ+(k-1)ω) ⋯ Λ_i(θ)‖ ≤ C β'^k`;
* `hinv0`: for every `0 < α' < α_{i₀}` there is `C` with
  `‖Λ_{i₀}⁻¹(θ-kω) ⋯ Λ_{i₀}⁻¹(θ-ω)‖ ≤ C α'^{-k}`;
* `hinv`: the same for each block `i_s` with `α_{i_s} ≠ 0` (such a block is invertible; the
  invertible version is `Λe`).

Further hypotheses: `0 < α_{i₀}` (in the paper `i₀ ∈ 𝓘`; without it `NonResonant` is satisfied
only because `0⁻¹ = 0` in Lean), and `0 ≤ α_{i_s} ≤ β_{i_s}`. -/
theorem homological_of_nonResonant (τ : Θ ≃ Θ) {α β : ι' → ℝ} {i0 : ι'} {i : Fin j → ι'}
    (Λ0 : Θ → G ≃L[ℝ] G) (Λ : ∀ s, Θ → E s →L[ℝ] E s)
    (hα0 : 0 < α i0) (hα : ∀ s, 0 ≤ α (i s)) (hαβ : ∀ s, α (i s) ≤ β (i s))
    (hstraight0 : ∀ β', β i0 < β' → ∃ C, ∀ θ k, ‖fwd τ Λ0 θ k‖ ≤ C * β' ^ k)
    (hinv0 : ∀ α', 0 < α' → α' < α i0 → ∃ C, ∀ θ k, ‖bwd τ Λ0 θ k‖ ≤ C * (α' ^ k)⁻¹)
    (hstraight : ∀ s, ∀ β', β (i s) < β' →
      ∃ C, ∀ θ k, ‖propagator τ (Λ s) θ k‖ ≤ C * β' ^ k)
    (hinv : ∀ s, 0 < α (i s) → ∃ Λe : Θ → E s ≃L[ℝ] E s,
      (∀ θ, (Λe θ : E s →L[ℝ] E s) = Λ s θ) ∧
      ∀ α', 0 < α' → α' < α (i s) → ∃ C, ∀ θ k, ‖bwd τ Λe θ k‖ ≤ C * (α' ^ k)⁻¹)
    (hnr : NonResonant α β i0 i)
    {Γ : Θ → ContinuousMultilinearMap ℝ E G} {MΓ : ℝ} (hΓ : ∀ θ, ‖Γ θ‖ ≤ MΓ) :
    ∃! u : Θ → ContinuousMultilinearMap ℝ E G, (∃ M', ∀ θ, ‖u θ‖ ≤ M') ∧
      ∀ θ, (Λ0 θ : G →L[ℝ] G).compContinuousMultilinearMap (u θ)
        - (u (τ θ)).compContinuousLinearMap (fun s => Λ s θ) = Γ θ := by
  rcases (nonResonant_iff i0 i).mp hnr with hup | hlow
  · -- forward iteration
    unfold resUpper at hup
    obtain ⟨at', bt, hat0, hata, hbt, hbt0, hq⟩ :=
      exists_tilde_upper (b := fun s => β (i s)) hα0 (fun s => (hα s).trans (hαβ s)) hup
    obtain ⟨C0, hC0⟩ := hinv0 at' hat0 hata
    choose C hC using fun s => hstraight s (bt s) (hbt s)
    exact homological_forward τ Λ0 Λ hat0 hbt0 hC0 hC hq hΓ
  · -- inverse iteration
    unfold resLower at hlow
    have hpos : ∀ s, 0 < α (i s) := by
      intro s
      rcases (hα s).eq_or_lt with h0 | h0
      · exfalso
        have : ∏ s, α (i s) = 0 := Finset.prod_eq_zero (Finset.mem_univ s) h0.symm
        rw [this, mul_zero] at hlow
        linarith
      · exact h0
    obtain ⟨bt0, at', hbt, hbt0, hat0, hata, hq⟩ :=
      exists_tilde_lower (a := fun s => α (i s)) hpos hlow
    obtain ⟨C0, hC0⟩ := hstraight0 bt0 hbt
    choose Λe hΛe hbound using fun s => hinv s (hpos s)
    choose C hC using fun s => hbound s (at' s) (hat0 s) (hata s)
    have key := homological_inverse τ Λ0 Λe hbt0 hat0 hC0 hC hq hΓ
    simpa only [hΛe] using key

/-- **Step 4, external components.** Under the hypotheses of `homological_of_nonResonant`, a
bounded solution `D` of the homogeneous equation
`Λ_{i₀}(θ) D(θ) = D(θ+ω) [Λ_{i₁}(θ) ⊗ ⋯ ⊗ Λ_{i_j}(θ)]`
(equivalently `D - Λ_{i₀}⁻¹ D(·+ω)[Λ_{i₁} ⊗ ⋯ ⊗ Λ_{i_j}] = 0`) vanishes identically. -/
theorem external_component_zero (τ : Θ ≃ Θ) {α β : ι' → ℝ} {i0 : ι'} {i : Fin j → ι'}
    (Λ0 : Θ → G ≃L[ℝ] G) (Λ : ∀ s, Θ → E s →L[ℝ] E s)
    (hα0 : 0 < α i0) (hα : ∀ s, 0 ≤ α (i s)) (hαβ : ∀ s, α (i s) ≤ β (i s))
    (hstraight0 : ∀ β', β i0 < β' → ∃ C, ∀ θ k, ‖fwd τ Λ0 θ k‖ ≤ C * β' ^ k)
    (hinv0 : ∀ α', 0 < α' → α' < α i0 → ∃ C, ∀ θ k, ‖bwd τ Λ0 θ k‖ ≤ C * (α' ^ k)⁻¹)
    (hstraight : ∀ s, ∀ β', β (i s) < β' →
      ∃ C, ∀ θ k, ‖propagator τ (Λ s) θ k‖ ≤ C * β' ^ k)
    (hinv : ∀ s, 0 < α (i s) → ∃ Λe : Θ → E s ≃L[ℝ] E s,
      (∀ θ, (Λe θ : E s →L[ℝ] E s) = Λ s θ) ∧
      ∀ α', 0 < α' → α' < α (i s) → ∃ C, ∀ θ k, ‖bwd τ Λe θ k‖ ≤ C * (α' ^ k)⁻¹)
    (hnr : NonResonant α β i0 i)
    {D : Θ → ContinuousMultilinearMap ℝ E G} {MD : ℝ} (hD : ∀ θ, ‖D θ‖ ≤ MD)
    (hhom : ∀ θ, (Λ0 θ : G →L[ℝ] G).compContinuousMultilinearMap (D θ)
      = (D (τ θ)).compContinuousLinearMap (fun s => Λ s θ)) :
    ∀ θ, D θ = 0 := by
  obtain ⟨u, -, huniq⟩ := homological_of_nonResonant τ Λ0 Λ hα0 hα hαβ hstraight0 hinv0
    hstraight hinv hnr (Γ := fun _ => 0) (MΓ := 0) (fun _ => by simp)
  have h1 : D = u := huniq D ⟨⟨MD, hD⟩, fun θ => sub_eq_zero.mpr (hhom θ)⟩
  have h2 : (fun _ => 0 : Θ → ContinuousMultilinearMap ℝ E G) = u :=
    huniq _ ⟨⟨0, fun _ => by simp⟩, fun θ => by
      ext m
      simp⟩
  intro θ
  rw [h1, ← h2]

end NonResonance

end QPFoliation
