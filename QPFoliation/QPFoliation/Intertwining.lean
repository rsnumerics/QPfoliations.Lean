import Mathlib
import QPFoliation.AdaptedNorms

/-!
# Proposition C.3 (vector fields): the intertwining relation and its consequences

Paper: appendix "Technical lemmas", Proposition C.3 (`prop:flows`), proof sketch
(lines ~1810–1825 of the original numbering).

* `intertwining_of_commute` : the relation
  `A_s(θ+ω) A(θ) = A(θ+sω_f) A_s(θ)` from the chain rule;
* `intertwine_propagator` : the iterated relation `J(θ+kω) Φ(θ,k) = Φ'(Sθ,k) J(θ)`;
* `fwdGrowth`, `bwdGrowth` : subspaces characterised by forward / backward growth of the
  propagator, and the theorems that an intertwining map with uniformly bounded (inverse) maps them
  into (onto) each other;
* `ker_comp_of_image_eq` : the conclusion `ker D₁U_s(K(θ),θ) = ker U¹(θ)` drawn in the paper.

`Θ` is an arbitrary type, `τ` plays the role of `θ ↦ θ + ω` and `S` of `θ ↦ θ + s ω_f`.
No analyticity and no dichotomy theory is used; in particular it is **not** proved here that the
spectral bundles `E_j` *are* characterised by growth (that is Sacker–Sell theory). See the
docstrings of `image_fwdGrowth_eq` and `image_bwdGrowth_eq` for the hypotheses that the paper's
one-line argument silently uses.
-/

namespace QPFoliation

section ChainRule

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Proposition C.3, intertwining relation.** Let `F(·,θ)` be the time-`Δt` map and
`G(·,θ) = φ_s(·,θ)`, and assume

* the torus is invariant under both: `K(θ+ω) = F(K(θ),θ)` and `φ_s(K(θ),θ) = K(θ+sω_f)`;
* the skew products commute: `φ_s(F(x,θ),θ+ω) = F(φ_s(x,θ),θ+sω_f)` (for all `x`; it would
  suffice near the torus);
* `A(θ) = D₁F(K(θ),θ)` and `A_s(θ) = D₁φ_s(K(θ),θ)` exist as Fréchet derivatives.

Then `A_s(θ+ω) A(θ) = A(θ+sω_f) A_s(θ)`. (The commutation `S ∘ τ = τ ∘ S` of the two rotations is
implicit in the commutation hypothesis and is not needed separately.) -/
theorem intertwining_of_commute {τ S : Θ → Θ} {F G : X → Θ → X} {K : Θ → X}
    {A As : Θ → X →L[ℝ] X}
    (hK : ∀ θ, K (τ θ) = F (K θ) θ) (hKG : ∀ θ, G (K θ) θ = K (S θ))
    (hcomm : ∀ x θ, G (F x θ) (τ θ) = F (G x θ) (S θ))
    (hA : ∀ θ, HasFDerivAt (fun x => F x θ) (A θ) (K θ))
    (hAs : ∀ θ, HasFDerivAt (fun x => G x θ) (As θ) (K θ)) (θ : Θ) :
    (As (τ θ)).comp (A θ) = (A (S θ)).comp (As θ) := by
  have h1 : HasFDerivAt (fun x => G (F x θ) (τ θ)) ((As (τ θ)).comp (A θ)) (K θ) := by
    have hg : HasFDerivAt (fun y => G y (τ θ)) (As (τ θ)) (F (K θ) θ) := by
      rw [← hK]; exact hAs (τ θ)
    exact hg.comp (K θ) (hA θ)
  have h2 : HasFDerivAt (fun x => F (G x θ) (S θ)) ((A (S θ)).comp (As θ)) (K θ) := by
    have hf : HasFDerivAt (fun y => F y (S θ)) (A (S θ)) (G (K θ) θ) := by
      rw [hKG]; exact hA (S θ)
    exact hf.comp (K θ) (hAs θ)
  have e : (fun x => G (F x θ) (τ θ)) = fun x => F (G x θ) (S θ) := funext fun x => hcomm x θ
  rw [e] at h1
  exact h1.unique h2

end ChainRule

section Growth

variable {𝕜 Θ Θ' X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- If `J(θ+ω) A(θ) = A'(Sθ) J(θ)` and `S(θ+ω) = S(θ)+ω'`, then for all `k`
`J(θ+kω) Φ_A(θ,k) = Φ_{A'}(Sθ,k) J(θ)`. -/
theorem intertwine_propagator {τ : Θ → Θ} {τ' : Θ' → Θ'} {S : Θ → Θ'}
    {A : Θ → X →L[𝕜] X} {A' : Θ' → Y →L[𝕜] Y} {J : Θ → X →L[𝕜] Y}
    (hS : ∀ θ, S (τ θ) = τ' (S θ))
    (hJ : ∀ θ, (J (τ θ)).comp (A θ) = (A' (S θ)).comp (J θ)) (θ : Θ) (k : ℕ) :
    (J (τ^[k] θ)).comp (propagator τ A θ k) = (propagator τ' A' (S θ) k).comp (J θ) := by
  induction k generalizing θ with
  | zero => ext x; simp [propagator]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    show (J (τ^[k] (τ θ))).comp ((propagator τ A (τ θ) k).comp (A θ))
      = ((propagator τ' A' (τ' (S θ)) k).comp (A' (S θ))).comp (J θ)
    rw [← ContinuousLinearMap.comp_assoc, ih (τ θ), hS, ContinuousLinearMap.comp_assoc, hJ,
      ContinuousLinearMap.comp_assoc]

/-- The set of vectors whose forward orbit under the cocycle grows at most like `a^k`:
`{x | ∃ C, ∀ k ≥ 0, |Φ(θ,k) x| ≤ C a^k}`. (For a dichotomy with projection `P` and rate `a` in a
resolvent interval, this is `rng P(θ)`; that identification is not proved here.) -/
def fwdGrowth (τ : Θ → Θ) (A : Θ → X →L[𝕜] X) (a : ℝ) (θ : Θ) : Set X :=
  {x | ∃ C : ℝ, ∀ k : ℕ, ‖propagator τ A θ k x‖ ≤ C * a ^ k}

/-- The set of vectors that have, for every `k`, a `k`-th preimage along the cocycle of size at
most `C a^k`: `{x | ∃ C, ∀ k, ∃ y, Φ(θ-kω,k) y = x ∧ |y| ≤ C a^k}`. (For a dichotomy this is
`ker P(θ)` with `a = α⁻¹`; that identification is not proved here.) -/
def bwdGrowth (τ : Θ ≃ Θ) (A : Θ → X →L[𝕜] X) (a : ℝ) (θ : Θ) : Set X :=
  {x | ∃ C : ℝ, ∀ k : ℕ, ∃ y, propagator τ A (τ.symm^[k] θ) k y = x ∧ ‖y‖ ≤ C * a ^ k}

variable {τ : Θ → Θ} {τ' : Θ' → Θ'} {S : Θ → Θ'} {a : ℝ}
  {A : Θ → X →L[𝕜] X} {A' : Θ' → Y →L[𝕜] Y} {J : Θ → X →L[𝕜] Y}

/-- **Proposition C.3, "maps the bundles into each other" (forward-growth part).**
A uniformly bounded intertwining map sends the forward-growth set at `θ` into the one at `Sθ`.
Hypotheses: `S ∘ τ = τ' ∘ S`, the intertwining relation, and `sup_θ ‖J(θ)‖ ≤ M`. -/
theorem image_fwdGrowth_subset (hS : ∀ θ, S (τ θ) = τ' (S θ))
    (hJ : ∀ θ, (J (τ θ)).comp (A θ) = (A' (S θ)).comp (J θ)) {M : ℝ} (hM : ∀ θ, ‖J θ‖ ≤ M)
    (θ : Θ) : J θ '' fwdGrowth τ A a θ ⊆ fwdGrowth τ' A' a (S θ) := by
  rintro _ ⟨x, ⟨C, hC⟩, rfl⟩
  refine ⟨M * C, fun k => ?_⟩
  have h := congrArg (fun L : X →L[𝕜] Y => L x) (intertwine_propagator hS hJ θ k)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [← h]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM θ)
  calc ‖J (τ^[k] θ) (propagator τ A θ k x)‖ ≤ ‖J (τ^[k] θ)‖ * ‖propagator τ A θ k x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * (C * a ^ k) := mul_le_mul (hM _) (hC k) (norm_nonneg _) hM0
    _ = M * C * a ^ k := by ring

/-- **Proposition C.3, "onto" (forward-growth part).** If in addition `J(θ)` has a two-sided
inverse `Jinv(θ)` with `sup_θ ‖Jinv(θ)‖ ≤ M'`, then `J(θ)` maps the forward-growth set at `θ`
**onto** the one at `Sθ`.

Hypotheses that the paper's sentence "hence it maps the dichotomy bundles … onto …" uses without
stating them: (1) `A_s` and `A_s⁻¹` are bounded uniformly in `θ` (true on the compact torus by
continuity); (2) forward growth characterises only the nested bundles `rng P_i^{ED}
= E_1 ⊕ ⋯ ⊕ E_i`, not the individual spectral bundles `E_j`, `j > 1`; for those one also needs the
backward statement `image_bwdGrowth_eq`. -/
theorem image_fwdGrowth_eq (hS : ∀ θ, S (τ θ) = τ' (S θ))
    (hJ : ∀ θ, (J (τ θ)).comp (A θ) = (A' (S θ)).comp (J θ)) {M : ℝ} (hM : ∀ θ, ‖J θ‖ ≤ M)
    {Jinv : Θ → Y →L[𝕜] X} (hl : ∀ θ x, Jinv θ (J θ x) = x) (hr : ∀ θ y, J θ (Jinv θ y) = y)
    {M' : ℝ} (hM' : ∀ θ, ‖Jinv θ‖ ≤ M') (θ : Θ) :
    J θ '' fwdGrowth τ A a θ = fwdGrowth τ' A' a (S θ) := by
  refine (image_fwdGrowth_subset hS hJ hM θ).antisymm ?_
  rintro y ⟨C, hC⟩
  refine ⟨Jinv θ y, ⟨M' * C, fun k => ?_⟩, hr θ y⟩
  have h := congrArg (fun L : X →L[𝕜] Y => L (Jinv θ y)) (intertwine_propagator hS hJ θ k)
  simp only [ContinuousLinearMap.comp_apply, hr] at h
  have e : propagator τ A θ k (Jinv θ y) = Jinv (τ^[k] θ) (propagator τ' A' (S θ) k y) := by
    rw [← h, hl]
  rw [e]
  have hM0 : 0 ≤ M' := (norm_nonneg _).trans (hM' θ)
  calc ‖Jinv (τ^[k] θ) (propagator τ' A' (S θ) k y)‖
      ≤ ‖Jinv (τ^[k] θ)‖ * ‖propagator τ' A' (S θ) k y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M' * (C * a ^ k) := mul_le_mul (hM' _) (hC k) (norm_nonneg _) hM0
    _ = M' * C * a ^ k := by ring

end Growth

section Backward

variable {𝕜 Θ Θ' X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {τ : Θ ≃ Θ} {τ' : Θ' ≃ Θ'} {S : Θ → Θ'}
  {A : Θ → X →L[𝕜] X} {A' : Θ' → Y →L[𝕜] Y} {J : Θ → X →L[𝕜] Y} {a : ℝ}

theorem semiconj_symm_iterate (hS : ∀ θ, S (τ θ) = τ' (S θ)) (θ : Θ) (k : ℕ) :
    S (τ.symm^[k] θ) = τ'.symm^[k] (S θ) := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    rw [Equiv.eq_symm_apply, ← hS, Equiv.apply_symm_apply]

theorem iterate_iterate_symm (θ : Θ) (k : ℕ) : τ^[k] (τ.symm^[k] θ) = θ :=
  (Function.LeftInverse.iterate τ.apply_symm_apply k) θ

/-- A uniformly bounded intertwining map sends the backward-growth set at `θ` into the one at
`Sθ`. -/
theorem image_bwdGrowth_subset (hS : ∀ θ, S (τ θ) = τ' (S θ))
    (hJ : ∀ θ, (J (τ θ)).comp (A θ) = (A' (S θ)).comp (J θ)) {M : ℝ} (hM : ∀ θ, ‖J θ‖ ≤ M)
    (θ : Θ) : J θ '' bwdGrowth τ A a θ ⊆ bwdGrowth τ' A' a (S θ) := by
  rintro _ ⟨x, ⟨C, hC⟩, rfl⟩
  refine ⟨M * C, fun k => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hC k
  refine ⟨J (τ.symm^[k] θ) y, ?_, ?_⟩
  · have h := congrArg (fun L : X →L[𝕜] Y => L y)
      (intertwine_propagator (τ := τ) (τ' := τ') hS hJ (τ.symm^[k] θ) k)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [← semiconj_symm_iterate hS, ← h, iterate_iterate_symm, hy]
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM θ)
    calc ‖J (τ.symm^[k] θ) y‖ ≤ ‖J (τ.symm^[k] θ)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * (C * a ^ k) := mul_le_mul (hM _) hyb (norm_nonneg _) hM0
      _ = M * C * a ^ k := by ring

/-- **Proposition C.3, "onto" (backward-growth part).** With a uniformly bounded two-sided
inverse, `J(θ)` maps the backward-growth set at `θ` onto the one at `Sθ`. Together with
`image_fwdGrowth_eq` this gives `J(θ) E_j(θ) = E_j(Sθ)` for every bundle of the form
`E_j = fwdGrowth b ∩ bwdGrowth a⁻¹` (see `image_inter_growth_eq`). -/
theorem image_bwdGrowth_eq (hS : ∀ θ, S (τ θ) = τ' (S θ))
    (hJ : ∀ θ, (J (τ θ)).comp (A θ) = (A' (S θ)).comp (J θ)) {M : ℝ} (hM : ∀ θ, ‖J θ‖ ≤ M)
    {Jinv : Θ → Y →L[𝕜] X} (hl : ∀ θ x, Jinv θ (J θ x) = x) (hr : ∀ θ y, J θ (Jinv θ y) = y)
    {M' : ℝ} (hM' : ∀ θ, ‖Jinv θ‖ ≤ M') (θ : Θ) :
    J θ '' bwdGrowth τ A a θ = bwdGrowth τ' A' a (S θ) := by
  refine (image_bwdGrowth_subset hS hJ hM θ).antisymm ?_
  rintro y ⟨C, hC⟩
  refine ⟨Jinv θ y, ⟨M' * C, fun k => ?_⟩, hr θ y⟩
  obtain ⟨z, hz, hzb⟩ := hC k
  refine ⟨Jinv (τ.symm^[k] θ) z, ?_, ?_⟩
  · have h := congrArg (fun L : X →L[𝕜] Y => L (Jinv (τ.symm^[k] θ) z))
      (intertwine_propagator (τ := τ) (τ' := τ') hS hJ (τ.symm^[k] θ) k)
    simp only [ContinuousLinearMap.comp_apply, hr] at h
    rw [iterate_iterate_symm, semiconj_symm_iterate hS, hz] at h
    rw [← hl θ (propagator τ A (τ.symm^[k] θ) k (Jinv (τ.symm^[k] θ) z)), h]
  · have hM0 : 0 ≤ M' := (norm_nonneg _).trans (hM' θ)
    calc ‖Jinv (τ.symm^[k] θ) z‖ ≤ ‖Jinv (τ.symm^[k] θ)‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M' * (C * a ^ k) := mul_le_mul (hM' _) hzb (norm_nonneg _) hM0
      _ = M' * C * a ^ k := by ring

/-- A spectral bundle characterised by forward growth `≤ b^k` *and* backward growth `≤ c^k`
(`c = α⁻¹`) is mapped onto the corresponding bundle at `Sθ` by an invertible intertwining map with
uniformly bounded inverse. -/
theorem image_inter_growth_eq {b c : ℝ}
    (hS : ∀ θ, S (τ θ) = τ' (S θ))
    (hJ : ∀ θ, (J (τ θ)).comp (A θ) = (A' (S θ)).comp (J θ)) {M : ℝ} (hM : ∀ θ, ‖J θ‖ ≤ M)
    {Jinv : Θ → Y →L[𝕜] X} (hl : ∀ θ x, Jinv θ (J θ x) = x) (hr : ∀ θ y, J θ (Jinv θ y) = y)
    {M' : ℝ} (hM' : ∀ θ, ‖Jinv θ‖ ≤ M') (θ : Θ) :
    J θ '' (fwdGrowth τ A b θ ∩ bwdGrowth τ A c θ)
      = fwdGrowth τ' A' b (S θ) ∩ bwdGrowth τ' A' c (S θ) := by
  have hinj : Function.Injective (J θ) := Function.LeftInverse.injective (hl θ)
  rw [Set.image_inter hinj,
    image_fwdGrowth_eq (τ := τ) (τ' := τ') hS hJ hM hl hr hM' θ,
    image_bwdGrowth_eq hS hJ hM hl hr hM' θ]

end Backward

section Kernel

variable {𝕜 X Y Z : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
  [AddCommGroup Z] [Module 𝕜 Z]

/-- **Proposition C.3, the step "Therefore `ker D₁U_s(K(θ),θ) = ker U¹(θ)`".**
Here `J = A_s(θ)` (injective), `U' = U¹(θ+sω_f)`, `N = ker U¹(θ) = ⊕_{j∉I} E_j(θ)`, and by the
chain rule `D₁U_s(K(θ),θ) = U¹(θ+sω_f) A_s(θ)`. If `A_s(θ)` maps `N` onto `ker U¹(θ+sω_f)`, then
`ker (U¹(θ+sω_f) A_s(θ)) = N`. -/
theorem ker_comp_of_image_eq (J : X →ₗ[𝕜] Y) (U' : Y →ₗ[𝕜] Z) (N : Submodule 𝕜 X)
    (hinj : Function.Injective J) (himg : N.map J = LinearMap.ker U') :
    LinearMap.ker (U'.comp J) = N := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    have : J x ∈ N.map J := by rw [himg]; exact h
    obtain ⟨y, hy, hxy⟩ := this
    rwa [← hinj hxy]
  · intro hx
    have : J x ∈ N.map J := ⟨x, hx, rfl⟩
    rw [himg] at this
    exact this

end Kernel

end QPFoliation
