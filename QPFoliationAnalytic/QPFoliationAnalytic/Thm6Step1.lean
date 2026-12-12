import Mathlib
import QPFoliationAnalytic.Thm6Step1Asymp
import QPFoliationAnalytic.Thm6Step1Sym

/-!
# Theorem 7, Step 1: the polynomial approximate solution

Order-by-order construction of `U^≤` and of the polynomial `R` such that the invariance equation
holds up to `O(‖x‖^{σ+1})`, `σ = ⌊ℶ_I⌋` (`Thm6Hyp.step1`). At order `j = s + 1 ≤ σ` the order-`j`
Taylor coefficient of the residual is removed with `Thm6Hyp.order_solver`: internal terms go into
the coefficient `c j` of `R`, external terms into `U^≤` (non-resonance is used for `2 ≤ j ≤ ℶ`).

**Symmetries.** Every symmetry `Thm6Sym S ω F Λ r γ φ J` of the data (realness, periodicity) is
inherited by the construction (`Thm6SymConcl`): the residual is equivariant, hence so are its
Taylor coefficients (`taylorCoeff_symJ`) and the normalised solution of the order-`j` equation
(`Thm6Hyp.order_equivariant`, by uniqueness).

`Thm6Approx1` has exactly the fields of `Thm6Approx` (`Thm6Step3Poly.lean`); it is restated here
because that file and `Thm6InfraBlocks.lean` cannot currently be imported together (both declare
`QPFoliation.leafDiag_apply` and `QPFoliation.blockDiag_apply`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace QPFoliation

open Filter Topology Set Metric Asymptotics

section PolyR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- `polyR` is jointly holomorphic. -/
theorem s1_polyR_differentiableOn {S : Set E} {σ : ℕ}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z}
    (hc : ∀ j, DifferentiableOn ℂ (c j) S) :
    DifferentiableOn ℂ (fun q : Z × E => polyR σ c q.1 q.2) (univ ×ˢ S) := by
  unfold polyR
  refine DifferentiableOn.fun_sum fun j _ => ?_
  have h1 : DifferentiableOn ℂ (fun q : Z × E => (c j q.2, q.1)) (univ ×ˢ S) :=
    ((hc j).comp differentiableOn_snd
      fun q (hq : q ∈ (univ : Set Z) ×ˢ S) => hq.2).prodMk differentiableOn_fst
  exact (differentiable_cmm_diag' j).comp_differentiableOn h1

/-- Bound of `polyR` on a ball. -/
theorem s1_norm_polyR_le {S : Set E} {σ : ℕ}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z} {Mc : ℕ → ℝ}
    (hc : ∀ j, ∀ θ ∈ S, ‖c j θ‖ ≤ Mc j) {θ : E} (hθ : θ ∈ S) {z : Z} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) :
    ‖polyR σ c z θ‖ ≤ ∑ j ∈ Finset.Icc 1 σ, |Mc j| * ρ ^ j := by
  unfold polyR
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h0 : ‖c j θ fun _ => z‖ ≤ ‖c j θ‖ * ‖z‖ ^ j := by
    have := (c j θ).le_opNorm fun _ => z
    simpa using this
  refine h0.trans ?_
  exact mul_le_mul ((hc j θ hθ).trans (le_abs_self _)) (pow_le_pow_left₀ (norm_nonneg _) hz j)
    (by positivity) (abs_nonneg _)

/-- Adding a coefficient of degree `j` (which was zero) to `R` adds the homogeneous term. -/
theorem polyR_update {σ j : ℕ} (hj : j ∈ Finset.Icc 1 σ)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z) (hc : ∀ θ, c j θ = 0)
    (rr : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z) (z : Z) (θ : E) :
    polyR σ (Function.update c j rr) z θ = polyR σ c z θ + rr θ fun _ => z := by
  classical
  unfold polyR
  have h1 : ∀ k, (Function.update c j rr k) θ (fun _ => z)
      = Function.update (fun k => c k θ fun _ => z) j (rr θ fun _ => z) k := by
    intro k
    rcases eq_or_ne k j with rfl | hk
    · simp
    · simp [Function.update_of_ne hk]
  simp only [h1]
  rw [Finset.sum_update_of_mem hj, Finset.sdiff_singleton_eq_erase,
    Finset.sum_erase _ (by simp [hc θ]), add_comm]

end PolyR

section Step1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

/-- An approximate solution of order `s`: the output of Step 1 (same fields as `Thm6Approx`). -/
structure Thm6Approx1 (S : Set E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i))
    (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (I : Finset ι) (σ s : ℕ) (r₁ M₁ : ℝ)
    (Uap : (∀ i, Xb i) → E → LeafSp Xb I)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)) :
    Prop where
  r₁_pos : 0 < r₁
  U_holo : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => Uap p.1 p.2) (ball 0 r₁ ×ˢ S)
  U_bound : ∀ θ ∈ S, ∀ x, ‖x‖ < r₁ → ‖Uap x θ‖ ≤ M₁
  U_zero : ∀ θ ∈ S, Uap 0 θ = 0
  U_deriv : ∀ θ ∈ S, HasFDerivAt (fun x => Uap x θ) (leafProj Xb I) 0
  c_holo : ∀ j, DifferentiableOn ℂ (c j) S
  c_bound : ∀ j, ∃ M, ∀ θ ∈ S, ‖c j θ‖ ≤ M
  c_one : ∀ θ ∈ S, ∀ z, c 1 θ (fun _ => z) = leafDiag I (fun i => Λ i θ) z
  /-- the residual of the invariance equation is `O(|x|^{s+1})` -/
  residual : ∀ θ ∈ S, (fun x => polyR σ c (Uap x θ) θ - Uap (F x θ) (θ + ω))
    =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1)

/-- `leafDiag` as a sum of compositions. -/
theorem leafDiag_eq_sum (L : ∀ i, Xb i →L[ℂ] Xb i) :
    leafDiag I L = ∑ i : I, (ContinuousLinearMap.single ℂ (fun i : I => Xb i) i).comp
      ((L i).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun i : I => Xb i) i)) := by
  ext z k
  simp only [leafDiag_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne (Ne.symm hb)]
  · simp

namespace Thm6Hyp

variable (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) [∀ i, CompleteSpace (Xb i)]
include H

/-- `R¹(θ) = diag(Λ_i(θ))_{i ∈ I}` is holomorphic. -/
theorem leafDiag_holo : DifferentiableOn ℂ (fun θ => leafDiag I fun i => Λ i θ) S := by
  have e : (fun θ => leafDiag I fun i => Λ i θ) = fun θ =>
      ∑ i : I, (ContinuousLinearMap.single ℂ (fun i : I => Xb i) i).comp
        ((Λ i θ).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun i : I => Xb i) i)) := by
    funext θ
    exact leafDiag_eq_sum _
  rw [e]
  refine DifferentiableOn.fun_sum fun i _ => ?_
  exact (differentiableOn_const _).clm_comp ((H.Λ_holo i).clm_comp (differentiableOn_const _))

/-- `R¹(θ)` is bounded on `S`. -/
theorem leafDiag_bound : ∃ M, ∀ θ ∈ S, ‖leafDiag I fun i => Λ i θ‖ ≤ M := by
  choose C hC using fun i => H.straight i (β i + 1) (lt_add_one _)
  refine ⟨∑ i, |C i * (β i + 1)|, fun θ hθ => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    fun z => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (norm_nonneg _))]
  intro i
  have h1 : ‖Λ i θ‖ ≤ C i * (β i + 1) := by
    have := hC i θ hθ 1
    simpa [propagator] using this
  have h2 : ‖Λ i θ‖ ≤ ∑ i, |C i * (β i + 1)| :=
    (h1.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i * (β i + 1)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (i : ι)))
  exact ((Λ i θ).le_opNorm _).trans
    (mul_le_mul h2 (norm_le_pi_norm z i) (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- **Equivariance of the residual.** If `U^≤` and `R = polyR σ c` are equivariant (on the ball of
radius `r₁`) and `F` maps the ball of radius `r₂ ≤ r₁` into that of radius `r₁`, then the residual
`G(x,θ) = R(U^≤(x,θ), θ) - U^≤(F(x,θ), θ+ω)` satisfies `G(J x, γ θ) = J G(x, θ)` for `‖x‖ < r₂`. -/
theorem residual_sym {γ : E → E} {φ : ℂ →+* ℂ} {J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i}
    (HS : Thm6Sym S ω F Λ r γ φ J) {σ : ℕ} {r₁ r₂ : ℝ} {Uap : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (hUs : ∀ θ ∈ S, ∀ x, ‖x‖ < r₁ → Uap (symJ J x) (γ θ) = symJI I J (Uap x θ))
    (hcs : ∀ j, ∀ θ ∈ S, ∀ m : Fin j → LeafSp Xb I,
      c j (γ θ) (fun s => symJI I J (m s)) = symJI I J (c j θ m))
    (hFmap : ∀ θ ∈ S, ∀ x, ‖x‖ < r₂ → ‖F x θ‖ < r₁) (hr₂r₁ : r₂ ≤ r₁) (hr₂r : r₂ ≤ r)
    {θ : E} (hθ : θ ∈ S)
    {x : ∀ i, Xb i} (hx : ‖x‖ < r₂) :
    polyR σ c (Uap (symJ J x) (γ θ)) (γ θ) - Uap (F (symJ J x) (γ θ)) (γ θ + ω)
      = symJI I J (polyR σ c (Uap x θ) θ - Uap (F x θ) (θ + ω)) := by
  rw [hUs θ hθ x (hx.trans_le hr₂r₁), polyR_sym (fun j => hcs j θ hθ), HS.F_sym θ hθ x (hx.trans_le hr₂r),
    ← HS.γ_add, hUs (θ + ω) ((H.shift θ).mp hθ) _ (hFmap θ hθ x hx), symJI_sub]

/-- **Step 1, base case** (`s = 1`): `U^≤ = U¹`, `R = R¹`. -/
theorem step1_base {σ : ℕ} (hσ : 1 ≤ σ) :
    ∃ (r₁ M₁ : ℝ) (Uap : (∀ i, Xb i) → E → LeafSp Xb I)
      (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
      Thm6Approx1 S ω F Λ I σ 1 r₁ M₁ Uap c ∧ (∀ k, 1 < k → ∀ θ, c k θ = 0) ∧
        RSimplest α β I 1 S c ∧
        ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
          Thm6SymConcl S I r₁ γ J Uap c := by
  classical
  set c1 : E → ContinuousMultilinearMap ℂ (fun _ : Fin 1 => LeafSp Xb I) (LeafSp Xb I) :=
    fun θ => ContinuousMultilinearMap.ofSubsingletonₗᵢ ℂ (LeafSp Xb I) (G' := LeafSp Xb I) (0 : Fin 1)
      (leafDiag I fun i => Λ i θ) with hc1
  set c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I) :=
    Function.update (fun _ _ => 0) 1 c1 with hc
  have hc1app : ∀ θ z, c1 θ (fun _ => z) = leafDiag I (fun i => Λ i θ) z := fun θ z => rfl
  have hpoly : ∀ z θ, polyR σ c z θ = leafDiag I (fun i => Λ i θ) z := by
    intro z θ
    rw [hc, polyR_update (Finset.mem_Icc.mpr ⟨le_rfl, hσ⟩) _ (fun _ => rfl)]
    simp [polyR, hc1app]
  obtain ⟨Md, hMd⟩ := H.leafDiag_bound
  refine ⟨r, ‖leafProj Xb I‖ * r, fun x _ => leafProj Xb I x, c, ⟨H.r_pos, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, ?_, fun k h2 h1 => by omega, ?_⟩
  · exact ((leafProj Xb I).differentiable.comp differentiable_fst).differentiableOn
  · intro θ _ x hx
    exact ((leafProj Xb I).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _))
  · intro θ _
    exact map_zero _
  · intro θ _
    exact (leafProj Xb I).hasFDerivAt
  · intro k
    rcases eq_or_ne k 1 with rfl | hk
    · rw [hc, Function.update_self]
      exact (ContinuousMultilinearMap.ofSubsingletonₗᵢ ℂ (LeafSp Xb I) (G' := LeafSp Xb I)
        (0 : Fin 1)).differentiable.comp_differentiableOn H.leafDiag_holo
    · rw [hc, Function.update_of_ne hk]
      exact differentiableOn_const _
  · intro k
    rcases eq_or_ne k 1 with rfl | hk
    · refine ⟨Md, fun θ hθ => ?_⟩
      rw [hc, Function.update_self, hc1, LinearIsometryEquiv.norm_map]
      exact hMd θ hθ
    · refine ⟨0, fun θ _ => ?_⟩
      rw [hc, Function.update_of_ne hk]
      simp
  · intro θ _ z
    rw [hc, Function.update_self]
    exact hc1app θ z
  · intro θ hθ
    have hFsq : (fun x => F x θ - blockDiag (fun i => Λ i θ) x) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ 2 :=
      isBigO_sub_linear_sq H.r_pos (differentiableOn_slice H.F_holo hθ) (H.F_zero θ hθ)
        (H.F_deriv θ hθ)
    have h1 := ((leafProj Xb I).isBigO_comp
      (fun x => F x θ - blockDiag (fun i => Λ i θ) x) (𝓝 0)).trans hFsq
    refine h1.neg_left.congr_left fun x => ?_
    rw [hpoly]
    ext i
    simp
  · intro k hk θ
    rw [hc, Function.update_of_ne (by omega)]
  · -- symmetries: `U¹` and `R¹` are equivariant
    intro γ φ J HS
    unfold Thm6SymConcl
    refine ⟨fun θ _ x _ => leafProj_symJ x, fun k θ hθ m => ?_⟩
    rcases eq_or_ne k 1 with rfl | hk
    · rw [hc, Function.update_self]
      exact HS.leafDiag_sym hθ (m 0)
    · rw [hc, Function.update_of_ne hk]
      simp [symJI_zero]

/-- **Step 1, induction step**: from residual order `s` to `s + 1 ≤ σ ≤ ℶ`. -/
theorem step1_succ {σ s : ℕ} (hs1 : 1 ≤ s) (hsσ : s + 1 ≤ σ) (hσ : (σ : ℝ) ≤ beth amin bm)
    {r₁ M₁ : ℝ} {Uap : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (A : Thm6Approx1 S ω F Λ I σ s r₁ M₁ Uap c) (hc0 : ∀ k, s < k → ∀ θ, c k θ = 0)
    (hR : RSimplest α β I s S c)
    (hS : ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
      Thm6SymConcl S I r₁ γ J Uap c) :
    ∃ (r₁' M₁' : ℝ) (Uap' : (∀ i, Xb i) → E → LeafSp Xb I)
      (c' : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
      Thm6Approx1 S ω F Λ I σ (s + 1) r₁' M₁' Uap' c' ∧ (∀ k, s + 1 < k → ∀ θ, c' k θ = 0) ∧
        RSimplest α β I (s + 1) S c' ∧
        ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
          Thm6SymConcl S I r₁' γ J Uap' c' := by
  classical
  -- estimates on `F`
  have hFlin : ∀ θ ∈ S, (fun x => F x θ) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ := fun θ hθ =>
    isBigO_norm_of_hasFDerivAt (H.F_deriv θ hθ) (H.F_zero θ hθ)
  have hFslice : ∀ θ ∈ S, DifferentiableOn ℂ (fun x => F x θ) (ball 0 r) := fun θ hθ =>
    differentiableOn_slice H.F_holo hθ
  have hFsch : ∀ θ ∈ S, ∀ x, ‖x‖ < r → ‖F x θ‖ ≤ MF * (‖x‖ / r) ^ 1 := fun θ hθ x hx =>
    schwarz_order_param (j := 1) hFslice H.F_bound
      (fun θ hθ => by simpa using hFlin θ hθ) hθ hx
  set r₂ := min (min r r₁) (r * r₁ / (|MF| + 1)) with hr₂
  have hMF1 : 0 < |MF| + 1 := by positivity
  have hr₂pos : 0 < r₂ :=
    lt_min (lt_min H.r_pos A.r₁_pos) (div_pos (mul_pos H.r_pos A.r₁_pos) hMF1)
  have hr₂r : r₂ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂r₁ : r₂ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hFmap : ∀ θ ∈ S, ∀ x, ‖x‖ < r₂ → ‖F x θ‖ < r₁ := by
    intro θ hθ x hx
    have h1 := hFsch θ hθ x (hx.trans_le hr₂r)
    rw [pow_one] at h1
    have h2 : MF * (‖x‖ / r) ≤ |MF| * (‖x‖ / r) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (div_nonneg (norm_nonneg _) H.r_pos.le)
    have h3 : ‖x‖ < r * r₁ / (|MF| + 1) := hx.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hMF1] at h3
    have h4 : |MF| * (‖x‖ / r) < r₁ := by
      rw [← mul_div_assoc, div_lt_iff₀ H.r_pos]
      nlinarith [abs_nonneg MF, norm_nonneg x]
    linarith
  -- the residual
  set G : (∀ i, Xb i) → E → LeafSp Xb I :=
    fun x θ => polyR σ c (Uap x θ) θ - Uap (F x θ) (θ + ω) with hG
  have hU2 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => Uap p.1 p.2) (ball 0 r₂ ×ˢ S) :=
    A.U_holo.mono (prod_mono (ball_subset_ball hr₂r₁) subset_rfl)
  have hGholo : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => G p.1 p.2) (ball 0 r₂ ×ˢ S) := by
    have h1 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => polyR σ c (Uap p.1 p.2) p.2)
        (ball 0 r₂ ×ˢ S) :=
      (s1_polyR_differentiableOn (σ := σ) A.c_holo).comp
        (f := fun p : (∀ i, Xb i) × E => (Uap p.1 p.2, p.2))
        (hU2.prodMk differentiableOn_snd) (fun p hp => ⟨mem_univ _, hp.2⟩)
    have hF2 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => (F p.1 p.2, p.2 + ω))
        (ball 0 r₂ ×ˢ S) :=
      (H.F_holo.mono (prod_mono (ball_subset_ball hr₂r) subset_rfl)).prodMk
        (differentiableOn_snd.add_const ω)
    have h2 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => Uap (F p.1 p.2) (p.2 + ω))
        (ball 0 r₂ ×ˢ S) :=
      A.U_holo.comp (f := fun p : (∀ i, Xb i) × E => (F p.1 p.2, p.2 + ω)) hF2
        (fun p hp => ⟨by simpa using hFmap p.2 hp.2 p.1 (by simpa using hp.1),
          (H.shift _).mp hp.2⟩)
    exact h1.sub h2
  choose Mc hMc using A.c_bound
  have hGb : ∀ θ ∈ S, ∀ x, ‖x‖ < r₂ →
      ‖G x θ‖ ≤ (∑ k ∈ Finset.Icc 1 σ, |Mc k| * M₁ ^ k) + M₁ := by
    intro θ hθ x hx
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact s1_norm_polyR_le hMc hθ (A.U_bound θ hθ x (hx.trans_le hr₂r₁))
    · exact A.U_bound (θ + ω) ((H.shift θ).mp hθ) _ (hFmap θ hθ x hx)
  have he := taylorCoeff_differentiableOn (G := G) H.isOpen hr₂pos hGholo (s + 1)
  obtain ⟨Me, hMe⟩ := taylorCoeff_bound (G := G) hr₂pos hGholo hGb (s + 1)
  have hrem : ∀ θ ∈ S, (fun x => G x θ - taylorCoeff G (s + 1) θ fun _ => x) =O[𝓝 0]
      fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1 + 1) := fun θ hθ =>
    taylorCoeff_isBigO hr₂pos (differentiableOn_slice hGholo hθ) (A.residual θ hθ)
  have hnr : ∀ i0 ∈ I, ∀ i : Fin (s + 1) → ι, (∃ t, i t ∉ I) → NonResonant α β i0 i :=
    H.nonres (s + 1) (by omega) ((Nat.cast_le.mpr hsσ).trans hσ)
  obtain ⟨u, rr, hu, ⟨Mu, hMu⟩, hrr, ⟨Mr, hMr⟩, hsimp, hun, hsol⟩ :=
    H.order_solver H.Λ_holo hnr he hMe
  have hσ1 : 1 ≤ σ := by omega
  have hjmem : s + 1 ∈ Finset.Icc 1 σ := Finset.mem_Icc.mpr ⟨by omega, hsσ⟩
  refine ⟨r₂, M₁ + Mu * r₂ ^ (s + 1), fun x θ => Uap x θ + u θ fun _ => x,
    Function.update c (s + 1) rr, ⟨hr₂pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- holomorphy
    refine hU2.add ?_
    have h1 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => (u p.2, p.1)) (ball 0 r₂ ×ˢ S) :=
      (hu.comp differentiableOn_snd
        fun p (hp : p ∈ ball (0 : ∀ i, Xb i) r₂ ×ˢ S) => hp.2).prodMk differentiableOn_fst
    exact (differentiable_cmm_diag' (s + 1)).comp_differentiableOn h1
  · -- bound
    intro θ hθ x hx
    refine (norm_add_le _ _).trans (add_le_add (A.U_bound θ hθ x (hx.trans_le hr₂r₁)) ?_)
    have h0 : ‖u θ fun _ => x‖ ≤ ‖u θ‖ * ‖x‖ ^ (s + 1) := by
      have := (u θ).le_opNorm fun _ => x
      simpa using this
    exact h0.trans (mul_le_mul (hMu θ hθ) (pow_le_pow_left₀ (norm_nonneg _) hx.le _)
      (by positivity) ((norm_nonneg _).trans (hMu θ hθ)))
  · intro θ hθ
    have : (u θ fun _ => (0 : ∀ i, Xb i)) = 0 := (u θ).map_coord_zero 0 rfl
    simp [A.U_zero θ hθ, this]
  · intro θ hθ
    have h1 : HasFDerivAt (fun x => u θ fun _ => x)
        (0 : (∀ i, Xb i) →L[ℂ] LeafSp Xb I) 0 :=
      IsBigO.hasFDerivAt (n := s + 1) (by simpa using isBigO_multilinear_diag (u θ)) (by omega)
    have h2 := (A.U_deriv θ hθ).add h1
    rw [add_zero] at h2
    exact h2
  · intro k
    rcases eq_or_ne k (s + 1) with rfl | hk
    · rw [Function.update_self]; exact hrr
    · rw [Function.update_of_ne hk]; exact A.c_holo k
  · intro k
    rcases eq_or_ne k (s + 1) with rfl | hk
    · rw [Function.update_self]; exact ⟨Mr, hMr⟩
    · rw [Function.update_of_ne hk]; exact A.c_bound k
  · intro θ hθ z
    rw [Function.update_of_ne (by omega)]
    exact A.c_one θ hθ z
  · -- the new residual
    intro θ hθ
    have ha : (fun x => Uap x θ) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ :=
      isBigO_norm_of_hasFDerivAt (A.U_deriv θ hθ) (A.U_zero θ hθ)
    have hh : (fun x => u θ fun _ => x) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1) :=
      isBigO_multilinear_diag (u θ)
    have hh1 : (fun x => u θ fun _ => x) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ :=
      hh.trans (isBigO_norm_pow_one (by omega))
    have hah : (fun x => Uap x θ + u θ fun _ => x) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ :=
      ha.add hh1
    have T1 := hrem θ hθ
    have hFsq : (fun x => F x θ - blockDiag (fun i => Λ i θ) x) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ 2 :=
      isBigO_sub_linear_sq H.r_pos (hFslice θ hθ) (H.F_zero θ hθ) (H.F_deriv θ hθ)
    have T4 : (fun x => u (θ + ω) (fun _ => F x θ)
        - u (θ + ω) (fun _ => blockDiag (fun i => Λ i θ) x)) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1 + 1) :=
      isBigO_cmm_diag_sub (k := s) (p := 2) (u (θ + ω)) (hFlin θ hθ) (isBigO_norm_clm _) hFsq
    have hUsq : (fun x => Uap x θ - leafProj Xb I x) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ 2 :=
      isBigO_sub_linear_sq A.r₁_pos (differentiableOn_slice A.U_holo hθ) (A.U_zero θ hθ)
        (A.U_deriv θ hθ)
    have hU'sq : (fun x => (Uap x θ + u θ fun _ => x) - leafProj Xb I x) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ 2 := by
      have h := hUsq.add (hh.trans (isBigO_norm_pow_of_le (by omega : 2 ≤ s + 1)))
      refine h.congr_left fun x => ?_
      abel
    have T3 : (fun x => rr θ (fun _ => Uap x θ + u θ fun _ => x)
        - rr θ (fun _ => leafProj Xb I x)) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1 + 1) :=
      isBigO_cmm_diag_sub (k := s) (p := 2) (rr θ) hah (isBigO_norm_clm _) hU'sq
    have T2 : (fun x => polyR σ c (Uap x θ + u θ fun _ => x) θ - polyR σ c (Uap x θ) θ
        - leafDiag I (fun i => Λ i θ) (u θ fun _ => x)) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1 + 1) := by
      have hterm : ∀ k ∈ Finset.Icc 1 σ,
          (fun x => c k θ (fun _ => Uap x θ + u θ fun _ => x) - c k θ (fun _ => Uap x θ)
            - (if k = 1 then leafDiag I (fun i => Λ i θ) (u θ fun _ => x) else 0)) =O[𝓝 0]
          fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1 + 1) := by
        intro k hk
        rcases eq_or_ne k 1 with rfl | hk1
        · have hz : ∀ x : ∀ i, Xb i, c 1 θ (fun _ => Uap x θ + u θ fun _ => x)
              - c 1 θ (fun _ => Uap x θ)
              - (if (1 : ℕ) = 1 then leafDiag I (fun i => Λ i θ) (u θ fun _ => x) else 0) = 0 := by
            intro x
            rw [if_pos rfl, A.c_one θ hθ, A.c_one θ hθ, map_add]
            abel
          exact (isBigO_zero _ _).congr_left fun x => (hz x).symm
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 :=
            ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
          have hd : (fun x => (Uap x θ + u θ fun _ => x) - Uap x θ) =O[𝓝 0]
              fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1) :=
            hh.congr_left fun x => by abel
          have h := isBigO_cmm_diag_sub (k := k') (p := s + 1) (c (k' + 1) θ) hah ha hd
          simp only [if_neg hk1, sub_zero]
          exact h.trans (isBigO_norm_pow_of_le (by omega))
      have hsum := IsBigO.sum hterm
      refine hsum.congr_left fun x => ?_
      simp only [polyR, Finset.sum_apply]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hσ1⟩)]
    refine (((T1.add T2).add T3).sub T4).congr_left fun x => ?_
    have hs := hsol θ hθ fun _ => x
    beta_reduce at hs
    rw [polyR_update hjmem c (hc0 (s + 1) (by omega)) rr, hG, ← hs]
    beta_reduce
    generalize polyR σ c (Uap x θ) θ = p1
    generalize polyR σ c (Uap x θ + u θ fun _ => x) θ = p2
    generalize Uap (F x θ) (θ + ω) = p3
    generalize (rr θ fun _ => Uap x θ + u θ fun _ => x) = p4
    generalize (u (θ + ω) fun _ => F x θ) = p5
    generalize (u (θ + ω) fun _ => blockDiag (fun i => Λ i θ) x) = p6
    generalize leafDiag I (fun i => Λ i θ) (u θ fun _ => x) = p7
    generalize (rr θ fun _ => leafProj Xb I x) = p8
    abel
  · intro k hk θ
    rw [Function.update_of_ne (by omega)]
    exact hc0 k (by omega) θ
  · -- the simplest form of `R` (part 2 of Theorem 7)
    intro k h2 hk θ hθ i0 i hnr' m
    rcases eq_or_ne k (s + 1) with rfl | hk'
    · rw [Function.update_self]; exact hsimp θ i0 i hnr' m
    · rw [Function.update_of_ne hk']; exact hR k h2 (by omega) θ hθ i0 i hnr' m
  · -- symmetries: the residual, its Taylor coefficient and the new terms are equivariant
    intro γ φ J HS
    obtain ⟨hUs, hcs⟩ := hS γ φ J HS
    have hGs : ∀ θ ∈ S, ∀ x, ‖x‖ < r₂ → G (symJ J x) (γ θ) = symJI I J (G x θ) :=
      fun θ hθ x hx => H.residual_sym HS hUs hcs hFmap hr₂r₁ hr₂r hθ hx
    have hes : ∀ θ ∈ S, ∀ m : Fin (s + 1) → ∀ i, Xb i,
        taylorCoeff G (s + 1) (γ θ) (fun t => symJ J (m t))
          = symJI I J (taylorCoeff G (s + 1) θ m) := fun θ hθ m =>
      taylorCoeff_symJ HS.J_smul hr₂pos (differentiableOn_slice hGholo hθ)
        (differentiableOn_slice hGholo (HS.γ_mem θ hθ)) (hGs θ hθ) m
    obtain ⟨huS, hrS⟩ := H.order_equivariant HS hnr hes hMu (fun θ _ => hun θ)
      (fun θ _ => hsimp θ) hsol
    unfold Thm6SymConcl
    refine ⟨fun θ hθ x hx => ?_, fun k θ hθ m => ?_⟩
    · have h1 := huS θ hθ fun _ => x
      beta_reduce at h1 ⊢
      rw [hUs θ hθ x (hx.trans_le hr₂r₁), h1, symJI_add]
    · rcases eq_or_ne k (s + 1) with rfl | hk
      · rw [Function.update_self]; exact hrS θ hθ m
      · rw [Function.update_of_ne hk]; exact hcs k θ hθ m

/-- **Step 1 of the proof of Theorem 7.** There is a polynomial `R` of degree at most
`σ = ⌊ℶ_I⌋` and a holomorphic `U^≤` with `U^≤(0,θ) = 0`, `D₁U^≤(0,θ) = U¹` such that the
invariance equation holds up to `O(‖x‖^{σ+1})`. `R` is in the simplest form: its nonlinear
terms are the internal resonant ones only (`RSimplest`). Every symmetry of the data is inherited
by `U^≤` and `R` (`Thm6SymConcl`). -/
theorem step1 :
    ∃ (r₁ M₁ : ℝ) (Uap : (∀ i, Xb i) → E → LeafSp Xb I)
      (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
      Thm6Approx1 S ω F Λ I ⌊beth amin bm⌋₊ ⌊beth amin bm⌋₊ r₁ M₁ Uap c ∧
        RSimplest α β I ⌊beth amin bm⌋₊ S c ∧
        ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
          Thm6SymConcl S I r₁ γ J Uap c := by
  obtain ⟨i, hi, hia⟩ := H.amin_attained
  have hab : amin ≤ bm := hia ▸ (H.α_le_β i).trans (H.β_le i)
  have hb1 : 1 ≤ beth amin bm := one_le_beth H.amin_pos hab H.bm_lt_one
  have hσ1 : 1 ≤ ⌊beth amin bm⌋₊ := Nat.le_floor (by simpa using hb1)
  have hσ : ((⌊beth amin bm⌋₊ : ℕ) : ℝ) ≤ beth amin bm := Nat.floor_le (by linarith)
  have key : ∀ s, 1 ≤ s → s ≤ ⌊beth amin bm⌋₊ →
      ∃ (r₁ M₁ : ℝ) (Uap : (∀ i, Xb i) → E → LeafSp Xb I)
        (c : ∀ j : ℕ, E →
          ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
        Thm6Approx1 S ω F Λ I ⌊beth amin bm⌋₊ s r₁ M₁ Uap c ∧ (∀ k, s < k → ∀ θ, c k θ = 0) ∧
          RSimplest α β I s S c ∧
          ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
            Thm6SymConcl S I r₁ γ J Uap c := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun _ => H.step1_base hσ1
    | succ s hs ih =>
      intro hle
      obtain ⟨r₁, M₁, Uap, c, A, hc0, hR, hS⟩ := ih (by omega)
      exact H.step1_succ hs hle hσ A hc0 hR hS
  obtain ⟨r₁, M₁, Uap, c, A, -, hR, hS⟩ := key _ hσ1 le_rfl
  exact ⟨r₁, M₁, Uap, c, A, hR, hS⟩

end Thm6Hyp

end Step1

end QPFoliation
