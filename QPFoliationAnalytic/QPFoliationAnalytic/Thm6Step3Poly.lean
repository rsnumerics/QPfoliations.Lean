import QPFoliationAnalytic.Thm6Setting
import QPFoliationAnalytic.Thm6Step3Inverse

/-!
# Step 3 in the setting of Theorem 7: preliminaries

* `Thm6Approx`: the output of Step 1 (an approximate polynomial solution);
* joint holomorphy, bounds and the derivative at `0` of the polynomial `polyR`;
* propagators of block diagonal cocycles;
* holomorphy of the linearisation `θ ↦ D₁F(0,θ)`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace QPFoliation

open Set Metric Filter Topology Asymptotics

section Eval

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- `(f, z) ↦ f(z,…,z)` is differentiable. -/
theorem differentiable_cmm_diag (j : ℕ) : Differentiable ℂ
    (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z × Z => q.1 fun _ => q.2) := by
  induction j with
  | zero =>
    have e : (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin 0 => Z) Z × Z => q.1 fun _ => q.2)
        = fun q => ContinuousMultilinearMap.apply ℂ (fun _ : Fin 0 => Z) Z (fun _ => 0) q.1 := by
      funext q
      show q.1 _ = q.1 _
      congr 1
      exact Subsingleton.elim _ _
    rw [e]
    exact (ContinuousLinearMap.differentiable _).comp differentiable_fst
  | succ j ih =>
    let e : ContinuousMultilinearMap ℂ (fun _ : Fin (j + 1) => Z) Z →L[ℂ]
        (Z →L[ℂ] ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z) :=
      (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (j + 1) => Z)
        Z).toContinuousLinearEquiv.toContinuousLinearMap
    have h1 : Differentiable ℂ (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin (j + 1) => Z) Z × Z
        => (e q.1) q.2) :=
      (e.differentiable.comp differentiable_fst).clm_apply differentiable_snd
    have h2 := ih.comp (h1.prodMk differentiable_snd)
    have e2 : (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin (j + 1) => Z) Z × Z =>
        q.1 fun _ => q.2) = (fun q : ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z × Z =>
          q.1 fun _ => q.2) ∘ fun q => ((e q.1) q.2, q.2) := by
      funext q
      show q.1 _ = (q.1.curryLeft q.2) fun _ => q.2
      rw [ContinuousMultilinearMap.curryLeft_apply]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [e2]
    exact h2

end Eval

section Poly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- `polyR` is jointly holomorphic. -/
theorem polyR_differentiableOn {S : Set E} {σ : ℕ}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z}
    (hc : ∀ j, DifferentiableOn ℂ (c j) S) :
    DifferentiableOn ℂ (fun q : Z × E => polyR σ c q.1 q.2) (univ ×ˢ S) := by
  unfold polyR
  refine DifferentiableOn.fun_sum fun j _ => ?_
  have h1 : DifferentiableOn ℂ (fun q : Z × E => (c j q.2, q.1)) (univ ×ˢ S) :=
    ((hc j).comp differentiableOn_snd fun q (hq : q ∈ (univ : Set Z) ×ˢ S) => hq.2).prodMk differentiableOn_fst
  exact (differentiable_cmm_diag j).comp_differentiableOn h1

theorem norm_cmm_diag_le (j : ℕ) (f : ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z) (z : Z) :
    ‖f fun _ => z‖ ≤ ‖f‖ * ‖z‖ ^ j := by
  have := f.le_opNorm fun _ => z
  simpa using this

/-- Bound of `polyR` on a ball. -/
theorem norm_polyR_le {S : Set E} {σ : ℕ}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z} {Mc : ℕ → ℝ}
    (hc : ∀ j, ∀ θ ∈ S, ‖c j θ‖ ≤ Mc j) {θ : E} (hθ : θ ∈ S) {z : Z} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) :
    ‖polyR σ c z θ‖ ≤ ∑ j ∈ Finset.Icc 1 σ, |Mc j| * ρ ^ j := by
  unfold polyR
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_cmm_diag_le j (c j θ) z).trans ?_
  exact mul_le_mul ((hc j θ hθ).trans (le_abs_self _)) (pow_le_pow_left₀ (norm_nonneg _) hz j)
    (by positivity) (abs_nonneg _)

/-- The derivative of `polyR` at `0` is its linear coefficient. -/
theorem polyR_hasFDerivAt_zero {σ : ℕ} (hσ : 1 ≤ σ)
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z} {θ : E}
    {L : Z →L[ℂ] Z} (h1 : ∀ z, c 1 θ (fun _ => z) = L z) :
    HasFDerivAt (fun z => polyR σ c z θ) L 0 := by
  unfold polyR
  have hterm : ∀ j ∈ Finset.Icc 1 σ, HasFDerivAt (fun z : Z => c j θ fun _ => z)
      (if j = 1 then L else 0) 0 := fun j hj => by
    by_cases hj1 : j = 1
    · subst hj1
      rw [if_pos rfl]
      have : (fun z : Z => c 1 θ fun _ => z) = L := funext h1
      rw [this]
      exact L.hasFDerivAt
    · rw [if_neg hj1]
      have hj2 : 1 < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 (Ne.symm hj1)
      refine IsBigO.hasFDerivAt (n := j) ?_ hj2
      refine IsBigO.of_bound ‖c j θ‖ (Eventually.of_forall fun z => ?_)
      rw [sub_zero, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact norm_cmm_diag_le j (c j θ) z
  have := HasFDerivAt.fun_sum hterm
  rw [Finset.sum_ite_eq' (Finset.Icc 1 σ) 1 (fun _ => L),
    if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hσ⟩)] at this
  exact this

theorem polyR_zero {σ : ℕ} {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z}
    (θ : E) : polyR σ c 0 θ = 0 := by
  unfold polyR
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact (c j θ).map_coord_zero ⟨0, hj1⟩ rfl

end Poly

section Blocks

variable {Θ : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]

@[simp] theorem blockDiag_apply_s3 (L : ∀ i, Xb i →L[ℂ] Xb i) (x : ∀ i, Xb i) (i : ι) :
    blockDiag L x i = L i (x i) := rfl

@[simp] theorem leafDiag_apply_s3 (I : Finset ι) (L : ∀ i, Xb i →L[ℂ] Xb i) (z : LeafSp Xb I)
    (i : I) : leafDiag I L z i = L i (z i) := rfl

theorem norm_blockDiag_le {L : ∀ i, Xb i →L[ℂ] Xb i} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖L i‖ ≤ C) : ‖blockDiag L‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x => by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    intro i
    exact ((L i).le_opNorm _).trans (mul_le_mul (h i) (norm_le_pi_norm x i) (norm_nonneg _) hC)

theorem norm_leafDiag_le {I : Finset ι} {L : ∀ i, Xb i →L[ℂ] Xb i} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ I, ‖L i‖ ≤ C) : ‖leafDiag I L‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x => by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    intro i
    exact ((L i).le_opNorm _).trans
      (mul_le_mul (h i i.2) (norm_le_pi_norm x i) (norm_nonneg _) hC)

theorem propagator_blockDiag (τ : Θ → Θ) (Λ : ∀ i, Θ → Xb i →L[ℂ] Xb i) (θ : Θ) (k : ℕ) :
    propagator τ (fun θ => blockDiag fun i => Λ i θ) θ k
      = blockDiag fun i => propagator τ (Λ i) θ k := by
  induction k generalizing θ with
  | zero => ext x i; simp [propagator]
  | succ k ih => ext x i; simp [propagator, ih]

theorem propagator_leafDiag (I : Finset ι) (τ : Θ → Θ) (Λ : ∀ i, Θ → Xb i →L[ℂ] Xb i) (θ : Θ)
    (k : ℕ) :
    propagator τ (fun θ => leafDiag I fun i => Λ i θ) θ k
      = leafDiag I fun i => propagator τ (Λ i) θ k := by
  induction k generalizing θ with
  | zero => ext x i; simp [propagator]
  | succ k ih => ext x i; simp [propagator, ih]

theorem propagator_comap_x {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {Θ' : Type*}
    (τ : Θ → Θ) (τ' : Θ' → Θ') (φ : Θ' → Θ) (hφ : ∀ θ', φ (τ' θ') = τ (φ θ'))
    (A : Θ → X →L[ℂ] X) (θ' : Θ') (k : ℕ) :
    propagator τ' (fun θ' => A (φ θ')) θ' k = propagator τ A (φ θ') k := by
  induction k generalizing θ' with
  | zero => rfl
  | succ k ih => simp [propagator, ih, hφ]

end Blocks

section Approx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]

/-- **Output of Step 1 (and Step 2):** an approximate solution `(U^≤, R)` of the invariance
equation. `R = polyR σ c` is a polynomial of degree at most `σ` in `z`, and the residual vanishes
to order `s + 1` at the torus, where `s` is the weight exponent of Step 3 (`s > ℶ`). -/
structure Thm6Approx (S : Set E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i))
    (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (I : Finset ι) (σ s : ℕ) (r₁ M₁ : ℝ)
    (Uap : (∀ i, Xb i) → E → LeafSp Xb I)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)) :
    Prop where
  r₁_pos : 0 < r₁
  /-- `U^≤` is holomorphic and bounded near the torus -/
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

end Approx

end QPFoliation
