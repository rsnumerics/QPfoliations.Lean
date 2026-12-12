import Mathlib
import QPFoliation.Lemma3
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Analyticity of the bounded solution of Lemma 3

The phase space is an open subset `U` of a complex normed space `E` (in the paper the strip
`Γ_δ ⊂ ℂ^d`), which is mapped to itself by the rotation `θ ↦ θ + ω`. The existing bounded-solution
theory (`Dichotomy.lean`, `Lemma3.lean`) is applied with `Θ = ↥U`.

A function `f : ↥U → V` is called holomorphic (`HolOn U f`) if its extension by zero is
complex-differentiable on `U`; equivalently, if *some* ambient function `E → V` which is
complex-differentiable on `U` restricts to `f` (`holOn_iff`).

Main results:

* `seriesSol_holOn`: the series of Step 1 (`seriesSol`) is holomorphic if its data are holomorphic
  and the geometric bound holds on `U` (uniform limit of holomorphic partial sums);
* `lemma3Sol_holOn`: **the bounded solution of Lemma 3 is holomorphic on `U`** if `A`, `P`, `N`,
  `η` are holomorphic on `U` and the dichotomy holds on `U` (this dichotomy on the complex strip
  is the content of Lemma C.1 and is a *hypothesis* here).
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Filter Topology Set

section Hol

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Extension by zero of a function defined on `U`. -/
noncomputable def ext0 (U : Set E) (f : U → V) (θ : E) : V :=
  open Classical in if h : θ ∈ U then f ⟨θ, h⟩ else 0

theorem ext0_apply (U : Set E) (f : U → V) (θ : U) : ext0 U f θ = f θ := by
  simp [ext0]

theorem ext0_of_mem (U : Set E) (f : U → V) {θ : E} (h : θ ∈ U) : ext0 U f θ = f ⟨θ, h⟩ := by
  simp [ext0, h]

/-- `f : ↥U → V` is holomorphic on `U`. -/
def HolOn (U : Set E) (f : U → V) : Prop := DifferentiableOn ℂ (ext0 U f) U

variable {U : Set E}

theorem holOn_of_eqOn {f : U → V} {g : E → V} (hg : DifferentiableOn ℂ g U)
    (h : ∀ θ : U, g θ = f θ) : HolOn U f :=
  hg.congr fun θ hθ => by rw [ext0_of_mem U f hθ, ← h ⟨θ, hθ⟩]

theorem holOn_iff {f : U → V} :
    HolOn U f ↔ ∃ g : E → V, DifferentiableOn ℂ g U ∧ ∀ θ : U, g θ = f θ :=
  ⟨fun h => ⟨_, h, ext0_apply U f⟩, fun ⟨_, hg, h⟩ => holOn_of_eqOn hg h⟩

theorem HolOn.add {f g : U → V} (hf : HolOn U f) (hg : HolOn U g) :
    HolOn U (fun θ => f θ + g θ) :=
  holOn_of_eqOn (DifferentiableOn.add hf hg) fun θ => by
    simp [ext0_apply]

theorem HolOn.sub {f g : U → V} (hf : HolOn U f) (hg : HolOn U g) :
    HolOn U (fun θ => f θ - g θ) :=
  holOn_of_eqOn (DifferentiableOn.sub hf hg) fun θ => by
    simp [ext0_apply]

theorem HolOn.neg {f : U → V} (hf : HolOn U f) : HolOn U (fun θ => -f θ) :=
  holOn_of_eqOn (DifferentiableOn.neg hf) fun θ => by
    simp [ext0_apply]

theorem holOn_zero : HolOn U (fun _ : U => (0 : V)) :=
  holOn_of_eqOn (g := fun _ => 0) (differentiableOn_const _) fun _ => rfl

/-- A holomorphic function on an open set is complex-differentiable at each point (as an ambient
function, through its zero extension). -/
theorem HolOn.differentiableAt {f : U → V} (hf : HolOn U f) (hU : IsOpen U) (θ : U) :
    DifferentiableAt ℂ (ext0 U f) θ :=
  (hf θ θ.2).differentiableAt (hU.mem_nhds θ.2)

/-! ### The series of Step 1 -/

/-- The ambient terms of the series: `t₀ = η`, `t_{k+1}(θ) = B(θ) t_k(σ θ)`, so that
`t_k(θ) = B(θ) B(σθ) ⋯ B(σ^{k-1}θ) η(σ^k θ)`. -/
def ambTerm (σ : E → E) (B : E → V →L[ℂ] V) (η : E → V) : ℕ → E → V
  | 0 => η
  | k + 1 => fun θ => B θ (ambTerm σ B η k (σ θ))

theorem ambTerm_differentiableOn {σ : E → E} {B : E → V →L[ℂ] V} {η : E → V}
    (hσ : DifferentiableOn ℂ σ U) (hσU : MapsTo σ U U) (hB : DifferentiableOn ℂ B U)
    (hη : DifferentiableOn ℂ η U) (k : ℕ) : DifferentiableOn ℂ (ambTerm σ B η k) U := by
  induction k with
  | zero => exact hη
  | succ k ih => exact hB.clm_apply (ih.comp hσ hσU)

theorem ambTerm_eq {σ : E → E} {B : E → V →L[ℂ] V} {η : E → V} (t : U → U)
    (ht : ∀ θ : U, ((t θ : U) : E) = σ θ) (k : ℕ) (θ : U) :
    ambTerm σ B η k θ
      = cocycle t (fun θ : U => (B θ).restrictScalars ℝ) θ k (η (t^[k] θ)) := by
  induction k generalizing θ with
  | zero => simp [ambTerm, cocycle]
  | succ k ih =>
    rw [cocycle_succ', Function.iterate_succ_apply]
    show B θ (ambTerm σ B η k (σ θ)) = B θ _
    rw [← ht θ, ih (t θ)]
    rfl

variable [CompleteSpace V]

/-- **The series solution of Step 1 is holomorphic**: if `B`, `η` and the rotation are holomorphic
on the open set `U` and `‖B(θ)⋯B(θ+(k-1)ω)‖ ≤ C q^k` (`q < 1`), `|η| ≤ M` on `U`, then
`seriesSol` (the unique bounded solution of `u(θ) - B(θ)u(θ+ω) = η(θ)`) is holomorphic on `U`. -/
theorem seriesSol_holOn (hU : IsOpen U) {σ : E → E} {B : E → V →L[ℂ] V} {η : E → V} (t : U → U)
    (ht : ∀ θ : U, ((t θ : U) : E) = σ θ) (hσ : DifferentiableOn ℂ σ U)
    (hB : DifferentiableOn ℂ B U) (hη : DifferentiableOn ℂ η U) {C q M : ℝ} (hq0 : 0 ≤ q)
    (hq : q < 1)
    (hBd : ∀ (θ : U) (k : ℕ), ‖cocycle t (fun θ : U => (B θ).restrictScalars ℝ) θ k‖ ≤ C * q ^ k)
    (hηb : ∀ θ : U, ‖η θ‖ ≤ M) :
    HolOn U (seriesSol t (fun θ : U => (B θ).restrictScalars ℝ) (fun θ : U => η θ)) := by
  have hσU : MapsTo σ U U := fun θ hθ => by
    have := ht ⟨θ, hθ⟩
    rw [← this]
    exact (t ⟨θ, hθ⟩).2
  have hbound : ∀ n θ, θ ∈ U → ‖ambTerm σ B η n θ‖ ≤ C * M * q ^ n := by
    intro n θ hθ
    have := ambTerm_eq (B := B) (η := η) t ht n ⟨θ, hθ⟩
    rw [this]
    exact cocycle_term_le (η := fun θ : U => η θ) hBd hηb ⟨θ, hθ⟩ n
  have hunif := tendstoUniformlyOn_tsum_nat
    ((summable_geometric_of_lt_one hq0 hq).mul_left (C * M)) hbound
  have hdiff : DifferentiableOn ℂ (fun θ => ∑' n, ambTerm σ B η n θ) U :=
    TendstoUniformlyOn.differentiableOn hunif
      (Eventually.of_forall fun N =>
        DifferentiableOn.fun_sum fun n _ => ambTerm_differentiableOn hσ hσU hB hη n) hU
  refine holOn_of_eqOn hdiff fun θ => ?_
  exact tsum_congr fun k => ambTerm_eq t ht k θ

end Hol

/-! ### Lemma 3 -/

section Lemma3

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {U : Set E}

/-- **Lemma 3, analyticity.** Let `U` be an open set of the complex phase space, `τ` a bijection
of `U` which is the restriction of a holomorphic map `σ`, with inverse the restriction of a
holomorphic map `σ'` (in the paper `σ θ = θ + ω`, `σ' θ = θ - ω`, `U = Γ_δ`). If `A`, `P`, `N`
and `η` are holomorphic on `U`, the cocycle has a dichotomy **on `U`** with rates `a, b < 1`,
and `η` is bounded on `U`, then the unique bounded solution of `x(θ+ω) = A(θ)x(θ) + η(θ)` is
holomorphic on `U`. -/
theorem lemma3Sol_holOn (hU : IsOpen U) (τ : U ≃ U) {σ σ' : E → E}
    (hτ : ∀ θ : U, ((τ θ : U) : E) = σ θ) (hτ' : ∀ θ : U, ((τ.symm θ : U) : E) = σ' θ)
    (hσ : DifferentiableOn ℂ σ U) (hσ' : DifferentiableOn ℂ σ' U)
    {A P N : E → X →L[ℂ] X} {η : E → X}
    (hA : DifferentiableOn ℂ A U) (hP : DifferentiableOn ℂ P U) (hN : DifferentiableOn ℂ N U)
    (hη : DifferentiableOn ℂ η U) {C a b M : ℝ}
    (h : IsDichotomyGen τ (fun θ : U => (A θ).restrictScalars ℝ)
      (fun θ : U => (P θ).restrictScalars ℝ) (fun θ : U => (N θ).restrictScalars ℝ) C a b)
    (ha0 : 0 ≤ a) (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1) (hηb : ∀ θ : U, ‖η θ‖ ≤ M) :
    HolOn U (lemma3Sol τ (fun θ : U => (A θ).restrictScalars ℝ)
      (fun θ : U => (P θ).restrictScalars ℝ) (fun θ : U => (N θ).restrictScalars ℝ)
      (fun θ : U => η θ)) := by
  have hσ'U : MapsTo σ' U U := fun θ hθ => by
    rw [← hτ' ⟨θ, hθ⟩]
    exact (τ.symm ⟨θ, hθ⟩).2
  have hC1 : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  -- stable part
  have hs : HolOn U (lemma3Stable τ (fun θ : U => (A θ).restrictScalars ℝ)
      (fun θ : U => (P θ).restrictScalars ℝ) (fun θ : U => η θ)) := by
    have key := seriesSol_holOn hU (σ := σ') (B := fun θ => (A (σ' θ)).comp (P (σ' θ)))
      (η := fun θ => P θ (η (σ' θ))) τ.symm hτ' hσ'
      ((hA.comp hσ' hσ'U).clm_comp (hP.comp hσ' hσ'U)) (hP.clm_apply (hη.comp hσ' hσ'U))
      (C := max C 1) (q := a) (M := C * M) ha0 ha
      (fun θ k => by
        have e : (fun θ : U => ((A (σ' θ)).comp (P (σ' θ))).restrictScalars ℝ)
            = BsL τ (fun θ : U => (A θ).restrictScalars ℝ)
              (fun θ : U => (P θ).restrictScalars ℝ) := by
          funext θ
          rw [← hτ' θ]
          rfl
        rw [e]
        exact h.norm_cocycle_BsL_le ha0 θ k)
      (fun θ => by
        have h1 : ‖P (θ : E)‖ ≤ C := h.norm_P_le θ
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul h1 (by rw [← hτ' θ]; exact hηb _) (norm_nonneg _)
            ((norm_nonneg _).trans h1)))
    have e : (fun θ : U => ((A (σ' θ)).comp (P (σ' θ))).restrictScalars ℝ)
        = BsL τ (fun θ : U => (A θ).restrictScalars ℝ)
          (fun θ : U => (P θ).restrictScalars ℝ) := by
      funext θ
      rw [← hτ' θ]
      rfl
    have e' : (fun θ : U => P (θ : E) (η (σ' θ)))
        = fun θ : U => (P (θ : E)).restrictScalars ℝ (η (τ.symm θ)) := by
      funext θ
      rw [← hτ' θ]
      rfl
    rw [e, e'] at key
    exact key
  -- unstable part
  have hu : HolOn U (lemma3Unstable τ (fun θ : U => (N θ).restrictScalars ℝ)
      (fun θ : U => η θ)) := by
    have key := seriesSol_holOn hU (σ := σ) (B := N) (η := fun θ => -(N θ (η θ))) τ hτ hσ hN
      (hN.clm_apply hη).neg (C := max C 1) (q := b) (M := max C 1 * b * M) hb0 hb
      (fun θ k => h.norm_cocycle_N_le hb0 θ k)
      (fun θ => by
        rw [norm_neg]
        have h1 : ‖(N (θ : E)).restrictScalars ℝ‖ ≤ max C 1 * b := by
          simpa [cocycle] using h.norm_cocycle_N_le hb0 θ 1
        exact ((N (θ : E)).restrictScalars ℝ).le_opNorm _ |>.trans
          (mul_le_mul h1 (hηb θ) (norm_nonneg _) (mul_nonneg hC1 hb0)))
    exact key
  exact hs.add hu

/-- The rotation `θ ↦ θ + ω` as a bijection of a set `U` with `θ ∈ U ↔ θ + ω ∈ U`. -/
def shiftEquiv (ω : E) (U : Set E) (hω : ∀ θ, θ ∈ U ↔ θ + ω ∈ U) : U ≃ U where
  toFun θ := ⟨θ + ω, (hω θ).mp θ.2⟩
  invFun θ := ⟨θ - ω, (hω _).mpr (by simp)⟩
  left_inv θ := by ext; simp
  right_inv θ := by ext; simp

@[simp] theorem shiftEquiv_apply (ω : E) (U : Set E) (hω : ∀ θ, θ ∈ U ↔ θ + ω ∈ U) (θ : U) :
    ((shiftEquiv ω U hω θ : U) : E) = θ + ω := rfl

@[simp] theorem shiftEquiv_symm_apply (ω : E) (U : Set E) (hω : ∀ θ, θ ∈ U ↔ θ + ω ∈ U)
    (θ : U) : (((shiftEquiv ω U hω).symm θ : U) : E) = θ - ω := rfl

/-- **Lemma 3, analyticity, for the rotation `θ ↦ θ + ω` on a rotation-invariant open set `U`**
(e.g. the strip `Γ_δ`). -/
theorem lemma3Sol_holOn_shift (hU : IsOpen U) (ω : E) (hω : ∀ θ, θ ∈ U ↔ θ + ω ∈ U)
    {A P N : E → X →L[ℂ] X} {η : E → X}
    (hA : DifferentiableOn ℂ A U) (hP : DifferentiableOn ℂ P U) (hN : DifferentiableOn ℂ N U)
    (hη : DifferentiableOn ℂ η U) {C a b M : ℝ}
    (h : IsDichotomyGen (shiftEquiv ω U hω) (fun θ : U => (A θ).restrictScalars ℝ)
      (fun θ : U => (P θ).restrictScalars ℝ) (fun θ : U => (N θ).restrictScalars ℝ) C a b)
    (ha0 : 0 ≤ a) (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1) (hηb : ∀ θ : U, ‖η θ‖ ≤ M) :
    HolOn U (lemma3Sol (shiftEquiv ω U hω) (fun θ : U => (A θ).restrictScalars ℝ)
      (fun θ : U => (P θ).restrictScalars ℝ) (fun θ : U => (N θ).restrictScalars ℝ)
      (fun θ : U => η θ)) :=
  lemma3Sol_holOn hU (shiftEquiv ω U hω) (σ := fun θ => θ + ω) (σ' := fun θ => θ - ω)
    (fun _ => rfl) (fun _ => rfl) (differentiableOn_id.add_const ω)
    (differentiableOn_id.sub_const ω) hA hP hN hη h ha0 ha hb0 hb hηb

end Lemma3

end QPFoliation
