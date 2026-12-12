import QPFoliationAnalytic.Thm6SpecMain
import QPFoliationAnalytic.Thm6OrigConsistent

/-!
# The dichotomy-level hypotheses of Theorem 7 are satisfiable

A nonlinear example with two scalar blocks, `F(x,θ) = (x₀/5 + x₁², x₁/2)`, spectral intervals
`{1/5}` and `{1/2}`, where the fast block `I = {0}` is selected (`ℶ_I ≈ 2.32`). The dichotomy
projections are `Q 0 = 0`, `Q 1 = diag(1,0)`, `Q 2 = I`. `theorem6_spectral_example` applies
`theorem6_spectral` to it.
-/

namespace QPFoliation

open Set Metric Filter Topology Matrix

section Diag

variable {n : Type*} [Fintype n] [DecidableEq n] {Θ : Type*}

theorem spec_diag_propagator (τ : Θ → Θ) (lam : n → ℂ) (θ : Θ) (k : ℕ) :
    propagator τ (fun _ : Θ => specR (Matrix.diagonal lam)) θ k
      = specR (Matrix.diagonal (lam ^ k)) := by
  induction k generalizing θ with
  | zero =>
    rw [pow_zero]
    show _ = specR (Matrix.diagonal fun _ => (1 : ℂ))
    rw [Matrix.diagonal_one, specR_one]; rfl
  | succ k ih =>
    show (propagator τ (fun _ : Θ => specR (Matrix.diagonal lam)) (τ θ) k).comp
      (specR (Matrix.diagonal lam)) = _
    rw [ih, ← specR_mul, Matrix.diagonal_mul_diagonal]
    congr 2

theorem spec_diag_cocycle (τ : Θ → Θ) (nu : n → ℂ) (θ : Θ) (k : ℕ) :
    cocycle τ (fun _ : Θ => specR (Matrix.diagonal nu)) θ k
      = specR (Matrix.diagonal (nu ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    show _ = specR (Matrix.diagonal fun _ => (1 : ℂ))
    rw [Matrix.diagonal_one, specR_one]; rfl
  | succ k ih =>
    show (cocycle τ (fun _ : Θ => specR (Matrix.diagonal nu)) θ k).comp
      (specR (Matrix.diagonal nu)) = _
    rw [ih, ← specR_mul, Matrix.diagonal_mul_diagonal]
    congr 2

/-- A constant diagonal cocycle with a coordinate projection has an exponential dichotomy. -/
theorem spec_diag_dichotomy (τ : Θ ≃ Θ) (lam p nu : n → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, (p i = 1 ∧ nu i = 0 ∧ ‖lam i‖ ≤ a) ∨ (p i = 0 ∧ nu i * lam i = 1 ∧ ‖nu i‖ ≤ b)) :
    IsDichotomyGen τ (fun _ : Θ => specR (Matrix.diagonal lam))
      (fun _ : Θ => specR (Matrix.diagonal p)) (fun _ : Θ => specR (Matrix.diagonal nu))
      1 a b where
  idem θ x := by
    funext i
    simp only [specR_apply, Matrix.mulVec_diagonal]
    rcases h i with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> simp [h1]
  inv θ x := by
    funext i
    simp only [specR_apply, Matrix.mulVec_diagonal]
    ring
  right_inv θ y := by
    funext i
    simp only [specR_apply, Matrix.mulVec_diagonal, Pi.sub_apply]
    rcases h i with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · simp [h1, h2]
    · rw [h1, ← mul_assoc, mul_comm (lam i), h2]; ring
  left_inv θ x := by
    funext i
    simp only [specR_apply, Matrix.mulVec_diagonal, Pi.sub_apply]
    rcases h i with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · simp [h1, h2]
    · rw [h1, ← mul_assoc, h2]; ring
  N_P θ y := by
    funext i
    simp only [specR_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases h i with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> simp [h1, h2]
  stable θ k := by
    rw [spec_diag_propagator, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg ha k) fun x => ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg ha k) (norm_nonneg _))]
    intro i
    simp only [ContinuousLinearMap.comp_apply, specR_apply, Matrix.mulVec_diagonal, Pi.pow_apply]
    rcases h i with ⟨h1, -, h3⟩ | ⟨h1, -, -⟩
    · rw [h1, one_mul, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h3 k) (norm_le_pi_norm x i)
        (norm_nonneg _) (pow_nonneg ha k)
    · rw [h1, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (pow_nonneg ha k) (norm_nonneg _)
  unstable θ k := by
    rw [spec_diag_cocycle, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hb k) fun x => ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hb k) (norm_nonneg _))]
    intro i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, specR_apply, Matrix.mulVec_diagonal, Pi.pow_apply,
      Pi.sub_apply]
    rcases h i with ⟨h1, h2, -⟩ | ⟨h1, -, h3⟩
    · rcases k with _ | k
      · simp [h1]
      · rw [h2, zero_pow (Nat.succ_ne_zero k), zero_mul, norm_zero]
        exact mul_nonneg (pow_nonneg hb _) (norm_nonneg _)
    · rw [h1, zero_mul, sub_zero, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h3 k) (norm_le_pi_norm x i)
        (norm_nonneg _) (pow_nonneg hb k)

end Diag

namespace Thm6SpecExample

/-- The two multipliers, in increasing order. -/
noncomputable def lam : Fin 2 → ℝ := ![1 / 5, 1 / 2]

noncomputable def lamC : Fin 2 → ℂ := ![1 / 5, 1 / 2]

/-- The map `F(x,θ) = (x₀/5 + x₁², x₁/2)`. -/
noncomputable def F (x : Fin 2 → ℂ) (_ : ℂ) : Fin 2 → ℂ :=
  ![(1 / 5 : ℂ) * x 0 + x 1 ^ 2, (1 / 2 : ℂ) * x 1]

/-- The torus `K = 0`. -/
noncomputable def K (_ : ℂ) : Fin 2 → ℂ := 0

/-- The linearisation about the torus. -/
noncomputable def A (_ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal lamC

noncomputable def q : Fin 3 → Fin 2 → ℂ := ![![0, 0], ![1, 0], ![1, 1]]

noncomputable def nu : Fin 3 → Fin 2 → ℂ := ![![5, 2], ![0, 2], ![0, 0]]

/-- The dichotomy projections. -/
noncomputable def Q (g : Fin 3) (_ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (q g)

/-- The inverses along the kernels of the dichotomy projections. -/
noncomputable def Nd (g : Fin 3) (_ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (nu g)

/-- The frames: the coordinate vectors. -/
noncomputable def V (i : Fin 2) (_ : ℂ) : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun a _ => if a = i then 1 else 0

theorem lam_pos (i : Fin 2) : 0 < lam i := by fin_cases i <;> simp [lam]

end Thm6SpecExample

open Thm6SpecExample Thm6OrigExample in
/-- **Non-vacuity of the dichotomy-level hypotheses of Theorem 7.** -/
theorem thm6SpecHyp_consistent :
    Thm6SpecHyp (d := fun _ : Fin 2 => 1) Thm6OrigExample.cj (1 : ℂ) Thm6SpecExample.F
      Thm6SpecExample.K Thm6SpecExample.A Thm6SpecExample.Q Thm6SpecExample.Nd Thm6SpecExample.V
      Thm6SpecExample.lam Thm6SpecExample.lam ({0} : Finset (Fin 2)) (1 / 5) (1 / 2) 1 2 1 where
  isConj := isConj_cj
  omega := by simp [cj]
  δ₀_pos := one_pos
  A_hol := Prop4Hol.const _
  r_pos := one_pos
  K_holo := differentiableOn_const _
  K_bound := fun θ _ => by simp [Thm6SpecExample.K]
  F_holo := by
    intro θ _ x _
    refine Differentiable.differentiableAt ?_
    rw [differentiable_pi]
    intro i
    fin_cases i
    · simp only [Thm6SpecExample.F, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
    · simp only [Thm6SpecExample.F, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop
  F_bound := by
    intro θ _ x hx
    simp only [Thm6SpecExample.K, sub_zero] at hx
    have h0 : ‖x 0‖ ≤ 1 := (norm_le_pi_norm x 0).trans hx.le
    have h1 : ‖x 1‖ ≤ 1 := (norm_le_pi_norm x 1).trans hx.le
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · simp only [Thm6SpecExample.F, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2 : ‖(1 / 5 : ℂ) * x 0‖ ≤ 1 := by
        rw [norm_mul]
        norm_num
        linarith
      have h3 : ‖x 1 ^ 2‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) h1
      exact (norm_add_le _ _).trans (by linarith)
    · simp only [Thm6SpecExample.F, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [norm_mul]
      norm_num
      linarith
  K_inv := by
    intro θ _
    ext i
    fin_cases i <;> simp [Thm6SpecExample.F, Thm6SpecExample.K]
  F_deriv := by
    intro θ _
    show HasFDerivAt (fun x => Thm6SpecExample.F x θ) (matCLM (Matrix.diagonal lamC)) 0
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · simp only [Thm6SpecExample.F, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : HasFDerivAt (fun x : Fin 2 → ℂ => (1 / 5 : ℂ) * x 0)
          ((1 / 5 : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt).const_mul _
      have h2 : HasFDerivAt (fun x : Fin 2 → ℂ => x 1 ^ 2)
          (((2 : ℕ) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)
            (0 : Fin 2 → ℂ)) ^ (2 - 1)) •
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt).pow 2
      convert h1.add h2 using 1
      ext x
      simp [lamC, Matrix.mulVec_diagonal]
    · simp only [Thm6SpecExample.F, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h : HasFDerivAt (fun x : Fin 2 → ℂ => (1 / 2 : ℂ) * x 1)
          ((1 / 2 : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt).const_mul _
      convert h using 1
      ext x
      simp [lamC, Matrix.mulVec_diagonal]
  α_nonneg := fun i => (Thm6SpecExample.lam_pos i).le
  α_le_β := fun _ => le_rfl
  β_le := by intro i; fin_cases i <;> norm_num [Thm6SpecExample.lam]
  bm_lt_one := by norm_num
  amin_pos := by norm_num
  amin_le := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp [Thm6SpecExample.lam]
  amin_attained := ⟨0, by simp, by simp [Thm6SpecExample.lam]⟩
  I_proper := ⟨1, by simp⟩
  gap := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd h (by decide)
        | norm_num [Thm6SpecExample.lam]
  Q_zero := by
    intro θ _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Thm6SpecExample.Q, q]
  Q_last := by
    intro θ _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Thm6SpecExample.Q, q, Fin.last]
  dich := by
    intro g _ a b ha hb hlo hhi
    have n5 : ‖(5 : ℂ)‖ = 5 := by simp
    have n2 : ‖(2 : ℂ)‖ = 2 := by simp
    have n15 : ‖(1 / 5 : ℂ)‖ = 1 / 5 := by simp
    have n12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    fin_cases g
    · have h5 : 5 < b := by
        have := hhi 0 rfl
        simp [Thm6SpecExample.lam] at this
        linarith
      refine ⟨1, spec_diag_dichotomy _ lamC (q 0) (nu 0) ha.le hb.le fun i => ?_⟩
      fin_cases i
      · right; refine ⟨by simp [q], by simp [nu, lamC], ?_⟩
        simp only [nu, Fin.zero_eta, Matrix.cons_val_zero]; rw [n5]; exact h5.le
      · right; refine ⟨by simp [q], by simp [nu, lamC], ?_⟩
        simp only [nu, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [n2]; linarith
    · have h1 : 1 / 5 < a := by
        have := hlo 0 rfl
        simpa [Thm6SpecExample.lam] using this
      have h2 : 2 < b := by
        have := hhi 1 rfl
        simp [Thm6SpecExample.lam] at this
        linarith
      refine ⟨1, spec_diag_dichotomy _ lamC (q 1) (nu 1) ha.le hb.le fun i => ?_⟩
      fin_cases i
      · left; refine ⟨by simp [q], by simp [nu], ?_⟩
        simp only [lamC, Fin.zero_eta, Matrix.cons_val_zero]; rw [n15]; exact h1.le
      · right; refine ⟨by simp [q], by simp [nu, lamC], ?_⟩
        simp only [nu, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [n2]; exact h2.le
    · have h1 : 1 / 2 < a := by
        have := hlo 1 rfl
        simpa [Thm6SpecExample.lam] using this
      refine ⟨1, spec_diag_dichotomy _ lamC (q 2) (nu 2) ha.le hb.le fun i => ?_⟩
      fin_cases i
      · left; refine ⟨by simp [q], by simp [nu], ?_⟩
        simp only [lamC, Fin.zero_eta, Matrix.cons_val_zero]; rw [n15]; linarith
      · left; refine ⟨by simp [q], by simp [nu], ?_⟩
        simp only [lamC, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [n12]; exact h1.le
  V_hol := fun i => Prop4Hol.const _
  V_real := by
    intro i θ _ a b
    simp only [Thm6SpecExample.V, Matrix.of_apply]
    split_ifs <;> simp
  PV := by
    intro i θ _
    ext a b
    fin_cases i <;> fin_cases a <;>
      simp [Thm6SpecExample.V, Thm6SpecExample.Q, q, Matrix.mul_apply, Matrix.diagonal]
  V_range := by
    intro i θ _
    refine ⟨(Thm6SpecExample.V i θ)ᵀ, ?_⟩
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [Thm6SpecExample.V, Thm6SpecExample.Q, q, Matrix.mul_apply, Matrix.diagonal]
  V_indep := by
    intro i
    refine ⟨1, fun θ _ c => ?_⟩
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    have : (Thm6SpecExample.V i θ *ᵥ c) i = c 0 := by
      simp [Thm6SpecExample.V, Matrix.mulVec, dotProduct]
    rw [← this]
    exact norm_le_pi_norm _ i
  nonres := by
    intro j hj2 hjb i0 hi0 i hext
    rw [Finset.mem_singleton] at hi0
    subst hi0
    have hb3 : beth (1 / 5) (1 / 2) < (3 : ℕ) :=
      (step2_iff (by norm_num) (by norm_num) (by norm_num) 3).mp (by norm_num)
    have hj3 : j < 3 := by exact_mod_cast hjb.trans_lt hb3
    obtain rfl : j = 2 := by omega
    rw [nonResonant_iff]
    unfold resUpper resLower
    rw [Fin.prod_univ_two]
    obtain ⟨s, hs⟩ := hext
    rw [Finset.mem_singleton] at hs
    have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases key s with rfl | rfl
    · have h0 : i 0 = 1 := (key (i 0)).resolve_left hs
      rcases key (i 1) with h1 | h1
      · left; rw [h0, h1]; norm_num [Thm6SpecExample.lam]
      · right; rw [h0, h1]; norm_num [Thm6SpecExample.lam]
    · have h1 : i 1 = 1 := (key (i 1)).resolve_left hs
      rcases key (i 0) with h0 | h0
      · left; rw [h0, h1]; norm_num [Thm6SpecExample.lam]
      · right; rw [h0, h1]; norm_num [Thm6SpecExample.lam]

/-- Theorem 7 applied to the example. -/
theorem theorem6_spectral_example :
    ∃ P : Fin 2 → ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i θ, Thm6OrigExample.cj θ = θ →
        P i θ = Thm6SpecExample.Q i.succ θ - Thm6SpecExample.Q i.castSucc θ) ∧
      Thm6FullStatement (d := fun _ : Fin 2 => 1) Thm6OrigExample.cj (1 : ℂ) Thm6SpecExample.F
        Thm6SpecExample.K Thm6SpecExample.A P Thm6SpecExample.V Thm6SpecExample.lam
        Thm6SpecExample.lam ({0} : Finset (Fin 2)) ⌊beth (1 / 5) (1 / 2)⌋₊ 1 1 :=
  theorem6_spectral thm6SpecHyp_consistent

end QPFoliation

#print axioms QPFoliation.theorem6_spectral
#print axioms QPFoliation.Thm6SpecHyp.toProj
#print axioms QPFoliation.thm6SpecHyp_consistent
#print axioms QPFoliation.theorem6_spectral_example
