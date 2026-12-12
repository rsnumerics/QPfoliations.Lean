import QPFoliationAnalytic.Thm6Setting

/-!
# The hypotheses of Theorem 7 are satisfiable

A nonlinear example with two scalar blocks, `F(x,θ) = (x₀/2, x₁/5 + x₀²)`, where the fast block
`I = {1}` is selected. Here `ℶ_I = log 5 / log 2 ≈ 2.32`, so the non-resonance condition is
non-vacuous: it has to be checked for `j = 2`, where the resonance intervals are the points
`5/4` and `1/2`.
-/

namespace QPFoliation

open Set Metric Filter Topology

namespace Thm6Example

/-- The two multipliers. -/
noncomputable def lam : Fin 2 → ℝ := ![1 / 2, 1 / 5]

/-- The map `F(x,θ) = (x₀/2, x₁/5 + x₀²)`. -/
noncomputable def F (x : Fin 2 → ℂ) (_ : ℂ) : Fin 2 → ℂ :=
  ![(1 / 2 : ℂ) * x 0, (1 / 5 : ℂ) * x 1 + x 0 ^ 2]

/-- The linear blocks. -/
noncomputable def Lam (i : Fin 2) (_ : ℂ) : ℂ →L[ℂ] ℂ := (lam i : ℂ) • ContinuousLinearMap.id ℂ ℂ

/-- Their inverses. -/
noncomputable def LamInv (i : Fin 2) (_ : ℂ) : ℂ →L[ℂ] ℂ :=
  ((lam i : ℂ)⁻¹) • ContinuousLinearMap.id ℂ ℂ

theorem lam_pos (i : Fin 2) : 0 < lam i := by fin_cases i <;> simp [lam]

theorem propagator_const (τ : ℂ → ℂ) (c : ℂ) (θ : ℂ) (k : ℕ) :
    propagator τ (fun _ : ℂ => c • ContinuousLinearMap.id ℂ ℂ) θ k
      = c ^ k • ContinuousLinearMap.id ℂ ℂ := by
  induction k generalizing θ with
  | zero => simp [propagator]
  | succ k ih =>
    rw [propagator, ih]
    ext
    simp [pow_succ, mul_comm]

theorem norm_propagator_const (τ : ℂ → ℂ) (c : ℂ) (θ : ℂ) (k : ℕ) :
    ‖propagator τ (fun _ : ℂ => c • ContinuousLinearMap.id ℂ ℂ) θ k‖ ≤ ‖c‖ ^ k := by
  rw [propagator_const]
  calc ‖c ^ k • ContinuousLinearMap.id ℂ ℂ‖ ≤ ‖c ^ k‖ * ‖ContinuousLinearMap.id ℂ ℂ‖ :=
        norm_smul_le _ _
    _ ≤ ‖c‖ ^ k * 1 := by
        rw [norm_pow]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
    _ = ‖c‖ ^ k := mul_one _

end Thm6Example

open Thm6Example in
/-- **Non-vacuity of the hypotheses of Theorem 7** (a nonlinear example with `ℶ_I ≈ 2.32`). -/
theorem thm6Hyp_consistent :
    Thm6Hyp (Xb := fun _ : Fin 2 => ℂ) (univ : Set ℂ) (1 : ℂ) Thm6Example.F Thm6Example.Lam
      Thm6Example.LamInv Thm6Example.lam Thm6Example.lam ({1} : Finset (Fin 2))
      (1 / 5) (1 / 2) 1 2 where
  isOpen := isOpen_univ
  shift := by simp
  r_pos := one_pos
  F_holo := by
    refine Differentiable.differentiableOn ?_
    rw [differentiable_pi]
    intro i
    fin_cases i
    · simp only [F, Fin.zero_eta, Matrix.cons_val_zero]
      fun_prop
    · simp only [F, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop
  F_bound := by
    intro θ _ x hx
    have h0 : ‖x 0‖ ≤ 1 := (norm_le_pi_norm x 0).trans hx.le
    have h1 : ‖x 1‖ ≤ 1 := (norm_le_pi_norm x 1).trans hx.le
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · simp only [F, Fin.zero_eta, Matrix.cons_val_zero]
      rw [norm_mul]
      norm_num
      linarith
    · simp only [F, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h2 : ‖(1 / 5 : ℂ) * x 1‖ ≤ 1 := by
        rw [norm_mul]
        norm_num
        linarith
      have h3 : ‖x 0 ^ 2‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) h0
      exact (norm_add_le _ _).trans (by linarith)
  F_zero := by
    intro θ _
    ext i
    fin_cases i <;> simp [F]
  F_deriv := by
    intro θ _
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · simp only [F, Fin.zero_eta, Matrix.cons_val_zero]
      have h : HasFDerivAt (fun x : Fin 2 → ℂ => (1 / 2 : ℂ) * x 0)
          ((1 / 2 : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt).const_mul _
      convert h using 1
      ext x
      simp [blockDiag, Lam, lam]
    · simp only [F, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 : HasFDerivAt (fun x : Fin 2 → ℂ => (1 / 5 : ℂ) * x 1)
          ((1 / 5 : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt).const_mul _
      have h2 : HasFDerivAt (fun x : Fin 2 → ℂ => x 0 ^ 2)
          (((2 : ℕ) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)
            (0 : Fin 2 → ℂ)) ^ (2 - 1)) •
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt).pow 2
      convert h1.add h2 using 1
      ext x
      simp [blockDiag, Lam, lam]
  α_nonneg := fun i => (lam_pos i).le
  α_le_β := fun _ => le_rfl
  β_le := by intro i; fin_cases i <;> norm_num [lam]
  bm_lt_one := by norm_num
  amin_pos := by norm_num
  amin_le := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp [lam]
  amin_attained := ⟨1, by simp, by simp [lam]⟩
  I_proper := ⟨0, by simp⟩
  straight := by
    intro i β' hβ'
    refine ⟨1, fun θ _ k => ?_⟩
    have h := norm_propagator_const (fun θ => θ + 1) (lam i : ℂ) θ k
    rw [Complex.norm_real, Real.norm_of_nonneg (lam_pos i).le] at h
    rw [one_mul]
    exact h.trans (pow_le_pow_left₀ (lam_pos i).le hβ'.le k)
  Λinv_left := by
    intro i _ θ _
    have hne : (lam i : ℂ) ≠ 0 := by exact_mod_cast (lam_pos i).ne'
    ext
    simp [LamInv, Lam, hne]
  Λinv_right := by
    intro i _ θ _
    have hne : (lam i : ℂ) ≠ 0 := by exact_mod_cast (lam_pos i).ne'
    ext
    simp [LamInv, Lam, hne]
  Λinv_holo := fun _ _ => differentiableOn_const _
  inverse := by
    intro i _ α' hα' hlt
    refine ⟨1, fun θ _ k => ?_⟩
    have h := norm_propagator_const (fun θ => θ - 1) ((lam i : ℂ)⁻¹) θ k
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (lam_pos i).le] at h
    rw [one_mul, ← inv_pow]
    exact h.trans (pow_le_pow_left₀ (inv_nonneg.mpr (lam_pos i).le)
      (inv_anti₀ hα' hlt.le) k)
  nonres := by
    intro j hj2 hjb i0 hi0 i hext
    rw [Finset.mem_singleton] at hi0
    subst hi0
    -- `ℶ < 3`, hence `j = 2`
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
    · have h0 : i 0 = 0 := (key (i 0)).resolve_right hs
      rcases key (i 1) with h1 | h1
      · right; rw [h0, h1]; norm_num [lam]
      · left; rw [h0, h1]; norm_num [lam]
    · have h1 : i 1 = 0 := (key (i 1)).resolve_right hs
      rcases key (i 0) with h0 | h0
      · right; rw [h0, h1]; norm_num [lam]
      · left; rw [h0, h1]; norm_num [lam]

end QPFoliation

#print axioms QPFoliation.thm6Hyp_consistent
