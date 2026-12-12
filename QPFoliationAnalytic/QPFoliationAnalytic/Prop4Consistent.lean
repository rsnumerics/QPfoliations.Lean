import QPFoliationAnalytic.Prop4Main

/-!
# The hypotheses of Proposition 4 are satisfiable

A constant example on `ℂ²` with two oblique (non-orthogonal) rank-one spectral projections
`P₀ = [[1,1],[0,0]]`, `P₁ = [[0,-1],[0,1]]`, `A = P₀/2 + P₁/5` and the non-normalised frames
`V₀ = (2,0)ᵀ`, `V₁ = (-1,1)ᵀ`; phases in `E = ℂ` with complex conjugation, `ω = 1`.
-/

namespace QPFoliation

open Set Matrix

namespace Prop4Example

/-- Complex conjugation on the phase space `ℂ`. -/
noncomputable def cj (θ : ℂ) : ℂ := (starRingEnd ℂ) θ

theorem isConj_cj : IsConj cj where
  map_add x y := by simp [cj]
  map_smul c x := by simp [cj]
  invol x := by simp [cj]
  norm_map x := by simp [cj]

noncomputable def PP : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![!![1, 1; 0, 0], !![0, -1; 0, 1]]

noncomputable def AA : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 3 / 10; 0, 1 / 5]

noncomputable def vv : Fin 2 → Fin 2 → ℂ := ![![2, 0], ![-1, 1]]

noncomputable def VV (i : Fin 2) : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun a _ => vv i a

noncomputable def LL : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ := ![!![1 / 2, 1 / 2], !![0, 1]]

end Prop4Example

open Prop4Example in
/-- **Non-vacuity of the hypotheses of Proposition 4.** -/
theorem prop4Hyp_consistent :
    Prop4Hyp (d := fun _ : Fin 2 => 1) cj (1 : ℂ) 1 (fun _ => AA) (fun i _ => PP i)
      (fun i _ => VV i) where
  isConj := isConj_cj
  omega := by simp [cj]
  δ₀_pos := one_pos
  A_hol := Prop4Hol.const _
  P_hol := fun _ => Prop4Hol.const _
  V_hol := fun _ => Prop4Hol.const _
  P_mul := fun _ _ i k => by
    fin_cases i <;> fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [PP, Matrix.mul_apply, Fin.sum_univ_two]
  P_sum := fun _ _ => by
    ext a b; fin_cases a <;> fin_cases b <;> simp [PP, Fin.sum_univ_two, Matrix.one_apply]
  P_inv := fun _ _ i => by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [PP, AA, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  V_real := fun i _ _ a b => by
    fin_cases i <;> fin_cases a <;> simp [VV, vv]
  PV := fun i _ _ => by
    fin_cases i <;> ext a b <;> fin_cases a <;>
      simp [PP, VV, vv, Matrix.mul_apply, Fin.sum_univ_two]
  V_range := fun i _ _ => ⟨LL i, by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [PP, VV, vv, LL, Matrix.mul_apply]⟩
  V_indep := fun i => ⟨1, fun θ _ c => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    have key : ∀ a : Fin 2, 1 ≤ ‖vv i a‖ → ‖c 0‖ ≤ ‖VV i *ᵥ c‖ := by
      intro a ha
      have h1 : (VV i *ᵥ c) a = vv i a * c 0 := by
        simp [VV, Matrix.mulVec, dotProduct]
      calc ‖c 0‖ ≤ ‖vv i a‖ * ‖c 0‖ := le_mul_of_one_le_left (norm_nonneg _) ha
        _ = ‖(VV i *ᵥ c) a‖ := by rw [h1, norm_mul]
        _ ≤ ‖VV i *ᵥ c‖ := norm_le_pi_norm _ a
    fin_cases i
    · exact key 0 (by simp [vv])
    · exact key 1 (by simp [vv])⟩

open Prop4Example in
/-- Proposition 4 applied to the example. -/
theorem proposition4_example :
    ∃ δ, 0 < δ ∧ δ ≤ (1 : ℝ) ∧ ∃ W : ∀ _ : Fin 2, ℂ → Matrix (Fin 2) (Fin 1) ℂ,
      Prop4Concl (d := fun _ : Fin 2 => 1) cj (1 : ℂ) δ (fun _ => AA) (fun i _ => PP i)
        (fun i _ => VV i) W :=
  proposition4 prop4Hyp_consistent

end QPFoliation

#print axioms QPFoliation.proposition4
#print axioms QPFoliation.prop4_gramSchmidt
#print axioms QPFoliation.prop4Hyp_consistent
#print axioms QPFoliation.proposition4_example
