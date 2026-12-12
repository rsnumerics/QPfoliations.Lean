import QPFoliationAnalytic.Thm6Torus
import QPFoliationAnalytic.Thm6SpecConsistent

/-!
# The torus hypotheses of Theorem 7 are satisfiable

The example of `Thm6SpecConsistent.lean` on the one-dimensional torus (`θ ∈ ℂ^1`): `F`, `K`,
`V`, `Q`, `Nd` do not depend on the phase, and the linearisation `torusA F K` is computed.
`theorem6_torus_example` (in `Thm6TorusUnique.lean`) applies `theorem6_torus` to it.
-/

namespace QPFoliation

open Set Metric Filter Topology Matrix

namespace TorusExample

noncomputable def F (x : Fin 2 → ℂ) (_ : Fin 1 → ℂ) : Fin 2 → ℂ := Thm6SpecExample.F x 0
noncomputable def K (_ : Fin 1 → ℂ) : Fin 2 → ℂ := 0
noncomputable def Q (g : Fin 3) (_ : Fin 1 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Thm6SpecExample.Q g 0
noncomputable def Nd (g : Fin 3) (_ : Fin 1 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Thm6SpecExample.Nd g 0
noncomputable def V (i : Fin 2) (_ : Fin 1 → ℂ) : Matrix (Fin 2) (Fin 1) ℂ := Thm6SpecExample.V i 0

/-- The linearisation is `diag(1/5, 1/2)`. -/
theorem torusA_eq (θ : Fin 1 → ℂ) : torusA F K θ = Thm6SpecExample.A 0 := by
  have h := thm6SpecHyp_consistent.F_deriv 0 (by simp [Thm6OrigExample.cj])
  have e : torusA F K θ = LinearMap.toMatrix'
      (fderiv ℂ (fun x => Thm6SpecExample.F x 0) (Thm6SpecExample.K 0) :
        (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) := rfl
  rw [e, h.fderiv]
  exact LinearMap.toMatrix'_toLin' _

end TorusExample

theorem TorusExample.omega_real : piConj (fun _ : Fin 1 => (1 : ℂ)) = fun _ => 1 := by
  funext i; simp [piConj]

open Thm6SpecExample in
/-- The dichotomies of the example, one projection per gap. -/
theorem TorusExample.dich : ∀ g : Fin 3, (∀ i : Fin 2, g = i.castSucc → 0 < lam i) →
    ∀ a b : ℝ, 0 < a → 0 < b → (∀ i : Fin 2, g = i.succ → lam i < a) →
      (∀ i : Fin 2, g = i.castSucc → 1 < b * lam i) →
      ∃ C, IsDichotomyGen (realShift (isConj_pi (d := 1)) TorusExample.omega_real)
        (fun θ : realPts (piConj (d := 1)) => specR (torusA TorusExample.F TorusExample.K θ))
        (fun θ : realPts (piConj (d := 1)) => specR (TorusExample.Q g θ))
        (fun θ : realPts (piConj (d := 1)) => specR (TorusExample.Nd g θ)) C a b := by
  intro g _ a b ha hb hlo hhi
  rw [show (fun θ : realPts (piConj (d := 1)) => specR (torusA TorusExample.F TorusExample.K θ))
      = fun _ => specR (Thm6SpecExample.A 0) from funext fun θ => by rw [TorusExample.torusA_eq]]
  simp only [TorusExample.Q, TorusExample.Nd]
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

open Thm6SpecExample in
/-- **Non-vacuity of the torus hypotheses of Theorem 7.** -/
theorem thm6TorusHyp_consistent :
    Thm6TorusHyp (d := fun _ : Fin 2 => 1) (fun _ : Fin 1 => (1 : ℂ)) TorusExample.F
      TorusExample.K TorusExample.Q TorusExample.Nd TorusExample.V
      Thm6SpecExample.lam Thm6SpecExample.lam ({0} : Finset (Fin 2)) (1 / 5) (1 / 2) where
  omega := TorusExample.omega_real
  K_per := fun _ _ => rfl
  K_an := ⟨univ, isOpen_univ, fun _ _ => trivial, differentiableOn_const _⟩
  F_per := fun _ _ _ => rfl
  F_an := by
    refine ⟨univ, isOpen_univ, fun _ _ => trivial, Differentiable.differentiableOn ?_⟩
    rw [differentiable_pi]
    intro i
    fin_cases i
    · simp only [TorusExample.F, Thm6SpecExample.F, Fin.zero_eta, Matrix.cons_val_zero]
      fun_prop
    · simp only [TorusExample.F, Thm6SpecExample.F, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      fun_prop
  V_per := fun _ _ _ => rfl
  V_an := fun i => ⟨univ, isOpen_univ, fun _ _ => trivial, fun a b => differentiableOn_const _⟩
  K_inv := by
    intro θ _
    ext i
    fin_cases i <;> simp [TorusExample.F, Thm6SpecExample.F, TorusExample.K]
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
    fin_cases i <;> fin_cases j <;> simp [TorusExample.Q, Thm6SpecExample.Q, q]
  Q_last := by
    intro θ _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TorusExample.Q, Thm6SpecExample.Q, q, Fin.last]
  res := fun g r hr => ⟨_, _, dichAt_of_rates (fun i => (lam_pos i).le)
    (TorusExample.dich g fun i _ => lam_pos i) r hr⟩
  Q_dich := fun g hg => by
    obtain ⟨r, hr⟩ := gapSet_nonempty (fun i => (lam_pos i).le) thm6SpecHyp_consistent.gap hg
    exact ⟨r, hr, dichAt_of_rates (fun i => (lam_pos i).le) (TorusExample.dich g hg) r hr⟩
  V_real := by
    intro i θ _ a b
    simp only [TorusExample.V, Thm6SpecExample.V, Matrix.of_apply]
    split_ifs <;> simp
  PV := by
    intro i θ _
    ext a b
    fin_cases i <;> fin_cases a <;>
      simp [TorusExample.V, Thm6SpecExample.V, TorusExample.Q, Thm6SpecExample.Q, q, Matrix.mul_apply, Matrix.diagonal]
  V_range := by
    intro i θ _
    refine ⟨(TorusExample.V i θ)ᵀ, ?_⟩
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [TorusExample.V, Thm6SpecExample.V, TorusExample.Q, Thm6SpecExample.Q, q, Matrix.mul_apply, Matrix.diagonal]
  V_inj := by
    intro i θ _ c hc
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    have : (TorusExample.V i θ *ᵥ c) i = c 0 := by
      simp [TorusExample.V, Thm6SpecExample.V, Matrix.mulVec, dotProduct]
    rw [← this, hc]; rfl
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

end QPFoliation

#print axioms QPFoliation.thm6TorusHyp_consistent
