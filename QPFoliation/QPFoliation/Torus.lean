import QPFoliation.Superposition
import QPFoliation.Lemma3

/-!
# Existence and uniqueness of the invariant torus (appendix, Theorem 9)

An abstract Banach-space version of the invariant-torus theorem, derived from Lemma 3
(`Lemma3.lean`) and the Newton–Kantorovich theorem (`Kantorovich.lean`), exactly along the lines
of the proof sketched in the paper:

* the unknown is `Δ = K - K₀` in the Banach space of **bounded** functions `Θ → X` with the
  supremum norm (`lp (fun _ : Θ => X) ∞`); `Θ` is an arbitrary set and `τ` a bijection of it;
* `𝒯(Δ)(θ) = Δ(θ+ω) - A₀(θ)Δ(θ) - N(Δ(θ),θ) - E(θ) = Δ(θ+ω) - F(K₀(θ)+Δ(θ),θ) + K₀(θ+ω)`
  (eq. TOR-implicit);
* `D𝒯(0)κ = κ(·+ω) - A₀ κ` is invertible by Lemma 3, with `‖D𝒯(0)⁻¹‖ ≤ μ = C(1/(1-a)+b/(1-b))`;
* `D𝒯` is `ν`-Lipschitz, where `ν` is a Lipschitz constant of `D₁F` on the `r_F`-neighbourhood
  of `K₀`.

**Assumed, not derived:** `F(·,θ)` is `C¹` on the `r_F`-neighbourhood of `K₀` with a uniformly
Lipschitz derivative (in the paper this follows from analyticity and a Cauchy estimate), the
linearisation `A₀` is uniformly bounded, and it has an exponential dichotomy in the *corrected*
sense `IsDichotomyGen` with rates `a, b < 1` (this is what `1 ∈ 𝓡(A₀;ω)` should mean, see
`lemma3_fails_for_literal_definition`). **Not formalised:** holomorphy of `K` on a strip and
realness.
-/

namespace QPFoliation

open scoped ENNReal
open Set Metric

section Torus

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The shift `κ ↦ κ(· + ω)` on bounded functions. -/
noncomputable def lpShift (τ : Θ → Θ) :
    lp (fun _ : Θ => X) ∞ →L[ℝ] lp (fun _ : Θ => X) ∞ :=
  lpComp (E := fun _ : Θ => X) τ fun _ => ContinuousLinearMap.id ℝ X

theorem lpShift_apply (τ : Θ → Θ) (g : lp (fun _ : Θ => X) ∞) (θ : Θ) :
    lpShift τ g θ = g (τ θ) :=
  lpComp_apply (E := fun _ : Θ => X) (K := 1) (fun _ => ContinuousLinearMap.norm_id_le) g θ

/-- Hypotheses of the invariant-torus theorem (see the module docstring). -/
structure TorusHyp (τ : Θ ≃ Θ) (F : X → Θ → X) (DF : X → Θ → X →L[ℝ] X) (K₀ : Θ → X)
    (P N : Θ → X →L[ℝ] X) (C a b rF nu KA : ℝ) : Prop where
  rF_pos : 0 < rF
  nu_pos : 0 < nu
  C_pos : 0 < C
  a_nonneg : 0 ≤ a
  a_lt : a < 1
  b_nonneg : 0 ≤ b
  b_lt : b < 1
  /-- `F(·,θ)` is differentiable on the `r_F`-neighbourhood of `K₀(θ)` -/
  hasFDeriv : ∀ θ x, ‖x - K₀ θ‖ < rF → HasFDerivAt (fun x => F x θ) (DF x θ) x
  /-- `D₁F` is `ν`-Lipschitz there, uniformly in `θ` -/
  lip : ∀ θ x y, ‖x - K₀ θ‖ < rF → ‖y - K₀ θ‖ < rF → ‖DF x θ - DF y θ‖ ≤ nu * ‖x - y‖
  /-- `A₀(θ) = D₁F(K₀(θ),θ)` is uniformly bounded -/
  A_bound : ∀ θ, ‖DF (K₀ θ) θ‖ ≤ KA
  /-- `1 ∈ 𝓡(A₀;ω)` in the corrected sense -/
  dich : IsDichotomyGen τ (fun θ => DF (K₀ θ) θ) P N C a b

variable {τ : Θ ≃ Θ} {F : X → Θ → X} {DF : X → Θ → X →L[ℝ] X} {K₀ : Θ → X}
  {P N : Θ → X →L[ℝ] X} {C a b rF nu KA : ℝ}

/-- Fibre map of the nonlinearity: `u ↦ F(K₀(θ)+u,θ) - K₀(θ+ω)` (`= A₀ u + N(u,θ) + E(θ)`). -/
def torusN (τ : Θ ≃ Θ) (F : X → Θ → X) (K₀ : Θ → X) (θ : Θ) (u : X) : X :=
  F (K₀ θ + u) θ - K₀ (τ θ)

/-- Its derivative `D₁F(K₀(θ)+u,θ)`. -/
def torusN' (DF : X → Θ → X →L[ℝ] X) (K₀ : Θ → X) (θ : Θ) (u : X) : X →L[ℝ] X :=
  DF (K₀ θ + u) θ

/-- The operator `𝒯` of (TOR-implicit). -/
noncomputable def torusT (τ : Θ ≃ Θ) (F : X → Θ → X) (K₀ : Θ → X)
    (Δ : lp (fun _ : Θ => X) ∞) : lp (fun _ : Θ => X) ∞ :=
  lpShift τ Δ - lpNem (E := fun _ : Θ => X) id (torusN τ F K₀) Δ

/-- The Fréchet derivative `D𝒯(Δ)κ = κ(·+ω) - D₁F(K₀+Δ,·)κ`. -/
noncomputable def torusDT (τ : Θ ≃ Θ) (DF : X → Θ → X →L[ℝ] X) (K₀ : Θ → X)
    (Δ : lp (fun _ : Θ => X) ∞) : lp (fun _ : Θ => X) ∞ →L[ℝ] lp (fun _ : Θ => X) ∞ :=
  lpShift τ - lpComp (E := fun _ : Θ => X) id fun θ => torusN' DF K₀ θ (Δ θ)

namespace TorusHyp

variable (H : TorusHyp τ F DF K₀ P N C a b rF nu KA)
include H

theorem N_hasFDerivAt (θ : Θ) (u : X) (hu : ‖u‖ < rF) :
    HasFDerivAt (torusN τ F K₀ θ) (torusN' DF K₀ θ u) u := by
  have h1 : HasFDerivAt (fun u : X => K₀ θ + u) (ContinuousLinearMap.id ℝ X) u :=
    (hasFDerivAt_id u).const_add (K₀ θ)
  have h2 := (H.hasFDeriv θ (K₀ θ + u) (by simpa using hu)).comp u h1
  have h3 := h2.sub_const (K₀ (τ θ))
  rw [ContinuousLinearMap.comp_id] at h3
  exact h3

theorem N_lip (θ : Θ) (u v : X) (hu : ‖u‖ < rF) (hv : ‖v‖ < rF) :
    ‖torusN' DF K₀ θ u - torusN' DF K₀ θ v‖ ≤ nu * ‖u - v‖ := by
  have := H.lip θ (K₀ θ + u) (K₀ θ + v) (by simpa using hu) (by simpa using hv)
  simpa [torusN'] using this

theorem N'_zero_le (θ : Θ) : ‖torusN' DF K₀ θ 0‖ ≤ KA := by
  simpa [torusN'] using H.A_bound θ

theorem mu_pos : 0 < lemma3Const C a b := by
  unfold lemma3Const
  have h1 : 0 < (1 - a)⁻¹ := inv_pos.mpr (by linarith [H.a_lt])
  have h2 : 0 ≤ b * (1 - b)⁻¹ := mul_nonneg H.b_nonneg (inv_nonneg.mpr (by linarith [H.b_lt]))
  exact mul_pos H.C_pos (by linarith)

end TorusHyp

section Main

variable [CompleteSpace X] (H : TorusHyp τ F DF K₀ P N C a b rF nu KA)
include H

omit [CompleteSpace X] in
theorem torusDT_zero_apply (κ : lp (fun _ : Θ => X) ∞) (θ : Θ) :
    torusDT τ DF K₀ 0 κ θ = κ (τ θ) - DF (K₀ θ) θ (κ θ) := by
  have hb : ∀ θ, ‖torusN' DF K₀ θ ((0 : lp (fun _ : Θ => X) ∞) θ)‖ ≤ KA := fun θ => by
    show ‖DF (K₀ θ + 0) θ‖ ≤ KA
    simpa using H.A_bound θ
  show lpShift τ κ θ - lpComp (E := fun _ : Θ => X) id
    (fun θ => torusN' DF K₀ θ ((0 : lp (fun _ : Θ => X) ∞) θ)) κ θ = _
  rw [lpShift_apply, lpComp_apply (E := fun _ : Θ => X) hb]
  show κ (τ θ) - DF (K₀ θ + 0) θ (κ θ) = _
  rw [add_zero]

/-- **`D𝒯(0)` is invertible by Lemma 3**, with `‖D𝒯(0)⁻¹‖ ≤ μ = C (1/(1-a) + b/(1-b))`. -/
theorem torus_linear_equiv :
    ∃ L : lp (fun _ : Θ => X) ∞ ≃L[ℝ] lp (fun _ : Θ => X) ∞,
      (L : lp (fun _ : Θ => X) ∞ →L[ℝ] lp (fun _ : Θ => X) ∞) = torusDT τ DF K₀ 0 ∧
      ‖(L.symm : lp (fun _ : Θ => X) ∞ →L[ℝ] lp (fun _ : Θ => X) ∞)‖ ≤ lemma3Const C a b := by
  have hd := H.dich
  have ha0 := H.a_nonneg; have ha := H.a_lt; have hb0 := H.b_nonneg; have hb := H.b_lt
  have hηb : ∀ (η : lp (fun _ : Θ => X) ∞) (θ : Θ), ‖η θ‖ ≤ ‖η‖ := fun η θ =>
    lp_norm_apply_le η θ
  set A₀ : Θ → X →L[ℝ] X := fun θ => DF (K₀ θ) θ with hA₀
  let sol : lp (fun _ : Θ => X) ∞ → lp (fun _ : Θ => X) ∞ := fun η =>
    lpOfFun (E := fun _ : Θ => X) (lemma3Sol τ A₀ P N fun θ => η θ)
  have hsol : ∀ η θ, sol η θ = lemma3Sol τ A₀ P N (fun θ => η θ) θ := fun η θ =>
    lpOfFun_apply (E := fun _ : Θ => X) (lemma3Sol_bound hd ha0 ha hb0 hb (hηb η)) θ
  let S : lp (fun _ : Θ => X) ∞ →ₗ[ℝ] lp (fun _ : Θ => X) ∞ :=
    { toFun := sol
      map_add' := fun η η' => by
        refine lp_ext_iff.mpr fun θ => ?_
        have e := congrFun (lemma3Sol_add hd ha0 ha hb0 hb (hηb η) (hηb η')) θ
        show sol (η + η') θ = sol η θ + sol η' θ
        rw [hsol, hsol, hsol]
        exact e
      map_smul' := fun c η => by
        refine lp_ext_iff.mpr fun θ => ?_
        have e := congrFun (lemma3Sol_smul hd ha0 ha hb0 hb (hηb η) c) θ
        show sol (c • η) θ = c • sol η θ
        rw [hsol, hsol]
        exact e }
  have hμ0 : 0 ≤ lemma3Const C a b := H.mu_pos.le
  have hSb : ∀ η, ‖S η‖ ≤ lemma3Const C a b * ‖η‖ := fun η =>
    lp.norm_le_of_forall_le (mul_nonneg hμ0 (norm_nonneg _)) fun θ => by
      show ‖sol η θ‖ ≤ _
      rw [hsol]
      exact lemma3Sol_bound hd ha0 ha hb0 hb (hηb η) θ
  let Sc : lp (fun _ : Θ => X) ∞ →L[ℝ] lp (fun _ : Θ => X) ∞ :=
    S.mkContinuous (lemma3Const C a b) hSb
  have hSc : ∀ η θ, Sc η θ = lemma3Sol τ A₀ P N (fun θ => η θ) θ := hsol
  have h₁ : Function.LeftInverse Sc (torusDT τ DF K₀ 0) := by
    intro κ
    refine lp_ext_iff.mpr fun θ => ?_
    rw [hSc]
    have hy : ∀ θ, κ (τ θ) = A₀ θ (κ θ) + torusDT τ DF K₀ 0 κ θ := fun θ => by
      rw [torusDT_zero_apply H]; abel
    exact (congrFun (lemma3Sol_unique hd ha0 ha hb0 hb (hηb (torusDT τ DF K₀ 0 κ))
      (hηb κ) hy) θ).symm
  have h₂ : Function.RightInverse Sc (torusDT τ DF K₀ 0) := by
    intro η
    refine lp_ext_iff.mpr fun θ => ?_
    rw [torusDT_zero_apply H, hSc, hSc, lemma3Sol_spec hd ha0 ha hb0 hb (hηb η)]
    abel
  refine ⟨ContinuousLinearEquiv.equivOfInverse (torusDT τ DF K₀ 0) Sc h₁ h₂, rfl, ?_⟩
  have e : ((ContinuousLinearEquiv.equivOfInverse (torusDT τ DF K₀ 0) Sc h₁ h₂).symm :
      lp (fun _ : Θ => X) ∞ →L[ℝ] lp (fun _ : Θ => X) ∞) = Sc := rfl
  rw [e]
  exact LinearMap.mkContinuous_norm_le S hμ0 hSb

omit [CompleteSpace X] in
/-- Zeros of `𝒯` are exactly the invariant tori `K = K₀ + Δ`. -/
theorem torusT_eq_zero_iff {ε : ℝ} (hE : ∀ θ, ‖F (K₀ θ) θ - K₀ (τ θ)‖ ≤ ε)
    {Δ : lp (fun _ : Θ => X) ∞} (hΔ : ‖Δ‖ < rF) :
    torusT τ F K₀ Δ = 0 ↔ ∀ θ, K₀ (τ θ) + Δ (τ θ) = F (K₀ θ + Δ θ) θ := by
  have h0 : ∀ θ, ‖torusN τ F K₀ θ 0‖ ≤ ε := fun θ => by simpa [torusN] using hE θ
  unfold torusT
  rw [sub_eq_zero, lp_ext_iff]
  refine forall_congr' fun θ => ?_
  rw [lpShift_apply, lpNem_apply (E := fun _ : Θ => X) H.N_hasFDerivAt H.N_lip H.N'_zero_le h0
    H.rF_pos H.nu_pos.le hΔ]
  show Δ (τ θ) = F (K₀ θ + Δ θ) θ - K₀ (τ θ) ↔ _
  rw [eq_sub_iff_add_eq, add_comm]

/-- **Invariant-torus theorem, explicit form.** Let `μ = C(1/(1-a)+b/(1-b))`, `λ = μ ε` where
`ε ≥ sup |E|` bounds the error `E(θ) = F(K₀(θ),θ) - K₀(θ+ω)`. If `λμν < 1/2` and `ρ₋ < r_F`, there
is an invariant torus `K` with `sup |K - K₀| ≤ ρ₋`, and it is the only one with
`sup |K - K₀| < min(r_F, ρ₊)`. -/
theorem torus_exists_unique {ε : ℝ} (hE : ∀ θ, ‖F (K₀ θ) θ - K₀ (τ θ)‖ ≤ ε) (hε : 0 ≤ ε)
    (hh : lemma3Const C a b * ε * lemma3Const C a b * nu < 1 / 2)
    (hr : rhoMinus (lemma3Const C a b * ε) (lemma3Const C a b) nu < rF) :
    ∃ K : Θ → X,
      (∀ θ, ‖K θ - K₀ θ‖ ≤ rhoMinus (lemma3Const C a b * ε) (lemma3Const C a b) nu) ∧
      (∀ θ, K (τ θ) = F (K θ) θ) ∧
      ∀ K' : Θ → X,
        (∃ r', r' < rF ∧ r' < rhoPlus (lemma3Const C a b * ε) (lemma3Const C a b) nu ∧
          ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
        (∀ θ, K' (τ θ) = F (K' θ) θ) → K' = K := by
  set mu := lemma3Const C a b with hmudef
  have hmu : 0 < mu := H.mu_pos
  have hnu := H.nu_pos
  obtain ⟨L, hL, hLsymm⟩ := torus_linear_equiv H
  have h0 : ∀ θ, ‖torusN τ F K₀ θ 0‖ ≤ ε := fun θ => by simpa [torusN] using hE θ
  have hT0 : ‖torusT τ F K₀ 0‖ ≤ ε := by
    unfold torusT
    rw [map_zero, zero_sub, norm_neg]
    exact norm_lpNem_zero_le (E := fun _ : Θ => X) H.N_hasFDerivAt H.N_lip H.N'_zero_le h0
      H.rF_pos hnu.le hε
  have h1 : ‖L.symm (torusT τ F K₀ 0)‖ ≤ mu * ε :=
    ((L.symm : lp (fun _ : Θ => X) ∞ →L[ℝ] lp (fun _ : Θ => X) ∞).le_opNorm _).trans
      (mul_le_mul hLsymm hT0 (norm_nonneg _) hmu.le)
  have hΩ : Convex ℝ (ball (0 : lp (fun _ : Θ => X) ∞) rF) := convex_ball _ _
  have hball : closedBall (0 : lp (fun _ : Θ => X) ∞) (rhoMinus (mu * ε) mu nu) ⊆ ball 0 rF :=
    closedBall_subset_ball hr
  have hderiv : ∀ x ∈ ball (0 : lp (fun _ : Θ => X) ∞) rF,
      HasFDerivAt (torusT τ F K₀) (torusDT τ DF K₀ x) x := fun x hx =>
    (lpShift τ).hasFDerivAt.sub
      (lpNem_hasFDerivAt (E := fun _ : Θ => X) H.N_hasFDerivAt H.N_lip H.N'_zero_le h0 H.rF_pos
        hnu.le (mem_ball_zero_iff.mp hx))
  have hlip : ∀ x ∈ ball (0 : lp (fun _ : Θ => X) ∞) rF, ∀ y ∈ ball (0 : lp (fun _ : Θ => X) ∞) rF,
      ‖torusDT τ DF K₀ x - torusDT τ DF K₀ y‖ ≤ nu * ‖x - y‖ := fun x hx y hy => by
    unfold torusDT
    rw [sub_sub_sub_cancel_left, norm_sub_rev x y]
    exact lpNem_deriv_lipschitz (E := fun _ : Θ => X) (N' := torusN' DF K₀) H.N_lip H.N'_zero_le
      H.rF_pos hnu.le (mem_ball_zero_iff.mp hy) (mem_ball_zero_iff.mp hx)
  obtain ⟨Δ, hΔ, hTΔ, huniq⟩ := kantorovich_zero hΩ hderiv (mem_ball_self H.rF_pos) L hL hmu hnu
    h1 hLsymm hlip hh hball
  have hΔr : ‖Δ‖ < rF := mem_ball_zero_iff.mp (hball hΔ)
  have hΔρ : ‖Δ‖ ≤ rhoMinus (mu * ε) mu nu := mem_closedBall_zero_iff.mp hΔ
  have hinv := (torusT_eq_zero_iff H hE hΔr).mp hTΔ
  refine ⟨fun θ => K₀ θ + Δ θ, fun θ => ?_, hinv, ?_⟩
  · rw [add_sub_cancel_left]
    exact (lp_norm_apply_le Δ θ).trans hΔρ
  · rintro K' ⟨r', hr'F, hr'ρ, hK'⟩ hK'inv
    have hρplus : 0 < rhoPlus (mu * ε) mu nu :=
      lt_of_lt_of_le (by have := mul_pos hmu hnu; positivity) (one_div_le_rhoPlus hmu hnu)
    have hbound : ∀ θ, ‖K' θ - K₀ θ‖ ≤ max r' 0 := fun θ => (hK' θ).trans (le_max_left _ _)
    set Δ' : lp (fun _ : Θ => X) ∞ := lpOfFun (E := fun _ : Θ => X) fun θ => K' θ - K₀ θ
      with hΔ'
    have hΔ'apply : ∀ θ, Δ' θ = K' θ - K₀ θ := lpOfFun_apply (E := fun _ : Θ => X) hbound
    have hΔ'norm : ‖Δ'‖ ≤ max r' 0 :=
      norm_lpOfFun_le (E := fun _ : Θ => X) (le_max_right _ _) hbound
    have hΔ'r : ‖Δ'‖ < rF := lt_of_le_of_lt hΔ'norm (max_lt hr'F H.rF_pos)
    have hΔ'ρ : ‖Δ'‖ < rhoPlus (mu * ε) mu nu := lt_of_le_of_lt hΔ'norm (max_lt hr'ρ hρplus)
    have hTΔ' : torusT τ F K₀ Δ' = 0 := by
      rw [torusT_eq_zero_iff H hE hΔ'r]
      intro θ
      rw [hΔ'apply, hΔ'apply, add_sub_cancel, add_sub_cancel]
      exact hK'inv θ
    have heq : Δ' = Δ := huniq Δ' ⟨mem_ball_zero_iff.mpr hΔ'r, mem_ball_zero_iff.mpr hΔ'ρ⟩ hTΔ'
    funext θ
    rw [← heq, hΔ'apply, add_sub_cancel]

/-- **Invariant-torus theorem in the form stated in the paper:** there are `ε, r > 0` such that
if `sup |E| < ε` then the invariance equation has a unique solution `K` with
`sup |K - K₀| < r`. As in the paper, `r = min{r_F/2, 1/(μν)}`; one may take `ε = r/(4μ)`. -/
theorem torus_theorem :
    ∃ ε > 0, ∃ r > 0, ∀ ε' < ε, (∀ θ, ‖F (K₀ θ) θ - K₀ (τ θ)‖ ≤ ε') →
      ∃! K : Θ → X, (∃ r' < r, ∀ θ, ‖K θ - K₀ θ‖ ≤ r') ∧ ∀ θ, K (τ θ) = F (K θ) θ := by
  set mu := lemma3Const C a b with hmudef
  have hmu : 0 < mu := H.mu_pos
  have hnu := H.nu_pos
  have hmn : 0 < mu * nu := mul_pos hmu hnu
  set r := min (rF / 2) (1 / (mu * nu)) with hrdef
  have hr : 0 < r := lt_min (half_pos H.rF_pos) (one_div_pos.mpr hmn)
  have hr1 : r ≤ rF / 2 := min_le_left _ _
  have hr2 : r ≤ 1 / (mu * nu) := min_le_right _ _
  refine ⟨r / (4 * mu), by positivity, r, hr, fun ε' hε' hE => ?_⟩
  set ε := max ε' 0 with hεdef
  have hε0 : 0 ≤ ε := le_max_right _ _
  have hεlt : ε < r / (4 * mu) := max_lt hε' (by positivity)
  have hE' : ∀ θ, ‖F (K₀ θ) θ - K₀ (τ θ)‖ ≤ ε := fun θ => (hE θ).trans (le_max_left _ _)
  have hlam : mu * ε < r / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * mu)).mp hεlt
    linarith
  have hmnr : mu * nu * r ≤ 1 := by
    have := (le_div_iff₀ hmn).mp hr2
    linarith
  have hh : mu * ε * mu * nu < 1 / 2 := by
    have h3 : mu * ε * (mu * nu) < r / 4 * (mu * nu) := mul_lt_mul_of_pos_right hlam hmn
    nlinarith
  have hρle : rhoMinus (mu * ε) mu nu ≤ 2 * (mu * ε) :=
    rhoMinus_le_two_mul (mul_nonneg hmu.le hε0) hmu hnu hh.le
  have hρr : rhoMinus (mu * ε) mu nu < rF := by linarith [H.rF_pos]
  obtain ⟨K, hK1, hK2, hK3⟩ := torus_exists_unique H hE' hε0 hh hρr
  refine ⟨K, ⟨⟨rhoMinus (mu * ε) mu nu, by linarith, hK1⟩, hK2⟩, ?_⟩
  rintro K' ⟨⟨r', hr', hK'⟩, hK'inv⟩
  refine hK3 K' ⟨r', by linarith [H.rF_pos], ?_, hK'⟩ hK'inv
  exact lt_of_lt_of_le (lt_of_lt_of_le hr' hr2) (one_div_le_rhoPlus hmu hnu)

end Main

end Torus

/-- **Consistency of `TorusHyp`**: it holds for `F ≡ 0`, `K₀ ≡ 0` (a superattracting torus, with
non-invertible `A₀ = 0`). This only shows that the hypotheses are not contradictory. -/
theorem torusHyp_consistent {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : Θ ≃ Θ) :
    TorusHyp τ (fun _ _ => (0 : X)) (fun _ _ => 0) (fun _ => 0)
      (fun _ => ContinuousLinearMap.id ℝ X) (fun _ => 0) 1 0 0 1 1 0 where
  rF_pos := one_pos
  nu_pos := one_pos
  C_pos := one_pos
  a_nonneg := le_rfl
  a_lt := one_pos
  b_nonneg := le_rfl
  b_lt := one_pos
  hasFDeriv := fun _ x _ => hasFDerivAt_const (0 : X) x
  lip := fun _ x y _ _ => by simp
  A_bound := fun _ => by simp
  dich := isDichotomyGen_zero τ le_rfl

end QPFoliation
