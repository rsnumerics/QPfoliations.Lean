import QPFoliationAnalytic.AnalyticLemma3
import QPFoliationAnalytic.AnalyticKantorovich
import QPFoliation.Torus

/-!
# The invariant torus is holomorphic (Theorem 9, analyticity)

The abstract invariant-torus theorem `torus_theorem` (`Torus.lean`) is applied with the phase space
`Θ = ↥U`, where `U` is an open subset of a complex normed space `E` which is invariant under the
rotation (in the paper `U = Γ_δ`). If the data are holomorphic, the bounded holomorphic functions
form a closed subspace (`isClosed_holSub`, a uniform limit of holomorphic functions is
holomorphic) which is invariant under `𝒯`, `D𝒯(Δ)` and `D𝒯(0)⁻¹` (the latter by
`lemma3Sol_holOn`), so the invariant torus is holomorphic by `kantorovich_zero_mem_subspace`.

**Assumed:** the hypotheses `TorusHyp` *on `U`* (in particular the dichotomy of the linearisation
on the complex strip, which is the content of Lemma C.1), and joint complex differentiability of
`F` and of `D₁F` at the points of the `r_F`-neighbourhood of `K₀` (in the paper both follow from
the analyticity of `F`).
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

section HolSub

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The subspace of bounded **holomorphic** functions inside the bounded functions `↥U → X`. -/
def holSub (U : Set E) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Submodule ℝ (lp (fun _ : U => X) ∞) where
  carrier := {g | HolOn U (fun θ => g θ)}
  zero_mem' := by
    show HolOn U (fun θ => (0 : lp (fun _ : U => X) ∞) θ)
    exact holOn_zero
  add_mem' := fun {f g} hf hg => by
    show HolOn U (fun θ => (f + g) θ)
    exact HolOn.add hf hg
  smul_mem' := fun c g hg => by
    show HolOn U (fun θ => (c • g) θ)
    refine holOn_of_eqOn (g := fun θ => (c : ℂ) • ext0 U (fun θ => g θ) θ)
      (DifferentiableOn.const_smul hg (c : ℂ)) fun θ => ?_
    rw [ext0_apply]
    exact Complex.coe_smul c (g θ)

variable {U : Set E}

theorem mem_holSub {g : lp (fun _ : U => X) ∞} : g ∈ holSub U X ↔ HolOn U (fun θ => g θ) :=
  Iff.rfl

/-- **The bounded holomorphic functions are closed in the bounded functions** (sup norm). -/
theorem isClosed_holSub [CompleteSpace X] (hU : IsOpen U) :
    IsClosed (holSub U X : Set (lp (fun _ : U => X) ∞)) := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hg
  show HolOn U (fun θ => g θ)
  refine TendstoUniformlyOn.differentiableOn (F := fun n => ext0 U (fun θ => u n θ))
    (l := atTop) ?_ (Eventually.of_forall hu) hU
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  filter_upwards [eventually_ge_atTop N] with n hn θ hθ
  rw [ext0_of_mem _ _ hθ, ext0_of_mem _ _ hθ, dist_eq_norm]
  have h1 := lp_norm_apply_le (g - u n) ⟨θ, hθ⟩
  have h2 : ‖g - u n‖ < ε := by
    rw [← dist_eq_norm, dist_comm]
    exact hN n hn
  exact lt_of_le_of_lt h1 h2

end HolSub

section Torus

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {U : Set E}
  {τ : U ≃ U} {σ σ' : E → E}
  {Fc : X → E → X} {DFc : X → E → X →L[ℂ] X} {K₀c : E → X} {Pc Nc : E → X →L[ℂ] X}
  {C a b rF nu KA : ℝ}

/-- The holomorphy hypotheses for the invariant-torus theorem on the open set `U`. -/
structure TorusHol (U : Set E) (τ : U ≃ U) (σ σ' : E → E) (Fc : X → E → X)
    (DFc : X → E → X →L[ℂ] X) (K₀c : E → X) (Pc Nc : E → X →L[ℂ] X) (rF : ℝ) : Prop where
  isOpen : IsOpen U
  /-- the rotation is the restriction of a holomorphic map `σ` (`σ θ = θ + ω`) -/
  hτ : ∀ θ : U, ((τ θ : U) : E) = σ θ
  /-- and its inverse of a holomorphic map `σ'` (`σ' θ = θ - ω`) -/
  hτ' : ∀ θ : U, ((τ.symm θ : U) : E) = σ' θ
  hσ : DifferentiableOn ℂ σ U
  hσ' : DifferentiableOn ℂ σ' U
  /-- the approximate torus is holomorphic -/
  hK₀ : DifferentiableOn ℂ K₀c U
  /-- the dichotomy projections are holomorphic (Lemma C.1) -/
  hP : DifferentiableOn ℂ Pc U
  hN : DifferentiableOn ℂ Nc U
  /-- `F` is jointly holomorphic on the `r_F`-neighbourhood of `K₀` -/
  hF : ∀ θ ∈ U, ∀ x, ‖x - K₀c θ‖ < rF →
    DifferentiableAt ℂ (fun p : X × E => Fc p.1 p.2) (x, θ)
  /-- and so is `D₁F` -/
  hDF : ∀ θ ∈ U, ∀ x, ‖x - K₀c θ‖ < rF →
    DifferentiableAt ℂ (fun p : X × E => DFc p.1 p.2) (x, θ)

variable (A : TorusHol U τ σ σ' Fc DFc K₀c Pc Nc rF)
  (H : TorusHyp τ (fun x (θ : U) => Fc x θ) (fun x (θ : U) => (DFc x θ).restrictScalars ℝ)
    (fun θ : U => K₀c θ) (fun θ : U => (Pc θ).restrictScalars ℝ)
    (fun θ : U => (Nc θ).restrictScalars ℝ) C a b rF nu KA)

include A in
theorem TorusHol.mapsTo : MapsTo σ U U := fun θ hθ => by
  rw [← A.hτ ⟨θ, hθ⟩]
  exact (τ ⟨θ, hθ⟩).2

include A in
/-- `θ ↦ (K₀(θ) + Δ(θ), θ)` is holomorphic for holomorphic `Δ`. -/
theorem TorusHol.graph_differentiableAt {Δ : U → X} (hΔ : HolOn U Δ) (θ : U) :
    DifferentiableAt ℂ (fun θ : E => (K₀c θ + ext0 U Δ θ, θ)) θ :=
  (((A.hK₀ θ θ.2).differentiableAt (A.isOpen.mem_nhds θ.2)).add
    (hΔ.differentiableAt A.isOpen θ)).prodMk differentiableAt_id

include A H in
/-- **`𝒯` preserves holomorphy.** -/
theorem torusT_mem_holSub {ε : ℝ}
    (hE : ∀ θ : U, ‖Fc (K₀c θ) θ - K₀c (τ θ)‖ ≤ ε) {Δ : lp (fun _ : U => X) ∞}
    (hΔr : ‖Δ‖ < rF) (hΔ : Δ ∈ holSub U X) :
    torusT τ (fun x (θ : U) => Fc x θ) (fun θ : U => K₀c θ) Δ ∈ holSub U X := by
  have h0 : ∀ θ : U, ‖torusN τ (fun x (θ : U) => Fc x θ) (fun θ : U => K₀c θ) θ 0‖ ≤ ε :=
    fun θ => by simpa [torusN] using hE θ
  have happ : ∀ θ : U, torusT τ (fun x (θ : U) => Fc x θ) (fun θ : U => K₀c θ) Δ θ
      = Δ (τ θ) - (Fc (K₀c θ + Δ θ) θ - K₀c (τ θ)) := fun θ => by
    unfold torusT
    show lpShift τ Δ θ - lpNem (E := fun _ : U => X) id _ Δ θ = _
    rw [lpShift_apply, lpNem_apply (E := fun _ : U => X) H.N_hasFDerivAt H.N_lip H.N'_zero_le h0
      H.rF_pos H.nu_pos.le hΔr]
    rfl
  have hΔ' : HolOn U (fun θ => Δ θ) := hΔ
  refine holOn_of_eqOn (g := fun θ => ext0 U (fun θ => Δ θ) (σ θ)
    - (Fc (K₀c θ + ext0 U (fun θ => Δ θ) θ) θ - K₀c (σ θ))) ?_ fun θ => ?_
  · refine (DifferentiableOn.comp hΔ' A.hσ A.mapsTo).sub (DifferentiableOn.sub ?_
      (A.hK₀.comp A.hσ A.mapsTo))
    intro θ hθ
    have hbd : ‖K₀c θ + ext0 U (fun θ => Δ θ) θ - K₀c θ‖ < rF := by
      rw [add_sub_cancel_left, ext0_of_mem _ _ hθ]
      exact lt_of_le_of_lt (lp_norm_apply_le Δ _) hΔr
    exact (DifferentiableAt.comp θ (g := fun p : X × E => Fc p.1 p.2)
      (f := fun θ : E => (K₀c θ + ext0 U (fun θ => Δ θ) θ, θ)) (A.hF θ hθ _ hbd)
      (A.graph_differentiableAt hΔ' ⟨θ, hθ⟩)).differentiableWithinAt
  · rw [happ, ← A.hτ θ, ext0_apply, ext0_apply]

include A H in
/-- **`D𝒯(Δ)` preserves holomorphy.** -/
theorem torusDT_mem_holSub {Δ κ : lp (fun _ : U => X) ∞}
    (hΔr : ‖Δ‖ < rF) (hΔ : Δ ∈ holSub U X) (hκ : κ ∈ holSub U X) :
    torusDT τ (fun x (θ : U) => (DFc x θ).restrictScalars ℝ) (fun θ : U => K₀c θ) Δ κ
      ∈ holSub U X := by
  have hb := nem_deriv_bound (E := fun _ : U => X) (ψ := id) H.N_lip H.N'_zero_le H.rF_pos
    H.nu_pos.le hΔr
  have happ : ∀ θ : U,
      torusDT τ (fun x (θ : U) => (DFc x θ).restrictScalars ℝ) (fun θ : U => K₀c θ) Δ κ θ
      = κ (τ θ) - DFc (K₀c θ + Δ θ) θ (κ θ) := fun θ => by
    show lpShift τ κ θ - lpComp (E := fun _ : U => X) id _ κ θ = _
    rw [lpShift_apply]
    congr 1
    exact lpComp_apply (E := fun _ : U => X) (ψ := id) hb κ θ
  have hΔ' : HolOn U (fun θ => Δ θ) := hΔ
  have hκ' : HolOn U (fun θ => κ θ) := hκ
  refine holOn_of_eqOn (g := fun θ => ext0 U (fun θ => κ θ) (σ θ)
    - DFc (K₀c θ + ext0 U (fun θ => Δ θ) θ) θ (ext0 U (fun θ => κ θ) θ)) ?_ fun θ => ?_
  · refine (DifferentiableOn.comp hκ' A.hσ A.mapsTo).sub (DifferentiableOn.clm_apply ?_ hκ')
    intro θ hθ
    have hbd : ‖K₀c θ + ext0 U (fun θ => Δ θ) θ - K₀c θ‖ < rF := by
      rw [add_sub_cancel_left, ext0_of_mem _ _ hθ]
      exact lt_of_le_of_lt (lp_norm_apply_le Δ _) hΔr
    exact (DifferentiableAt.comp θ (g := fun p : X × E => DFc p.1 p.2)
      (f := fun θ : E => (K₀c θ + ext0 U (fun θ => Δ θ) θ, θ)) (A.hDF θ hθ _ hbd)
      (A.graph_differentiableAt hΔ' ⟨θ, hθ⟩)).differentiableWithinAt
  · rw [happ, ← A.hτ θ, ext0_apply, ext0_apply, ext0_apply]

include A H in
/-- The linearisation `A₀(θ) = D₁F(K₀(θ),θ)` is holomorphic. -/
theorem TorusHol.A₀_differentiableOn :
    DifferentiableOn ℂ (fun θ => DFc (K₀c θ) θ) U := by
  intro θ hθ
  have hbd : ‖K₀c θ - K₀c θ‖ < rF := by simpa using H.rF_pos
  have hg : DifferentiableAt ℂ (fun θ : E => (K₀c θ, θ)) θ :=
    ((A.hK₀ θ hθ).differentiableAt (A.isOpen.mem_nhds hθ)).prodMk differentiableAt_id
  exact (DifferentiableAt.comp θ (g := fun p : X × E => DFc p.1 p.2)
    (f := fun θ : E => (K₀c θ, θ)) (A.hDF θ hθ _ hbd) hg).differentiableWithinAt

include A H in
/-- **`D𝒯(0)⁻¹` preserves holomorphy** (Lemma 3, analyticity). -/
theorem torus_inverse_mem_holSub
    (L : lp (fun _ : U => X) ∞ ≃L[ℝ] lp (fun _ : U => X) ∞)
    (hL : (L : lp (fun _ : U => X) ∞ →L[ℝ] lp (fun _ : U => X) ∞)
      = torusDT τ (fun x (θ : U) => (DFc x θ).restrictScalars ℝ) (fun θ : U => K₀c θ) 0)
    {y : lp (fun _ : U => X) ∞} (hy : y ∈ holSub U X) : L.symm y ∈ holSub U X := by
  have hd := H.dich
  have ha0 := H.a_nonneg; have ha := H.a_lt; have hb0 := H.b_nonneg; have hb := H.b_lt
  set κ := L.symm y with hκ
  have hLκ : torusDT τ (fun x (θ : U) => (DFc x θ).restrictScalars ℝ) (fun θ : U => K₀c θ) 0 κ
      = y := by
    rw [← hL]
    exact L.apply_symm_apply y
  have hyb : ∀ θ : U, ‖y θ‖ ≤ ‖y‖ := fun θ => lp_norm_apply_le y θ
  have hsol : ∀ θ : U, κ (τ θ) = (DFc (K₀c θ) θ).restrictScalars ℝ (κ θ) + y θ := fun θ => by
    have := congrArg (fun g : lp (fun _ : U => X) ∞ => g θ) hLκ
    simp only [torusDT_zero_apply H] at this
    rw [← this]
    abel
  have huniq := lemma3Sol_unique hd ha0 ha hb0 hb hyb (fun θ => lp_norm_apply_le κ θ) hsol
  have hy' : HolOn U (fun θ => y θ) := hy
  have hhol := lemma3Sol_holOn A.isOpen τ A.hτ A.hτ' A.hσ A.hσ'
    (A := fun θ => DFc (K₀c θ) θ) (P := Pc) (N := Nc) (η := ext0 U (fun θ => y θ))
    (A.A₀_differentiableOn H) A.hP A.hN hy' (C := C) (a := a) (b := b) (M := ‖y‖) hd ha0 ha hb0 hb
    (fun θ => by rw [ext0_apply]; exact hyb θ)
  have e : (fun θ : U => ext0 U (fun θ => y θ) (θ : E)) = fun θ : U => y θ :=
    funext fun θ => ext0_apply U _ θ
  rw [e] at hhol
  show HolOn U (fun θ => κ θ)
  rw [huniq]
  exact hhol

include A H in
/-- **Every zero of `𝒯` in the Kantorovich uniqueness region is holomorphic.** -/
theorem torus_zero_mem_holSub {ε : ℝ}
    (hE : ∀ θ : U, ‖Fc (K₀c θ) θ - K₀c (τ θ)‖ ≤ ε) (hε : 0 ≤ ε)
    (hh : lemma3Const C a b * ε * lemma3Const C a b * nu < 1 / 2)
    (hr : rhoMinus (lemma3Const C a b * ε) (lemma3Const C a b) nu < rF)
    {Δ : lp (fun _ : U => X) ∞} (hΔr : ‖Δ‖ < rF)
    (hΔρ : ‖Δ‖ < rhoPlus (lemma3Const C a b * ε) (lemma3Const C a b) nu)
    (hT : torusT τ (fun x (θ : U) => Fc x θ) (fun θ : U => K₀c θ) Δ = 0) :
    Δ ∈ holSub U X := by
  set mu := lemma3Const C a b with hmudef
  have hmu : 0 < mu := H.mu_pos
  have hnu := H.nu_pos
  obtain ⟨L, hL, hLsymm⟩ := torus_linear_equiv H
  have h0 : ∀ θ : U, ‖torusN τ (fun x (θ : U) => Fc x θ) (fun θ : U => K₀c θ) θ 0‖ ≤ ε :=
    fun θ => by simpa [torusN] using hE θ
  have hT0 : ‖torusT τ (fun x (θ : U) => Fc x θ) (fun θ : U => K₀c θ) 0‖ ≤ ε := by
    unfold torusT
    rw [map_zero, zero_sub, norm_neg]
    exact norm_lpNem_zero_le (E := fun _ : U => X) H.N_hasFDerivAt H.N_lip H.N'_zero_le h0
      H.rF_pos hnu.le hε
  have h1 : ‖L.symm (torusT τ (fun x (θ : U) => Fc x θ) (fun θ : U => K₀c θ) 0)‖ ≤ mu * ε :=
    ((L.symm : lp (fun _ : U => X) ∞ →L[ℝ] lp (fun _ : U => X) ∞).le_opNorm _).trans
      (mul_le_mul hLsymm hT0 (norm_nonneg _) hmu.le)
  have hΩ : Convex ℝ (ball (0 : lp (fun _ : U => X) ∞) rF) := convex_ball _ _
  have hball : closedBall (0 : lp (fun _ : U => X) ∞) (rhoMinus (mu * ε) mu nu) ⊆ ball 0 rF :=
    closedBall_subset_ball hr
  have hderiv : ∀ x ∈ ball (0 : lp (fun _ : U => X) ∞) rF,
      HasFDerivAt (torusT τ (fun x (θ : U) => Fc x θ) (fun θ : U => K₀c θ))
        (torusDT τ (fun x (θ : U) => (DFc x θ).restrictScalars ℝ) (fun θ : U => K₀c θ) x) x :=
    fun x hx => (lpShift τ).hasFDerivAt.sub
      (lpNem_hasFDerivAt (E := fun _ : U => X) H.N_hasFDerivAt H.N_lip H.N'_zero_le h0 H.rF_pos
        hnu.le (mem_ball_zero_iff.mp hx))
  have hlip : ∀ x ∈ ball (0 : lp (fun _ : U => X) ∞) rF,
      ∀ y ∈ ball (0 : lp (fun _ : U => X) ∞) rF,
      ‖torusDT τ (fun x (θ : U) => (DFc x θ).restrictScalars ℝ) (fun θ : U => K₀c θ) x
        - torusDT τ (fun x (θ : U) => (DFc x θ).restrictScalars ℝ) (fun θ : U => K₀c θ) y‖
        ≤ nu * ‖x - y‖ := fun x hx y hy => by
    unfold torusDT
    rw [sub_sub_sub_cancel_left, norm_sub_rev x y]
    exact lpNem_deriv_lipschitz (E := fun _ : U => X)
      (N' := torusN' (fun x (θ : U) => (DFc x θ).restrictScalars ℝ) (fun θ : U => K₀c θ))
      H.N_lip H.N'_zero_le H.rF_pos hnu.le (mem_ball_zero_iff.mp hy) (mem_ball_zero_iff.mp hx)
  exact kantorovich_zero_mem_subspace hΩ isOpen_ball hderiv (mem_ball_self H.rF_pos) L hL hmu hnu
    h1 hLsymm hlip hh.le hball (holSub U X) (holSub U X) (isClosed_holSub A.isOpen)
    (holSub U X).zero_mem
    (fun x hx hxH => torusT_mem_holSub A H hE (mem_ball_zero_iff.mp hx) hxH)
    (fun x hx hxH v hv => torusDT_mem_holSub A H (mem_ball_zero_iff.mp hx) hxH hv)
    (fun y hy => torus_inverse_mem_holSub A H L hL hy)
    (Or.inr ⟨mem_ball_zero_iff.mpr hΔr, mem_ball_zero_iff.mpr hΔρ⟩) hT

include A H in
/-- **Theorem 9, analyticity (explicit form).** In the situation of `torus_exists_unique` on the
open set `U`, with holomorphic data, every invariant torus `K` in the uniqueness region
`sup |K - K₀| ≤ r' < min(r_F, ρ₊)` — in particular the one given by the theorem — is holomorphic
on `U`. -/
theorem torus_holOn {ε : ℝ}
    (hE : ∀ θ : U, ‖Fc (K₀c θ) θ - K₀c (τ θ)‖ ≤ ε) (hε : 0 ≤ ε)
    (hh : lemma3Const C a b * ε * lemma3Const C a b * nu < 1 / 2)
    (hr : rhoMinus (lemma3Const C a b * ε) (lemma3Const C a b) nu < rF)
    {K : U → X} {r' : ℝ} (hr'F : r' < rF)
    (hr'ρ : r' < rhoPlus (lemma3Const C a b * ε) (lemma3Const C a b) nu)
    (hK : ∀ θ : U, ‖K θ - K₀c θ‖ ≤ r') (hinv : ∀ θ : U, K (τ θ) = Fc (K θ) θ) :
    HolOn U K := by
  set mu := lemma3Const C a b with hmudef
  have hmu : 0 < mu := H.mu_pos
  have hnu := H.nu_pos
  have hρplus : 0 < rhoPlus (mu * ε) mu nu :=
    lt_of_lt_of_le (by have := mul_pos hmu hnu; positivity) (one_div_le_rhoPlus hmu hnu)
  have hbound : ∀ θ : U, ‖K θ - K₀c θ‖ ≤ max r' 0 := fun θ => (hK θ).trans (le_max_left _ _)
  set Δ : lp (fun _ : U => X) ∞ := lpOfFun (E := fun _ : U => X) fun θ => K θ - K₀c θ with hΔ
  have hΔapply : ∀ θ : U, Δ θ = K θ - K₀c θ := lpOfFun_apply (E := fun _ : U => X) hbound
  have hΔnorm : ‖Δ‖ ≤ max r' 0 := norm_lpOfFun_le (E := fun _ : U => X) (le_max_right _ _) hbound
  have hΔr : ‖Δ‖ < rF := lt_of_le_of_lt hΔnorm (max_lt hr'F H.rF_pos)
  have hΔρ : ‖Δ‖ < rhoPlus (mu * ε) mu nu := lt_of_le_of_lt hΔnorm (max_lt hr'ρ hρplus)
  have hTΔ : torusT τ (fun x (θ : U) => Fc x θ) (fun θ : U => K₀c θ) Δ = 0 := by
    rw [torusT_eq_zero_iff H hE hΔr]
    intro θ
    rw [hΔapply, hΔapply, add_sub_cancel, add_sub_cancel]
    exact hinv θ
  have hmem : HolOn U (fun θ => Δ θ) := torus_zero_mem_holSub A H hE hε hh hr hΔr hΔρ hTΔ
  have hK₀ : HolOn U (fun θ : U => K₀c θ) := holOn_of_eqOn A.hK₀ fun _ => rfl
  have := hK₀.add hmem
  have e : (fun θ : U => K₀c θ + Δ θ) = K := funext fun θ => by rw [hΔapply, add_sub_cancel]
  rwa [e] at this

include A H in
/-- **Theorem 9 with analyticity and explicit constants.** With `μ = lemma3Const C a b` (the
constant `c` of Lemma 3 for the dichotomy) and `ν` the Lipschitz constant of `D₁F`, let
`r = min (r_F/2) (1/(μν))` and `ε = r/(4μ)`. If `sup |E| < ε` on `U` then the invariance equation
has a unique solution `K` with `sup |K - K₀| < r` on `U`, and this `K` is holomorphic on `U`. -/
theorem torus_theorem_holOn_explicit :
    ∀ ε' < min (rF / 2) (1 / (lemma3Const C a b * nu)) / (4 * lemma3Const C a b),
      (∀ θ : U, ‖Fc (K₀c θ) θ - K₀c (τ θ)‖ ≤ ε') →
      ∃ K : U → X, ((∃ r' < min (rF / 2) (1 / (lemma3Const C a b * nu)),
          ∀ θ, ‖K θ - K₀c θ‖ ≤ r') ∧ ∀ θ, K (τ θ) = Fc (K θ) θ)
        ∧ HolOn U K ∧ ∀ K' : U → X, (∃ r' < min (rF / 2) (1 / (lemma3Const C a b * nu)),
          ∀ θ, ‖K' θ - K₀c θ‖ ≤ r') → (∀ θ, K' (τ θ) = Fc (K' θ) θ) → K' = K := by
  intro ε' hε' hE
  set mu := lemma3Const C a b with hmudef
  have hmu : 0 < mu := H.mu_pos
  have hnu := H.nu_pos
  have hmn : 0 < mu * nu := mul_pos hmu hnu
  set r := min (rF / 2) (1 / (mu * nu)) with hrdef
  have hr : 0 < r := lt_min (half_pos H.rF_pos) (one_div_pos.mpr hmn)
  have hr1 : r ≤ rF / 2 := min_le_left _ _
  have hr2 : r ≤ 1 / (mu * nu) := min_le_right _ _
  set ε := max ε' 0 with hεdef
  have hε0 : 0 ≤ ε := le_max_right _ _
  have hεlt : ε < r / (4 * mu) := max_lt hε' (by positivity)
  have hE' : ∀ θ : U, ‖Fc (K₀c θ) θ - K₀c (τ θ)‖ ≤ ε := fun θ => (hE θ).trans (le_max_left _ _)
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
  have hρplus : r ≤ rhoPlus (mu * ε) mu nu := hr2.trans (one_div_le_rhoPlus hmu hnu)
  have hKb : ∃ r' < r, ∀ θ, ‖K θ - K₀c θ‖ ≤ r' := ⟨rhoMinus (mu * ε) mu nu, by linarith, hK1⟩
  refine ⟨K, ⟨hKb, hK2⟩, ?_, ?_⟩
  · obtain ⟨r', hr', hK'⟩ := hKb
    exact torus_holOn A H hE' hε0 hh hρr (by linarith [H.rF_pos]) (lt_of_lt_of_le hr' hρplus)
      hK' hK2
  · rintro K' ⟨r', hr', hK'⟩ hK'inv
    exact hK3 K' ⟨r', by linarith [H.rF_pos], lt_of_lt_of_le hr' hρplus, hK'⟩ hK'inv

include A H in
/-- **Theorem 9 with analyticity, in the form stated in the paper:** there are `ε, r > 0` such
that if `sup |E| < ε` on `U` then the invariance equation has a unique solution `K` with
`sup |K - K₀| < r` on `U`, **and this `K` is holomorphic on `U`**. Uniqueness holds among all
bounded solutions, holomorphic or not. The constants are given explicitly in
`torus_theorem_holOn_explicit`. -/
theorem torus_theorem_holOn :
    ∃ ε > 0, ∃ r > 0, ∀ ε' < ε, (∀ θ : U, ‖Fc (K₀c θ) θ - K₀c (τ θ)‖ ≤ ε') →
      ∃ K : U → X, ((∃ r' < r, ∀ θ, ‖K θ - K₀c θ‖ ≤ r') ∧ ∀ θ, K (τ θ) = Fc (K θ) θ)
        ∧ HolOn U K ∧ ∀ K' : U → X, (∃ r' < r, ∀ θ, ‖K' θ - K₀c θ‖ ≤ r') →
          (∀ θ, K' (τ θ) = Fc (K' θ) θ) → K' = K := by
  have hmu : 0 < lemma3Const C a b := H.mu_pos
  have hr : 0 < min (rF / 2) (1 / (lemma3Const C a b * nu)) :=
    lt_min (half_pos H.rF_pos) (one_div_pos.mpr (mul_pos hmu H.nu_pos))
  exact ⟨_, by positivity, _, hr, torus_theorem_holOn_explicit A H⟩

end Torus

end QPFoliation
