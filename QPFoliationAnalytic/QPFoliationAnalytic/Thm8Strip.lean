import QPFoliationAnalytic.AnalyticTorus
import QPFoliationAnalytic.StripDichotomyMain
import QPFoliationAnalytic.Thm6InfraTaylor
import QPFoliationAnalytic.Thm6Resolvent
import QPFoliationAnalytic.AnalyticSymmetry
import QPFoliationAnalytic.StripReflect

/-!
# Theorem 9 (invariant torus) for holomorphic data on a strip

`torus_theorem_holOn` (`AnalyticTorus.lean`) is the abstract invariant-torus theorem: its
hypotheses `TorusHyp`, `TorusHol` include a Lipschitz bound on `D₁F`, a bound on `A₀`, and an
exponential dichotomy of `A₀` on the complex strip with holomorphic projections. Here they are
derived from the hypotheses of the paper's Theorem 9:

* `K₀` is holomorphic on the strip `Γ_δ`;
* `F` is jointly holomorphic and bounded (by `MF`) on the `r_F`-neighbourhood
  `{(x, θ) : θ ∈ Γ_δ, ‖x - K₀(θ)‖ < r_F}` of the approximate torus;
* `1 ∈ 𝓡(A₀; ω)`: the linearisation `A₀(θ) = D₁F(K₀(θ), θ)` has an exponential dichotomy at
  rate `1` over the real phases, in the sense of Definition 1 (`DichAt`).

The bound on `A₀` and the Lipschitz constant of `D₁F` come from Cauchy estimates, the joint
holomorphy of `D₁F` from `differentiableOn_fderiv_left`, and the dichotomy on a thinner strip
`Γ_δ'` with holomorphic projections from Lemma C.1 (`StripHyp.strip_dichotomy`).

The conclusion (`theorem8_strip`) is the paper's: there are `δ' ∈ (0, δ]` and `ε, r > 0` such
that if `sup_{Γ_δ'} |E| < ε` then the invariance equation has a unique solution `K` on `Γ_δ'`
with `sup |K - K₀| < r`, and `K` is holomorphic.

`theorem8_strip_const` gives the constants explicitly: `r = min (r_F/2) (1/(c·D2))` and
`ε = r/(4c)`, where `c` is the constant of Lemma 3 for a dichotomy of `A₀` on the strip and `D2`
bounds `|D₁²F|` on the `r_F`-neighbourhood. This is the paper's remark that `ε` and `r` depend on
`K₀` only through `c`, `r_F` and `sup |D₁²F|`.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Metric

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A dichotomy with a constant `C` is one with any larger constant. -/
theorem IsDichotomyGen.mono_C {Θ Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {τ : Θ ≃ Θ} {A P N : Θ → Y →L[ℝ] Y} {C C' a b : ℝ} (h : IsDichotomyGen τ A P N C a b)
    (hC : C ≤ C') (ha : 0 ≤ a) (hb : 0 ≤ b) : IsDichotomyGen τ A P N C' a b where
  idem := h.idem
  inv := h.inv
  right_inv := h.right_inv
  left_inv := h.left_inv
  N_P := h.N_P
  stable θ k := (h.stable θ k).trans (mul_le_mul_of_nonneg_right hC (pow_nonneg ha k))
  unstable θ k := (h.unstable θ k).trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hb k))

/-- **Hypotheses of Theorem 9** for holomorphic data on the strip `Γ_δ = strip conj δ`. -/
structure Thm8Hyp (conj : E → E) (ω : E) (F : X → E → X) (K₀ : E → X) (δ rF MF : ℝ)
    (P N : realPts conj → X →L[ℝ] X) : Prop where
  isConj : IsConj conj
  /-- the rotation vector is real -/
  omega : conj ω = ω
  δ_pos : 0 < δ
  rF_pos : 0 < rF
  /-- the approximate torus is holomorphic on the strip -/
  K₀_holo : DifferentiableOn ℂ K₀ (strip conj δ)
  /-- `F` is jointly holomorphic on the `r_F`-neighbourhood of the approximate torus -/
  F_holo : ∀ θ ∈ strip conj δ, ∀ x, ‖x - K₀ θ‖ < rF →
    DifferentiableAt ℂ (fun p : X × E => F p.1 p.2) (x, θ)
  /-- and bounded there -/
  F_bound : ∀ θ ∈ strip conj δ, ∀ x, ‖x - K₀ θ‖ < rF → ‖F x θ‖ ≤ MF
  /-- `1 ∈ 𝓡(A₀; ω)`: `A₀(θ) = D₁F(K₀(θ), θ)` has an exponential dichotomy at rate `1` over
  the real phases (Definition 1) -/
  res : DichAt (realShift isConj omega)
    (fun θ : realPts conj => (fderiv ℂ (fun x => F x θ) (K₀ θ)).restrictScalars ℝ) 1 P N

variable {conj : E → E} {ω : E} {F : X → E → X} {K₀ : E → X} {δ rF MF : ℝ}
  {P N : realPts conj → X →L[ℝ] X}

namespace Thm8Hyp

variable (H : Thm8Hyp conj ω F K₀ δ rF MF P N)
include H

/-- The `r_F`-neighbourhood of the approximate torus, an open set. -/
def nbhd (K₀ : E → X) (conj : E → E) (δ rF : ℝ) : Set (X × E) :=
  (Prod.snd ⁻¹' strip conj δ) ∩ (fun p : X × E => p.1 - K₀ p.2) ⁻¹' ball 0 rF

theorem mem_nbhd {p : X × E} : p ∈ nbhd K₀ conj δ rF ↔ p.2 ∈ strip conj δ ∧ ‖p.1 - K₀ p.2‖ < rF :=
  by simp [nbhd, mem_ball_zero_iff]

theorem isOpen_nbhd : IsOpen (nbhd K₀ conj δ rF) := by
  refine ContinuousOn.isOpen_inter_preimage ?_ ((H.isConj.isOpen_strip δ).preimage continuous_snd)
    isOpen_ball
  exact continuousOn_fst.sub (H.K₀_holo.continuousOn.comp continuousOn_snd fun p hp => hp)

theorem F_differentiableOn :
    DifferentiableOn ℂ (fun p : X × E => F p.1 p.2) (nbhd K₀ conj δ rF) := fun p hp => by
  rw [H.mem_nbhd] at hp
  exact (H.F_holo p.2 hp.1 p.1 hp.2).differentiableWithinAt

/-- `D₁F` is jointly holomorphic on the neighbourhood. -/
theorem DF_differentiableOn :
    DifferentiableOn ℂ (fun p : X × E => fderiv ℂ (fun x => F x p.2) p.1) (nbhd K₀ conj δ rF) :=
  differentiableOn_fderiv_left (g := fun p : X × E => F p.1 p.2) H.isOpen_nbhd
    H.F_differentiableOn

theorem slice_differentiableOn {θ : E} (hθ : θ ∈ strip conj δ) :
    DifferentiableOn ℂ (fun x => F x θ) (ball (K₀ θ) rF) := fun x hx => by
  rw [mem_ball, dist_eq_norm] at hx
  have hc : DifferentiableAt ℂ (fun x : X => (x, θ)) x :=
    differentiableAt_id.prodMk (differentiableAt_const θ)
  exact (DifferentiableAt.comp (g := fun p : X × E => F p.1 p.2) x (H.F_holo θ hθ x hx)
    hc).differentiableWithinAt

theorem slice_bound {θ : E} (hθ : θ ∈ strip conj δ) : ∀ y ∈ ball (K₀ θ) rF, ‖F y θ‖ ≤ MF :=
  fun y hy => H.F_bound θ hθ y (by rwa [mem_ball, dist_eq_norm] at hy)

/-- Cauchy estimate for `D₁F` on the `3r_F/4`-neighbourhood. -/
theorem fderiv_bound {θ : E} (hθ : θ ∈ strip conj δ) {z : X} (hz : ‖z - K₀ θ‖ < 3 * rF / 4) :
    ‖fderiv ℂ (fun x => F x θ) z‖ ≤ 2 * MF / (rF / 4) := by
  have hsub : ball z (rF / 4) ⊆ ball (K₀ θ) rF := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    calc ‖w - K₀ θ‖ = ‖(w - z) + (z - K₀ θ)‖ := by abel_nf
      _ ≤ ‖w - z‖ + ‖z - K₀ θ‖ := norm_add_le _ _
      _ < rF := by linarith
  exact TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
    ((H.slice_differentiableOn hθ).mono hsub) (by linarith [H.rF_pos])
    fun y hy => H.slice_bound hθ y (hsub hy)

/-- The hypotheses hold with half the radius. -/
theorem half : Thm8Hyp conj ω F K₀ δ (rF / 2) MF P N where
  isConj := H.isConj
  omega := H.omega
  δ_pos := H.δ_pos
  rF_pos := half_pos H.rF_pos
  K₀_holo := H.K₀_holo
  F_holo := fun θ hθ x hx => H.F_holo θ hθ x (by linarith [H.rF_pos])
  F_bound := fun θ hθ x hx => H.F_bound θ hθ x (by linarith [H.rF_pos])
  res := H.res

/-- The Lipschitz constant of `D₁F` on the `r_F/2`-neighbourhood. -/
noncomputable def nu (MF rF : ℝ) : ℝ := |2 * (2 * MF / (rF / 4)) / (rF / 4)| + 1

theorem nu_pos : 0 < nu MF rF := by unfold nu; positivity

/-- Cauchy estimate for `D₁²F` on the `r_F/2`-neighbourhood. -/
theorem fderiv2_bound {θ : E} (hθ : θ ∈ strip conj δ) {z : X} (hz : ‖z - K₀ θ‖ < rF / 2) :
    ‖fderiv ℂ (fderiv ℂ fun x => F x θ) z‖ ≤ nu MF rF := by
  have hr := H.rF_pos
  have han : AnalyticOnNhd ℂ (fun x => F x θ) (Metric.ball (K₀ θ) rF) :=
    (H.slice_differentiableOn hθ).analyticOnNhd_of_completeSpace isOpen_ball
  have hd : DifferentiableOn ℂ (fderiv ℂ fun x => F x θ) (ball (K₀ θ) rF) :=
    han.fderiv.differentiableOn
  have hsub : ball z (rF / 4) ⊆ ball (K₀ θ) (3 * rF / 4) := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    calc ‖w - K₀ θ‖ = ‖(w - z) + (z - K₀ θ)‖ := by abel_nf
      _ ≤ ‖w - z‖ + ‖z - K₀ θ‖ := norm_add_le _ _
      _ < 3 * rF / 4 := by linarith
  have := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
    (hd.mono (hsub.trans (ball_subset_ball (by linarith)))) (by linarith) fun w hw => by
      have := hsub hw
      rw [mem_ball, dist_eq_norm] at this
      exact H.fderiv_bound hθ this
  exact this.trans (le_trans (le_abs_self _) (by unfold nu; linarith))

/-- `D₁F` is Lipschitz with constant `D2` on the `r_F`-neighbourhood if `|D₁²F| ≤ D2` there. -/
theorem fderiv_lip_of_bound {D2 : ℝ} {θ : E} (hθ : θ ∈ strip conj δ)
    (hD2 : ∀ x, ‖x - K₀ θ‖ < rF → ‖fderiv ℂ (fderiv ℂ fun x => F x θ) x‖ ≤ D2) {x y : X}
    (hx : ‖x - K₀ θ‖ < rF) (hy : ‖y - K₀ θ‖ < rF) :
    ‖fderiv ℂ (fun x => F x θ) x - fderiv ℂ (fun x => F x θ) y‖ ≤ D2 * ‖x - y‖ := by
  have han : AnalyticOnNhd ℂ (fun x => F x θ) (ball (K₀ θ) rF) :=
    (H.slice_differentiableOn hθ).analyticOnNhd_of_completeSpace isOpen_ball
  have hd : DifferentiableOn ℂ (fderiv ℂ fun x => F x θ) (ball (K₀ θ) rF) :=
    han.fderiv.differentiableOn
  exact (convex_ball (K₀ θ) rF).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℂ fun x => F x θ) (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds hz))
    (fun z hz => hD2 z (by rwa [mem_ball, dist_eq_norm] at hz))
    (by rw [mem_ball, dist_eq_norm]; exact hy) (by rw [mem_ball, dist_eq_norm]; exact hx)

/-- `D₁F` is Lipschitz on the `r_F/2`-neighbourhood (Cauchy estimate for `D₁²F`). -/
theorem fderiv_lip {θ : E} (hθ : θ ∈ strip conj δ) {x y : X} (hx : ‖x - K₀ θ‖ < rF / 2)
    (hy : ‖y - K₀ θ‖ < rF / 2) :
    ‖fderiv ℂ (fun x => F x θ) x - fderiv ℂ (fun x => F x θ) y‖ ≤ nu MF rF * ‖x - y‖ :=
  H.half.fderiv_lip_of_bound hθ (fun _ hz => H.fderiv2_bound hθ hz) hx hy

/-- **Lemma C.1 for `A₀`.** The linearisation `A₀(θ) = D₁F(K₀(θ), θ)` has an exponential
dichotomy on a thinner strip `Γ_δ'`, with holomorphic projections and rates `a, b < 1`. -/
theorem strip_dich : ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∃ (C a b : ℝ) (P' N' : E → X →L[ℂ] X),
    0 < C ∧ 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 ∧ DifferentiableOn ℂ P' (strip conj δ') ∧
    DifferentiableOn ℂ N' (strip conj δ') ∧
    IsDichotomyGen (stripShift H.isConj H.omega δ')
      (fun θ : strip conj δ' => (fderiv ℂ (fun x => F x θ) (K₀ θ)).restrictScalars ℝ)
      (fun θ : strip conj δ' => (P' θ).restrictScalars ℝ)
      (fun θ : strip conj δ' => (N' θ).restrictScalars ℝ) C a b := by
  have hr := H.rF_pos
  set A : E → X →L[ℂ] X := fun θ => fderiv ℂ (fun x => F x θ) (K₀ θ) with hA
  have hmaps : MapsTo (fun θ : E => (K₀ θ, θ)) (strip conj δ) (nbhd K₀ conj δ rF) :=
    fun θ hθ => H.mem_nbhd.mpr ⟨hθ, by simpa using hr⟩
  have hAholo : DifferentiableOn ℂ A (strip conj δ) :=
    H.DF_differentiableOn.comp (H.K₀_holo.prodMk differentiableOn_id) hmaps
  have hAb : ∀ θ ∈ strip conj δ, ‖A θ‖ ≤ 2 * MF / (rF / 4) := fun θ hθ =>
    H.fderiv_bound hθ (by simp; positivity)
  have HS : StripHyp conj ω A δ (2 * MF / (rF / 4)) :=
    { isConj := H.isConj, omega := H.omega, δ₀_pos := H.δ_pos, holo := hAholo, bound := hAb }
  obtain ⟨C, am, ap, ham0, ham1, hap1, hD⟩ := H.res
  have hap : 0 < ap := one_pos.trans hap1
  have hb0 : 0 ≤ ap⁻¹ := inv_nonneg.mpr hap.le
  have hb1 : ap⁻¹ < 1 := inv_lt_one_of_one_lt₀ hap1
  set a' := (am + 1) / 2
  set b' := (ap⁻¹ + 1) / 2
  have ha' : a' < 1 := by simp only [a']; linarith
  have hb' : b' < 1 := by simp only [b']; linarith
  have ha'0 : 0 ≤ a' := by simp only [a']; linarith
  have hb'0 : 0 ≤ b' := by simp only [b']; linarith
  obtain ⟨δ', hδ', hδ'δ, C', P', N', hPN, -, hD'⟩ := HS.strip_dichotomy hD ham0 hb0
    (show am < a' by simp only [a']; linarith) (show ap⁻¹ < b' by simp only [b']; linarith)
    (by nlinarith)
  exact ⟨δ', hδ', hδ'δ, max C' 1, a', b', P', N', lt_of_lt_of_le one_pos (le_max_right _ _),
    ha'0, ha', hb'0, hb', fun θ hθ => (hPN θ hθ).1.differentiableWithinAt,
    fun θ hθ => (hPN θ hθ).2.differentiableWithinAt, hD'.mono_C (le_max_left _ _) ha'0 hb'0⟩

end Thm8Hyp

/-- The radius of Theorem 9, `r = min (r_F/2) (1/(cν))`, in terms of the constant `c` of
Lemma 3, the radius `r_F` and a bound `ν` on `D₁²F`. -/
noncomputable def thm8Rad (c rF ν : ℝ) : ℝ := min (rF / 2) (1 / (c * ν))

/-- The admissible error of Theorem 9, `ε = r/(4c)`. -/
noncomputable def thm8Eps (c rF ν : ℝ) : ℝ := thm8Rad c rF ν / (4 * c)

theorem lemma3Const_pos {C a b : ℝ} (hC : 0 < C) (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1) :
    0 < lemma3Const C a b := by
  unfold lemma3Const
  have h1 : 0 < (1 - a)⁻¹ := inv_pos.mpr (by linarith)
  have h2 : 0 ≤ b * (1 - b)⁻¹ := mul_nonneg hb0 (inv_nonneg.mpr (by linarith))
  exact mul_pos hC (by linarith)

theorem thm8Rad_pos {c rF ν : ℝ} (hc : 0 < c) (hrF : 0 < rF) (hν : 0 < ν) :
    0 < thm8Rad c rF ν :=
  lt_min (half_pos hrF) (one_div_pos.mpr (mul_pos hc hν))

theorem thm8Eps_pos {c rF ν : ℝ} (hc : 0 < c) (hrF : 0 < rF) (hν : 0 < ν) :
    0 < thm8Eps c rF ν := by
  unfold thm8Eps; have := thm8Rad_pos hc hrF hν; positivity

open Thm8Hyp in
/-- **Theorem 9 with explicit constants.** Let `A₀` have an exponential dichotomy on a strip
`Γ_δ' ⊆ Γ_δ` with holomorphic projections, constant `C` and rates `a, b < 1`, so that the constant
of Lemma 3 is `c = lemma3Const C a b`, and let `|D₁²F| ≤ D2` on the `r_F`-neighbourhood of the
approximate torus. With `r = thm8Rad c r_F D2 = min (r_F/2) (1/(c·D2))` and
`ε = thm8Eps c r_F D2 = r/(4c)`: if `sup_{Γ_δ'} |E| < ε`, then the invariance equation has a
unique solution `K` on `Γ_δ'` with `sup |K - K₀| < r`, and `K` is holomorphic.

So `ε` and `r` depend on `K₀` only through `c`, `r_F` and the bound on `D₁²F`, as remarked in
the paper. -/
theorem theorem8_strip_const (H : Thm8Hyp conj ω F K₀ δ rF MF P N) {D2 : ℝ} (hD2 : 0 < D2)
    (hD2b : ∀ θ ∈ strip conj δ, ∀ x, ‖x - K₀ θ‖ < rF →
      ‖fderiv ℂ (fderiv ℂ fun x => F x θ) x‖ ≤ D2)
    {δ' C a b : ℝ} {P' N' : E → X →L[ℂ] X} (hδ'δ : δ' ≤ δ) (hC : 0 < C)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hP' : DifferentiableOn ℂ P' (strip conj δ')) (hN' : DifferentiableOn ℂ N' (strip conj δ'))
    (hD : IsDichotomyGen (stripShift H.isConj H.omega δ')
      (fun θ : strip conj δ' => (fderiv ℂ (fun x => F x θ) (K₀ θ)).restrictScalars ℝ)
      (fun θ : strip conj δ' => (P' θ).restrictScalars ℝ)
      (fun θ : strip conj δ' => (N' θ).restrictScalars ℝ) C a b) :
    ∀ ε' < thm8Eps (lemma3Const C a b) rF D2,
      (∀ θ ∈ strip conj δ', ‖F (K₀ θ) θ - K₀ (θ + ω)‖ ≤ ε') →
      ∃ K : strip conj δ' → X,
        ((∃ r' < thm8Rad (lemma3Const C a b) rF D2, ∀ θ, ‖K θ - K₀ θ‖ ≤ r') ∧
          ∀ θ, K (stripShift H.isConj H.omega δ' θ) = F (K θ) θ) ∧
        HolOn (strip conj δ') K ∧
        ∀ K' : strip conj δ' → X, (∃ r' < thm8Rad (lemma3Const C a b) rF D2,
          ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
          (∀ θ, K' (stripShift H.isConj H.omega δ' θ) = F (K' θ) θ) → K' = K := by
  have hr := H.rF_pos
  have hsub : strip conj δ' ⊆ strip conj δ := fun _ hθ => lt_of_lt_of_le hθ hδ'δ
  set U := strip conj δ'
  have hUopen : IsOpen U := H.isConj.isOpen_strip δ'
  have TH : TorusHol U (stripShift H.isConj H.omega δ') (· + ω) (· - ω) F
      (fun x θ => fderiv ℂ (fun x => F x θ) x) K₀ P' N' rF :=
    { isOpen := hUopen
      hτ := fun _ => rfl
      hτ' := fun _ => rfl
      hσ := (differentiable_id.add_const ω).differentiableOn
      hσ' := (differentiable_id.sub_const ω).differentiableOn
      hK₀ := H.K₀_holo.mono hsub
      hP := hP'
      hN := hN'
      hF := fun θ hθ x hx => H.F_holo θ (hsub hθ) x hx
      hDF := fun θ hθ x hx => H.DF_differentiableOn.differentiableAt
        (H.isOpen_nbhd.mem_nhds (H.mem_nbhd.mpr ⟨hsub hθ, hx⟩)) }
  have TY : TorusHyp (stripShift H.isConj H.omega δ') (fun x (θ : U) => F x θ)
      (fun x (θ : U) => (fderiv ℂ (fun x => F x (θ : E)) x).restrictScalars ℝ)
      (fun θ : U => K₀ θ) (fun θ : U => (P' θ).restrictScalars ℝ)
      (fun θ : U => (N' θ).restrictScalars ℝ) C a b rF D2 (2 * MF / (rF / 4)) :=
    { rF_pos := hr
      nu_pos := hD2
      C_pos := hC
      a_nonneg := ha0
      a_lt := ha1
      b_nonneg := hb0
      b_lt := hb1
      hasFDeriv := fun θ x hx => by
        have hd : DifferentiableAt ℂ (fun x => F x (θ : E)) x :=
          (H.slice_differentiableOn (hsub θ.2)).differentiableAt (isOpen_ball.mem_nhds
            (by rw [mem_ball, dist_eq_norm]; exact hx))
        exact hd.hasFDerivAt.restrictScalars ℝ
      lip := fun θ x y hx hy => by
        rw [← ContinuousLinearMap.restrictScalars_sub, ContinuousLinearMap.norm_restrictScalars]
        exact H.fderiv_lip_of_bound (hsub θ.2) (hD2b θ (hsub θ.2)) hx hy
      A_bound := fun θ => by
        rw [ContinuousLinearMap.norm_restrictScalars]
        exact H.fderiv_bound (hsub θ.2) (by simp; positivity)
      dich := hD }
  intro ε' hε' hE
  exact torus_theorem_holOn_explicit TH TY ε' hε' fun θ => hE θ θ.2

open Thm8Hyp in
/-- **Theorem 9 for holomorphic data on a strip**, with a radius `r ≤ r_F`. -/
theorem theorem8_strip_rad (H : Thm8Hyp conj ω F K₀ δ rF MF P N) :
    ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∃ ε > 0, ∃ r > 0, r ≤ rF ∧ ∀ ε' < ε,
      (∀ θ ∈ strip conj δ', ‖F (K₀ θ) θ - K₀ (θ + ω)‖ ≤ ε') →
      ∃ K : strip conj δ' → X,
        ((∃ r' < r, ∀ θ, ‖K θ - K₀ θ‖ ≤ r') ∧
          ∀ θ, K (stripShift H.isConj H.omega δ' θ) = F (K θ) θ) ∧
        HolOn (strip conj δ') K ∧
        ∀ K' : strip conj δ' → X, (∃ r' < r, ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
          (∀ θ, K' (stripShift H.isConj H.omega δ' θ) = F (K' θ) θ) → K' = K := by
  obtain ⟨δ', hδ', hδ'δ, C, a, b, P', N', hC, ha0, ha1, hb0, hb1, hP', hN', hD⟩ := H.strip_dich
  have hc := lemma3Const_pos hC ha1 hb0 hb1
  have hr2 : (0 : ℝ) < rF / 2 := half_pos H.rF_pos
  refine ⟨δ', hδ', hδ'δ, _, thm8Eps_pos hc hr2 (nu_pos H), _,
    thm8Rad_pos hc hr2 (nu_pos H), ?_,
    theorem8_strip_const H.half (nu_pos H) (fun θ hθ x hx => H.fderiv2_bound hθ hx) hδ'δ hC ha0 ha1
      hb0 hb1 hP' hN' hD⟩
  unfold thm8Rad
  linarith [min_le_left (rF / 2 / 2) (1 / (lemma3Const C a b * nu MF rF)), H.rF_pos]

/-- **Theorem 9 for holomorphic data on a strip.** Under `Thm8Hyp` there are `δ' ∈ (0, δ]` and
`ε, r > 0` such that if the error `E(θ) = F(K₀(θ), θ) - K₀(θ + ω)` satisfies
`sup_{Γ_δ'} |E| < ε`, then the invariance equation `K(θ + ω) = F(K(θ), θ)` has a unique solution
`K` on `Γ_δ'` with `sup |K - K₀| < r` (unique among all such functions, holomorphic or not),
and this solution is holomorphic. -/
theorem theorem8_strip (H : Thm8Hyp conj ω F K₀ δ rF MF P N) :
    ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∃ ε > 0, ∃ r > 0, ∀ ε' < ε,
      (∀ θ ∈ strip conj δ', ‖F (K₀ θ) θ - K₀ (θ + ω)‖ ≤ ε') →
      ∃ K : strip conj δ' → X,
        ((∃ r' < r, ∀ θ, ‖K θ - K₀ θ‖ ≤ r') ∧
          ∀ θ, K (stripShift H.isConj H.omega δ' θ) = F (K θ) θ) ∧
        HolOn (strip conj δ') K ∧
        ∀ K' : strip conj δ' → X, (∃ r' < r, ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
          (∀ θ, K' (stripShift H.isConj H.omega δ' θ) = F (K' θ) θ) → K' = K := by
  obtain ⟨δ', hδ', hδ'δ, ε, hε, r, hr, -, h⟩ := theorem8_strip_rad H
  exact ⟨δ', hδ', hδ'δ, ε, hε, r, hr, h⟩

open Thm8Hyp in
/-- **Theorem 9 with realness.** If moreover `F` and `K₀` commute with conjugations — `conj` on
the phases and an involutive isometry `J` on the state (complex conjugation of `X_ℂ` in the
paper) — then so does the invariant torus: `K(θ̄) = J(K(θ))`. In particular `K(θ)` is real for
real `θ`. As in the paper, this follows from uniqueness. -/
theorem theorem8_strip_real (H : Thm8Hyp conj ω F K₀ δ rF MF P N) {J : X → X}
    (hJ : ∀ x, J (J x) = x) (hJd : ∀ x y, ‖J x - J y‖ = ‖x - y‖)
    (hF : ∀ x, ∀ θ ∈ strip conj δ, F (J x) (conj θ) = J (F x θ))
    (hK₀ : ∀ θ ∈ strip conj δ, K₀ (conj θ) = J (K₀ θ)) :
    ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∃ ε > 0, ∃ r > 0, ∀ ε' < ε,
      (∀ θ ∈ strip conj δ', ‖F (K₀ θ) θ - K₀ (θ + ω)‖ ≤ ε') →
      ∃ K : strip conj δ' → X,
        ((∃ r' < r, ∀ θ, ‖K θ - K₀ θ‖ ≤ r') ∧
          ∀ θ, K (stripShift H.isConj H.omega δ' θ) = F (K θ) θ) ∧
        HolOn (strip conj δ') K ∧
        (∀ K' : strip conj δ' → X, (∃ r' < r, ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
          (∀ θ, K' (stripShift H.isConj H.omega δ' θ) = F (K' θ) θ) → K' = K) ∧
        ∀ θ : strip conj δ', K ⟨conj θ, H.isConj.conj_mem_strip θ.2⟩ = J (K θ) := by
  obtain ⟨δ', hδ', hδ'δ, ε, hε, r, hr, hmain⟩ := theorem8_strip H
  refine ⟨δ', hδ', hδ'δ, ε, hε, r, hr, fun ε' hε' hE => ?_⟩
  obtain ⟨K, hK, hhol, huniq⟩ := hmain ε' hε' hE
  have hsub : strip conj δ' ⊆ strip conj δ := fun _ hθ => lt_of_lt_of_le hθ hδ'δ
  refine ⟨K, hK, hhol, huniq, fun θ => ?_⟩
  refine invariant_torus_symmetric (τ := stripShift H.isConj H.omega δ')
    (γ := fun θ => ⟨conj θ, H.isConj.conj_mem_strip θ.2⟩) (F := fun x θ => F x θ)
    (K₀ := fun θ => K₀ θ) (r := r)
    (fun θ => Subtype.ext (H.isConj.invol θ)) (fun θ => Subtype.ext ?_) hJ hJd
    (fun x θ => hF x θ (hsub θ.2)) (fun θ => hK₀ θ (hsub θ.2)) hK.1 hK.2 huniq θ
  show conj (θ + ω) = conj θ + ω
  rw [H.isConj.map_add, H.omega]

/-- **Non-vacuity of `Thm8Hyp`**: the hypotheses hold for `F ≡ 0`, `K₀ ≡ 0` on the strip of
`(Fin 1 → ℂ)` (a superattracting torus), with `A₀ = 0`, `P = I`, `N = 0`. -/
theorem thm8Hyp_consistent :
    Thm8Hyp (piConj (d := 1)) (fun _ => (1 : ℂ)) (fun _ _ => (0 : ℂ)) (fun _ => 0) 1 1 0
      (fun _ => ContinuousLinearMap.id ℝ ℂ) (fun _ => 0) where
  isConj := isConj_pi
  omega := by funext i; simp [piConj]
  δ_pos := one_pos
  rF_pos := one_pos
  K₀_holo := differentiableOn_const _
  F_holo := fun _ _ _ _ => differentiableAt_const _
  F_bound := fun _ _ _ _ => by simp
  res := ⟨1, 0, 2, le_rfl, one_pos, one_lt_two, by
    simpa using isDichotomyGen_zero (X := ℂ) (realShift isConj_pi (by funext i; simp [piConj]))
      (b := 2⁻¹) (by norm_num)⟩

/-- Theorem 9 applies to the example. -/
theorem theorem8_strip_example :
    ∃ δ', 0 < δ' ∧ δ' ≤ 1 ∧ ∃ ε > 0, ∃ r > 0, ∀ ε' < ε,
      (∀ θ ∈ strip (piConj (d := 1)) δ', ‖(0 : ℂ) - 0‖ ≤ ε') →
      ∃ K : strip (piConj (d := 1)) δ' → ℂ,
        ((∃ r' < r, ∀ θ, ‖K θ - 0‖ ≤ r') ∧
          ∀ θ, K (stripShift thm8Hyp_consistent.isConj thm8Hyp_consistent.omega δ' θ) = 0) ∧
        HolOn (strip (piConj (d := 1)) δ') K ∧
        ∀ K' : strip (piConj (d := 1)) δ' → ℂ, (∃ r' < r, ∀ θ, ‖K' θ - 0‖ ≤ r') →
          (∀ θ, K' (stripShift thm8Hyp_consistent.isConj thm8Hyp_consistent.omega δ' θ) = 0) →
          K' = K :=
  theorem8_strip thm8Hyp_consistent

end QPFoliation
