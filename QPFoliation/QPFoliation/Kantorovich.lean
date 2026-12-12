import Mathlib

/-!
# Newton–Kantorovich theorem (Theorem 8) and the estimates of Step 3

* `rhoMinus`, `rhoPlus` and the elementary facts about them used in the paper;
* `kantorovich_zero`: existence of a zero in the closed ball of radius `ρ₋` and its uniqueness in
  `B_{ρ₊}(x₀) ∩ Ω₀`, for `h = λμν < 1/2`. The proof is by the contraction principle for the
  simplified Newton map `x ↦ x - DT(x₀)⁻¹ T(x)`; the convergence of the Newton sequence itself
  and the limiting case `h = 1/2` are not proved in this file but in `NewtonSequence.lean`
  (`newton_kantorovich`);
* the smallness arguments in Step 3 (c), (d) of the proof of Theorem 7.
-/

namespace QPFoliation

open Set Metric

/-- `ρ₋ = (1 - √(1 - 2λμν)) / (μν)`. -/
noncomputable def rhoMinus (lam mu nu : ℝ) : ℝ := (1 - √(1 - 2 * lam * mu * nu)) / (mu * nu)

/-- `ρ₊ = (1 + √(1 - 2λμν)) / (μν)`. -/
noncomputable def rhoPlus (lam mu nu : ℝ) : ℝ := (1 + √(1 - 2 * lam * mu * nu)) / (mu * nu)

section Radii

variable {lam mu nu : ℝ}

theorem rhoMinus_mul (hmu : 0 < mu) (hnu : 0 < nu) :
    rhoMinus lam mu nu * (mu * nu) = 1 - √(1 - 2 * lam * mu * nu) :=
  div_mul_cancel₀ _ (mul_pos hmu hnu).ne'

theorem sqrt_le_one' (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu) :
    √(1 - 2 * lam * mu * nu) ≤ 1 := by
  have : 0 ≤ lam * mu * nu := by positivity
  calc √(1 - 2 * lam * mu * nu) ≤ √1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

theorem rhoMinus_nonneg (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu) :
    0 ≤ rhoMinus lam mu nu :=
  div_nonneg (sub_nonneg.mpr (sqrt_le_one' hlam hmu hnu)) (mul_pos hmu hnu).le

/-- `ρ₋` is a root of the majorant polynomial: `(μν/2) ρ² - ρ + λ = 0`. -/
theorem rhoMinus_quadratic (hmu : 0 < mu) (hnu : 0 < nu) (h : lam * mu * nu ≤ 1 / 2) :
    mu * nu * rhoMinus lam mu nu ^ 2 / 2 + lam = rhoMinus lam mu nu := by
  have hm : mu * nu ≠ 0 := (mul_pos hmu hnu).ne'
  have hs2 : √(1 - 2 * lam * mu * nu) ^ 2 = 1 - 2 * lam * mu * nu :=
    Real.sq_sqrt (by linarith)
  have hrm := rhoMinus_mul (lam := lam) hmu hnu
  apply mul_left_cancel₀ hm
  linear_combination
    ((rhoMinus lam mu nu * (mu * nu) + (1 - √(1 - 2 * lam * mu * nu))) / 2 - 1) * hrm
      + (1 / 2 : ℝ) * hs2

/-- Step 3 (d) and Theorem 9: `ρ₋ ≤ 2λ`. -/
theorem rhoMinus_le_two_mul (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu)
    (h : lam * mu * nu ≤ 1 / 2) : rhoMinus lam mu nu ≤ 2 * lam := by
  have hs0 : 0 ≤ √(1 - 2 * lam * mu * nu) := Real.sqrt_nonneg _
  have hs1 := sqrt_le_one' hlam hmu hnu
  have hs2 : √(1 - 2 * lam * mu * nu) ^ 2 = 1 - 2 * lam * mu * nu :=
    Real.sq_sqrt (by linarith)
  unfold rhoMinus
  rw [div_le_iff₀ (mul_pos hmu hnu)]
  nlinarith

/-- `λ ≤ ρ₋`: the first Newton step stays in the ball. -/
theorem le_rhoMinus (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu)
    (h : lam * mu * nu ≤ 1 / 2) : lam ≤ rhoMinus lam mu nu := by
  have hs0 : 0 ≤ √(1 - 2 * lam * mu * nu) := Real.sqrt_nonneg _
  have hs1 := sqrt_le_one' hlam hmu hnu
  have hs2 : √(1 - 2 * lam * mu * nu) ^ 2 = 1 - 2 * lam * mu * nu :=
    Real.sq_sqrt (by linarith)
  unfold rhoMinus
  rw [le_div_iff₀ (mul_pos hmu hnu)]
  nlinarith

theorem rhoMinus_le_rhoPlus (hmu : 0 < mu) (hnu : 0 < nu) :
    rhoMinus lam mu nu ≤ rhoPlus lam mu nu := by
  unfold rhoMinus rhoPlus
  have hs0 : 0 ≤ √(1 - 2 * lam * mu * nu) := Real.sqrt_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hmu hnu).le

/-- Used in the proof of Theorem 9 (`r = min{r_F/2, 1/(μν)}`): `1/(μν) ≤ ρ₊`. -/
theorem one_div_le_rhoPlus (hmu : 0 < mu) (hnu : 0 < nu) :
    1 / (mu * nu) ≤ rhoPlus lam mu nu := by
  unfold rhoPlus
  have hs0 : 0 ≤ √(1 - 2 * lam * mu * nu) := Real.sqrt_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hmu hnu).le

theorem rhoMinus_add_rhoPlus (hmu : 0 < mu) (hnu : 0 < nu) :
    mu * nu * (rhoMinus lam mu nu + rhoPlus lam mu nu) / 2 = 1 := by
  have hm : mu * nu ≠ 0 := (mul_pos hmu hnu).ne'
  unfold rhoMinus rhoPlus
  field_simp
  ring

theorem mul_rhoMinus_lt_one (hmu : 0 < mu) (hnu : 0 < nu) (h : lam * mu * nu < 1 / 2) :
    mu * nu * rhoMinus lam mu nu < 1 := by
  have hs : 0 < √(1 - 2 * lam * mu * nu) := Real.sqrt_pos.mpr (by linarith)
  rw [mul_comm, rhoMinus_mul hmu hnu]
  linarith

end Radii

/-! ## The theorem -/

section Theorem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integral mean value estimate: on a convex set where `DT` is `ν`-Lipschitz,
`‖T x - T y - DT(x₀)(x - y)‖ ≤ ν (‖x - x₀‖ + ‖y - x₀‖)/2 ‖x - y‖`. -/
theorem taylor_estimate {T : E → F} {T' : E → E →L[ℝ] F} {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hT : ∀ x ∈ Ω, HasFDerivAt T (T' x) x) {nu : ℝ}
    (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖T' x - T' y‖ ≤ nu * ‖x - y‖)
    {x₀ x y : E} (hx₀ : x₀ ∈ Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖T x - T y - T' x₀ (x - y)‖ ≤ nu * ((‖x - x₀‖ + ‖y - x₀‖) / 2) * ‖x - y‖ := by
  set γ : ℝ → E := fun t => y + t • (x - y) with hγ
  have hγmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := by
    intro t ht
    have : γ t = (1 - t) • y + t • x := by simp only [hγ, smul_sub, sub_smul, one_smul]; abel
    rw [this]
    exact hΩ hy hx (by linarith [ht.2]) ht.1 (by ring)
  set g : ℝ → F := fun t => T (γ t) - t • T' x₀ (x - y) - T y with hg
  set g' : ℝ → F := fun t => (T' (γ t) - T' x₀) (x - y) with hg'
  set B : ℝ → ℝ := fun t =>
    nu * ‖x - y‖ * ((t - t ^ 2 / 2) * ‖y - x₀‖ + t ^ 2 / 2 * ‖x - x₀‖) with hB
  set B' : ℝ → ℝ := fun t => nu * ‖x - y‖ * ((1 - t) * ‖y - x₀‖ + t * ‖x - x₀‖) with hB'
  have hγd : ∀ t, HasDerivAt γ (x - y) t := by
    intro t
    have := ((hasDerivAt_id' t).smul_const (x - y)).const_add y
    rw [one_smul] at this
    exact this
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := (hT (γ t) (hγmem t ht)).comp_hasDerivAt t (hγd t)
    have h2 := (hasDerivAt_id' t).smul_const (T' x₀ (x - y))
    have h3 := (h1.sub h2).sub_const (T y)
    rw [one_smul] at h3
    exact h3
  have hBd : ∀ t, HasDerivAt B (B' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1
      norm_num
    have h2 := (((hasDerivAt_id' t).sub h1).mul_const ‖y - x₀‖).add (h1.mul_const ‖x - x₀‖)
    exact h2.const_mul (nu * ‖x - y‖)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ B' t := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have h1 : ‖g' t‖ ≤ ‖T' (γ t) - T' x₀‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖T' (γ t) - T' x₀‖ ≤ nu * ‖γ t - x₀‖ := hLip _ (hγmem t htI) _ hx₀
    have h3 : ‖γ t - x₀‖ ≤ (1 - t) * ‖y - x₀‖ + t * ‖x - x₀‖ := by
      have : γ t - x₀ = (1 - t) • (y - x₀) + t • (x - x₀) := by
        simp only [hγ, smul_sub, sub_smul, one_smul]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t),
        Real.norm_of_nonneg ht.1]
    rcases eq_or_ne ‖x - y‖ 0 with hzero | hxy
    · have : g' t = 0 := by
        have hxy : x - y = 0 := norm_eq_zero.mp hzero
        simp [hg', hxy]
      rw [this, norm_zero]
      simp [hB', hzero]
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      have hnu0 : 0 ≤ nu :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hLip x hx y hy)) hpos
      calc ‖g' t‖ ≤ ‖T' (γ t) - T' x₀‖ * ‖x - y‖ := h1
        _ ≤ nu * ‖γ t - x₀‖ * ‖x - y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ nu * ((1 - t) * ‖y - x₀‖ + t * ‖x - x₀‖) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hnu0) (norm_nonneg _)
        _ = B' t := by simp only [hB']; ring
  have hcont : ContinuousOn g (Icc 0 1) := fun t ht =>
    (hgd t ht).continuousAt.continuousWithinAt
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont
    (fun t ht => (hgd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (B := B) (B' := B')
    (by simp [hg, hγ, hB]) hBd hbound (right_mem_Icc.mpr zero_le_one)
  have e1 : g 1 = T x - T y - T' x₀ (x - y) := by simp [hg, hγ]; abel
  have e2 : B 1 = nu * ((‖x - x₀‖ + ‖y - x₀‖) / 2) * ‖x - y‖ := by simp only [hB]; ring
  rwa [e1, e2] at hmain

variable [CompleteSpace E]

/-- **Newton–Kantorovich theorem (Theorem 8), existence and uniqueness of the zero**, for
`h = λμν < 1/2` and `μ, ν > 0`. -/
theorem kantorovich_zero {T : E → F} {T' : E → E →L[ℝ] F} {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hT : ∀ x ∈ Ω, HasFDerivAt T (T' x) x) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (L : E ≃L[ℝ] F) (hL : (L : E →L[ℝ] F) = T' x₀)
    {lam mu nu : ℝ} (hmu : 0 < mu) (hnu : 0 < nu)
    (h1 : ‖L.symm (T x₀)‖ ≤ lam) (h2 : ‖(L.symm : F →L[ℝ] E)‖ ≤ mu)
    (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖T' x - T' y‖ ≤ nu * ‖x - y‖)
    (hh : lam * mu * nu < 1 / 2)
    (hball : closedBall x₀ (rhoMinus lam mu nu) ⊆ Ω) :
    ∃ x ∈ closedBall x₀ (rhoMinus lam mu nu), T x = 0 ∧
      ∀ y ∈ Ω ∩ ball x₀ (rhoPlus lam mu nu), T y = 0 → y = x := by
  set r := rhoMinus lam mu nu with hr
  have hlam : 0 ≤ lam := (norm_nonneg _).trans h1
  have hr0 : 0 ≤ r := rhoMinus_nonneg hlam hmu hnu
  set G : E → E := fun x => x - L.symm (T x) with hG
  -- the basic estimate for the simplified Newton map
  have hGest : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖G x - G y‖ ≤ mu * (nu * ((‖x - x₀‖ + ‖y - x₀‖) / 2) * ‖x - y‖) := by
    intro x hx y hy
    have e : G x - G y = -(L.symm (T x - T y - T' x₀ (x - y))) := by
      simp only [hG, map_sub, ← hL, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      abel
    rw [e, norm_neg]
    calc ‖L.symm (T x - T y - T' x₀ (x - y))‖
        ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖T x - T y - T' x₀ (x - y)‖ :=
          (L.symm : F →L[ℝ] E).le_opNorm _
      _ ≤ mu * (nu * ((‖x - x₀‖ + ‖y - x₀‖) / 2) * ‖x - y‖) :=
          mul_le_mul h2 (taylor_estimate hΩ hT hLip hx₀ hx hy) (norm_nonneg _) hmu.le
  have hGx₀ : ‖G x₀ - x₀‖ ≤ lam := by simpa [hG] using h1
  -- `G` maps the closed ball into itself
  have hmaps : MapsTo G (closedBall x₀ r) (closedBall x₀ r) := by
    intro x hx
    have hxr : ‖x - x₀‖ ≤ r := by simpa [dist_eq_norm] using hx
    have h3 := hGest x (hball hx) x₀ hx₀
    simp only [sub_self, norm_zero, add_zero] at h3
    have hq := rhoMinus_quadratic hmu hnu hh.le
    rw [mem_closedBall, dist_eq_norm]
    have h4 : ‖x - x₀‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxr 2
    have hmn : 0 < mu * nu := mul_pos hmu hnu
    calc ‖G x - x₀‖ = ‖(G x - G x₀) + (G x₀ - x₀)‖ := by congr 1; abel
      _ ≤ ‖G x - G x₀‖ + ‖G x₀ - x₀‖ := norm_add_le _ _
      _ ≤ mu * (nu * (‖x - x₀‖ / 2) * ‖x - x₀‖) + lam := add_le_add h3 hGx₀
      _ = mu * nu * ‖x - x₀‖ ^ 2 / 2 + lam := by ring
      _ ≤ mu * nu * r ^ 2 / 2 + lam := by nlinarith
      _ = r := hq
  -- `G` is a contraction on the closed ball
  have hK1 : mu * nu * r < 1 := mul_rhoMinus_lt_one hmu hnu hh
  have hK0 : 0 ≤ mu * nu * r := by positivity
  have hcontr : ContractingWith ⟨mu * nu * r, hK0⟩ (hmaps.restrict G _ _) := by
    refine ⟨by exact_mod_cast hK1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hxr : ‖(x : E) - x₀‖ ≤ r := mem_closedBall_iff_norm.mp x.2
    have hyr : ‖(y : E) - x₀‖ ≤ r := mem_closedBall_iff_norm.mp y.2
    have h3 := hGest x (hball x.2) y (hball y.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [MapsTo.val_restrict_apply]
    refine h3.trans ?_
    have hn := norm_nonneg ((x : E) - y)
    have hmn : 0 < mu * nu := mul_pos hmu hnu
    have : mu * nu * ((‖(x : E) - x₀‖ + ‖(y : E) - x₀‖) / 2) ≤ mu * nu * r :=
      mul_le_mul_of_nonneg_left (by linarith) hmn.le
    calc mu * (nu * ((‖(x : E) - x₀‖ + ‖(y : E) - x₀‖) / 2) * ‖(x : E) - y‖)
        = mu * nu * ((‖(x : E) - x₀‖ + ‖(y : E) - x₀‖) / 2) * ‖(x : E) - y‖ := by ring
      _ ≤ mu * nu * r * ‖(x : E) - y‖ := mul_le_mul_of_nonneg_right this hn
  obtain ⟨x, hxmem, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hr0) (edist_ne_top _ _)
  have hTx : T x = 0 := by
    have : x - L.symm (T x) = x := hfix
    have h0 : L.symm (T x) = 0 := by simpa using this
    simpa using congrArg L h0
  refine ⟨x, hxmem, hTx, ?_⟩
  rintro y ⟨hyΩ, hyball⟩ hTy
  have hxr : ‖x - x₀‖ ≤ r := by simpa [dist_eq_norm] using hxmem
  have hyr : ‖y - x₀‖ < rhoPlus lam mu nu := by simpa [dist_eq_norm] using hyball
  have hGy : G y = y := by simp [hG, hTy]
  have hGx : G x = x := hfix
  have h3 := hGest y hyΩ x (hball hxmem)
  rw [hGy, hGx] at h3
  by_contra hne
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hmn : 0 < mu * nu := mul_pos hmu hnu
  have hsum := rhoMinus_add_rhoPlus (lam := lam) hmu hnu
  have hlt : mu * nu * ((‖y - x₀‖ + ‖x - x₀‖) / 2) < 1 := by
    have : mu * nu * ((‖y - x₀‖ + ‖x - x₀‖) / 2)
        < mu * nu * ((rhoPlus lam mu nu + r) / 2) :=
      mul_lt_mul_of_pos_left (by linarith) hmn
    have e : mu * nu * ((rhoPlus lam mu nu + r) / 2) = 1 := by rw [← hsum, hr]; ring
    linarith
  have : ‖y - x‖ < ‖y - x‖ := by
    calc ‖y - x‖ ≤ mu * (nu * ((‖y - x₀‖ + ‖x - x₀‖) / 2) * ‖y - x‖) := h3
      _ = mu * nu * ((‖y - x₀‖ + ‖x - x₀‖) / 2) * ‖y - x‖ := by ring
      _ < 1 * ‖y - x‖ := mul_lt_mul_of_pos_right hlt hpos
      _ = ‖y - x‖ := one_mul _
  exact lt_irrefl _ this

end Theorem

/-! ## Step 3 of the proof of Theorem 7: smallness for small `ρ` -/

section Step3

/-- (FOIL-comp-bound): if `|Δ(y)| ≤ M |y|^σ` and `|F(x)| ≤ β̂ |x|` then
`|Δ(F(x))| ≤ β̂^σ M |x|^σ`. -/
theorem comp_bound {nΔ nF nx M βh : ℝ} {σ : ℕ} (hΔ : nΔ ≤ M * nF ^ σ) (hF : nF ≤ βh * nx)
    (hF0 : 0 ≤ nF) (hM : 0 ≤ M) : nΔ ≤ βh ^ σ * M * nx ^ σ := by
  have : nF ^ σ ≤ (βh * nx) ^ σ := pow_le_pow_left₀ hF0 hF σ
  calc nΔ ≤ M * nF ^ σ := hΔ
    _ ≤ M * (βh * nx) ^ σ := mul_le_mul_of_nonneg_left this hM
    _ = βh ^ σ * M * nx ^ σ := by rw [mul_pow]; ring

/-- Step 3 (c), (d): with `β̃^σ < α̃` (FOIL-choice-tilde), for all sufficiently small `ρ > 0`
* `β̂ = β̃ + C_N ρ < 1` (FOIL-F-contracts),
* `q = (α̃⁻¹ + L₁ C_U ρ)(β̃ + C_N ρ)^σ < 1` (FOIL-q),
* the Kantorovich product `λ μ ν` with `μ = (1-q)⁻¹`, `λ = μ L₀ C_r ρ`,
  `ν = L₂ β̂^{2σ} ρ^σ` is `< 1/2`. -/
theorem step3_small_rho {αt βt : ℝ} {σ : ℕ} (hαt : 0 < αt) (hβ1 : βt < 1)
    (hchoice : βt ^ σ < αt) (cN cU L0 L1 L2 Cr : ℝ) :
    ∃ ρ0 > 0, ∀ ρ, 0 < ρ → ρ < ρ0 →
      βt + cN * ρ < 1 ∧
      (αt⁻¹ + L1 * cU * ρ) * (βt + cN * ρ) ^ σ < 1 ∧
      ((1 - (αt⁻¹ + L1 * cU * ρ) * (βt + cN * ρ) ^ σ)⁻¹ * L0 * Cr * ρ)
        * (1 - (αt⁻¹ + L1 * cU * ρ) * (βt + cN * ρ) ^ σ)⁻¹
        * (L2 * (βt + cN * ρ) ^ (2 * σ) * ρ ^ σ) < 1 / 2 := by
  set q : ℝ → ℝ := fun ρ => (αt⁻¹ + L1 * cU * ρ) * (βt + cN * ρ) ^ σ with hq
  have hqc : Continuous q := by simp only [hq]; fun_prop
  have hq0 : q 0 < 1 := by
    simp only [hq, mul_zero, add_zero]
    rw [inv_mul_lt_iff₀ hαt, mul_one]
    exact hchoice
  have hβc : Continuous fun ρ : ℝ => βt + cN * ρ := by fun_prop
  have hinv : ContinuousAt (fun ρ => (1 - q ρ)⁻¹) 0 :=
    ContinuousAt.inv₀ (f := fun ρ => 1 - q ρ) (continuous_const.sub hqc).continuousAt
      (sub_pos.mpr hq0).ne'
  have hpoly1 : Continuous fun ρ : ℝ => L0 * Cr * ρ := by fun_prop
  have hpoly2 : Continuous fun ρ : ℝ => L2 * (βt + cN * ρ) ^ (2 * σ) * ρ ^ σ := by fun_prop
  have hK : ContinuousAt
      (fun ρ => ((1 - q ρ)⁻¹ * (L0 * Cr * ρ)) * (1 - q ρ)⁻¹
        * (L2 * (βt + cN * ρ) ^ (2 * σ) * ρ ^ σ)) 0 :=
    ((hinv.mul hpoly1.continuousAt).mul hinv).mul hpoly2.continuousAt
  have e1 := hβc.continuousAt.eventually (gt_mem_nhds (show βt + cN * 0 < 1 by simpa using hβ1))
  have e2 := hqc.continuousAt.eventually (gt_mem_nhds hq0)
  have e3 := hK.eventually (gt_mem_nhds (show ((1 - q 0)⁻¹ * (L0 * Cr * 0)) * (1 - q 0)⁻¹
        * (L2 * (βt + cN * 0) ^ (2 * σ) * 0 ^ σ) < 1 / 2 by simp))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and e3))
  refine ⟨ε, hε, fun ρ hρ hρε => ?_⟩
  have := hball (y := ρ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hρ]; exact hρε)
  refine ⟨this.1, this.2.1, ?_⟩
  have h3 := this.2.2
  simp only [hq] at h3
  convert h3 using 2
  ring

end Step3

end QPFoliation
