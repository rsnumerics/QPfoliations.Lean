import QPFoliation.Superposition

/-!
# Theorem 7, Step 3: the correction term `U^>` (abstract version)

We formalise Step 3 of the proof of Theorem 7 in the following abstract setting.

* `D` is the domain `D_ρ` of pairs `p = (x, θ)`; `w p` is the weight `|x|_θ`, `0 ≤ w p ≤ ρ`;
  `Φ p = (F(x,θ), θ+ω)`, and (FOIL-F-contracts) is the hypothesis `w (Φ p) ≤ β̂ w p`.
* `E p` is the fibre `(Z_ℂ, |·|_θ)`: a normed space that may depend on `p`, so that the
  `θ`-dependent adapted norms of the paper are covered.
* `a p = U^≤(x,θ)`, `Rm p = R(·,θ) : E p → E (Φ p)`, `G p = R⁻¹(·,θ) : E (Φ p) → E p` with
  derivative `G' p = D₁R⁻¹(·,θ)`, defined on the ball of radius `r_Z`.

The space `X_{σ,ρ}` is represented by `lp E ∞` through the scaling `Δ p = (w p)^σ • g p`, so that
`‖g‖ = sup_p (w p)^{-σ} ‖Δ p‖` is the norm (FOIL-norm). **The space consists of all families with
finite weighted norm; holomorphy is not formalised** (in the paper `X_{σ,ρ}` is the closed
subspace of holomorphic functions). All analytic input is assumed in the structure `Step3Hyp`
(the constants `L₀, L₁, L₂` of the inverse function theorem, `C_r` of (FOIL-residual), `C_U`,
the bound (FOIL-adapted) for `D₁R⁻¹(0,θ)`), exactly as they are used in the paper; nothing about
them is derived here.

Main results: `step3_H0_norm_le` ((c), (FOIL-q)), `step3_H_zero_norm_le` ((a)),
`step3_DH_lipschitz` ((b)), `step3_DH_zero_inverse` (Neumann series) and
`step3_exists_unique` ((d), the application of the Newton–Kantorovich theorem).
-/

namespace QPFoliation

open scoped ENNReal
open Set Metric

section Step3

variable {D : Type*} {E : D → Type*} [∀ p, NormedAddCommGroup (E p)]
  [∀ p, NormedSpace ℝ (E p)]

/-- The hypotheses of Step 3 (all of them are *assumed*; see the module docstring for the
dictionary with the paper). -/
structure Step3Hyp (Φ : D → D) (w : D → ℝ) (σ : ℕ) (a : ∀ p, E p)
    (Rm : ∀ p, E p → E (Φ p)) (G : ∀ p, E (Φ p) → E p)
    (G' : ∀ p, E (Φ p) → E (Φ p) →L[ℝ] E p) (ρ βh αt L0 L1 L2 Cr CU rZ : ℝ) : Prop where
  ρ_pos : 0 < ρ
  rZ_pos : 0 < rZ
  βh_pos : 0 < βh
  /-- `β̂ < 1` in (FOIL-F-contracts); only `≤ 1` is needed -/
  βh_le : βh ≤ 1
  αt_pos : 0 < αt
  L0_nonneg : 0 ≤ L0
  L1_nonneg : 0 ≤ L1
  L2_pos : 0 < L2
  Cr_nonneg : 0 ≤ Cr
  CU_nonneg : 0 ≤ CU
  /-- the weight `|x|_θ` on `D_ρ` -/
  w_nonneg : ∀ p, 0 ≤ w p
  w_le : ∀ p, w p ≤ ρ
  /-- (FOIL-F-contracts) -/
  contract : ∀ p, w (Φ p) ≤ βh * w p
  /-- `R⁻¹(·,θ)` is differentiable on the ball of radius `r_Z` -/
  hasFDeriv : ∀ p u, ‖u‖ < rZ → HasFDerivAt (G p) (G' p u) u
  /-- `|R⁻¹(w) - R⁻¹(ŵ)| ≤ L₀ |w - ŵ|` -/
  lip0 : ∀ p u v, ‖u‖ < rZ → ‖v‖ < rZ → ‖G p u - G p v‖ ≤ L0 * ‖u - v‖
  /-- `‖D₁R⁻¹(w) - D₁R⁻¹(0)‖ ≤ L₁ |w|` -/
  lip1 : ∀ p u, ‖u‖ < rZ → ‖G' p u - G' p 0‖ ≤ L1 * ‖u‖
  /-- `‖D₁R⁻¹(w) - D₁R⁻¹(ŵ)‖ ≤ L₂ |w - ŵ|` -/
  lip2 : ∀ p u v, ‖u‖ < rZ → ‖v‖ < rZ → ‖G' p u - G' p v‖ ≤ L2 * ‖u - v‖
  /-- (FOIL-adapted): `‖R¹(θ)⁻¹‖ ≤ α̃⁻¹` in the adapted norms -/
  adapted : ∀ p, ‖G' p 0‖ ≤ αt⁻¹
  /-- `|U^≤(F(x,θ),θ+ω)| ≤ C_U ρ` -/
  a_bound : ∀ p, ‖a (Φ p)‖ ≤ CU * ρ
  /-- `ρ` is so small that `C_U ρ ≤ r_Z/2` -/
  a_small : CU * ρ ≤ rZ / 2
  /-- `U^≤ = R⁻¹(R(U^≤))` -/
  R_left : ∀ p, G p (Rm p (a p)) = a p
  R_small : ∀ p, ‖Rm p (a p)‖ < rZ
  /-- `R(R⁻¹(w)) = w` on the ball of radius `r_Z` -/
  R_right : ∀ p u, ‖u‖ < rZ → Rm p (G p u) = u
  /-- (FOIL-residual): `|R(U^≤(x,θ),θ) - U^≤(F(x,θ),θ+ω)| ≤ C_r |x|^{σ+1}` -/
  residual : ∀ p, ‖Rm p (a p) - a (Φ p)‖ ≤ Cr * w p ^ (σ + 1)

variable {Φ : D → D} {w : D → ℝ} {σ : ℕ} {a : ∀ p, E p} {Rm : ∀ p, E p → E (Φ p)}
  {G : ∀ p, E (Φ p) → E p} {G' : ∀ p, E (Φ p) → E (Φ p) →L[ℝ] E p}
  {ρ βh αt L0 L1 L2 Cr CU rZ : ℝ}

/-- **Consistency of `Step3Hyp`.** The hypotheses are satisfiable with a non-trivial weight:
`D = ℕ`, `F(n) = n+1`, `|x| = 2^{-n}`, `R = R⁻¹ = id` on `ℝ`, `U^≤ = 0`. (This only shows that
the structure is not contradictory; it is not an instance of the paper's setting.) -/
theorem step3Hyp_consistent (σ : ℕ) :
    Step3Hyp (D := ℕ) (E := fun _ => ℝ) (fun n => n + 1) (fun n => (1 / 2 : ℝ) ^ n) σ
      (fun _ => 0) (fun _ u => u) (fun _ u => u) (fun _ _ => ContinuousLinearMap.id ℝ ℝ)
      1 (1 / 2) 1 1 0 1 0 0 1 where
  ρ_pos := one_pos
  rZ_pos := one_pos
  βh_pos := by norm_num
  βh_le := by norm_num
  αt_pos := one_pos
  L0_nonneg := zero_le_one
  L1_nonneg := le_rfl
  L2_pos := one_pos
  Cr_nonneg := le_rfl
  CU_nonneg := le_rfl
  w_nonneg := fun n => by positivity
  w_le := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  contract := fun n => by rw [pow_succ]; linarith [show (0:ℝ) ≤ (1/2:ℝ)^n by positivity]
  hasFDeriv := fun _ u _ => hasFDerivAt_id u
  lip0 := fun _ u v _ _ => by simp
  lip1 := fun _ u _ => by simp
  lip2 := fun _ u v _ _ => by simp
  adapted := fun _ => by simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
  a_bound := fun _ => by simp
  a_small := by norm_num
  R_left := fun _ => rfl
  R_small := fun _ => by simp
  R_right := fun _ _ _ => rfl
  residual := fun _ => by simp


/-- The contraction factor (FOIL-q): `q = (α̃⁻¹ + L₁ C_U ρ) β̂^σ`. -/
noncomputable def step3q (σ : ℕ) (ρ βh αt L1 CU : ℝ) : ℝ := (αt⁻¹ + L1 * CU * ρ) * βh ^ σ

/-- `ν = L₂ β̂^{2σ} ρ^σ`. -/
noncomputable def step3nu (σ : ℕ) (ρ βh L2 : ℝ) : ℝ := L2 * βh ^ (2 * σ) * ρ ^ σ

/-- `M = r_Z / (2 ρ^σ)`, the radius of `Ω₀`. -/
noncomputable def step3M (σ : ℕ) (ρ rZ : ℝ) : ℝ := rZ / (2 * ρ ^ σ)

/-- In scaled coordinates `Δ = w^σ g`: `(𝓝 g)(p) = w(p)^{-σ} (R⁻¹(U^≤∘F + Δ∘F) - U^≤)(p)`, so
that `𝓗(Δ) = 0` reads `g - 𝓝 g = 0`. This is the fibre map. -/
noncomputable def step3N (Φ : D → D) (w : D → ℝ) (σ : ℕ) (a : ∀ p, E p)
    (G : ∀ p, E (Φ p) → E p) (p : D) (u : E (Φ p)) : E p :=
  (w p ^ σ)⁻¹ • (G p (a (Φ p) + w (Φ p) ^ σ • u) - a p)

/-- The derivative of `step3N`. -/
noncomputable def step3N' (Φ : D → D) (w : D → ℝ) (σ : ℕ) (a : ∀ p, E p)
    (G' : ∀ p, E (Φ p) → E (Φ p) →L[ℝ] E p) (p : D) (u : E (Φ p)) : E (Φ p) →L[ℝ] E p :=
  ((w p ^ σ)⁻¹ * w (Φ p) ^ σ) • G' p (a (Φ p) + w (Φ p) ^ σ • u)

namespace Step3Hyp

variable (S : Step3Hyp Φ w σ a Rm G G' ρ βh αt L0 L1 L2 Cr CU rZ)
include S

theorem cW_nonneg (p : D) : 0 ≤ w (Φ p) ^ σ := pow_nonneg (S.w_nonneg _) _

theorem cW_le (p : D) : w (Φ p) ^ σ ≤ βh ^ σ * w p ^ σ := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (S.w_nonneg _) (S.contract p) σ

theorem wpow_le (p : D) : w p ^ σ ≤ ρ ^ σ := pow_le_pow_left₀ (S.w_nonneg _) (S.w_le p) σ

theorem βpow_le_one : βh ^ σ ≤ 1 := pow_le_one₀ S.βh_pos.le S.βh_le

theorem cW_le_ρ (p : D) : w (Φ p) ^ σ ≤ ρ ^ σ := by
  have h1 := S.cW_le p
  have h2 := S.wpow_le p
  have h3 := S.βpow_le_one
  have h4 : 0 ≤ w p ^ σ := pow_nonneg (S.w_nonneg _) _
  nlinarith [pow_nonneg S.βh_pos.le σ]

theorem sW_nonneg (p : D) : 0 ≤ (w p ^ σ)⁻¹ := inv_nonneg.mpr (pow_nonneg (S.w_nonneg _) _)

/-- `w(p)^{-σ} w(Φ p)^σ ≤ β̂^σ` (this is (FOIL-comp-bound)). -/
theorem sc_le (p : D) : (w p ^ σ)⁻¹ * w (Φ p) ^ σ ≤ βh ^ σ := by
  rcases eq_or_ne (w p ^ σ) 0 with h0 | h0
  · rw [h0, inv_zero, zero_mul]; exact pow_nonneg S.βh_pos.le _
  · have hpos : 0 < w p ^ σ := lt_of_le_of_ne (pow_nonneg (S.w_nonneg _) _) (Ne.symm h0)
    rw [inv_mul_le_iff₀ hpos, mul_comm]
    exact S.cW_le p

theorem sc_nonneg (p : D) : 0 ≤ (w p ^ σ)⁻¹ * w (Φ p) ^ σ :=
  mul_nonneg (S.sW_nonneg p) (S.cW_nonneg p)

/-- `w(p)^{-σ} w(Φ p)^{2σ} ≤ β̂^{2σ} ρ^σ`. -/
theorem scc_le (p : D) : (w p ^ σ)⁻¹ * w (Φ p) ^ σ * w (Φ p) ^ σ ≤ βh ^ (2 * σ) * ρ ^ σ := by
  have h1 := S.sc_le p
  have h2 := S.cW_le p
  have h3 := S.wpow_le p
  have hb : 0 ≤ βh ^ σ := pow_nonneg S.βh_pos.le _
  calc (w p ^ σ)⁻¹ * w (Φ p) ^ σ * w (Φ p) ^ σ ≤ βh ^ σ * (βh ^ σ * w p ^ σ) :=
        mul_le_mul h1 h2 (S.cW_nonneg p) hb
    _ ≤ βh ^ σ * (βh ^ σ * ρ ^ σ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hb) hb
    _ = βh ^ (2 * σ) * ρ ^ σ := by rw [two_mul, pow_add]; ring

theorem M_pos : 0 < step3M σ ρ rZ := div_pos S.rZ_pos (by have := pow_pos S.ρ_pos σ; positivity)

theorem ρpow_mul_M : ρ ^ σ * step3M σ ρ rZ = rZ / 2 := by
  have := (pow_pos S.ρ_pos σ).ne'
  unfold step3M; field_simp

/-- For `‖u‖ < M` the argument of `R⁻¹` has norm `< r_Z`. -/
theorem arg_lt (p : D) {u : E (Φ p)} (hu : ‖u‖ < step3M σ ρ rZ) :
    ‖a (Φ p) + w (Φ p) ^ σ • u‖ < rZ := by
  have h1 : ‖w (Φ p) ^ σ • u‖ ≤ ρ ^ σ * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (S.cW_nonneg p)]
    exact mul_le_mul_of_nonneg_right (S.cW_le_ρ p) (norm_nonneg _)
  have h2 : ρ ^ σ * ‖u‖ < ρ ^ σ * step3M σ ρ rZ := mul_lt_mul_of_pos_left hu (pow_pos S.ρ_pos σ)
  have h3 := S.ρpow_mul_M
  have h4 := S.a_bound p
  have h5 := S.a_small
  calc ‖a (Φ p) + w (Φ p) ^ σ • u‖ ≤ ‖a (Φ p)‖ + ‖w (Φ p) ^ σ • u‖ := norm_add_le _ _
    _ < rZ := by linarith

theorem a_lt (p : D) : ‖a (Φ p)‖ < rZ := by
  have := S.a_bound p; have := S.a_small; have := S.rZ_pos; linarith

/-- **(a), pointwise:** `|𝓗(0)(x,θ)| ≤ L₀ C_r |x|^{σ+1}`, derived from `U^≤ = R⁻¹(R(U^≤))`, the
Lipschitz bound for `R⁻¹` and (FOIL-residual). -/
theorem H_zero_pointwise (p : D) : ‖a p - G p (a (Φ p))‖ ≤ L0 * Cr * w p ^ (σ + 1) := by
  have h1 := S.lip0 p _ _ (S.R_small p) (S.a_lt p)
  rw [S.R_left p] at h1
  calc ‖a p - G p (a (Φ p))‖ ≤ L0 * ‖Rm p (a p) - a (Φ p)‖ := h1
    _ ≤ L0 * (Cr * w p ^ (σ + 1)) := mul_le_mul_of_nonneg_left (S.residual p) S.L0_nonneg
    _ = L0 * Cr * w p ^ (σ + 1) := by ring

theorem N_hasFDerivAt (p : D) (u : E (Φ p)) (hu : ‖u‖ < step3M σ ρ rZ) :
    HasFDerivAt (step3N Φ w σ a G p) (step3N' Φ w σ a G' p u) u := by
  have h1 : HasFDerivAt (fun u : E (Φ p) => a (Φ p) + w (Φ p) ^ σ • u)
      (w (Φ p) ^ σ • ContinuousLinearMap.id ℝ (E (Φ p))) u :=
    ((hasFDerivAt_id u).const_smul (w (Φ p) ^ σ)).const_add (a (Φ p))
  have h2 := (S.hasFDeriv p _ (S.arg_lt p hu)).comp u h1
  have h3 := (h2.sub_const (a p)).const_smul (w p ^ σ)⁻¹
  have h4 : HasFDerivAt (step3N Φ w σ a G p) _ u := h3
  refine h4.congr_fderiv ?_
  ext v
  simp [step3N', mul_smul]

theorem N_lip (p : D) (u v : E (Φ p)) (hu : ‖u‖ < step3M σ ρ rZ) (hv : ‖v‖ < step3M σ ρ rZ) :
    ‖step3N' Φ w σ a G' p u - step3N' Φ w σ a G' p v‖ ≤ step3nu σ ρ βh L2 * ‖u - v‖ := by
  have h1 := S.lip2 p _ _ (S.arg_lt p hu) (S.arg_lt p hv)
  have e : a (Φ p) + w (Φ p) ^ σ • u - (a (Φ p) + w (Φ p) ^ σ • v) = w (Φ p) ^ σ • (u - v) := by
    rw [smul_sub]; abel
  rw [e, norm_smul, Real.norm_of_nonneg (S.cW_nonneg p)] at h1
  unfold step3N'
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (S.sc_nonneg p)]
  calc (w p ^ σ)⁻¹ * w (Φ p) ^ σ * ‖G' p (a (Φ p) + w (Φ p) ^ σ • u)
          - G' p (a (Φ p) + w (Φ p) ^ σ • v)‖
      ≤ (w p ^ σ)⁻¹ * w (Φ p) ^ σ * (L2 * (w (Φ p) ^ σ * ‖u - v‖)) :=
        mul_le_mul_of_nonneg_left h1 (S.sc_nonneg p)
    _ = ((w p ^ σ)⁻¹ * w (Φ p) ^ σ * w (Φ p) ^ σ) * (L2 * ‖u - v‖) := by ring
    _ ≤ (βh ^ (2 * σ) * ρ ^ σ) * (L2 * ‖u - v‖) :=
        mul_le_mul_of_nonneg_right (S.scc_le p) (mul_nonneg S.L2_pos.le (norm_nonneg _))
    _ = step3nu σ ρ βh L2 * ‖u - v‖ := by unfold step3nu; ring

/-- **(c), pointwise:** `‖D₁R⁻¹(U^≤∘F)‖ w(Φp)^σ / w(p)^σ ≤ (α̃⁻¹ + L₁ C_U ρ) β̂^σ = q`. -/
theorem N'_zero_le (p : D) : ‖step3N' Φ w σ a G' p 0‖ ≤ step3q σ ρ βh αt L1 CU := by
  unfold step3N' step3q
  rw [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (S.sc_nonneg p), mul_comm]
  have h1 := S.lip1 p _ (S.a_lt p)
  have h2 : ‖G' p (a (Φ p))‖ ≤ αt⁻¹ + L1 * CU * ρ := by
    have h3 : ‖G' p (a (Φ p))‖ ≤ ‖G' p (a (Φ p)) - G' p 0‖ + ‖G' p 0‖ := by
      have := norm_add_le (G' p (a (Φ p)) - G' p 0) (G' p 0)
      simpa using this
    have h4 : L1 * ‖a (Φ p)‖ ≤ L1 * (CU * ρ) :=
      mul_le_mul_of_nonneg_left (S.a_bound p) S.L1_nonneg
    linarith [S.adapted p]
  exact mul_le_mul h2 (S.sc_le p) (S.sc_nonneg p) ((norm_nonneg _).trans h2)

/-- **(a), in the weighted norm:** `w(p)^{-σ} |𝓗(0)(p)| ≤ L₀ C_r ρ`. -/
theorem N_zero_le (p : D) : ‖step3N Φ w σ a G p 0‖ ≤ L0 * Cr * ρ := by
  unfold step3N
  rw [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (S.sW_nonneg p), norm_sub_rev]
  have h1 := S.H_zero_pointwise p
  have hLC : 0 ≤ L0 * Cr := mul_nonneg S.L0_nonneg S.Cr_nonneg
  rcases eq_or_ne (w p ^ σ) 0 with h0 | h0
  · rw [h0, inv_zero, zero_mul]; exact mul_nonneg hLC S.ρ_pos.le
  · have hpos : 0 < w p ^ σ := lt_of_le_of_ne (pow_nonneg (S.w_nonneg _) _) (Ne.symm h0)
    rw [inv_mul_le_iff₀ hpos]
    calc ‖a p - G p (a (Φ p))‖ ≤ L0 * Cr * w p ^ (σ + 1) := h1
      _ = w p ^ σ * (L0 * Cr * w p) := by rw [pow_succ]; ring
      _ ≤ w p ^ σ * (L0 * Cr * ρ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (S.w_le p) hLC) hpos.le

theorem nu_pos : 0 < step3nu σ ρ βh L2 := by
  unfold step3nu
  have := pow_pos S.βh_pos (2 * σ); have := pow_pos S.ρ_pos σ; have := S.L2_pos
  positivity

theorem q_nonneg : 0 ≤ step3q σ ρ βh αt L1 CU := by
  unfold step3q
  have := S.αt_pos; have := S.L1_nonneg; have := S.CU_nonneg; have := S.ρ_pos
  have := pow_nonneg S.βh_pos.le σ
  positivity

end Step3Hyp

/-- The operator `𝓗` of (FOIL-root-of) in the scaled coordinates `Δ = w^σ g`. -/
noncomputable def step3H (Φ : D → D) (w : D → ℝ) (σ : ℕ) (a : ∀ p, E p)
    (G : ∀ p, E (Φ p) → E p) (g : lp E ∞) : lp E ∞ :=
  g - lpNem Φ (step3N Φ w σ a G) g

/-- The operator `𝓗₀` of Step 3 (c) in scaled coordinates. -/
noncomputable def step3H0 (Φ : D → D) (w : D → ℝ) (σ : ℕ) (a : ∀ p, E p)
    (G' : ∀ p, E (Φ p) → E (Φ p) →L[ℝ] E p) : lp E ∞ →L[ℝ] lp E ∞ :=
  lpComp Φ fun p => step3N' Φ w σ a G' p 0

/-- `D𝓗(U^>)` in scaled coordinates. -/
noncomputable def step3DH (Φ : D → D) (w : D → ℝ) (σ : ℕ) (a : ∀ p, E p)
    (G' : ∀ p, E (Φ p) → E (Φ p) →L[ℝ] E p) (g : lp E ∞) : lp E ∞ →L[ℝ] lp E ∞ :=
  ContinuousLinearMap.id ℝ (lp E ∞) - lpComp Φ fun p => step3N' Φ w σ a G' p (g (Φ p))

variable (S : Step3Hyp Φ w σ a Rm G G' ρ βh αt L0 L1 L2 Cr CU rZ)
include S

/-- **Step 3 (c), (FOIL-q):** `‖𝓗₀‖ ≤ q = (α̃⁻¹ + L₁ C_U ρ) β̂^σ`. -/
theorem step3_H0_norm_le : ‖step3H0 Φ w σ a G'‖ ≤ step3q σ ρ βh αt L1 CU :=
  norm_lpComp_le S.q_nonneg S.N'_zero_le

/-- **Step 3 (c), Neumann series:** if `q < 1` then `D𝓗(0) = I - 𝓗₀` is invertible and
`‖D𝓗(0)⁻¹‖ ≤ (1 - q)⁻¹`. -/
theorem step3_DH_zero_inverse [∀ p, CompleteSpace (E p)]
    (hq : step3q σ ρ βh αt L1 CU < 1) :
    (step3DH Φ w σ a G' 0).IsInvertible ∧
      ‖(step3DH Φ w σ a G' 0).inverse‖ ≤ (1 - step3q σ ρ βh αt L1 CU)⁻¹ :=
  neumann_inverse (step3H0 Φ w σ a G') (step3_H0_norm_le S) hq

/-- **Step 3 (a):** `‖𝓗(0)‖_{σ,ρ} ≤ L₀ C_r ρ`. -/
theorem step3_H_zero_norm_le : ‖step3H Φ w σ a G 0‖ ≤ L0 * Cr * ρ := by
  unfold step3H
  rw [zero_sub, norm_neg]
  exact norm_lpNem_zero_le S.N_hasFDerivAt S.N_lip S.N'_zero_le S.N_zero_le S.M_pos
    S.nu_pos.le (mul_nonneg (mul_nonneg S.L0_nonneg S.Cr_nonneg) S.ρ_pos.le)

/-- **Step 3 (b):** `D𝓗` is Lipschitz on `Ω₀ = {‖U^>‖_{σ,ρ} < M}` with constant
`ν = L₂ β̂^{2σ} ρ^σ`. -/
theorem step3_DH_lipschitz {g g' : lp E ∞} (hg : ‖g‖ < step3M σ ρ rZ)
    (hg' : ‖g'‖ < step3M σ ρ rZ) :
    ‖step3DH Φ w σ a G' g - step3DH Φ w σ a G' g'‖ ≤ step3nu σ ρ βh L2 * ‖g - g'‖ := by
  unfold step3DH
  rw [sub_sub_sub_cancel_left, norm_sub_rev g g']
  have := lpNem_deriv_lipschitz (N' := step3N' Φ w σ a G') S.N_lip S.N'_zero_le S.M_pos
    S.nu_pos.le hg' hg
  exact this

/-- `𝓗` is Fréchet differentiable on `Ω₀` with derivative `D𝓗`. -/
theorem step3_H_hasFDerivAt {g : lp E ∞} (hg : ‖g‖ < step3M σ ρ rZ) :
    HasFDerivAt (step3H Φ w σ a G) (step3DH Φ w σ a G' g) g :=
  (hasFDerivAt_id g).sub
    (lpNem_hasFDerivAt S.N_hasFDerivAt S.N_lip S.N'_zero_le S.N_zero_le S.M_pos S.nu_pos.le hg)

omit S in
/-- `μ = (1 - q)⁻¹`. -/
noncomputable def step3mu (σ : ℕ) (ρ βh αt L1 CU : ℝ) : ℝ := (1 - step3q σ ρ βh αt L1 CU)⁻¹

omit S in
/-- `λ = μ L₀ C_r ρ`. -/
noncomputable def step3lam (σ : ℕ) (ρ βh αt L0 L1 Cr CU : ℝ) : ℝ :=
  step3mu σ ρ βh αt L1 CU * (L0 * Cr * ρ)

/-- Zeros of `𝓗` in scaled coordinates are fixed points of the fibre maps. -/
theorem step3H_eq_zero_iff {g : lp E ∞} (hg : ‖g‖ < step3M σ ρ rZ) :
    step3H Φ w σ a G g = 0 ↔ ∀ p, g p = step3N Φ w σ a G p (g (Φ p)) := by
  unfold step3H
  rw [sub_eq_zero, lp_ext_iff]
  refine forall_congr' fun p => ?_
  rw [lpNem_apply S.N_hasFDerivAt S.N_lip S.N'_zero_le S.N_zero_le S.M_pos S.nu_pos.le hg]

/-- **Step 3 (d): existence and uniqueness of the correction term `U^>`.**

Assume the hypotheses `Step3Hyp` and that `ρ` is so small that `q < 1`, `λμν < 1/2` and
`2λ < M` (see `step3_small_rho` and `step3_small_rho_radius` for the fact that these hold for all
small `ρ` when the constants do not depend on `ρ`). Then there is `Δ = U^>` with
* `|Δ(x,θ)| ≤ ρ₋ |x|^σ`,
* `𝓗(Δ) = 0`, i.e. `U^≤ + Δ = R⁻¹(U^≤∘F + Δ∘F)`,
* the invariance equation (FOIL-invariance) for `U = U^≤ + Δ`: `R(U(x,θ),θ) = U(F(x,θ),θ+ω)`,
* uniqueness: every root `Δ'` of `𝓗` with `‖Δ'‖_{σ,ρ} < min(M, ρ₊)`, i.e. in
  `Ω₀ ∩ B_{ρ₊}(0)`, equals `Δ`.

Not formalised: that `Δ` is holomorphic (the space here consists of all functions with finite
weighted norm, so uniqueness is proved in a larger space than in the paper, and existence in the
holomorphic subspace is not obtained). -/
theorem step3_exists_unique [∀ p, CompleteSpace (E p)]
    (hq : step3q σ ρ βh αt L1 CU < 1)
    (hh : step3lam σ ρ βh αt L0 L1 Cr CU * step3mu σ ρ βh αt L1 CU * step3nu σ ρ βh L2 < 1 / 2)
    (hM : 2 * step3lam σ ρ βh αt L0 L1 Cr CU < step3M σ ρ rZ) :
    ∃ Δ : ∀ p, E p,
      (∀ p, ‖Δ p‖ ≤ rhoMinus (step3lam σ ρ βh αt L0 L1 Cr CU) (step3mu σ ρ βh αt L1 CU)
        (step3nu σ ρ βh L2) * w p ^ σ) ∧
      (∀ p, a p + Δ p = G p (a (Φ p) + Δ (Φ p))) ∧
      (∀ p, Rm p (a p + Δ p) = a (Φ p) + Δ (Φ p)) ∧
      ∀ Δ' : ∀ p, E p,
        (∃ M', M' < step3M σ ρ rZ ∧
          M' < rhoPlus (step3lam σ ρ βh αt L0 L1 Cr CU) (step3mu σ ρ βh αt L1 CU)
            (step3nu σ ρ βh L2) ∧ ∀ p, ‖Δ' p‖ ≤ M' * w p ^ σ) →
        (∀ p, a p + Δ' p = G p (a (Φ p) + Δ' (Φ p))) → Δ' = Δ := by
  set mu := step3mu σ ρ βh αt L1 CU with hmudef
  set lam := step3lam σ ρ βh αt L0 L1 Cr CU with hlamdef
  set nu := step3nu σ ρ βh L2 with hnudef
  set M := step3M σ ρ rZ with hMdef
  have hmu : 0 < mu := inv_pos.mpr (by linarith)
  have hnu : 0 < nu := S.nu_pos
  have hlam : 0 ≤ lam :=
    mul_nonneg hmu.le (mul_nonneg (mul_nonneg S.L0_nonneg S.Cr_nonneg) S.ρ_pos.le)
  obtain ⟨⟨L, hL⟩, hLinv⟩ := step3_DH_zero_inverse S hq
  have hLsymm : ‖(L.symm : lp E ∞ →L[ℝ] lp E ∞)‖ ≤ mu := by
    have h := ContinuousLinearMap.inverse_equiv L
    rw [hL] at h
    rw [← h]
    exact hLinv
  have h1 : ‖L.symm (step3H Φ w σ a G 0)‖ ≤ lam :=
    ((L.symm : lp E ∞ →L[ℝ] lp E ∞).le_opNorm _).trans
      (mul_le_mul hLsymm (step3_H_zero_norm_le S) (norm_nonneg _) hmu.le)
  have hΩ : Convex ℝ (ball (0 : lp E ∞) M) := convex_ball _ _
  have hρle : rhoMinus lam mu nu ≤ 2 * lam := rhoMinus_le_two_mul hlam hmu hnu hh.le
  have hball : closedBall (0 : lp E ∞) (rhoMinus lam mu nu) ⊆ ball 0 M :=
    closedBall_subset_ball (lt_of_le_of_lt hρle hM)
  obtain ⟨g, hg, hTg, huniq⟩ := kantorovich_zero (T := step3H Φ w σ a G)
    (T' := step3DH Φ w σ a G') hΩ
    (fun x hx => step3_H_hasFDerivAt S (mem_ball_zero_iff.mp hx)) (mem_ball_self S.M_pos) L hL
    hmu hnu h1 hLsymm
    (fun x hx y hy => step3_DH_lipschitz S (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy))
    hh hball
  have hgM : ‖g‖ < M := mem_ball_zero_iff.mp (hball hg)
  have hgρ : ‖g‖ ≤ rhoMinus lam mu nu := mem_closedBall_zero_iff.mp hg
  have hfix := (step3H_eq_zero_iff S hgM).mp hTg
  -- facts about points with vanishing weight
  have hzero : ∀ p, w p ^ σ = 0 → w (Φ p) ^ σ = 0 ∧ a p = G p (a (Φ p)) := by
    intro p h0
    have hc : w (Φ p) ^ σ = 0 :=
      le_antisymm (by have := S.cW_le p; rw [h0, mul_zero] at this; exact this) (S.cW_nonneg p)
    refine ⟨hc, ?_⟩
    have h2 := S.H_zero_pointwise p
    rw [pow_succ, h0, zero_mul, mul_zero] at h2
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  set Δ : ∀ p, E p := fun p => w p ^ σ • g p with hΔ
  have hroot : ∀ p, a p + Δ p = G p (a (Φ p) + Δ (Φ p)) := by
    intro p
    have hgp : g p = (w p ^ σ)⁻¹ • (G p (a (Φ p) + Δ (Φ p)) - a p) := hfix p
    by_cases h0 : w p ^ σ = 0
    · obtain ⟨hc, hap⟩ := hzero p h0
      have e1 : Δ p = 0 := by simp only [hΔ, h0, zero_smul]
      have e2 : Δ (Φ p) = 0 := by simp only [hΔ, hc, zero_smul]
      rw [e1, e2, add_zero, add_zero]
      exact hap
    · have e1 : Δ p = G p (a (Φ p) + Δ (Φ p)) - a p := by
        show w p ^ σ • g p = _
        rw [hgp, smul_inv_smul₀ h0]
      rw [e1]; abel
  refine ⟨Δ, fun p => ?_, hroot, fun p => ?_, ?_⟩
  · show ‖w p ^ σ • g p‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (S.w_nonneg p) _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((lp_norm_apply_le g p).trans hgρ)
      (pow_nonneg (S.w_nonneg p) _)
  · rw [hroot p]
    refine S.R_right p _ (S.arg_lt p (u := g (Φ p)) ?_)
    exact lt_of_le_of_lt (lp_norm_apply_le g _) hgM
  · rintro Δ' ⟨M', hM'M, hM'ρ, hΔ'⟩ hroot'
    have hρplus : 0 < rhoPlus lam mu nu :=
      lt_of_lt_of_le (by have := mul_pos hmu hnu; positivity) (one_div_le_rhoPlus hmu hnu)
    have hbound : ∀ p, ‖(w p ^ σ)⁻¹ • Δ' p‖ ≤ max M' 0 := by
      intro p
      rw [norm_smul, Real.norm_of_nonneg (S.sW_nonneg p)]
      by_cases h0 : w p ^ σ = 0
      · rw [h0, inv_zero, zero_mul]; exact le_max_right _ _
      · have hpos : 0 < w p ^ σ := lt_of_le_of_ne (pow_nonneg (S.w_nonneg _) _) (Ne.symm h0)
        rw [inv_mul_le_iff₀ hpos]
        calc ‖Δ' p‖ ≤ M' * w p ^ σ := hΔ' p
          _ ≤ max M' 0 * w p ^ σ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
          _ = w p ^ σ * max M' 0 := mul_comm _ _
    have hΔ'zero : ∀ p, w p ^ σ = 0 → Δ' p = 0 := by
      intro p h0
      have := hΔ' p
      rw [h0, mul_zero] at this
      exact norm_le_zero_iff.mp this
    set g' : lp E ∞ := lpOfFun fun p => (w p ^ σ)⁻¹ • Δ' p with hg'
    have hg'apply : ∀ p, g' p = (w p ^ σ)⁻¹ • Δ' p := lpOfFun_apply hbound
    have hg'norm : ‖g'‖ ≤ max M' 0 := norm_lpOfFun_le (le_max_right _ _) hbound
    have hg'M : ‖g'‖ < M := lt_of_le_of_lt hg'norm (max_lt hM'M S.M_pos)
    have hg'ρ : ‖g'‖ < rhoPlus lam mu nu := lt_of_le_of_lt hg'norm (max_lt hM'ρ hρplus)
    have hback : ∀ p, w p ^ σ • g' p = Δ' p := by
      intro p
      rw [hg'apply]
      by_cases h0 : w p ^ σ = 0
      · rw [hΔ'zero p h0, smul_zero, smul_zero]
      · rw [smul_inv_smul₀ h0]
    have hTg' : step3H Φ w σ a G g' = 0 := by
      rw [step3H_eq_zero_iff S hg'M]
      intro p
      unfold step3N
      rw [hback (Φ p), ← hroot' p, add_sub_cancel_left, hg'apply]
    have heq : g' = g := huniq g' ⟨mem_ball_zero_iff.mpr hg'M, mem_ball_zero_iff.mpr hg'ρ⟩ hTg'
    funext p
    rw [← hback p, heq]

end Step3

/-- Step 3 (d), the remaining smallness conditions: for all sufficiently small `ρ > 0`,
`C_U ρ ≤ r_Z/2` and `2λ < M = r_Z/(2ρ^σ)` with `λ = (1-q)⁻¹ L₀ C_r ρ`
("the radius `ρ₋ ≤ 2λ = O(ρ)` is far smaller than `M = O(ρ^{-σ})`"). -/
theorem step3_small_rho_radius {αt βt : ℝ} {σ : ℕ} (hαt : 0 < αt) (hchoice : βt ^ σ < αt)
    (cN cU L0 L1 Cr : ℝ) {rZ : ℝ} (hrZ : 0 < rZ) :
    ∃ ρ0 > 0, ∀ ρ, 0 < ρ → ρ < ρ0 →
      cU * ρ ≤ rZ / 2 ∧
      2 * ((1 - (αt⁻¹ + L1 * cU * ρ) * (βt + cN * ρ) ^ σ)⁻¹ * (L0 * Cr * ρ)) < rZ / (2 * ρ ^ σ) := by
  set q : ℝ → ℝ := fun ρ => (αt⁻¹ + L1 * cU * ρ) * (βt + cN * ρ) ^ σ with hq
  have hqc : Continuous q := by simp only [hq]; fun_prop
  have hq0 : q 0 < 1 := by
    simp only [hq, mul_zero, add_zero]
    rw [inv_mul_lt_iff₀ hαt, mul_one]
    exact hchoice
  have hinv : ContinuousAt (fun ρ => (1 - q ρ)⁻¹) 0 :=
    ContinuousAt.inv₀ (f := fun ρ => 1 - q ρ) (continuous_const.sub hqc).continuousAt
      (sub_pos.mpr hq0).ne'
  have hpoly : Continuous fun ρ : ℝ => L0 * Cr * ρ * (2 * ρ ^ σ) := by fun_prop
  have hK : ContinuousAt (fun ρ => 2 * ((1 - q ρ)⁻¹ * (L0 * Cr * ρ * (2 * ρ ^ σ)))) 0 :=
    continuousAt_const.mul (hinv.mul hpoly.continuousAt)
  have hc : Continuous fun ρ : ℝ => cU * ρ := by fun_prop
  have e1 := hc.continuousAt.eventually (gt_mem_nhds (show cU * 0 < rZ / 2 by simpa using hrZ))
  have e2 := hK.eventually (gt_mem_nhds (show 2 * ((1 - q 0)⁻¹ * (L0 * Cr * 0 * (2 * 0 ^ σ)))
    < rZ by simpa using hrZ))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
  refine ⟨ε, hε, fun ρ hρ hρε => ?_⟩
  have := hball (y := ρ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hρ]; exact hρε)
  refine ⟨this.1.le, ?_⟩
  have hpos : 0 < 2 * ρ ^ σ := by positivity
  rw [lt_div_iff₀ hpos]
  have h3 := this.2
  simp only [hq] at h3
  calc _ = 2 * ((1 - (αt⁻¹ + L1 * cU * ρ) * (βt + cN * ρ) ^ σ)⁻¹
        * (L0 * Cr * ρ * (2 * ρ ^ σ))) := by ring
    _ < rZ := h3

end QPFoliation
