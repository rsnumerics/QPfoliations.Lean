import QPFoliation.Kantorovich

/-!
# Newton–Kantorovich theorem (Theorem 8): the Newton sequence

`Kantorovich.lean` proves existence and uniqueness of the zero for `h = λμν < 1/2` via the
simplified Newton map. Here we prove the statement that Theorem 8 actually makes, including the
limiting case `h = 1/2`, by the classical majorant-sequence argument
(Ortega–Rheinboldt, Thm. 12.6.2):

* the Newton sequence `x_{k+1} = x_k - DT(x_k)⁻¹ T(x_k)` is well defined, i.e. every `DT(x_k)` is
  invertible (`ContinuousLinearMap.IsInvertible`);
* it stays in the closed ball of radius `ρ₋` around `x₀`;
* it converges to a zero `x*` of `T`, with `‖x* - x_k‖ ≤ ρ₋ - t_k ≤ ρ₋ 2^{-k}`;
* every zero in the closed ball of radius `ρ₋` or in `Ω₀ ∩ B_{ρ₊}(x₀)` equals `x*`.

For `h = 1/2` the uniqueness claim of Theorem 8 as printed ("the only zero of `T` in
`B_{ρ₊}(x₀) ∩ Ω₀`", an *open* ball) is not correct as stated: `ρ₊ = ρ₋` and the zero may lie on
the boundary of the ball, see `kantorovich_half_zero_not_in_open_ball`.
-/

namespace QPFoliation

open Set Metric Filter Topology

/-! ## Perturbation lemma (Banach lemma / Neumann series) -/

section Perturbation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Perturbation lemma for inverses.** If `L` is invertible and `‖L⁻¹ (L - S)‖ ≤ q < 1`, then
`S` is invertible and `‖S⁻¹‖ ≤ ‖L⁻¹‖ / (1 - q)`. -/
theorem isInvertible_of_close (L : E ≃L[ℝ] F) (S : E →L[ℝ] F) {q : ℝ}
    (hq : ‖(L.symm : F →L[ℝ] E).comp ((L : E →L[ℝ] F) - S)‖ ≤ q) (hq1 : q < 1) :
    S.IsInvertible ∧ ‖S.inverse‖ ≤ (1 - q)⁻¹ * ‖(L.symm : F →L[ℝ] E)‖ := by
  set D : E →L[ℝ] E := (L.symm : F →L[ℝ] E).comp ((L : E →L[ℝ] F) - S) with hD
  have hD1 : ‖D‖ < 1 := lt_of_le_of_lt hq hq1
  set u : (E →L[ℝ] E)ˣ := Units.oneSub D hD1 with hu
  set e : E ≃L[ℝ] F := (ContinuousLinearEquiv.ofUnit u).trans L with he
  have hval : ((1 : E →L[ℝ] E) - D) = (L.symm : F →L[ℝ] E).comp S := by
    ext x
    simp [hD]
  have heS : (e : E →L[ℝ] F) = S := by
    ext x
    have h1 : (ContinuousLinearEquiv.ofUnit u) x = ((1 : E →L[ℝ] E) - D) x := rfl
    simp only [he, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, h1, hval,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hinv : S.inverse = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E).comp (L.symm : F →L[ℝ] E) := by
    rw [← heS, ContinuousLinearMap.inverse_equiv]
    ext y
    rfl
  refine ⟨heS ▸ ContinuousLinearMap.isInvertible_equiv, ?_⟩
  rw [hinv]
  have hgeom : ‖((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ ≤ (1 - q)⁻¹ := by
    have h1 : ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = ∑' n : ℕ, D ^ n := rfl
    rw [h1]
    have h2 := tsum_geometric_le_of_norm_lt_one D hD1
    have h3 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h4 : (1 - ‖D‖)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    linarith
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hgeom (norm_nonneg _))

/-- **Neumann series** (Step 3 (c) of the proof of Theorem 7): if `‖H‖ ≤ q < 1` then `I - H` is
invertible and `‖(I - H)⁻¹‖ ≤ (1 - q)⁻¹`. -/
theorem neumann_inverse (H : E →L[ℝ] E) {q : ℝ} (hH : ‖H‖ ≤ q) (hq1 : q < 1) :
    ((1 : E →L[ℝ] E) - H).IsInvertible ∧ ‖((1 : E →L[ℝ] E) - H).inverse‖ ≤ (1 - q)⁻¹ := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hH
  have key := isInvertible_of_close (ContinuousLinearEquiv.refl ℝ E) ((1 : E →L[ℝ] E) - H)
    (q := q) (by
      have : ((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E).comp
          (((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) - (1 - H)) = H := by
        ext x; simp
      rw [this]; exact hH) hq1
  refine ⟨key.1, key.2.trans ?_⟩
  have h1 : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have h2 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  calc (1 - q)⁻¹ * ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖ ≤ (1 - q)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = (1 - q)⁻¹ := mul_one _

end Perturbation

/-! ## The scalar majorant sequence -/

section Majorant

/-- The majorant sequence: Newton's method for `p(t) = a t²/2 - t + λ` (with `a = μν`) started at
`t₀ = 0`, i.e. `t_{k+1} = t_k + p(t_k) / (1 - a t_k)`. -/
noncomputable def kantT (a lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => kantT a lam k + (a * kantT a lam k ^ 2 / 2 - kantT a lam k + lam) / (1 - a * kantT a lam k)

variable {a lam : ℝ}

theorem kantT_zero : kantT a lam 0 = 0 := rfl

theorem kantT_succ (k : ℕ) : kantT a lam (k + 1)
    = kantT a lam k + (a * kantT a lam k ^ 2 / 2 - kantT a lam k + lam) / (1 - a * kantT a lam k) :=
  rfl

theorem kantT_one : kantT a lam 1 = lam := by simp [kantT]

/-- `a t_k < 1`: the derivative of the majorant never vanishes along the sequence, also when
`h = aλ = 1/2`. -/
theorem kantT_lt (hh : a * lam ≤ 1 / 2) (k : ℕ) : a * kantT a lam k < 1 := by
  induction k with
  | zero => simp [kantT]
  | succ k ih =>
    have hd : 0 < 1 - a * kantT a lam k := by linarith
    have e : 1 - a * kantT a lam (k + 1)
        = ((1 - a * kantT a lam k) ^ 2 + (1 - 2 * (a * lam))) / (2 * (1 - a * kantT a lam k)) := by
      rw [kantT_succ]
      field_simp
      ring
    have : 0 < 1 - a * kantT a lam (k + 1) := by
      rw [e]
      apply div_pos _ (by linarith)
      have := sq_pos_of_pos hd
      linarith
    linarith

/-- `p(t_{k+1}) = (a/2)(t_{k+1} - t_k)²`, hence
`t_{k+2} - t_{k+1} = (a/2)(t_{k+1} - t_k)² / (1 - a t_{k+1})`. -/
theorem kantT_step (hh : a * lam ≤ 1 / 2) (k : ℕ) :
    kantT a lam (k + 2) - kantT a lam (k + 1)
      = (1 - a * kantT a lam (k + 1))⁻¹ * (a / 2 * (kantT a lam (k + 1) - kantT a lam k) ^ 2) := by
  have hd : 1 - a * kantT a lam k ≠ 0 := by have := kantT_lt hh k; linarith
  have hd1 : 1 - a * kantT a lam (k + 1) ≠ 0 := by have := kantT_lt hh (k + 1); linarith
  have e0 : (kantT a lam (k + 1) - kantT a lam k) * (1 - a * kantT a lam k)
      = a * kantT a lam k ^ 2 / 2 - kantT a lam k + lam := by
    rw [kantT_succ k, add_sub_cancel_left, div_mul_cancel₀ _ hd]
  have e2 : kantT a lam (k + 2) = kantT a lam (k + 1)
      + (a * kantT a lam (k + 1) ^ 2 / 2 - kantT a lam (k + 1) + lam)
        / (1 - a * kantT a lam (k + 1)) := kantT_succ (k + 1)
  rw [e2, add_sub_cancel_left, div_eq_inv_mul]
  congr 1
  linear_combination (-1 : ℝ) * e0

variable {mu nu : ℝ}

/-- `ρ₋ - t_{k+1} = (a/2)(ρ₋ - t_k)² / (1 - a t_k)`. -/
theorem rhoMinus_sub_kantT_succ (hmu : 0 < mu) (hnu : 0 < nu) (hh : lam * mu * nu ≤ 1 / 2)
    (k : ℕ) :
    rhoMinus lam mu nu - kantT (mu * nu) lam (k + 1)
      = (1 - mu * nu * kantT (mu * nu) lam k)⁻¹
        * (mu * nu / 2 * (rhoMinus lam mu nu - kantT (mu * nu) lam k) ^ 2) := by
  have hh' : mu * nu * lam ≤ 1 / 2 := by linarith
  have hd : 1 - mu * nu * kantT (mu * nu) lam k ≠ 0 := by have := kantT_lt hh' k; linarith
  have hq := rhoMinus_quadratic hmu hnu hh
  have e0 : (kantT (mu * nu) lam (k + 1) - kantT (mu * nu) lam k)
      * (1 - mu * nu * kantT (mu * nu) lam k)
      = mu * nu * kantT (mu * nu) lam k ^ 2 / 2 - kantT (mu * nu) lam k + lam := by
    rw [kantT_succ k, add_sub_cancel_left, div_mul_cancel₀ _ hd]
  rw [eq_inv_mul_iff_mul_eq₀ hd]
  linear_combination (-1 : ℝ) * e0 - hq

theorem mul_rhoMinus_le_one (hmu : 0 < mu) (hnu : 0 < nu) : mu * nu * rhoMinus lam mu nu ≤ 1 := by
  rw [mul_comm, rhoMinus_mul hmu hnu]
  linarith [Real.sqrt_nonneg (1 - 2 * lam * mu * nu)]

/-- `t_k ≤ ρ₋`. -/
theorem kantT_le_rhoMinus (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu)
    (hh : lam * mu * nu ≤ 1 / 2) (k : ℕ) : kantT (mu * nu) lam k ≤ rhoMinus lam mu nu := by
  have hh' : mu * nu * lam ≤ 1 / 2 := by linarith
  cases k with
  | zero => exact rhoMinus_nonneg hlam hmu hnu
  | succ k =>
    have hd : 0 < 1 - mu * nu * kantT (mu * nu) lam k := by have := kantT_lt hh' k; linarith
    have := rhoMinus_sub_kantT_succ (lam := lam) hmu hnu hh k
    have hnn : 0 ≤ (1 - mu * nu * kantT (mu * nu) lam k)⁻¹
        * (mu * nu / 2 * (rhoMinus lam mu nu - kantT (mu * nu) lam k) ^ 2) := by
      have := mul_pos hmu hnu
      positivity
    linarith

/-- `ρ₋ - t_{k+1} ≤ (ρ₋ - t_k)/2`: the majorant sequence converges to `ρ₋` at least linearly with
rate `1/2` (this is the actual rate when `h = 1/2`). -/
theorem rhoMinus_sub_kantT_succ_le (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu)
    (hh : lam * mu * nu ≤ 1 / 2) (k : ℕ) :
    rhoMinus lam mu nu - kantT (mu * nu) lam (k + 1)
      ≤ (rhoMinus lam mu nu - kantT (mu * nu) lam k) / 2 := by
  have hh' : mu * nu * lam ≤ 1 / 2 := by linarith
  have hd : 0 < 1 - mu * nu * kantT (mu * nu) lam k := by have := kantT_lt hh' k; linarith
  have hle := kantT_le_rhoMinus hlam hmu hnu hh k
  have h1 := mul_rhoMinus_le_one (lam := lam) hmu hnu
  rw [rhoMinus_sub_kantT_succ hmu hnu hh k, inv_mul_le_iff₀ hd]
  have hmn := mul_pos hmu hnu
  nlinarith [mul_nonneg (sub_nonneg.mpr hle)
    (sub_nonneg.mpr (show mu * nu * (rhoMinus lam mu nu - kantT (mu * nu) lam k)
      ≤ 1 - mu * nu * kantT (mu * nu) lam k by linarith))]

theorem rhoMinus_sub_kantT_le (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu)
    (hh : lam * mu * nu ≤ 1 / 2) (k : ℕ) :
    rhoMinus lam mu nu - kantT (mu * nu) lam k ≤ rhoMinus lam mu nu * (1 / 2) ^ k := by
  induction k with
  | zero => simp [kantT]
  | succ k ih =>
    have := rhoMinus_sub_kantT_succ_le hlam hmu hnu hh k
    rw [pow_succ]
    linarith

theorem tendsto_kantT (hlam : 0 ≤ lam) (hmu : 0 < mu) (hnu : 0 < nu)
    (hh : lam * mu * nu ≤ 1 / 2) :
    Tendsto (fun k => rhoMinus lam mu nu - kantT (mu * nu) lam k) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ => rhoMinus lam mu nu * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (rhoMinus lam mu nu)
    simpa using this
  exact squeeze_zero (fun k => sub_nonneg.mpr (kantT_le_rhoMinus hlam hmu hnu hh k))
    (rhoMinus_sub_kantT_le hlam hmu hnu hh) h0

end Majorant

/-! ## The Newton sequence -/

section Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Newton sequence `x_{k+1} = x_k - DT(x_k)⁻¹ T(x_k)`. It is defined with the total function
`ContinuousLinearMap.inverse` (which returns `0` for non-invertible maps); the theorem
`newton_kantorovich` shows that every `DT(x_k)` is in fact invertible, i.e. that the sequence is
well defined in the sense of Theorem 8. -/
noncomputable def newtonSeq (T : E → F) (T' : E → E →L[ℝ] F) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => newtonSeq T T' x₀ k - (T' (newtonSeq T T' x₀ k)).inverse (T (newtonSeq T T' x₀ k))

variable [CompleteSpace E]

variable {T : E → F} {T' : E → E →L[ℝ] F} {Ω : Set E} {x₀ : E} {lam mu nu : ℝ}

/-- Invertibility of `DT(x)` at distance `≤ t` from `x₀`, with `‖DT(x)⁻¹‖ ≤ μ / (1 - μν t)`. -/
theorem newton_inv_bound (hx₀ : x₀ ∈ Ω) (L : E ≃L[ℝ] F) (hL : (L : E →L[ℝ] F) = T' x₀)
    (hmu : 0 < mu) (hnu : 0 ≤ nu) (h2 : ‖(L.symm : F →L[ℝ] E)‖ ≤ mu)
    (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖T' x - T' y‖ ≤ nu * ‖x - y‖)
    {x : E} (hx : x ∈ Ω) {t : ℝ} (hxt : ‖x - x₀‖ ≤ t) (ht : mu * nu * t < 1) :
    (T' x).IsInvertible ∧ ‖(T' x).inverse‖ ≤ (1 - mu * nu * t)⁻¹ * mu := by
  have hq : ‖(L.symm : F →L[ℝ] E).comp ((L : E →L[ℝ] F) - T' x)‖ ≤ mu * nu * t := by
    have hlip := hLip x₀ hx₀ x hx
    calc ‖(L.symm : F →L[ℝ] E).comp ((L : E →L[ℝ] F) - T' x)‖
        ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖(L : E →L[ℝ] F) - T' x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ mu * (nu * ‖x₀ - x‖) := by
          rw [hL]; exact mul_le_mul h2 hlip (norm_nonneg _) hmu.le
      _ ≤ mu * (nu * t) := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxt hnu) hmu.le
      _ = mu * nu * t := by ring
  obtain ⟨hinv, hb⟩ := isInvertible_of_close L (T' x) hq ht
  refine ⟨hinv, hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by linarith))

section Main

variable (hΩ : Convex ℝ Ω) (hT : ∀ x ∈ Ω, HasFDerivAt T (T' x) x) (hx₀ : x₀ ∈ Ω)
  (L : E ≃L[ℝ] F) (hL : (L : E →L[ℝ] F) = T' x₀) (hmu : 0 < mu) (hnu : 0 < nu)
  (h1 : ‖L.symm (T x₀)‖ ≤ lam) (h2 : ‖(L.symm : F →L[ℝ] E)‖ ≤ mu)
  (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖T' x - T' y‖ ≤ nu * ‖x - y‖)
  (hh : lam * mu * nu ≤ 1 / 2) (hball : closedBall x₀ (rhoMinus lam mu nu) ⊆ Ω)

include hΩ hT hx₀ hL hmu hnu h1 h2 hLip hh hball

/-- The majorant induction: `‖x_k - x₀‖ ≤ t_k`, `DT(x_k)` is invertible, and
`‖x_{k+1} - x_k‖ ≤ t_{k+1} - t_k`. -/
theorem newton_invariant (k : ℕ) :
    ‖newtonSeq T T' x₀ k - x₀‖ ≤ kantT (mu * nu) lam k ∧
    (T' (newtonSeq T T' x₀ k)).IsInvertible ∧
    ‖newtonSeq T T' x₀ (k + 1) - newtonSeq T T' x₀ k‖
      ≤ kantT (mu * nu) lam (k + 1) - kantT (mu * nu) lam k := by
  have hlam : 0 ≤ lam := (norm_nonneg _).trans h1
  have hh' : mu * nu * lam ≤ 1 / 2 := by linarith
  have hmem : ∀ k, ‖newtonSeq T T' x₀ k - x₀‖ ≤ kantT (mu * nu) lam k →
      newtonSeq T T' x₀ k ∈ Ω := fun k hk =>
    hball (mem_closedBall_iff_norm.mpr (hk.trans (kantT_le_rhoMinus hlam hmu hnu hh k)))
  induction k with
  | zero =>
    refine ⟨by simp [newtonSeq, kantT], ?_, ?_⟩
    · show (T' x₀).IsInvertible
      rw [← hL]; exact ContinuousLinearMap.isInvertible_equiv
    · have e : newtonSeq T T' x₀ 1 - newtonSeq T T' x₀ 0 = -(L.symm (T x₀)) := by
        show x₀ - (T' x₀).inverse (T x₀) - x₀ = _
        rw [← hL, ContinuousLinearMap.inverse_equiv]
        simp
      rw [e, norm_neg, kantT_one, kantT_zero, sub_zero]
      exact h1
  | succ k ih =>
    obtain ⟨hk0, hkinv, hkstep⟩ := ih
    set xk := newtonSeq T T' x₀ k with hxk
    set xk1 := newtonSeq T T' x₀ (k + 1) with hxk1
    have hx1 : ‖xk1 - x₀‖ ≤ kantT (mu * nu) lam (k + 1) := by
      calc ‖xk1 - x₀‖ = ‖(xk1 - xk) + (xk - x₀)‖ := by congr 1; abel
        _ ≤ ‖xk1 - xk‖ + ‖xk - x₀‖ := norm_add_le _ _
        _ ≤ (kantT (mu * nu) lam (k + 1) - kantT (mu * nu) lam k) + kantT (mu * nu) lam k :=
            add_le_add hkstep hk0
        _ = kantT (mu * nu) lam (k + 1) := by ring
    have hxkΩ : xk ∈ Ω := hmem k hk0
    have hxk1Ω : xk1 ∈ Ω := hmem (k + 1) hx1
    obtain ⟨hinv1, hb1⟩ := newton_inv_bound hx₀ L hL hmu hnu.le h2 hLip hxk1Ω hx1
      (kantT_lt hh' (k + 1))
    refine ⟨hx1, hinv1, ?_⟩
    have hstepk : xk1 - xk = -((T' xk).inverse (T xk)) := by
      show xk - (T' xk).inverse (T xk) - xk = _
      abel
    have hTk : T xk1 = T xk1 - T xk - T' xk (xk1 - xk) := by
      rw [hstepk, map_neg, hkinv.self_apply_inverse]; abel
    have htay := taylor_estimate hΩ hT hLip hxkΩ hxk1Ω hxkΩ
    rw [← hTk, sub_self, norm_zero, add_zero] at htay
    have hδ0 : 0 ≤ ‖xk1 - xk‖ := norm_nonneg _
    have hTb : ‖T xk1‖ ≤ nu / 2 * (kantT (mu * nu) lam (k + 1) - kantT (mu * nu) lam k) ^ 2 := by
      have : ‖xk1 - xk‖ ^ 2 ≤ (kantT (mu * nu) lam (k + 1) - kantT (mu * nu) lam k) ^ 2 :=
        pow_le_pow_left₀ hδ0 hkstep 2
      calc ‖T xk1‖ ≤ nu * (‖xk1 - xk‖ / 2) * ‖xk1 - xk‖ := htay
        _ = nu / 2 * ‖xk1 - xk‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have hstep1 : newtonSeq T T' x₀ (k + 1 + 1) - xk1 = -((T' xk1).inverse (T xk1)) := by
      show xk1 - (T' xk1).inverse (T xk1) - xk1 = _
      abel
    have hd : 0 < 1 - mu * nu * kantT (mu * nu) lam (k + 1) := by
      have := kantT_lt hh' (k + 1); linarith
    rw [hstep1, norm_neg, kantT_step hh' k]
    calc ‖(T' xk1).inverse (T xk1)‖ ≤ ‖(T' xk1).inverse‖ * ‖T xk1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((1 - mu * nu * kantT (mu * nu) lam (k + 1))⁻¹ * mu)
          * (nu / 2 * (kantT (mu * nu) lam (k + 1) - kantT (mu * nu) lam k) ^ 2) :=
          mul_le_mul hb1 hTb (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hd.le) hmu.le)
      _ = _ := by ring

/-- The majorant sequence is non-decreasing. -/
theorem kantT_mono_step (k : ℕ) : kantT (mu * nu) lam k ≤ kantT (mu * nu) lam (k + 1) := by
  have := (newton_invariant hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball k).2.2
  linarith [norm_nonneg (newtonSeq T T' x₀ (k + 1) - newtonSeq T T' x₀ k)]

theorem newton_dist_le (k j : ℕ) :
    ‖newtonSeq T T' x₀ (k + j) - newtonSeq T T' x₀ k‖
      ≤ kantT (mu * nu) lam (k + j) - kantT (mu * nu) lam k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h3 := (newton_invariant hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball (k + j)).2.2
    calc ‖newtonSeq T T' x₀ (k + (j + 1)) - newtonSeq T T' x₀ k‖
        = ‖(newtonSeq T T' x₀ (k + j + 1) - newtonSeq T T' x₀ (k + j))
            + (newtonSeq T T' x₀ (k + j) - newtonSeq T T' x₀ k)‖ := by
          congr 1; rw [← add_assoc]; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ (kantT (mu * nu) lam (k + j + 1) - kantT (mu * nu) lam (k + j))
            + (kantT (mu * nu) lam (k + j) - kantT (mu * nu) lam k) := add_le_add h3 ih
      _ = _ := by rw [← add_assoc]; ring

/-- `‖T(x_{k+1})‖ ≤ (ν/2)(t_{k+1} - t_k)²`. -/
theorem newton_residual_le (k : ℕ) :
    ‖T (newtonSeq T T' x₀ (k + 1))‖
      ≤ nu / 2 * (kantT (mu * nu) lam (k + 1) - kantT (mu * nu) lam k) ^ 2 := by
  have hlam : 0 ≤ lam := (norm_nonneg _).trans h1
  obtain ⟨hk0, hkinv, hkstep⟩ := newton_invariant hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball k
  have hk1 := (newton_invariant hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball (k + 1)).1
  set xk := newtonSeq T T' x₀ k with hxk
  set xk1 := newtonSeq T T' x₀ (k + 1) with hxk1
  have hxkΩ : xk ∈ Ω :=
    hball (mem_closedBall_iff_norm.mpr (hk0.trans (kantT_le_rhoMinus hlam hmu hnu hh k)))
  have hxk1Ω : xk1 ∈ Ω :=
    hball (mem_closedBall_iff_norm.mpr (hk1.trans (kantT_le_rhoMinus hlam hmu hnu hh (k + 1))))
  have hstepk : xk1 - xk = -((T' xk).inverse (T xk)) := by
    show xk - (T' xk).inverse (T xk) - xk = _
    abel
  have hTk : T xk1 = T xk1 - T xk - T' xk (xk1 - xk) := by
    rw [hstepk, map_neg, hkinv.self_apply_inverse]; abel
  have htay := taylor_estimate hΩ hT hLip hxkΩ hxk1Ω hxkΩ
  rw [← hTk, sub_self, norm_zero, add_zero] at htay
  have hδ0 : 0 ≤ ‖xk1 - xk‖ := norm_nonneg _
  have : ‖xk1 - xk‖ ^ 2 ≤ (kantT (mu * nu) lam (k + 1) - kantT (mu * nu) lam k) ^ 2 :=
    pow_le_pow_left₀ hδ0 hkstep 2
  calc ‖T xk1‖ ≤ nu * (‖xk1 - xk‖ / 2) * ‖xk1 - xk‖ := htay
    _ = nu / 2 * ‖xk1 - xk‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- Any zero of `T` in the closed ball of radius `ρ₋` satisfies `‖y - x_k‖ ≤ ρ₋ - t_k`. -/
theorem newton_zero_dist_le {y : E} (hy : y ∈ closedBall x₀ (rhoMinus lam mu nu))
    (hTy : T y = 0) (k : ℕ) :
    ‖y - newtonSeq T T' x₀ k‖ ≤ rhoMinus lam mu nu - kantT (mu * nu) lam k := by
  have hlam : 0 ≤ lam := (norm_nonneg _).trans h1
  have hh' : mu * nu * lam ≤ 1 / 2 := by linarith
  induction k with
  | zero =>
    rw [kantT_zero, sub_zero]
    exact mem_closedBall_iff_norm.mp hy
  | succ k ih =>
    obtain ⟨hk0, hkinv, -⟩ := newton_invariant hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball k
    set xk := newtonSeq T T' x₀ k with hxk
    have hxkΩ : xk ∈ Ω :=
      hball (mem_closedBall_iff_norm.mpr (hk0.trans (kantT_le_rhoMinus hlam hmu hnu hh k)))
    obtain ⟨-, hb⟩ := newton_inv_bound hx₀ L hL hmu hnu.le h2 hLip hxkΩ hk0 (kantT_lt hh' k)
    have e : y - newtonSeq T T' x₀ (k + 1)
        = -((T' xk).inverse (T y - T xk - T' xk (y - xk))) := by
      show y - (xk - (T' xk).inverse (T xk)) = _
      rw [hTy, map_sub, map_sub, map_zero, hkinv.inverse_apply_self]
      abel
    have htay := taylor_estimate hΩ hT hLip hxkΩ (hball hy) hxkΩ
    rw [sub_self, norm_zero, add_zero] at htay
    have hd : 0 < 1 - mu * nu * kantT (mu * nu) lam k := by
      have := kantT_lt hh' k; linarith
    have hsq : ‖y - xk‖ ^ 2 ≤ (rhoMinus lam mu nu - kantT (mu * nu) lam k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ih 2
    rw [e, norm_neg, rhoMinus_sub_kantT_succ hmu hnu hh k]
    calc ‖(T' xk).inverse (T y - T xk - T' xk (y - xk))‖
        ≤ ‖(T' xk).inverse‖ * ‖T y - T xk - T' xk (y - xk)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((1 - mu * nu * kantT (mu * nu) lam k)⁻¹ * mu)
            * (nu / 2 * (rhoMinus lam mu nu - kantT (mu * nu) lam k) ^ 2) := by
          refine mul_le_mul hb ?_ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hd.le) hmu.le)
          calc ‖T y - T xk - T' xk (y - xk)‖ ≤ nu * (‖y - xk‖ / 2) * ‖y - xk‖ := htay
            _ = nu / 2 * ‖y - xk‖ ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring

/-- **Newton–Kantorovich theorem (Theorem 8)**, including `h = λμν = 1/2`.

Under the hypotheses of Theorem 8 (`Ω` convex, `T` differentiable at the points of `Ω` with
`ν`-Lipschitz derivative, `‖DT(x₀)⁻¹ T(x₀)‖ ≤ λ`, `‖DT(x₀)⁻¹‖ ≤ μ`, `λμν ≤ 1/2`, and the closed
ball of radius `ρ₋` around `x₀` contained in `Ω`; we also need `μ, ν > 0` for `ρ∓` to make sense)
the Newton sequence
* is well defined: every `DT(x_k)` is invertible;
* stays in the closed ball of radius `ρ₋`;
* converges to a zero `x` of `T` in that ball, with `‖x - x_k‖ ≤ ρ₋ 2^{-k}`;
* every zero of `T` in the closed ball of radius `ρ₋` equals `x`;
* every zero of `T` in `Ω ∩ B_{ρ₊}(x₀)` equals `x` (for `λμν = 1/2` this open ball has radius
  `ρ₊ = ρ₋` and need not contain `x` itself, see `kantorovich_half_zero_not_in_open_ball`). -/
theorem newton_kantorovich :
    (∀ k, (T' (newtonSeq T T' x₀ k)).IsInvertible) ∧
    (∀ k, newtonSeq T T' x₀ k ∈ closedBall x₀ (rhoMinus lam mu nu)) ∧
    ∃ x ∈ closedBall x₀ (rhoMinus lam mu nu),
      Tendsto (newtonSeq T T' x₀) atTop (𝓝 x) ∧ T x = 0 ∧
      (∀ k, ‖x - newtonSeq T T' x₀ k‖ ≤ rhoMinus lam mu nu * (1 / 2) ^ k) ∧
      (∀ y ∈ closedBall x₀ (rhoMinus lam mu nu), T y = 0 → y = x) ∧
      (∀ y ∈ Ω ∩ ball x₀ (rhoPlus lam mu nu), T y = 0 → y = x) := by
  have hlam : 0 ≤ lam := (norm_nonneg _).trans h1
  have hinvar := newton_invariant hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball
  have hmemball : ∀ k, newtonSeq T T' x₀ k ∈ closedBall x₀ (rhoMinus lam mu nu) := fun k =>
    mem_closedBall_iff_norm.mpr ((hinvar k).1.trans (kantT_le_rhoMinus hlam hmu hnu hh k))
  have htend := tendsto_kantT hlam hmu hnu hh
  -- Cauchy
  have hmono : ∀ k j, kantT (mu * nu) lam k ≤ kantT (mu * nu) lam (k + j) := by
    intro k j
    have := newton_dist_le hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball k j
    linarith [norm_nonneg (newtonSeq T T' x₀ (k + j) - newtonSeq T T' x₀ k)]
  have hdist : ∀ k j, ‖newtonSeq T T' x₀ (k + j) - newtonSeq T T' x₀ k‖
      ≤ rhoMinus lam mu nu - kantT (mu * nu) lam k := fun k j =>
    (newton_dist_le hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball k j).trans
      (by linarith [kantT_le_rhoMinus hlam hmu hnu hh (k + j)])
  have hcauchy : CauchySeq (newtonSeq T T' x₀) := by
    refine cauchySeq_of_le_tendsto_0
      (fun N => 2 * (rhoMinus lam mu nu - kantT (mu * nu) lam N)) ?_ ?_
    · intro n m N hn hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
      have h3 := hdist N j
      have h4 := hdist N i
      rw [dist_eq_norm]
      calc ‖newtonSeq T T' x₀ (N + j) - newtonSeq T T' x₀ (N + i)‖
          = ‖(newtonSeq T T' x₀ (N + j) - newtonSeq T T' x₀ N)
              - (newtonSeq T T' x₀ (N + i) - newtonSeq T T' x₀ N)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := by linarith
    · simpa using htend.const_mul 2
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxball : x ∈ closedBall x₀ (rhoMinus lam mu nu) :=
    isClosed_closedBall.mem_of_tendsto hx (Eventually.of_forall hmemball)
  -- error bound
  have herr : ∀ k, ‖x - newtonSeq T T' x₀ k‖ ≤ rhoMinus lam mu nu - kantT (mu * nu) lam k := by
    intro k
    have h3 : Tendsto (fun j => ‖newtonSeq T T' x₀ (k + j) - newtonSeq T T' x₀ k‖) atTop
        (𝓝 ‖x - newtonSeq T T' x₀ k‖) := by
      have : Tendsto (fun j => newtonSeq T T' x₀ (k + j)) atTop (𝓝 x) :=
        (hx.comp (tendsto_add_atTop_nat k)).congr fun j => by
          simp only [Function.comp_apply, add_comm]
      exact (this.sub_const _).norm
    exact le_of_tendsto' h3 (hdist k)
  -- the limit is a zero
  have hTx : T x = 0 := by
    have hcont : ContinuousAt T x := (hT x (hball hxball)).continuousAt
    have h3 : Tendsto (fun k => T (newtonSeq T T' x₀ (k + 1))) atTop (𝓝 (T x)) :=
      hcont.tendsto.comp (hx.comp (tendsto_add_atTop_nat 1))
    have h4 : Tendsto (fun k => T (newtonSeq T T' x₀ (k + 1))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k =>
        nu / 2 * (rhoMinus lam mu nu - kantT (mu * nu) lam k) ^ 2) (fun k => ?_) ?_
      · refine (newton_residual_le hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball k).trans ?_
        have h5 := hmono k 1
        have h6 := kantT_le_rhoMinus hlam hmu hnu hh (k + 1)
        have h7 : (kantT (mu * nu) lam (k + 1) - kantT (mu * nu) lam k) ^ 2
            ≤ (rhoMinus lam mu nu - kantT (mu * nu) lam k) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        exact mul_le_mul_of_nonneg_left h7 (by positivity)
      · have := (htend.pow 2).const_mul (nu / 2)
        simpa using this
    exact tendsto_nhds_unique h3 h4
  -- uniqueness in the closed ball
  have huniq : ∀ y ∈ closedBall x₀ (rhoMinus lam mu nu), T y = 0 → y = x := by
    intro y hy hTy
    have h3 : Tendsto (newtonSeq T T' x₀) atTop (𝓝 y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) htend
      rw [norm_sub_rev]
      exact newton_zero_dist_le hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball hy hTy k
    exact tendsto_nhds_unique h3 hx
  refine ⟨fun k => (hinvar k).2.1, hmemball, x, hxball, hx, hTx, ?_, huniq, ?_⟩
  · exact fun k => (herr k).trans (rhoMinus_sub_kantT_le hlam hmu hnu hh k)
  · intro y hy hTy
    rcases hh.lt_or_eq with hlt | heq
    swap
    · -- `h = 1/2`: `ρ₊ = ρ₋`, so the open ball of radius `ρ₊` lies in the closed ball
      have e : rhoPlus lam mu nu = rhoMinus lam mu nu := by
        have h0 : 1 - 2 * lam * mu * nu = 0 := by linarith
        unfold rhoPlus rhoMinus
        rw [h0, Real.sqrt_zero, add_zero, sub_zero]
      refine huniq y ?_ hTy
      rw [← e]
      exact ball_subset_closedBall hy.2
    obtain ⟨x', hx'ball, hTx', hx'uniq⟩ :=
      kantorovich_zero hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hlt hball
    have hlt' : rhoMinus lam mu nu < rhoPlus lam mu nu := by
      unfold rhoMinus rhoPlus
      have hs : 0 < √(1 - 2 * lam * mu * nu) := Real.sqrt_pos.mpr (by linarith)
      exact div_lt_div_of_pos_right (by linarith) (mul_pos hmu hnu)
    have hxx' : x = x' := hx'uniq x ⟨hball hxball, lt_of_le_of_lt
      (mem_closedBall.mp hxball) hlt'⟩ hTx
    rw [hxx']
    exact hx'uniq y hy hTy

end Main

end Newton

/-! ## The limiting case `h = 1/2`: the uniqueness statement of Theorem 8 as printed -/

/-- **Theorem 8 as printed is not correct for `h = 1/2`.** Take `X = Y = ℝ`, `Ω₀ = ℝ`,
`T(x) = (x-1)²/2`, `x₀ = 0`. Then `DT(0) = -1`, `λ = 1/2`, `μ = 1`, `ν = 1`, `h = λμν = 1/2`,
`ρ₋ = ρ₊ = 1`, all hypotheses of Theorem 8 hold, but `T` has **no** zero in the open ball
`B_{ρ₊}(x₀) ∩ Ω₀`: the zero `x = 1` to which the Newton sequence converges lies on the boundary.
So "which is the only zero of `T` in `B_{ρ₊}(x₀) ∩ Ω₀`" is only correct if read as "there is no
other zero in that set"; a correct formulation is "the only zero in
`(closedBall x₀ ρ₋ ∪ B_{ρ₊}(x₀)) ∩ Ω₀`", which is what `newton_kantorovich` proves. -/
theorem kantorovich_half_zero_not_in_open_ball :
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / 2) (x - 1) x) ∧
    |(-1 : ℝ)⁻¹ * ((0 - 1) ^ 2 / 2)| ≤ 1 / 2 ∧ |(-1 : ℝ)⁻¹| ≤ 1 ∧
    (∀ x y : ℝ, |(x - 1) - (y - 1)| ≤ 1 * |x - y|) ∧
    (1 / 2 : ℝ) * 1 * 1 ≤ 1 / 2 ∧
    rhoMinus (1 / 2) 1 1 = 1 ∧ rhoPlus (1 / 2) 1 1 = 1 ∧
    (∀ y : ℝ, y ∈ ball (0 : ℝ) (rhoPlus (1 / 2) 1 1) → (y - 1) ^ 2 / 2 ≠ 0) ∧
    ((1 : ℝ) - 1) ^ 2 / 2 = 0 ∧ (1 : ℝ) ∈ closedBall (0 : ℝ) (rhoMinus (1 / 2) 1 1) := by
  have hm : rhoMinus (1 / 2) 1 1 = 1 := by simp [rhoMinus]
  have hp : rhoPlus (1 / 2) 1 1 = 1 := by simp [rhoPlus]
  refine ⟨fun x => ?_, by norm_num, by norm_num, fun x y => by simp, by norm_num, hm, hp, ?_,
    by norm_num, by rw [hm]; simp⟩
  · have h := ((hasDerivAt_id' x).sub_const 1).pow 2
    have h2 := h.div_const 2
    convert h2 using 1
    simp
  · intro y hy
    rw [hp, mem_ball, Real.dist_eq, sub_zero] at hy
    have : y < 1 := (abs_lt.mp hy).2
    have : y - 1 ≠ 0 := by linarith
    positivity

end QPFoliation
