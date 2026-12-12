import QPFoliation.Lemma3
import QPFoliation.Homological

/-!
# Nested dichotomies: abstract lemmas

For two exponential dichotomies of the same cocycle whose rates are separated
(`a₁ b₂ < 1`, i.e. the forward rate of the first is below the backward rate of the second) the
ranges and the kernels of the projections are nested: `P₂ P₁ = P₁` and `P₁ P₂ = P₁`.
This is equation (ED-commute) of the paper for adjacent resolvent intervals.
-/

namespace QPFoliation

open Filter Topology

section Abstract

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {τ : Θ ≃ Θ} {A : Θ → X →L[ℝ] X}

theorem spec_zero_of_geom {y : X} {M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ k : ℕ, ‖y‖ ≤ M * q ^ k) : y = 0 := by
  have ht : Tendsto (fun k : ℕ => M * q ^ k) atTop (𝓝 (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul M
  rw [mul_zero] at ht
  have : ‖y‖ ≤ 0 := ge_of_tendsto' ht h
  exact norm_le_zero_iff.mp this

namespace IsDichotomyGen

variable {P N : Θ → X →L[ℝ] X} {C a b : ℝ}

theorem spec_P_prop (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) (x : X) :
    P (τ^[k] θ) (propagator τ A θ k x) = propagator τ A θ k (P θ x) := by
  induction k generalizing θ x with
  | zero => rfl
  | succ k ih =>
    show P (τ^[k] (τ θ)) (propagator τ A (τ θ) k (A θ x)) = propagator τ A (τ θ) k (A θ (P θ x))
    rw [ih, h.inv]

theorem spec_N_prop (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) (x : X) :
    cocycle τ N θ k (propagator τ A θ k (x - P θ x)) = x - P θ x := by
  induction k generalizing θ x with
  | zero => rfl
  | succ k ih =>
    rw [cocycle_succ']
    show N θ (cocycle τ N (τ θ) k (propagator τ A (τ θ) k (A θ (x - P θ x)))) = x - P θ x
    rw [map_sub, ← h.inv, ih, h.N_compl, h.left_inv]

theorem spec_P_cocycle (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) (w : X) :
    P θ (cocycle τ N θ k (w - P (τ^[k] θ) w)) = 0 := by
  cases k with
  | zero =>
    show P θ (w - P θ w) = 0
    rw [map_sub, h.idem, sub_self]
  | succ k =>
    rw [cocycle_succ']
    exact h.P_N _ _

theorem spec_prop_N (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) (w : X) :
    propagator τ A θ k (cocycle τ N θ k (w - P (τ^[k] θ) w)) = w - P (τ^[k] θ) w := by
  induction k generalizing θ w with
  | zero => rfl
  | succ k ih =>
    rw [cocycle_succ']
    show propagator τ A (τ θ) k (A θ (N θ (cocycle τ N (τ θ) k (w - P (τ^[k] (τ θ)) w))))
      = w - P (τ^[k] (τ θ)) w
    rw [h.right_inv, h.spec_P_cocycle, sub_zero, ih]

end IsDichotomyGen

variable {P₁ N₁ P₂ N₂ : Θ → X →L[ℝ] X} {C₁ a₁ b₁ C₂ a₂ b₂ : ℝ}

/-- Nested ranges: `P₂ P₁ = P₁`. -/
theorem spec_range_nested (h₁ : IsDichotomyGen τ A P₁ N₁ C₁ a₁ b₁)
    (h₂ : IsDichotomyGen τ A P₂ N₂ C₂ a₂ b₂) (ha : 0 ≤ a₁) (hb : 0 ≤ b₂) (hab : a₁ * b₂ < 1)
    (θ : Θ) (x : X) : P₂ θ (P₁ θ x) = P₁ θ x := by
  have hy : P₁ θ x - P₂ θ (P₁ θ x) = 0 := by
    refine spec_zero_of_geom (M := C₂ * C₁ * ‖x‖) (mul_nonneg ha hb) hab fun k => ?_
    have e1 := h₂.spec_N_prop θ k (P₁ θ x)
    rw [map_sub, ← h₂.spec_P_prop] at e1
    have e2 : ((cocycle τ N₂ θ k).comp (1 - P₂ (τ^[k] θ)))
        (((propagator τ A θ k).comp (P₁ θ)) x) = P₁ θ x - P₂ θ (P₁ θ x) := by
      simpa using e1
    have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (h₂.norm_P_le θ)
    calc ‖P₁ θ x - P₂ θ (P₁ θ x)‖
        = ‖((cocycle τ N₂ θ k).comp (1 - P₂ (τ^[k] θ)))
            (((propagator τ A θ k).comp (P₁ θ)) x)‖ := by rw [e2]
      _ ≤ (C₂ * b₂ ^ k) * ((C₁ * a₁ ^ k) * ‖x‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h₂.unstable θ k)
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (h₁.stable θ k) (norm_nonneg _)))
            (norm_nonneg _) (mul_nonneg hC₂ (pow_nonneg hb _)))
      _ = C₂ * C₁ * ‖x‖ * (a₁ * b₂) ^ k := by rw [mul_pow]; ring
  exact (sub_eq_zero.mp hy).symm

theorem spec_kernel_aux (h₁ : IsDichotomyGen τ A P₁ N₁ C₁ a₁ b₁)
    (h₂ : IsDichotomyGen τ A P₂ N₂ C₂ a₂ b₂) (hb : 0 ≤ b₂)
    (θ' : Θ) (k : ℕ) (y : X) (hy : P₂ (τ^[k] θ') y = 0) :
    ‖P₁ (τ^[k] θ') y‖ ≤ C₂ * C₁ * ‖y‖ * (a₁ * b₂) ^ k := by
  have e1 := h₂.spec_prop_N θ' k y
  rw [hy, sub_zero] at e1
  have e2 : P₁ (τ^[k] θ') y
      = ((propagator τ A θ' k).comp (P₁ θ')) (((cocycle τ N₂ θ' k).comp (1 - P₂ (τ^[k] θ'))) y) := by
    have : ((cocycle τ N₂ θ' k).comp (1 - P₂ (τ^[k] θ'))) y = cocycle τ N₂ θ' k y := by
      simp [hy]
    rw [this, ContinuousLinearMap.comp_apply, ← h₁.spec_P_prop, e1]
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h₁.norm_P_le θ')
  have ha : 0 ≤ C₁ * a₁ ^ k := (norm_nonneg _).trans (h₁.stable θ' k)
  rw [e2]
  calc _ ≤ (C₁ * a₁ ^ k) * ((C₂ * b₂ ^ k) * ‖y‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h₁.stable θ' k)
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (h₂.unstable θ' k) (norm_nonneg _)))
            (norm_nonneg _) ha)
      _ = C₂ * C₁ * ‖y‖ * (a₁ * b₂) ^ k := by rw [mul_pow]; ring

/-- Nested kernels: `P₁ (1 - P₂) = 0`. -/
theorem spec_kernel_nested (h₁ : IsDichotomyGen τ A P₁ N₁ C₁ a₁ b₁)
    (h₂ : IsDichotomyGen τ A P₂ N₂ C₂ a₂ b₂) (ha : 0 ≤ a₁) (hb : 0 ≤ b₂) (hab : a₁ * b₂ < 1)
    (θ : Θ) (x : X) : P₁ θ (P₂ θ x) = P₁ θ x := by
  have hy : P₁ θ (x - P₂ θ x) = 0 := by
    refine spec_zero_of_geom (M := C₂ * C₁ * ‖x - P₂ θ x‖) (mul_nonneg ha hb) hab fun k => ?_
    have e : τ^[k] (τ.symm^[k] θ) = θ := (τ.rightInverse_symm.iterate k) θ
    have := spec_kernel_aux h₁ h₂ hb (τ.symm^[k] θ) k (x - P₂ θ x)
    rw [e] at this
    exact this (by rw [map_sub, h₂.idem, sub_self])
  rw [map_sub, sub_eq_zero] at hy
  exact hy.symm

end Abstract

section Ring

variable {R : Type*} [Ring R]

/-- Chain rule for the projections: from adjacent relations to all pairs. -/
theorem spec_chain_mul {m : ℕ} {Q : ℕ → R} (hl : ∀ g, g < m → Q g * Q (g + 1) = Q g)
    (hr : ∀ g, g < m → Q (g + 1) * Q g = Q g) (hid : ∀ g, g ≤ m → Q g * Q g = Q g) :
    ∀ g h, g ≤ m → h ≤ m → Q g * Q h = Q (min g h) := by
  have key : ∀ d g, g + d ≤ m → Q g * Q (g + d) = Q g ∧ Q (g + d) * Q g = Q g := by
    intro d
    induction d with
    | zero => intro g hg; exact ⟨hid g hg, hid g hg⟩
    | succ d ih =>
      intro g hg
      obtain ⟨h1, h2⟩ := ih g (by omega)
      have e : g + (d + 1) = g + d + 1 := by omega
      rw [e]
      constructor
      · calc Q g * Q (g + d + 1) = Q g * (Q (g + d) * Q (g + d + 1)) := by rw [← mul_assoc, h1]
          _ = Q g := by rw [hl _ (by omega), h1]
      · calc Q (g + d + 1) * Q g = (Q (g + d + 1) * Q (g + d)) * Q g := by rw [mul_assoc, h2]
          _ = Q g := by rw [hr _ (by omega), h2]
  intro g h hg hh
  rcases le_total g h with hgh | hgh
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hgh
    rw [min_eq_left hgh]; exact (key d g hh).1
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hgh
    rw [min_eq_right hgh]; exact (key d h hg).2

/-- The algebra behind the inverse along a spectral bundle. `Q, R` are the lower and upper
dichotomy projections at `θ`, `Q', R'` those at `θ + ω`, and `N` is the pseudo-inverse of `A`
belonging to `Q`. -/
theorem spec_inverse_alg {N A Q Q' R' Rr : R} (hNA : N * A = 1 - Q) (hAN : A * N = 1 - Q')
    (hQN : Q * N = 0) (hRA : R' * A = A * Rr) (hQQ : Q * Q = Q) (hQR : Q * Rr = Q)
    (hQ'Q' : Q' * Q' = Q') (hQ'R' : Q' * R' = Q') (hR'Q' : R' * Q' = Q') (hR'R' : R' * R' = R') :
    N * A * (Rr - Q) = Rr - Q ∧ A * N * (R' - Q') = R' - Q' ∧
      (Rr - Q) * N * (R' - Q') = N * (R' - Q') := by
  have h2 : A * N * (R' - Q') = R' - Q' := by
    rw [hAN]; simp only [sub_mul, mul_sub, one_mul, hQ'R', hQ'Q']; abel
  refine ⟨?_, h2, ?_⟩
  · rw [hNA]; simp only [sub_mul, mul_sub, one_mul, hQR, hQQ]; abel
  · set Z := N * (R' - Q') with hZ
    have hQZ : Q * Z = 0 := by rw [hZ, ← mul_assoc, hQN, zero_mul]
    have hAZ : A * Z = R' - Q' := by rw [hZ, ← mul_assoc, h2]
    set W := Rr * Z - Z with hW
    have hAW : A * W = 0 := by
      rw [hW, mul_sub, ← mul_assoc, ← hRA, mul_assoc, hAZ]
      simp only [mul_sub, hR'R', hR'Q']; abel
    have hQW : Q * W = 0 := by
      rw [hW, mul_sub, ← mul_assoc, hQR, hQZ, sub_self]
    have hW0 : W = 0 := by
      have : (1 - Q) * W = 0 := by rw [← hNA, mul_assoc, hAW, mul_zero]
      rw [sub_mul, one_mul, hQW, sub_zero] at this
      exact this
    have hRZ : Rr * Z = Z := sub_eq_zero.mp (hW ▸ hW0)
    calc (Rr - Q) * N * (R' - Q') = (Rr - Q) * Z := by rw [hZ, mul_assoc]
      _ = Z := by rw [sub_mul, hRZ, hQZ, sub_zero]

end Ring

end QPFoliation
