import QPFoliationAnalytic.Thm6SpecSetting
import QPFoliation.Bundles

/-!
# Theorem 7 from the dichotomy spectrum: the real phases

From the dichotomies of `Thm6SpecHyp` we derive, at the real phases,

* equation (ED-commute): `Q g * Q h = Q (min g h)` (`Thm6SpecHyp.Q_mul`),
* the properties of the spectral projections `P_i = Q i.succ - Q i.castSucc`
  (`P_mul`, `P_sum`, `P_inv`),
* the growth bounds on the spectral bundles (`straight`, `inverse`), which are the bounds
  (ED-straight-bound) and (ED-inverse-bound) of the paper before the frames are chosen.
-/

namespace QPFoliation

open Set Matrix

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {conj : E → E} {ω : E} (hc : IsConj conj) (hω : conj ω = ω)

include hc hω in
theorem spec_real_add {θ : E} (hθ : conj θ = θ) : conj (θ + ω) = θ + ω := by
  rw [hc.map_add, hθ, hω]

theorem spec_shift_iter (k : ℕ) (θ : realPts conj) :
    (((realShift hc hω)^[k] θ : realPts conj) : E) = (θ : E) + (k : ℂ) • ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show (((realShift hc hω)^[k] θ : realPts conj) : E) + ω = _
    rw [ih]; push_cast; module

theorem specR_zero : specR (0 : Matrix n n ℂ) = 0 := by
  ext x : 1
  simp

theorem spec_matProp (A : E → Matrix n n ℂ) (θ : realPts conj) (k : ℕ) :
    specR (matProp ω A θ k)
      = propagator (realShift hc hω) (fun θ : realPts conj => specR (A θ)) θ k := by
  induction k with
  | zero => exact specR_one
  | succ k ih =>
    rw [propagator_succ', ← ih]
    show specR (A ((θ : E) + (k : ℂ) • ω) * matProp ω A θ k) = _
    rw [specR_mul, spec_shift_iter]

theorem spec_matBack (N : E → Matrix n n ℂ) (θ : E) (k : ℕ) (θ₀ : realPts conj)
    (h0 : (θ₀ : E) = θ - (k : ℂ) • ω) :
    specR (matBack ω N θ k)
      = cocycle (realShift hc hω) (fun θ : realPts conj => specR (N θ)) θ₀ k := by
  induction k generalizing θ₀ with
  | zero => exact specR_one
  | succ k ih =>
    rw [cocycle_succ']
    have h1 : ((realShift hc hω θ₀ : realPts conj) : E) = θ - (k : ℂ) • ω := by
      show (θ₀ : E) + ω = _
      rw [h0]; push_cast; module
    rw [← ih _ h1]
    show specR (N (θ - ((k : ℂ) + 1) • ω) * matBack ω N θ k) = _
    rw [specR_mul]
    have h2 : θ - ((k : ℂ) + 1) • ω = (θ₀ : E) := by rw [h0]; push_cast; rfl
    rw [h2]

variable {A Qm Nm : E → Matrix n n ℂ} {C a b : ℝ}

section
variable (hD : IsDichotomyGen (realShift hc hω) (fun θ : realPts conj => specR (A θ))
  (fun θ : realPts conj => specR (Qm θ)) (fun θ : realPts conj => specR (Nm θ)) C a b)
include hD

theorem spec_mat_inv {θ : E} (hθ : conj θ = θ) : Qm (θ + ω) * A θ = A θ * Qm θ := by
  refine spec_mat_ext fun x => ?_
  have := hD.inv ⟨θ, hθ⟩ x
  change Qm (θ + ω) *ᵥ (A θ *ᵥ x) = A θ *ᵥ (Qm θ *ᵥ x) at this
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this

theorem spec_mat_idem {θ : E} (hθ : conj θ = θ) : Qm θ * Qm θ = Qm θ := by
  refine spec_mat_ext fun x => ?_
  have := hD.idem ⟨θ, hθ⟩ x
  change Qm θ *ᵥ (Qm θ *ᵥ x) = Qm θ *ᵥ x at this
  rwa [Matrix.mulVec_mulVec] at this

theorem spec_mat_NA {θ : E} (hθ : conj θ = θ) : Nm θ * A θ = 1 - Qm θ := by
  refine spec_mat_ext fun x => ?_
  have := hD.left_inv ⟨θ, hθ⟩ x
  change Nm θ *ᵥ (A θ *ᵥ x) = x - Qm θ *ᵥ x at this
  rw [Matrix.mulVec_mulVec] at this
  rw [this, Matrix.sub_mulVec, Matrix.one_mulVec]

theorem spec_mat_AN {θ : E} (hθ : conj θ = θ) : A θ * Nm θ = 1 - Qm (θ + ω) := by
  refine spec_mat_ext fun x => ?_
  have := hD.right_inv ⟨θ, hθ⟩ x
  change A θ *ᵥ (Nm θ *ᵥ x) = x - Qm (θ + ω) *ᵥ x at this
  rw [Matrix.mulVec_mulVec] at this
  rw [this, Matrix.sub_mulVec, Matrix.one_mulVec]

theorem spec_mat_QN {θ : E} (hθ : conj θ = θ) : Qm θ * Nm θ = 0 := by
  refine spec_mat_ext fun x => ?_
  have := hD.P_N ⟨θ, hθ⟩ x
  change Qm θ *ᵥ (Nm θ *ᵥ x) = 0 at this
  rw [Matrix.mulVec_mulVec] at this
  rw [this, Matrix.zero_mulVec]

theorem spec_mat_norm {θ : E} (hθ : conj θ = θ) : ‖specR (Qm θ)‖ ≤ C :=
  hD.norm_P_le ⟨θ, hθ⟩

end

end Bridge

section Hyp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {m : ℕ} {d : Fin m → ℕ}
variable {conj : E → E} {ω : E} {F : (n → ℂ) → E → (n → ℂ)} {K : E → (n → ℂ)}
  {A : E → Matrix n n ℂ} {Q Nd : Fin (m + 1) → E → Matrix n n ℂ}
  {V : ∀ i : Fin m, E → Matrix n (Fin (d i)) ℂ}
  {α β : Fin m → ℝ} {I : Finset (Fin m)} {amin bm r MF δ₀ : ℝ}

/-- The dichotomy projections with a natural number index (clamped at `m`). -/
def specQn (Q : Fin (m + 1) → E → Matrix n n ℂ) (θ : E) (k : ℕ) : Matrix n n ℂ :=
  Q ⟨min k m, by omega⟩ θ

theorem specQn_succ (Q : Fin (m + 1) → E → Matrix n n ℂ) (θ : E) (i : Fin m) :
    specQn Q θ (i + 1) = Q i.succ θ := by
  show Q ⟨min ((i : ℕ) + 1) m, _⟩ θ = Q i.succ θ
  congr 1; try (ext; simp; try omega)

theorem specQn_cast (Q : Fin (m + 1) → E → Matrix n n ℂ) (θ : E) (i : Fin m) :
    specQn Q θ i = Q i.castSucc θ := by
  show Q ⟨min (i : ℕ) m, _⟩ θ = Q i.castSucc θ
  congr 1; try (ext; simp; try omega)

theorem specQn_clamp (Q : Fin (m + 1) → E → Matrix n n ℂ) (θ : E) (k : ℕ) :
    specQn Q θ (min k m) = specQn Q θ k := by
  show Q ⟨min (min k m) m, _⟩ θ = Q ⟨min k m, _⟩ θ
  congr 1; try (ext; simp)

theorem specQn_cases (Q : Fin (m + 1) → E → Matrix n n ℂ) (k : ℕ) :
    (∀ θ, specQn Q θ k = Q 0 θ) ∨ ∃ j : Fin m, ∀ θ, specQn Q θ k = Q j.succ θ := by
  by_cases h : min k m = 0
  · left; intro θ
    show Q ⟨min k m, _⟩ θ = Q 0 θ
    congr 1; try (ext; simpa using h)
  · right
    refine ⟨⟨min k m - 1, by omega⟩, fun θ => ?_⟩
    show Q ⟨min k m, _⟩ θ = _
    congr 1; try (ext; simp; try omega)

namespace Thm6SpecHyp

variable (H : Thm6SpecHyp conj ω F K A Q Nd V α β I amin bm r MF δ₀)
include H

theorem β_nonneg (i : Fin m) : 0 ≤ β i := (H.α_nonneg i).trans (H.α_le_β i)

theorem dich_succ (i : Fin m) {a b : ℝ} (ha : β i < a) (hb : 0 < b)
    (hb' : ∀ i' : Fin m, i.succ = i'.castSucc → 1 < b * α i') :
    ∃ C, IsDichotomyGen (realShift H.isConj H.omega)
      (fun θ : realPts conj => specR (A θ)) (fun θ : realPts conj => specR (Q i.succ θ))
      (fun θ : realPts conj => specR (Nd i.succ θ)) C a b :=
  H.dich i.succ (fun i' h => lt_of_le_of_lt (H.β_nonneg i) (H.gap i i' h)) a b
    (lt_of_le_of_lt (H.β_nonneg i) ha) hb
    (fun j h => by obtain rfl := Fin.succ_inj.mp h; exact ha) hb'

theorem dich_castSucc (i : Fin m) (hα : 0 < α i) {a b : ℝ} (ha0 : 0 < a)
    (ha : ∀ j : Fin m, i.castSucc = j.succ → β j < a) (hb0 : 0 < b) (hb : 1 < b * α i) :
    ∃ C, IsDichotomyGen (realShift H.isConj H.omega)
      (fun θ : realPts conj => specR (A θ)) (fun θ : realPts conj => specR (Q i.castSucc θ))
      (fun θ : realPts conj => specR (Nd i.castSucc θ)) C a b :=
  H.dich i.castSucc (fun i' h => by obtain rfl := Fin.castSucc_inj.mp h; exact hα) a b ha0 hb0 ha
    (fun i' h => by obtain rfl := Fin.castSucc_inj.mp h; exact hb)

theorem exists_b (i : Fin m) :
    ∃ b : ℝ, 0 < b ∧ ∀ i' : Fin m, i.succ = i'.castSucc → 1 < b * α i' := by
  by_cases h : ∃ i' : Fin m, i.succ = i'.castSucc
  · obtain ⟨i', hi'⟩ := h
    have hα : 0 < α i' := lt_of_le_of_lt (H.β_nonneg i) (H.gap i i' hi')
    refine ⟨2 / α i', by positivity, fun i'' h'' => ?_⟩
    obtain rfl := Fin.castSucc_inj.mp (hi'.symm.trans h'')
    rw [div_mul_cancel₀ _ hα.ne']; norm_num
  · exact ⟨1, one_pos, fun i' hi' => absurd ⟨i', hi'⟩ h⟩

theorem some_dich_succ (i : Fin m) :
    ∃ C a b, IsDichotomyGen (realShift H.isConj H.omega)
      (fun θ : realPts conj => specR (A θ)) (fun θ : realPts conj => specR (Q i.succ θ))
      (fun θ : realPts conj => specR (Nd i.succ θ)) C a b := by
  obtain ⟨b, hb, hb'⟩ := H.exists_b i
  obtain ⟨C, hC⟩ := H.dich_succ i (lt_add_one (β i)) hb hb'
  exact ⟨C, _, _, hC⟩

/-- (ED-commute) for adjacent gaps. -/
theorem Q_adj (j i : Fin m) (hji : j.succ = i.castSucc) {θ : E} (hθ : conj θ = θ) :
    Q j.succ θ * Q i.succ θ = Q j.succ θ ∧ Q i.succ θ * Q j.succ θ = Q j.succ θ := by
  have hαi : β j < α i := H.gap j i hji
  have hαi0 : 0 < α i := lt_of_le_of_lt (H.β_nonneg j) hαi
  have hβi : 0 < β i := hαi0.trans_le (H.α_le_β i)
  obtain ⟨C₁, h₁⟩ := H.dich_succ j (a := (β j + α i) / 2) (b := 2 / α i) (by linarith)
    (by positivity) (fun i' h => by
      obtain rfl := Fin.castSucc_inj.mp (hji.symm.trans h)
      rw [div_mul_cancel₀ _ hαi0.ne']; norm_num)
  obtain ⟨C₂, h₂⟩ := H.dich_succ i (a := β i + 1) (b := 1 / β i) (lt_add_one _)
    (by positivity) (fun i' h => by
      rw [one_div, inv_mul_eq_div, one_lt_div hβi]; exact H.gap i i' h)
  have ha : 0 ≤ (β j + α i) / 2 := by have := H.β_nonneg j; positivity
  have hb : 0 ≤ 1 / β i := by positivity
  have hab : (β j + α i) / 2 * (1 / β i) < 1 := by
    rw [mul_one_div, div_lt_one hβi]; have := H.α_le_β i; linarith
  constructor
  · refine spec_mat_ext fun x => ?_
    have := spec_kernel_nested h₁ h₂ ha hb hab ⟨θ, hθ⟩ x
    change Q j.succ θ *ᵥ (Q i.succ θ *ᵥ x) = Q j.succ θ *ᵥ x at this
    rwa [Matrix.mulVec_mulVec] at this
  · refine spec_mat_ext fun x => ?_
    have := spec_range_nested h₁ h₂ ha hb hab ⟨θ, hθ⟩ x
    change Q i.succ θ *ᵥ (Q j.succ θ *ᵥ x) = Q j.succ θ *ᵥ x at this
    rwa [Matrix.mulVec_mulVec] at this

theorem Qn_idem {θ : E} (hθ : conj θ = θ) (k : ℕ) :
    specQn Q θ k * specQn Q θ k = specQn Q θ k := by
  rcases specQn_cases Q k with h | ⟨j, h⟩
  · rw [h, H.Q_zero θ hθ, zero_mul]
  · rw [h]
    obtain ⟨C, a, b, hD⟩ := H.some_dich_succ j
    exact spec_mat_idem H.isConj H.omega hD hθ

/-- (ED-commute): `P_g^{ED} P_h^{ED} = P_{min(g,h)}^{ED}` at the real phases. -/
theorem Qn_mul {θ : E} (hθ : conj θ = θ) (g h : ℕ) :
    specQn Q θ g * specQn Q θ h = specQn Q θ (min g h) := by
  have hl : ∀ k, k < m → specQn Q θ k * specQn Q θ (k + 1) = specQn Q θ k ∧
      specQn Q θ (k + 1) * specQn Q θ k = specQn Q θ k := by
    intro k hk
    cases k with
    | zero =>
      have : specQn Q θ 0 = 0 := by
        rw [← H.Q_zero θ hθ]; show Q ⟨min 0 m, _⟩ θ = Q 0 θ; congr 1; try (ext; simp)
      rw [this, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩
    | succ k =>
      have e1 := specQn_succ Q θ (⟨k, by omega⟩ : Fin m)
      have e2 := specQn_succ Q θ (⟨k + 1, hk⟩ : Fin m)
      simp only at e1 e2
      rw [e1, e2]
      exact H.Q_adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by ext; simp) hθ
  have key := spec_chain_mul (m := m) (Q := specQn Q θ) (fun k hk => (hl k hk).1)
    (fun k hk => (hl k hk).2) (fun k _ => H.Qn_idem hθ k) (min g m) (min h m)
    (min_le_right _ _) (min_le_right _ _)
  rw [specQn_clamp, specQn_clamp] at key
  rw [key, ← specQn_clamp Q θ (min g h)]
  congr 1; omega

theorem Qn_inv {θ : E} (hθ : conj θ = θ) (k : ℕ) :
    specQn Q (θ + ω) k * A θ = A θ * specQn Q θ k := by
  rcases specQn_cases Q k with h | ⟨j, h⟩
  · rw [h, h, H.Q_zero θ hθ, H.Q_zero _ (spec_real_add H.isConj H.omega hθ), zero_mul, mul_zero]
  · rw [h, h]
    obtain ⟨C, a, b, hD⟩ := H.some_dich_succ j
    exact spec_mat_inv H.isConj H.omega hD hθ

theorem Qn_bound (k : ℕ) : ∃ B : ℝ, ∀ θ, conj θ = θ → ‖specR (specQn Q θ k)‖ ≤ B := by
  rcases specQn_cases Q k with h | ⟨j, h⟩
  · exact ⟨0, fun θ hθ => by rw [h, H.Q_zero θ hθ, specR_zero, norm_zero]⟩
  · obtain ⟨C, a, b, hD⟩ := H.some_dich_succ j
    exact ⟨C, fun θ hθ => by rw [h]; exact spec_mat_norm H.isConj H.omega hD hθ⟩

/-- The spectral projections are mutually orthogonal idempotents. -/
theorem P_mul {θ : E} (hθ : conj θ = θ) (i k : Fin m) :
    (Q i.succ θ - Q i.castSucc θ) * (Q k.succ θ - Q k.castSucc θ)
      = if i = k then Q i.succ θ - Q i.castSucc θ else 0 := by
  have := spectral_proj_mul (Q := specQn Q θ) (H.Qn_mul hθ) i k
  simp only [specQn_succ, specQn_cast] at this
  rw [this]
  simp only [Fin.val_inj]

theorem P_sum {θ : E} (hθ : conj θ = θ) : ∑ i : Fin m, (Q i.succ θ - Q i.castSucc θ) = 1 := by
  have h0 : specQn Q θ 0 = 0 := by
    rw [← H.Q_zero θ hθ]; show Q ⟨min 0 m, _⟩ θ = Q 0 θ; congr 1; try (ext; simp)
  have hm : specQn Q θ m = 1 := by
    rw [← H.Q_last θ hθ]; show Q ⟨min m m, _⟩ θ = Q (Fin.last m) θ; congr 1; try (ext; simp)
  have := spectral_proj_sum (Q := specQn Q θ) m h0 hm
  rw [← Fin.sum_univ_eq_sum_range (fun k => specQn Q θ (k + 1) - specQn Q θ k) m] at this
  simpa only [specQn_succ, specQn_cast] using this

theorem P_inv {θ : E} (hθ : conj θ = θ) (i : Fin m) :
    (Q i.succ (θ + ω) - Q i.castSucc (θ + ω)) * A θ = A θ * (Q i.succ θ - Q i.castSucc θ) := by
  have h1 := H.Qn_inv hθ i
  have h2 := H.Qn_inv hθ (i + 1)
  simp only [specQn_succ, specQn_cast] at h1 h2
  exact invariant_sub h1 h2

theorem P_bound (i : Fin m) :
    ∃ B : ℝ, ∀ θ, conj θ = θ → ‖specR (Q i.succ θ - Q i.castSucc θ)‖ ≤ B := by
  obtain ⟨B₁, h₁⟩ := H.Qn_bound (Q := Q) (i + 1)
  obtain ⟨B₀, h₀⟩ := H.Qn_bound (Q := Q) i
  refine ⟨B₁ + B₀, fun θ hθ => ?_⟩
  have e1 := h₁ θ hθ
  have e0 := h₀ θ hθ
  rw [specQn_succ] at e1
  rw [specQn_cast] at e0
  rw [specR_sub]
  exact (norm_sub_le _ _).trans (add_le_add e1 e0)

/-- Forward growth on `rng P_i` is at most `β_i` (real phases). -/
theorem straight (i : Fin m) (β' : ℝ) (hβ' : β i < β') :
    ∃ C, ∀ θ, conj θ = θ → ∀ k a b,
      ‖(matProp ω A θ k * (Q i.succ θ - Q i.castSucc θ)) a b‖ ≤ C * β' ^ k := by
  obtain ⟨b, hb, hb'⟩ := H.exists_b i
  obtain ⟨C, hD⟩ := H.dich_succ i hβ' hb hb'
  obtain ⟨B, hB⟩ := H.P_bound i
  refine ⟨C * B, fun θ hθ k a' b' => ?_⟩
  have hβ0 : 0 ≤ β' := (H.β_nonneg i).trans hβ'.le
  have hC : 0 ≤ C := (norm_nonneg _).trans (spec_mat_norm H.isConj H.omega hD hθ)
  have hmul : Q i.succ θ * (Q i.succ θ - Q i.castSucc θ) = Q i.succ θ - Q i.castSucc θ := by
    have h1 := H.Qn_mul hθ (i + 1) (i + 1)
    have h2 := H.Qn_mul hθ (i + 1) i
    rw [min_self] at h1
    rw [min_eq_right (Nat.le_succ _)] at h2
    simp only [specQn_succ, specQn_cast] at h1 h2
    rw [mul_sub, h1, h2]
  have e : specR (matProp ω A θ k * (Q i.succ θ - Q i.castSucc θ))
      = ((propagator (realShift H.isConj H.omega) (fun θ : realPts conj => specR (A θ))
          ⟨θ, hθ⟩ k).comp (specR (Q i.succ θ))).comp (specR (Q i.succ θ - Q i.castSucc θ)) := by
    rw [← spec_matProp H.isConj H.omega A ⟨θ, hθ⟩ k, ← specR_mul, ← specR_mul, mul_assoc, hmul]
  calc ‖(matProp ω A θ k * (Q i.succ θ - Q i.castSucc θ)) a' b'‖
      ≤ ‖specR (matProp ω A θ k * (Q i.succ θ - Q i.castSucc θ))‖ := spec_entry_le _ _ _
    _ ≤ (C * β' ^ k) * B := by
        rw [e]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hD.stable ⟨θ, hθ⟩ k) (hB θ hθ) (norm_nonneg _)
            (mul_nonneg hC (pow_nonneg hβ0 _)))
    _ = C * B * β' ^ k := by ring

/-- If `α_i > 0`, `A` is invertible along `rng P_i` and backward growth is at most `α_i⁻¹`.
The inverse is `Nd i.castSucc`, the pseudo-inverse of the dichotomy in the gap below. -/
theorem inverse (i : Fin m) (hα : 0 < α i) :
      (∀ θ, conj θ = θ →
        Nd i.castSucc θ * A θ * (Q i.succ θ - Q i.castSucc θ) = Q i.succ θ - Q i.castSucc θ ∧
        A θ * Nd i.castSucc θ * (Q i.succ (θ + ω) - Q i.castSucc (θ + ω))
          = Q i.succ (θ + ω) - Q i.castSucc (θ + ω) ∧
        (Q i.succ θ - Q i.castSucc θ) * Nd i.castSucc θ *
            (Q i.succ (θ + ω) - Q i.castSucc (θ + ω))
          = Nd i.castSucc θ * (Q i.succ (θ + ω) - Q i.castSucc (θ + ω))) ∧
      ∀ α', 0 < α' → α' < α i → ∃ C, ∀ θ, conj θ = θ → ∀ k a b,
        ‖(matBack ω (Nd i.castSucc) θ k * (Q i.succ θ - Q i.castSucc θ)) a b‖
          ≤ C * (α' ^ k)⁻¹ := by
  have hbm : ∀ j : Fin m, i.castSucc = j.succ → β j < bm + 1 := fun j _ =>
    lt_of_le_of_lt (H.β_le j) (lt_add_one _)
  have hbm0 : 0 < bm + 1 := lt_of_le_of_lt ((H.β_nonneg i).trans (H.β_le i)) (lt_add_one _)
  refine ⟨fun θ hθ => ?_, fun α' hα'0 hα' => ?_⟩
  · obtain ⟨C, hD⟩ := H.dich_castSucc i hα (a := bm + 1) (b := 2 / α i) hbm0 hbm (by positivity)
      (by rw [div_mul_cancel₀ _ hα.ne']; norm_num)
    have hθ' := spec_real_add H.isConj H.omega hθ
    have q1 := H.Qn_mul hθ i i
    have q2 := H.Qn_mul hθ i (i + 1)
    have q3 := H.Qn_mul hθ' i i
    have q4 := H.Qn_mul hθ' i (i + 1)
    have q5 := H.Qn_mul hθ' (i + 1) i
    have q6 := H.Qn_mul hθ' (i + 1) (i + 1)
    rw [min_self] at q1 q3 q6
    rw [min_eq_left (Nat.le_succ _)] at q2 q4
    rw [min_eq_right (Nat.le_succ _)] at q5
    simp only [specQn_succ, specQn_cast] at q1 q2 q3 q4 q5 q6
    have hRA := H.Qn_inv hθ (i + 1)
    simp only [specQn_succ] at hRA
    exact spec_inverse_alg (spec_mat_NA H.isConj H.omega hD hθ)
      (spec_mat_AN H.isConj H.omega hD hθ) (spec_mat_QN H.isConj H.omega hD hθ) hRA
      q1 q2 q3 q4 q5 q6
  · obtain ⟨C, hD⟩ := H.dich_castSucc i hα (a := bm + 1) (b := 1 / α') hbm0 hbm (by positivity)
      (by rw [one_div, inv_mul_eq_div, one_lt_div hα'0]; exact hα')
    obtain ⟨B, hB⟩ := H.P_bound i
    refine ⟨C * B, fun θ hθ k a' b' => ?_⟩
    have hθ₀ : conj (θ - (k : ℂ) • ω) = θ - (k : ℂ) • ω := by
      rw [H.isConj.map_sub, H.isConj.map_smul, hθ, H.omega]; simp
    have hC : 0 ≤ C := (norm_nonneg _).trans (spec_mat_norm H.isConj H.omega hD hθ)
    have hmul : (1 - Q i.castSucc θ) * (Q i.succ θ - Q i.castSucc θ)
        = Q i.succ θ - Q i.castSucc θ := by
      have h1 := H.Qn_mul hθ i i
      have h2 := H.Qn_mul hθ i (i + 1)
      rw [min_self] at h1
      rw [min_eq_left (Nat.le_succ _)] at h2
      simp only [specQn_succ, specQn_cast] at h1 h2
      rw [sub_mul, one_mul, mul_sub, h1, h2, sub_self, sub_zero]
    have eit : (((realShift H.isConj H.omega)^[k] ⟨θ - (k : ℂ) • ω, hθ₀⟩ : realPts conj) : E)
        = θ := by
      rw [spec_shift_iter]; simp
    have hun := hD.unstable ⟨θ - (k : ℂ) • ω, hθ₀⟩ k
    simp only [eit] at hun
    have e : specR (matBack ω (Nd i.castSucc) θ k * (Q i.succ θ - Q i.castSucc θ))
        = ((cocycle (realShift H.isConj H.omega) (fun θ : realPts conj => specR (Nd i.castSucc θ))
            ⟨θ - (k : ℂ) • ω, hθ₀⟩ k).comp (1 - specR (Q i.castSucc θ))).comp
            (specR (Q i.succ θ - Q i.castSucc θ)) := by
      rw [← spec_matBack H.isConj H.omega (Nd i.castSucc) θ k ⟨θ - (k : ℂ) • ω, hθ₀⟩ rfl,
        ← specR_one_sub, ← specR_mul, ← specR_mul, mul_assoc, hmul]
    calc ‖(matBack ω (Nd i.castSucc) θ k * (Q i.succ θ - Q i.castSucc θ)) a' b'‖
        ≤ ‖specR (matBack ω (Nd i.castSucc) θ k * (Q i.succ θ - Q i.castSucc θ))‖ :=
          spec_entry_le _ _ _
      _ ≤ (C * (1 / α') ^ k) * B := by
          rw [e]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hun (hB θ hθ) (norm_nonneg _)
              (mul_nonneg hC (pow_nonneg (by positivity) _)))
      _ = C * B * (α' ^ k)⁻¹ := by rw [one_div, inv_pow]; ring

end Thm6SpecHyp

end Hyp

end QPFoliation
