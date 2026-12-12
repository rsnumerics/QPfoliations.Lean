import QPFoliation.Lemma3

/-!
# Uniqueness of dichotomy projections and rate-independence on resolvent intervals

Definition 1 of the paper defines an exponential dichotomy *at a rate* `α`: a projection `P`, a
constant `C` and rates `0 ≤ α₋ < α < α₊` with the stable bound `C α₋ᵏ` and the unstable bound
`C α₊⁻ᵏ`. The resolvent set is the set of such `α`; the paper then cites that within a resolvent
interval the projection does not depend on `α`. This file proves that statement.

* `IsDichotomyGen.proj_unique` (6a): two dichotomies of the same cocycle with overlapping rate
  intervals (`a₁ b₂ < 1`, `a₂ b₁ < 1`) have the same projection.
* `IsDichotomyGen.N_unique`: given the projection, the inverse `N` on the unstable bundle is unique.
  (The normalisation `P θ (N θ y) = 0`, i.e. `N` maps into `rng (I - P)`, is automatic for
  `IsDichotomyGen`, see `IsDichotomyGen.P_N`; no extra predicate is needed.)
* `DichAt τ A α P N`: the paper-literal "exponential dichotomy at rate `α`" with data `P`, `N`.
* `exists_dich_of_isPreconnected` (6b): if every rate in a preconnected set `S` has a dichotomy,
  there is one `P`, `N` that works for every forward rate `a ≥ α` and backward factor
  `b ≥ α⁻¹` with `α ∈ S`. Specialisations: `exists_dich_Ioo`, `exists_dich_Ioi`.
* `exists_dich_of_resolvent` (6c): the interface with exactly the shape of the field `dich` of
  `Thm6SpecHyp`, for gaps `g : Fin (m+1)` between spectral intervals `[α i, β i]`.
-/

namespace QPFoliation

open Filter Topology Set

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `‖v‖ ≤ K qᵏ` for all `k` with `0 ≤ q < 1`, then `v = 0`. -/
theorem eq_zero_of_le_geom {v : X} {K q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hv : ∀ k : ℕ, ‖v‖ ≤ K * q ^ k) : v = 0 := by
  have ht : Tendsto (fun k : ℕ => K * q ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul K
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hv)

namespace IsDichotomyGen

variable {τ : Θ ≃ Θ} {A : Θ → X →L[ℝ] X} {P N : Θ → X →L[ℝ] X} {C a b : ℝ}

/-- Invariance of `P` along the propagator: `P(θ+kω) Φ(θ,k) = Φ(θ,k) P(θ)`. -/
theorem P_propagator (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) (x : X) :
    P (τ^[k] θ) (propagator τ A θ k x) = propagator τ A θ k (P θ x) := by
  induction k generalizing θ x with
  | zero => rfl
  | succ k ih =>
    change P (τ^[k] (τ θ)) (propagator τ A (τ θ) k (A θ x))
      = propagator τ A (τ θ) k (A θ (P θ x))
    rw [ih, h.inv]

/-- The `N`-cocycle undoes the propagator on the unstable part:
`A⁻¹ ⋯ A⁻¹ (I - P(θ+kω)) Φ(θ,k) = I - P(θ)`. -/
theorem cocycle_propagator (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) (x : X) :
    cocycle τ N θ k ((1 - P (τ^[k] θ)) (propagator τ A θ k x)) = x - P θ x := by
  induction k generalizing θ x with
  | zero => simp [cocycle, propagator]
  | succ k ih =>
    rw [cocycle_succ']
    change N θ (cocycle τ N (τ θ) k ((1 - P (τ^[k] (τ θ))) (propagator τ A (τ θ) k (A θ x))))
      = _
    rw [ih, map_sub, h.left_inv, h.N_P, sub_zero]

/-- The `N`-cocycle maps into `ker P`. -/
theorem P_cocycle (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) (z : X) :
    P θ (cocycle τ N θ k ((1 - P (τ^[k] θ)) z)) = 0 := by
  cases k with
  | zero => simp [cocycle, h.idem]
  | succ k =>
    rw [cocycle_succ']
    exact h.P_N θ _

/-- The propagator undoes the `N`-cocycle: `Φ(θ,k) A⁻¹ ⋯ A⁻¹ (I - P(θ+kω)) = I - P(θ+kω)`. -/
theorem propagator_cocycle (h : IsDichotomyGen τ A P N C a b) (θ : Θ) (k : ℕ) (z : X) :
    propagator τ A θ k (cocycle τ N θ k ((1 - P (τ^[k] θ)) z)) = (1 - P (τ^[k] θ)) z := by
  induction k generalizing θ with
  | zero => rfl
  | succ k ih =>
    rw [cocycle_succ']
    change propagator τ A (τ θ) k (A θ (N θ (cocycle τ N (τ θ) k ((1 - P (τ^[k] (τ θ))) z))))
      = (1 - P (τ^[k] (τ θ))) z
    rw [h.right_inv, h.P_cocycle, sub_zero, ih]

variable {P₁ P₂ N₁ N₂ : Θ → X →L[ℝ] X} {C₁ C₂ a₁ a₂ b₁ b₂ : ℝ}

/-- **Uniqueness of the dichotomy projection (6a).** Two dichotomies of the same cocycle whose
rate intervals overlap (`a₁ b₂ < 1` and `a₂ b₁ < 1`, i.e. `α₋⁽¹⁾ < α₊⁽²⁾` and
`α₋⁽²⁾ < α₊⁽¹⁾`) have the same projection. -/
theorem proj_unique (h₁ : IsDichotomyGen τ A P₁ N₁ C₁ a₁ b₁)
    (h₂ : IsDichotomyGen τ A P₂ N₂ C₂ a₂ b₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (h12 : a₁ * b₂ < 1) (h21 : a₂ * b₁ < 1) : P₁ = P₂ := by
  -- `rng P₁ ⊆ rng P₂`
  have hrng : ∀ θ x, P₂ θ (P₁ θ x) = P₁ θ x := by
    intro θ x
    have hv : ∀ k : ℕ, ‖P₁ θ x - P₂ θ (P₁ θ x)‖ ≤ (C₂ * C₁ * ‖x‖) * (a₁ * b₂) ^ k := by
      intro k
      rw [← h₂.cocycle_propagator θ k (P₁ θ x)]
      calc ‖cocycle τ N₂ θ k ((1 - P₂ (τ^[k] θ)) (propagator τ A θ k (P₁ θ x)))‖
          = ‖((cocycle τ N₂ θ k).comp (1 - P₂ (τ^[k] θ)))
              (((propagator τ A θ k).comp (P₁ θ)) x)‖ := rfl
        _ ≤ ‖(cocycle τ N₂ θ k).comp (1 - P₂ (τ^[k] θ))‖
              * (‖(propagator τ A θ k).comp (P₁ θ)‖ * ‖x‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (C₂ * b₂ ^ k) * ((C₁ * a₁ ^ k) * ‖x‖) :=
            mul_le_mul (h₂.unstable θ k) (mul_le_mul_of_nonneg_right (h₁.stable θ k)
              (norm_nonneg _)) (by positivity) ((norm_nonneg _).trans (h₂.unstable θ k))
        _ = (C₂ * C₁ * ‖x‖) * (a₁ * b₂) ^ k := by rw [mul_pow]; ring
    exact (sub_eq_zero.mp (eq_zero_of_le_geom (mul_nonneg ha₁ hb₂) h12 hv)).symm
  -- `ker P₁ ⊆ ker P₂`
  have hker : ∀ θ x, P₁ θ x = 0 → P₂ θ x = 0 := by
    intro θ x hx
    have hv : ∀ k : ℕ, ‖P₂ θ x‖ ≤ (C₂ * C₁ * ‖x‖) * (a₂ * b₁) ^ k := by
      intro k
      obtain ⟨θ', rfl⟩ := (τ.surjective.iterate k) θ
      set y := cocycle τ N₁ θ' k ((1 - P₁ (τ^[k] θ')) x) with hy_def
      have hxe : propagator τ A θ' k y = x := by
        rw [hy_def, h₁.propagator_cocycle]; simp [hx]
      have hy : ‖y‖ ≤ C₁ * b₁ ^ k * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm ((cocycle τ N₁ θ' k).comp (1 - P₁ (τ^[k] θ'))) x).trans
          (mul_le_mul_of_nonneg_right (h₁.unstable θ' k) (norm_nonneg _))
      calc ‖P₂ (τ^[k] θ') x‖ = ‖((propagator τ A θ' k).comp (P₂ θ')) y‖ := by
            rw [ContinuousLinearMap.comp_apply, ← h₂.P_propagator, hxe]
        _ ≤ ‖(propagator τ A θ' k).comp (P₂ θ')‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C₂ * a₂ ^ k) * (C₁ * b₁ ^ k * ‖x‖) :=
            mul_le_mul (h₂.stable θ' k) hy (norm_nonneg _) ((norm_nonneg _).trans (h₂.stable θ' k))
        _ = (C₂ * C₁ * ‖x‖) * (a₂ * b₁) ^ k := by rw [mul_pow]; ring
    exact norm_le_zero_iff.mp (by
      rw [eq_zero_of_le_geom (mul_nonneg ha₂ hb₁) h21 hv, norm_zero])
  funext θ
  ext x
  have := hker θ (x - P₁ θ x) (by rw [map_sub, h₁.idem, sub_self])
  rw [map_sub, hrng] at this
  exact (sub_eq_zero.mp this).symm

/-- **Uniqueness of `N` given `P`.** `N θ` is the inverse of
`A(θ) : rng(I - P(θ)) → rng(I - P(θ+ω))` extended by zero on `rng P(θ+ω)`;
it is determined by `A` and `P`. (The paper's normalisation `P θ (N θ y) = 0` holds automatically,
`IsDichotomyGen.P_N`.) -/
theorem N_unique (h₁ : IsDichotomyGen τ A P N₁ C₁ a₁ b₁) (h₂ : IsDichotomyGen τ A P N₂ C₂ a₂ b₂) :
    N₁ = N₂ := by
  funext θ
  ext y
  have e : N₁ θ y = N₁ θ (A θ (N₂ θ y)) := by rw [h₂.right_inv, h₁.N_compl]
  rw [e, h₁.left_inv, h₂.P_N, sub_zero]

/-- Projection and inverse together: overlapping dichotomies have the same `P` and `N`. -/
theorem unique (h₁ : IsDichotomyGen τ A P₁ N₁ C₁ a₁ b₁)
    (h₂ : IsDichotomyGen τ A P₂ N₂ C₂ a₂ b₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (h12 : a₁ * b₂ < 1) (h21 : a₂ * b₁ < 1) : P₁ = P₂ ∧ N₁ = N₂ := by
  obtain rfl := h₁.proj_unique h₂ ha₁ ha₂ hb₁ hb₂ h12 h21
  exact ⟨rfl, h₁.N_unique h₂⟩

/-- Version of `unique` in terms of the paper's rates `α₋ = am`, `α₊ = ap` (so `b = ap⁻¹`). -/
theorem unique_of_rates {P' N' : Θ → X →L[ℝ] X} {C' am ap am' ap' : ℝ}
    (h : IsDichotomyGen τ A P N C am ap⁻¹) (h' : IsDichotomyGen τ A P' N' C' am' ap'⁻¹)
    (ham : 0 ≤ am) (ham' : 0 ≤ am') (hap : 0 < ap) (hap' : 0 < ap') (h1 : am < ap')
    (h2 : am' < ap) : P = P' ∧ N = N' :=
  h.unique h' ham ham' (inv_nonneg.mpr hap.le) (inv_nonneg.mpr hap'.le)
    (by rw [← div_eq_mul_inv, div_lt_one hap']; exact h1)
    (by rw [← div_eq_mul_inv, div_lt_one hap]; exact h2)

end IsDichotomyGen

/-! ### Dichotomy at a rate (paper's Definition 1) -/

/-- Paper-literal Definition 1: an exponential dichotomy *at rate `α`* with projection `P` and
inverse `N` (`N θ = A(θ)⁻¹ (I - P(θ+ω))`): there are `C` and `0 ≤ α₋ < α < α₊` with stable bound
`C α₋ᵏ` and unstable bound `C α₊⁻ᵏ`. -/
def DichAt (τ : Θ ≃ Θ) (A : Θ → X →L[ℝ] X) (α : ℝ) (P N : Θ → X →L[ℝ] X) : Prop :=
  ∃ C am ap : ℝ, 0 ≤ am ∧ am < α ∧ α < ap ∧ IsDichotomyGen τ A P N C am ap⁻¹

section Interval

variable {τ : Θ ≃ Θ} {A : Θ → X →L[ℝ] X}

/-- Two dichotomies at the same rate have the same data. -/
theorem DichAt.eq {α : ℝ} {P N P' N' : Θ → X →L[ℝ] X} (h : DichAt τ A α P N)
    (h' : DichAt τ A α P' N') : P = P' ∧ N = N' := by
  obtain ⟨C, am, ap, ham, h1, h2, hd⟩ := h
  obtain ⟨C', am', ap', ham', h1', h2', hd'⟩ := h'
  exact hd.unique_of_rates hd' ham ham' (by linarith) (by linarith) (by linarith) (by linarith)

/-- **The dichotomy data are constant on a preconnected set of rates.** -/
theorem DichAt.eq_of_isPreconnected {S : Set ℝ} (hS : IsPreconnected S)
    (H : ∀ α ∈ S, ∃ P N, DichAt τ A α P N) {α α' : ℝ} (hα : α ∈ S) (hα' : α' ∈ S)
    {P N P' N' : Θ → X →L[ℝ] X} (h : DichAt τ A α P N) (h' : DichAt τ A α' P' N') :
    P = P' ∧ N = N' := by
  let R : ℝ → ℝ → Prop := fun x y => ∀ P N P' N' : Θ → X →L[ℝ] X,
    DichAt τ A x P N → DichAt τ A y P' N' → P = P' ∧ N = N'
  refine hS.induction₂ R ?_ ?_ ?_ hα hα' P N P' N' h h'
  · intro x hx
    obtain ⟨P₀, N₀, h₀⟩ := H x hx
    obtain ⟨C₀, am, ap, ham, h1, h2, hd₀⟩ := id h₀
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h1 h2)] with y hy
    intro P N P' N' hP hP'
    obtain ⟨rfl, rfl⟩ := hP.eq h₀
    obtain ⟨C', am', ap', ham', h1', h2', hd'⟩ := hP'
    exact hd₀.unique_of_rates hd' ham ham' (by linarith) (by linarith [hy.1, hy.2])
      (by linarith [hy.1, hy.2]) (by linarith [hy.1, hy.2])
  · intro x y z _ hy _ hxy hyz P N P' N' hP hP'
    obtain ⟨P₁, N₁, h₁⟩ := H y hy
    obtain ⟨e1, e2⟩ := hxy _ _ _ _ hP h₁
    obtain ⟨e3, e4⟩ := hyz _ _ _ _ h₁ hP'
    exact ⟨e1.trans e3, e2.trans e4⟩
  · intro x y _ _ hxy P N P' N' hP hP'
    obtain ⟨e1, e2⟩ := hxy _ _ _ _ hP' hP
    exact ⟨e1.symm, e2.symm⟩

/-- **Rate-independence on a preconnected set of rates (6b, general form).** If every rate `α` in a
preconnected set `S` admits a dichotomy (paper's Definition 1), then there are a single `P` and `N`
such that every dichotomy at a rate in `S` has these data, and
`IsDichotomyGen τ A P N C a b` holds (for some `C`) whenever `a ≥ α` for some `α ∈ S` and
`b α' ≥ 1` for some `α' ∈ S`. -/
theorem exists_dich_of_isPreconnected {S : Set ℝ} (hS : IsPreconnected S)
    (H : ∀ α ∈ S, ∃ P N, DichAt τ A α P N) :
    ∃ P N : Θ → X →L[ℝ] X, (∀ α ∈ S, ∀ P' N', DichAt τ A α P' N' → P' = P ∧ N' = N) ∧
      ∀ a b : ℝ, (∃ α ∈ S, α ≤ a) → (∃ α ∈ S, 1 ≤ b * α) →
        ∃ C, IsDichotomyGen τ A P N C a b := by
  by_cases hne : S.Nonempty
  · obtain ⟨α₀, h₀⟩ := hne
    obtain ⟨P, N, hPN⟩ := H α₀ h₀
    refine ⟨P, N, fun α hα P' N' h' => DichAt.eq_of_isPreconnected hS H hα h₀ h' hPN, ?_⟩
    rintro a b ⟨α₁, h₁, ha⟩ ⟨α₂, h₂, hb⟩
    obtain ⟨P₁, N₁, hd₁⟩ := H α₁ h₁
    obtain ⟨P₂, N₂, hd₂⟩ := H α₂ h₂
    obtain ⟨rfl, rfl⟩ := DichAt.eq_of_isPreconnected hS H h₁ h₀ hd₁ hPN
    obtain ⟨rfl, rfl⟩ := DichAt.eq_of_isPreconnected hS H h₂ h₀ hd₂ hPN
    obtain ⟨C₁, am₁, ap₁, ham₁, hlt₁, hgt₁, hd₁⟩ := hd₁
    obtain ⟨C₂, am₂, ap₂, ham₂, hlt₂, hgt₂, hd₂⟩ := hd₂
    have hα₂ : 0 < α₂ := ham₂.trans_lt hlt₂
    have hap₂ : 0 < ap₂ := hα₂.trans hgt₂
    have hbpos : 0 < b := by
      by_contra hb0
      replace hb0 := not_lt.mp hb0
      have : b * α₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 hα₂.le
      linarith
    have hinv : ap₂⁻¹ ≤ b := by
      rw [inv_le_iff_one_le_mul₀ hap₂]
      calc (1 : ℝ) ≤ b * α₂ := hb
        _ ≤ b * ap₂ := mul_le_mul_of_nonneg_left hgt₂.le hbpos.le
    refine ⟨max (max C₁ C₂) 0, ⟨hd₁.idem, hd₁.inv, hd₁.right_inv, hd₁.left_inv, hd₁.N_P, ?_, ?_⟩⟩
    · intro θ k
      refine (hd₁.stable θ k).trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
        (pow_le_pow_left₀ ham₁ (hlt₁.le.trans ha) k) (pow_nonneg ham₁ k) (le_max_right _ _))
    · intro θ k
      refine (hd₂.unstable θ k).trans (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
        (pow_le_pow_left₀ (inv_nonneg.mpr hap₂.le) hinv k)
        (pow_nonneg (inv_nonneg.mpr hap₂.le) k) (le_max_right _ _))
  · refine ⟨0, 0, fun α hα => absurd ⟨α, hα⟩ hne, ?_⟩
    rintro a b ⟨α, hα, -⟩
    exact absurd ⟨α, hα⟩ hne

/-- **6b for a bounded resolvent interval `(lo, hi)`.** One `P`, `N` for all `a > lo` and all
`b > 0` with `b · hi > 1` (i.e. `1/b < hi`). -/
theorem exists_dich_Ioo {lo hi : ℝ} (hlohi : lo < hi)
    (H : ∀ α ∈ Ioo lo hi, ∃ P N, DichAt τ A α P N) :
    ∃ P N : Θ → X →L[ℝ] X, (∀ α ∈ Ioo lo hi, ∀ P' N', DichAt τ A α P' N' → P' = P ∧ N' = N) ∧
      ∀ a b : ℝ, lo < a → 0 < b → 1 < b * hi → ∃ C, IsDichotomyGen τ A P N C a b := by
  obtain ⟨P, N, hu, hd⟩ := exists_dich_of_isPreconnected isPreconnected_Ioo H
  refine ⟨P, N, hu, fun a b ha hb hbhi => hd a b ?_ ?_⟩
  · refine ⟨(lo + min a hi) / 2, ⟨?_, ?_⟩, ?_⟩
    · have := lt_min ha hlohi; linarith
    · have := min_le_right a hi; have := lt_min ha hlohi; linarith
    · have := min_le_left a hi; have := lt_min ha hlohi; linarith
  · have hbinv : b⁻¹ < hi := by
      rw [inv_lt_iff_one_lt_mul₀ hb]; linarith [mul_comm b hi]
    have hm : max lo b⁻¹ < hi := max_lt hlohi hbinv
    refine ⟨(max lo b⁻¹ + hi) / 2, ⟨?_, ?_⟩, ?_⟩
    · have := le_max_left lo b⁻¹; linarith
    · linarith
    · have h1 : b⁻¹ ≤ (max lo b⁻¹ + hi) / 2 := by have := le_max_right lo b⁻¹; linarith
      calc (1 : ℝ) = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
        _ ≤ b * ((max lo b⁻¹ + hi) / 2) := mul_le_mul_of_nonneg_left h1 hb.le

/-- **6b for the unbounded top resolvent interval `(lo, ∞)`.** One `P`, `N` for all `a > lo` and
all `b > 0`. -/
theorem exists_dich_Ioi {lo : ℝ} (H : ∀ α ∈ Ioi lo, ∃ P N, DichAt τ A α P N) :
    ∃ P N : Θ → X →L[ℝ] X, (∀ α ∈ Ioi lo, ∀ P' N', DichAt τ A α P' N' → P' = P ∧ N' = N) ∧
      ∀ a b : ℝ, lo < a → 0 < b → ∃ C, IsDichotomyGen τ A P N C a b := by
  obtain ⟨P, N, hu, hd⟩ := exists_dich_of_isPreconnected isPreconnected_Ioi H
  refine ⟨P, N, hu, fun a b ha hb => hd a b ⟨a, ha, le_rfl⟩ ⟨max a b⁻¹, ?_, ?_⟩⟩
  · exact lt_of_lt_of_le ha (le_max_left _ _)
  · calc (1 : ℝ) = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
      _ ≤ b * max a b⁻¹ := mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le

end Interval

/-! ### Interface for Theorem 7 -/

/-- The `g`-th resolvent interval (gap) for spectral intervals `[α i, β i]`, `i : Fin m`:
`(β (g-1), α g)`, with lower end `0` if `g = 0` and no upper end if `g = last`. -/
def gapSet {m : ℕ} (α β : Fin m → ℝ) (g : Fin (m + 1)) : Set ℝ :=
  {r | 0 < r ∧ (∀ i : Fin m, g = i.succ → β i < r) ∧ (∀ i : Fin m, g = i.castSucc → r < α i)}

theorem gapSet_ordConnected {m : ℕ} (α β : Fin m → ℝ) (g : Fin (m + 1)) :
    (gapSet α β g).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans_le hz.1, fun i hi => (hx.2.1 i hi).trans_le hz.1,
    fun i hi => hz.2.trans_lt (hy.2.2 i hi)⟩⟩

/-- The lower end of a gap. -/
theorem gap_lower {m : ℕ} (β : Fin m → ℝ) (g : Fin (m + 1)) :
    ∃ lo : ℝ, ∀ r, (0 < r ∧ ∀ i : Fin m, g = i.succ → β i < r) ↔ lo < r := by
  rcases Fin.eq_zero_or_eq_succ g with rfl | ⟨j, rfl⟩
  · exact ⟨0, fun r => ⟨fun h => h.1,
      fun h => ⟨h, fun i hi => absurd hi.symm (Fin.succ_ne_zero i)⟩⟩⟩
  · refine ⟨max 0 (β j), fun r => ?_⟩
    rw [max_lt_iff]
    refine ⟨fun h => ⟨h.1, h.2 j rfl⟩, fun h => ⟨h.1, fun i hi => ?_⟩⟩
    rw [Fin.succ_inj.mp hi] at h
    exact h.2

/-- The upper end of a gap: `α j` if `g = j.castSucc`, none if `g = last`. -/
theorem gap_upper {m : ℕ} (α : Fin m → ℝ) (g : Fin (m + 1)) :
    (∃ j : Fin m, g = j.castSucc ∧ ∀ r, (∀ i : Fin m, g = i.castSucc → r < α i) ↔ r < α j) ∨
      ∀ r, ∀ i : Fin m, g = i.castSucc → r < α i := by
  rcases Fin.eq_castSucc_or_eq_last g with ⟨j, rfl⟩ | rfl
  · refine Or.inl ⟨j, rfl, fun r => ⟨fun h => h j rfl, fun h i hi => ?_⟩⟩
    rw [Fin.castSucc_inj.mp hi] at h
    exact h
  · exact Or.inr fun r i hi => absurd hi.symm (Fin.castSucc_lt_last i).ne

/-- **Interface for Theorem 7 (6c).** Spectral intervals `[α i, β i]` (`i : Fin m`) ordered by
`β i < α (i+1)`; gaps `g : Fin (m+1)` as in `gapSet`. Paper-literal hypothesis: every rate in every
gap admits an exponential dichotomy (Definition 1). Conclusion: projections `Q g` and inverses
`Nd g`, the data of every dichotomy at a rate in gap `g` (uniqueness clause), satisfying exactly
the statement of the field `dich` of `Thm6SpecHyp`. -/
theorem exists_dich_of_resolvent {m : ℕ} (τ : Θ ≃ Θ) (A : Θ → X →L[ℝ] X) (α β : Fin m → ℝ)
    (hgap : ∀ i j : Fin m, i.succ = j.castSucc → β i < α j)
    (H : ∀ g : Fin (m + 1), ∀ r ∈ gapSet α β g, ∃ P N, DichAt τ A r P N) :
    ∃ Q Nd : Fin (m + 1) → Θ → X →L[ℝ] X,
      (∀ g : Fin (m + 1), ∀ r ∈ gapSet α β g, ∀ P N, DichAt τ A r P N → P = Q g ∧ N = Nd g) ∧
      ∀ g : Fin (m + 1), (∀ i : Fin m, g = i.castSucc → 0 < α i) →
        ∀ a b : ℝ, 0 < a → 0 < b → (∀ i : Fin m, g = i.succ → β i < a) →
          (∀ i : Fin m, g = i.castSucc → 1 < b * α i) →
          ∃ C, IsDichotomyGen τ A (Q g) (Nd g) C a b := by
  have key : ∀ g : Fin (m + 1), ∃ P N : Θ → X →L[ℝ] X,
      (∀ r ∈ gapSet α β g, ∀ P' N', DichAt τ A r P' N' → P' = P ∧ N' = N) ∧
      ((∀ i : Fin m, g = i.castSucc → 0 < α i) →
        ∀ a b : ℝ, 0 < a → 0 < b → (∀ i : Fin m, g = i.succ → β i < a) →
          (∀ i : Fin m, g = i.castSucc → 1 < b * α i) →
          ∃ C, IsDichotomyGen τ A P N C a b) := by
    intro g
    obtain ⟨P, N, hu, hd⟩ :=
      exists_dich_of_isPreconnected (gapSet_ordConnected α β g).isPreconnected (H g)
    refine ⟨P, N, hu, fun hpos a b ha hb hβa hαb => hd a b ?_ ?_⟩ <;>
    obtain ⟨lo, hlo⟩ := gap_lower β g
    · have hla : lo < a := (hlo a).mp ⟨ha, hβa⟩
      rcases gap_upper α g with ⟨j, hj, hup⟩ | hnone
      · have hlj : lo < α j := (hlo _).mp ⟨hpos j hj, fun i hi => hgap i j (hi.symm.trans hj)⟩
        refine ⟨(lo + min a (α j)) / 2, ?_, ?_⟩
        · have h1 := lt_min hla hlj
          have h2 := min_le_right a (α j)
          have hr : lo < (lo + min a (α j)) / 2 := by linarith
          obtain ⟨hr0, hr1⟩ := (hlo _).mpr hr
          exact ⟨hr0, hr1, (hup _).mpr (by linarith)⟩
        · have := min_le_left a (α j); have := lt_min hla hlj; linarith
      · refine ⟨a, ⟨ha, hβa, hnone a⟩, le_rfl⟩
    · rcases gap_upper α g with ⟨j, hj, hup⟩ | hnone
      · have hlj : lo < α j := (hlo _).mp ⟨hpos j hj, fun i hi => hgap i j (hi.symm.trans hj)⟩
        have hbinv : b⁻¹ < α j := by
          rw [inv_lt_iff_one_lt_mul₀ hb]; linarith [mul_comm b (α j), hαb j hj]
        have hm : max lo b⁻¹ < α j := max_lt hlj hbinv
        set r := (max lo b⁻¹ + α j) / 2
        have hr : lo < r := by have := le_max_left lo b⁻¹; simp only [r]; linarith
        obtain ⟨hr0, hr1⟩ := (hlo _).mpr hr
        refine ⟨r, ⟨hr0, hr1, (hup _).mpr (by simp only [r]; linarith)⟩, ?_⟩
        have h1 : b⁻¹ ≤ r := by have := le_max_right lo b⁻¹; simp only [r]; linarith
        calc (1 : ℝ) = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
          _ ≤ b * r := mul_le_mul_of_nonneg_left h1 hb.le
      · have hr : lo < max (lo + 1) b⁻¹ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        obtain ⟨hr0, hr1⟩ := (hlo _).mpr hr
        refine ⟨max (lo + 1) b⁻¹, ⟨hr0, hr1, hnone _⟩, ?_⟩
        calc (1 : ℝ) = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
          _ ≤ b * max (lo + 1) b⁻¹ := mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le
  choose Q Nd hQ using key
  exact ⟨Q, Nd, fun g => (hQ g).1, fun g => (hQ g).2⟩

end QPFoliation
