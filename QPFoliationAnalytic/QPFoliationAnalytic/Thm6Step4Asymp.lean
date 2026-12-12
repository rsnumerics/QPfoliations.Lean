import Mathlib
import QPFoliationAnalytic.Thm6InfraTaylor

/-!
# Theorem 7, Step 4: asymptotic bookkeeping

Generic lemmas used in the order-by-order induction of Step 4 (`Thm6Step4Induct.lean`):
little-o versions of the homogeneity and Taylor lemmas, perturbation of homogeneous terms,
expansion of a strictly differentiable map, and elementary facts on the polynomials `polyR`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace QPFoliation

open Filter Topology Set Metric Asymptotics

section Asymp

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- `‖x‖^{k+1} = o(‖x‖^k)` at `0`. -/
theorem isLittleO_norm_pow_succ (k : ℕ) :
    (fun x : X => ‖x‖ ^ (k + 1)) =o[𝓝 0] fun x : X => ‖x‖ ^ k := by
  rw [isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ x : X in 𝓝 0, ‖x‖ < ε := by
    have : Tendsto (fun x : X => ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : X))
    exact this.eventually (gt_mem_nhds hε)
  filter_upwards [h1] with x hx
  rw [norm_pow, norm_pow, norm_norm, pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_right hx.le (pow_nonneg (norm_nonneg _) _)

/-- A homogeneous term of degree `j` that is `o(‖x‖^j)` vanishes identically. -/
theorem multilinear_diag_eq_zero_of_isLittleO {j : ℕ}
    (c : ContinuousMultilinearMap ℂ (fun _ : Fin j => X) Y)
    (h : (fun x => c fun _ => x) =o[𝓝 0] fun x : X => ‖x‖ ^ j) (x : X) :
    (c fun _ => x) = 0 := by
  by_contra hne
  have hpos : 0 < ‖c fun _ => x‖ := norm_pos_iff.mpr hne
  set ε := ‖c fun _ => x‖ / (2 * (‖x‖ ^ j + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hev := h.def hεpos
  have ht : Tendsto (fun t : ℝ => (t : ℂ) • x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (t : ℂ) • x) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) • x)) :=
      ((Complex.continuous_ofReal.smul continuous_const).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht0⟩ := ((ht.eventually hev).and self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  have e1 : (c fun _ => (t : ℂ) • x) = (t : ℂ) ^ j • c fun _ => x := by
    have := c.map_smul_univ (fun _ : Fin j => (t : ℂ)) (fun _ => x)
    simpa using this
  have n1 : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0'.le]
  have e2 : ‖c fun _ => (t : ℂ) • x‖ = t ^ j * ‖c fun _ => x‖ := by
    rw [e1, norm_smul, norm_pow, n1]
  have e3 : ‖‖(t : ℂ) • x‖ ^ j‖ = t ^ j * ‖x‖ ^ j := by
    rw [norm_pow, norm_norm, norm_smul, n1, mul_pow]
  rw [e2, e3] at ht1
  have htj : 0 < t ^ j := pow_pos ht0' j
  have h3 : ‖c fun _ => x‖ ≤ ε * ‖x‖ ^ j := by
    refine le_of_mul_le_mul_left ?_ htj
    calc t ^ j * ‖c fun _ => x‖ ≤ ε * (t ^ j * ‖x‖ ^ j) := ht1
      _ = t ^ j * (ε * ‖x‖ ^ j) := by ring
  have h4 : ε * (‖x‖ ^ j + 1) = ‖c fun _ => x‖ / 2 := by
    rw [hε]; field_simp
  nlinarith

/-- A map that is holomorphic near `0` and `o(‖x‖^k)` is `O(‖x‖^{k+1})`. -/
theorem isBigO_succ_of_isLittleO [CompleteSpace Y] {G : X → Y} {k : ℕ}
    (hG : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ G x)
    (ho : G =o[𝓝 0] fun x : X => ‖x‖ ^ k) : G =O[𝓝 0] fun x : X => ‖x‖ ^ (k + 1) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hG
  have hd : DifferentiableOn ℂ (fun x => (fun (x : X) (_ : ℂ) => G x) x 0) (ball 0 r) :=
    fun x hx => (hball x hx).differentiableWithinAt
  have h1 := taylorCoeff_isBigO (G := fun (x : X) (_ : ℂ) => G x) (j := k) (θ := 0) hr hd
    ho.isBigO
  set e := taylorCoeff (fun (x : X) (_ : ℂ) => G x) k 0 with he
  have h2 : (fun x => e fun _ => x) =o[𝓝 0] fun x : X => ‖x‖ ^ k := by
    have h3 : (fun x => G x - e fun _ => x) =o[𝓝 0] fun x : X => ‖x‖ ^ k :=
      h1.trans_isLittleO (isLittleO_norm_pow_succ k)
    exact (ho.sub h3).congr_left fun x => by simp
  have h0 := multilinear_diag_eq_zero_of_isLittleO e h2
  exact h1.congr_left fun x => by rw [h0 x, sub_zero]

/-- A map with a derivative at `0` that vanishes at `0` is `O(‖x‖)`. -/
theorem isBigO_of_hasFDerivAt_zero {g : X → Y} {g' : X →L[ℂ] Y} (hg : HasFDerivAt g g' 0)
    (h0 : g 0 = 0) : g =O[𝓝 0] fun x : X => ‖x‖ ^ 1 := by
  have h := hg.isBigO_sub
  have h' : g =O[𝓝 0] fun x : X => x := h.congr (fun x => by rw [h0, sub_zero]) fun x => sub_zero x
  exact h'.norm_right.congr_right fun x => (pow_one _).symm

theorem tendsto_zero_of_hasFDerivAt_zero {g : X → Y} {g' : X →L[ℂ] Y} (hg : HasFDerivAt g g' 0)
    (h0 : g 0 = 0) : Tendsto g (𝓝 0) (𝓝 0) := by
  have := hg.continuousAt.tendsto
  rwa [h0] at this

/-- Two maps with the same derivative and the same value at `0` differ by `o(‖x‖)`. -/
theorem isLittleO_sub_of_hasFDerivAt {g₁ g₂ : X → Y} {g' : X →L[ℂ] Y}
    (h₁ : HasFDerivAt g₁ g' 0) (h₂ : HasFDerivAt g₂ g' 0) (h0 : g₁ 0 = g₂ 0) :
    (fun x => g₁ x - g₂ x) =o[𝓝 0] fun x : X => ‖x‖ ^ 1 := by
  have h := (h₁.isLittleO.sub h₂.isLittleO)
  have h' : (fun x => g₁ x - g₂ x) =o[𝓝 0] fun x : X => x :=
    h.congr (fun x => by simp only [sub_zero]; rw [h0]; abel) fun x => sub_zero x
  exact h'.norm_right.congr_right fun x => (pow_one _).symm

/-- Perturbation of a homogeneous term: if `a, b = O(‖x‖)` and `a - b = o(‖x‖)` then
`c (a x)^{⊗(n+1)} - c (b x)^{⊗(n+1)} = o(‖x‖^{n+1})`. -/
theorem isLittleO_multilinear_diag_sub {n : ℕ}
    (c : ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) => Y) Z) {a b : X → Y}
    (ha : a =O[𝓝 0] fun x : X => ‖x‖ ^ 1) (hb : b =O[𝓝 0] fun x : X => ‖x‖ ^ 1)
    (hab : (fun x => a x - b x) =o[𝓝 0] fun x : X => ‖x‖ ^ 1) :
    (fun x => (c fun _ => a x) - c fun _ => b x) =o[𝓝 0] fun x : X => ‖x‖ ^ (n + 1) := by
  obtain ⟨Ca, hCa⟩ := ha.bound
  obtain ⟨Cb, hCb⟩ := hb.bound
  have hmax : (fun x => max ‖a x‖ ‖b x‖ ^ n) =O[𝓝 0] fun x : X => ‖x‖ ^ n := by
    refine IsBigO.of_bound ((|Ca| + |Cb|) ^ n) ?_
    filter_upwards [hCa, hCb] with x hxa hxb
    rw [norm_pow, norm_pow, norm_norm, Real.norm_of_nonneg (le_max_of_le_left (norm_nonneg _)),
      ← mul_pow]
    rw [norm_pow, norm_norm, pow_one] at hxa hxb
    refine pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le ?_ ?_) n
    · calc ‖a x‖ ≤ Ca * ‖x‖ := hxa
        _ ≤ |Ca| * ‖x‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ ≤ (|Ca| + |Cb|) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cb]) (norm_nonneg _)
    · calc ‖b x‖ ≤ Cb * ‖x‖ := hxb
        _ ≤ |Cb| * ‖x‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ ≤ (|Ca| + |Cb|) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Ca]) (norm_nonneg _)
  have hprod : (fun x => max ‖a x‖ ‖b x‖ ^ n * ‖a x - b x‖) =o[𝓝 0]
      fun x : X => ‖x‖ ^ (n + 1) :=
    (hmax.mul_isLittleO hab.norm_left).congr_right fun x => by rw [pow_one, pow_succ]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (‖c‖ * (n + 1)) ?_) hprod
  refine Eventually.of_forall fun x => ?_
  have h := c.norm_image_sub_le (fun _ => a x) (fun _ => b x)
  haveI : Nonempty (Fin (n + 1)) := ⟨0⟩
  have e1 := pi_norm_const (ι := Fin (n + 1)) (a x)
  have e2 := pi_norm_const (ι := Fin (n + 1)) (b x)
  have e3 := pi_norm_const (ι := Fin (n + 1)) (a x - b x)
  rw [e1, e2, Pi.sub_def] at h
  rw [e3] at h
  simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  rw [norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg (le_max_of_le_left (norm_nonneg _))]
  calc ‖(c fun _ => a x) - c fun _ => b x‖
      ≤ ‖c‖ * (n + 1) * max ‖a x‖ ‖b x‖ ^ n * ‖a x - b x‖ := h
    _ = ‖c‖ * (n + 1) * (max ‖a x‖ ‖b x‖ ^ n * ‖a x - b x‖) := by ring

/-- Expansion of a strictly differentiable map: `q(a+h) - q(a) - q'(h) = o(‖x‖^k)` if
`a, h → 0` and `h = O(‖x‖^k)`. -/
theorem isLittleO_strict_expand {q : Y → Z} {q' : Y →L[ℂ] Z} (hq : HasStrictFDerivAt q q' 0)
    {a h : X → Y} (ha : Tendsto a (𝓝 0) (𝓝 0)) (hh : Tendsto h (𝓝 0) (𝓝 0)) {k : ℕ}
    (hhO : h =O[𝓝 0] fun x : X => ‖x‖ ^ k) :
    (fun x => q (a x + h x) - q (a x) - q' (h x)) =o[𝓝 0] fun x : X => ‖x‖ ^ k := by
  have hφ : Tendsto (fun x => (a x + h x, a x)) (𝓝 0) (𝓝 ((0 : Y), (0 : Y))) := by
    have := (ha.add hh).prodMk_nhds ha
    simpa using this
  have h1 := hq.isLittleO.comp_tendsto hφ
  have h2 : (fun x => q (a x + h x) - q (a x) - q' (h x)) =o[𝓝 0] h :=
    h1.congr (fun x => by simp) fun x => by simp
  exact h2.trans_isBigO hhO

/-- Composition of maps that are holomorphic near `0`. -/
theorem eventually_differentiableAt_comp {g : Y → Z} {f : X → Y}
    (hg : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ g y) (hf : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ f x)
    (hf0 : f 0 = 0) : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ (fun x => g (f x)) x := by
  have hc : Tendsto f (𝓝 0) (𝓝 0) := by
    have := hf.self_of_nhds.continuousAt.tendsto
    rwa [hf0] at this
  filter_upwards [hc.eventually hg, hf] with x hx1 hx2
  exact DifferentiableAt.comp x hx1 hx2

theorem eventually_differentiableAt_of_ball {g : X → Y} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ g x :=
  eventually_of_mem (ball_mem_nhds 0 hr) fun x hx => hg.differentiableAt (isOpen_ball.mem_nhds hx)

end Asymp

section Poly

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem polyR_differentiable (n : ℕ)
    (t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z) (θ : E) :
    Differentiable ℂ fun z => polyR n t z θ := by
  unfold polyR
  refine Differentiable.fun_sum fun k _ => ?_
  have h1 : Differentiable ℂ (t k θ) := fun x => ((t k θ).hasFDerivAt x).differentiableAt
  have h2 : Differentiable ℂ (fun z : Z => (fun _ : Fin k => z)) :=
    differentiable_pi.mpr fun _ => differentiable_id
  exact h1.comp h2

theorem polyR_zero_s4 (n : ℕ)
    (t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z) (θ : E) :
    polyR n t 0 θ = 0 := by
  unfold polyR
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  exact (t k θ).map_coord_zero (⟨0, hk1⟩ : Fin k) rfl

theorem polyR_update_s4 (n : ℕ)
    (t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z)
    (tj : E → ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) => Z) Z) (z : Z) (θ : E) :
    polyR (n + 1) (Function.update t (n + 1) tj) z θ = polyR n t z θ + tj θ fun _ => z := by
  unfold polyR
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : k ≠ n + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
  rw [Function.update_of_ne hk1]

theorem polyR_bound {S : Set E} (n : ℕ)
    {t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z}
    (ht : ∀ k, ∃ B, ∀ θ ∈ S, ‖t k θ‖ ≤ B) (R : ℝ) :
    ∃ C, ∀ θ ∈ S, ∀ z, ‖z‖ ≤ R → ‖polyR n t z θ‖ ≤ C := by
  choose B hB using ht
  refine ⟨∑ k ∈ Finset.Icc 1 n, B k * R ^ k, fun θ hθ z hz => ?_⟩
  unfold polyR
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h1 := (t k θ).le_opNorm fun _ => z
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans ?_
  exact mul_le_mul (hB k θ hθ) (pow_le_pow_left₀ (norm_nonneg _) hz k)
    (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hB k θ hθ))

theorem bounded_update {S : Set E} {n : ℕ}
    {t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z}
    (ht : ∀ k, ∃ B, ∀ θ ∈ S, ‖t k θ‖ ≤ B)
    {tj : E → ContinuousMultilinearMap ℂ (fun _ : Fin n => Z) Z}
    (htj : ∃ B, ∀ θ ∈ S, ‖tj θ‖ ≤ B) (k : ℕ) :
    ∃ B, ∀ θ ∈ S, ‖Function.update t n tj k θ‖ ≤ B := by
  by_cases h : k = n
  · subst h
    simpa using htj
  · rw [Function.update_of_ne h]
    exact ht k

end Poly

end QPFoliation
