import QPFoliation.NewtonSequence

/-!
# Superposition (Nemytskii) operators on spaces of bounded families

Both applications of the Newton–Kantorovich theorem in the paper (Step 3 of the proof of
Theorem 7 and the invariant-torus theorem of the appendix) concern operators of the form
`g ↦ (i ↦ N i (g (ψ i)))` on a space of bounded functions with the supremum norm. This file
provides the common functional-analytic part on `lp E ∞` (bounded families `g i ∈ E i` with
`‖g‖ = sup_i ‖g i‖`; the fibres `E i` may be different normed spaces, which lets us model the
`θ`-dependent adapted norms `|·|_θ` of the paper):

* `lpComp ψ A`: the bounded operator `(lpComp ψ A g) i = A i (g (ψ i))`;
* `lpNem ψ N`: the superposition operator `(lpNem ψ N g) i = N i (g (ψ i))`;
* `lpNem_hasFDerivAt`: Fréchet differentiability of `lpNem` in the sup norm, with derivative
  `lpComp ψ (N' i (g (ψ i)))`, when the `N i` are differentiable on a ball with uniformly
  Lipschitz derivatives; and `lpNem_deriv_lipschitz`: the derivative is Lipschitz with the same
  constant.

No holomorphy is involved here: the spaces consist of *all* bounded families.
-/

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- The element of `lp E ∞` given by a family, if the family is bounded (and `0` otherwise). -/
noncomputable def lpOfFun (f : ∀ i, E i) : lp E ∞ :=
  open Classical in if h : Memℓp f ∞ then ⟨f, h⟩ else 0

theorem memℓp_of_bound {f : ∀ i, E i} {C : ℝ} (hC : ∀ i, ‖f i‖ ≤ C) : Memℓp f ∞ :=
  memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; exact hC i⟩

theorem lpOfFun_apply {f : ∀ i, E i} {C : ℝ} (hC : ∀ i, ‖f i‖ ≤ C) (i : ι) :
    lpOfFun f i = f i := by
  simp only [lpOfFun, memℓp_of_bound hC, ↓reduceDIte]

theorem norm_lpOfFun_le {f : ∀ i, E i} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖f i‖ ≤ C) :
    ‖lpOfFun f‖ ≤ C :=
  lp.norm_le_of_forall_le hC0 fun i => by rw [lpOfFun_apply hC]; exact hC i

theorem lp_norm_apply_le (g : lp E ∞) (i : ι) : ‖g i‖ ≤ ‖g‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero g i

theorem lp_ext_iff {f g : lp E ∞} : f = g ↔ ∀ i, f i = g i :=
  ⟨fun h i => by rw [h], fun h => lp.ext (funext h)⟩

variable [∀ i, NormedSpace ℝ (E i)]

section Comp

variable (ψ : ι → ι)

/-- The raw map underlying `lpComp`. -/
noncomputable def lpCompFun (A : ∀ i, E (ψ i) →L[ℝ] E i) (g : lp E ∞) : lp E ∞ :=
  lpOfFun fun i => A i (g (ψ i))

variable {ψ} in
theorem lpCompFun_bound {A : ∀ i, E (ψ i) →L[ℝ] E i} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i, ‖A i‖ ≤ K) (g : lp E ∞) (i : ι) : ‖A i (g (ψ i))‖ ≤ K * ‖g‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hK i) (lp_norm_apply_le g _) (norm_nonneg _) hK0)

variable {ψ} in
theorem lpCompFun_apply {A : ∀ i, E (ψ i) →L[ℝ] E i} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i, ‖A i‖ ≤ K) (g : lp E ∞) (i : ι) : lpCompFun ψ A g i = A i (g (ψ i)) :=
  lpOfFun_apply (lpCompFun_bound hK0 hK g) i

/-- `(lpComp ψ A g) i = A i (g (ψ i))` as a bounded operator on `lp E ∞`, for a uniformly bounded
family of operators `A i : E (ψ i) → E i` (it is `0` if the family is not uniformly bounded). -/
noncomputable def lpComp (A : ∀ i, E (ψ i) →L[ℝ] E i) : lp E ∞ →L[ℝ] lp E ∞ :=
  open Classical in
  if h : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖A i‖ ≤ K then
    LinearMap.mkContinuous
      { toFun := lpCompFun ψ A
        map_add' := fun g g' => by
          refine lp_ext_iff.mpr fun i => ?_
          have e1 := lpCompFun_apply h.choose_spec.1 h.choose_spec.2 (g + g') i
          have e2 := lpCompFun_apply h.choose_spec.1 h.choose_spec.2 g i
          have e3 := lpCompFun_apply h.choose_spec.1 h.choose_spec.2 g' i
          have e4 : (lpCompFun ψ A g + lpCompFun ψ A g') i
              = lpCompFun ψ A g i + lpCompFun ψ A g' i := rfl
          have e5 : (g + g') (ψ i) = g (ψ i) + g' (ψ i) := rfl
          rw [e4, e1, e2, e3, e5, map_add]
        map_smul' := fun c g => by
          refine lp_ext_iff.mpr fun i => ?_
          have e1 := lpCompFun_apply h.choose_spec.1 h.choose_spec.2 (c • g) i
          have e2 := lpCompFun_apply h.choose_spec.1 h.choose_spec.2 g i
          have e4 : (c • lpCompFun ψ A g) i = c • lpCompFun ψ A g i := rfl
          have e5 : (c • g) (ψ i) = c • g (ψ i) := rfl
          rw [RingHom.id_apply, e4, e1, e2, e5, map_smul] }
      h.choose (fun g => norm_lpOfFun_le (mul_nonneg h.choose_spec.1 (norm_nonneg _))
        (lpCompFun_bound h.choose_spec.1 h.choose_spec.2 g))
  else 0

variable {ψ} {A : ∀ i, E (ψ i) →L[ℝ] E i} {K : ℝ}

theorem lpComp_apply (hK : ∀ i, ‖A i‖ ≤ K) (g : lp E ∞) (i : ι) :
    lpComp ψ A g i = A i (g (ψ i)) := by
  have hK' : ∀ i, ‖A i‖ ≤ max K 0 := fun i => (hK i).trans (le_max_left _ _)
  have h : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖A i‖ ≤ K := ⟨max K 0, le_max_right _ _, hK'⟩
  have e : lpComp ψ A g = lpCompFun ψ A g := by
    simp only [lpComp, h, ↓reduceDIte]
    rfl
  rw [e]
  exact lpCompFun_apply (le_max_right _ _) hK' g i

theorem norm_lpComp_le (hK0 : 0 ≤ K) (hK : ∀ i, ‖A i‖ ≤ K) : ‖lpComp ψ A‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun g => ?_
  refine lp.norm_le_of_forall_le (mul_nonneg hK0 (norm_nonneg _)) fun i => ?_
  rw [lpComp_apply hK]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hK i) (lp_norm_apply_le g _) (norm_nonneg _) hK0)

/-- Difference of two such operators. -/
theorem norm_lpComp_sub_le {A' : ∀ i, E (ψ i) →L[ℝ] E i} {K' c : ℝ} (hK : ∀ i, ‖A i‖ ≤ K)
    (hK' : ∀ i, ‖A' i‖ ≤ K') (hc0 : 0 ≤ c) (hc : ∀ i, ‖A i - A' i‖ ≤ c) :
    ‖lpComp ψ A - lpComp ψ A'‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun g => ?_
  refine lp.norm_le_of_forall_le (mul_nonneg hc0 (norm_nonneg _)) fun i => ?_
  have e : ((lpComp ψ A - lpComp ψ A') g) i = (A i - A' i) (g (ψ i)) := by
    show lpComp ψ A g i - lpComp ψ A' g i = A i (g (ψ i)) - A' i (g (ψ i))
    rw [lpComp_apply hK, lpComp_apply hK']
  rw [e]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hc i) (lp_norm_apply_le g _) (norm_nonneg _) hc0)

end Comp

section Nemytskii

variable (ψ : ι → ι)

/-- The superposition operator `(lpNem ψ N g) i = N i (g (ψ i))` (it is `0` if the resulting
family is unbounded). -/
noncomputable def lpNem (N : ∀ i, E (ψ i) → E i) (g : lp E ∞) : lp E ∞ :=
  lpOfFun fun i => N i (g (ψ i))

variable {ψ} {N : ∀ i, E (ψ i) → E i} {N' : ∀ i, E (ψ i) → E (ψ i) →L[ℝ] E i}
  {r nu K K0 : ℝ}

/-- Pointwise Taylor estimate on the ball of radius `r`. -/
theorem nem_taylor (hN : ∀ i u, ‖u‖ < r → HasFDerivAt (N i) (N' i u) u)
    (hLip : ∀ i u v, ‖u‖ < r → ‖v‖ < r → ‖N' i u - N' i v‖ ≤ nu * ‖u - v‖)
    (i : ι) {u v : E (ψ i)} (hu : ‖u‖ < r) (hv : ‖v‖ < r) :
    ‖N i u - N i v - N' i v (u - v)‖ ≤ nu / 2 * ‖u - v‖ ^ 2 := by
  have hΩ : Convex ℝ (ball (0 : E (ψ i)) r) := convex_ball _ _
  have hmem : ∀ {x : E (ψ i)}, ‖x‖ < r → x ∈ ball (0 : E (ψ i)) r := fun h => by
    simpa using h
  have h := taylor_estimate (T := N i) (T' := N' i) hΩ
    (fun x hx => hN i x (by simpa using hx))
    (fun x hx y hy => hLip i x y (by simpa using hx) (by simpa using hy))
    (hmem hv) (hmem hu) (hmem hv)
  rw [sub_self, norm_zero, add_zero] at h
  calc _ ≤ nu * (‖u - v‖ / 2) * ‖u - v‖ := h
    _ = nu / 2 * ‖u - v‖ ^ 2 := by ring

variable (hN : ∀ i u, ‖u‖ < r → HasFDerivAt (N i) (N' i u) u)
  (hLip : ∀ i u v, ‖u‖ < r → ‖v‖ < r → ‖N' i u - N' i v‖ ≤ nu * ‖u - v‖)
  (hK : ∀ i, ‖N' i 0‖ ≤ K) (h0 : ∀ i, ‖N i 0‖ ≤ K0) (hr : 0 < r) (hnu : 0 ≤ nu)

include hLip hK hr hnu in
/-- Uniform bound for the derivatives along `g`. -/
theorem nem_deriv_bound {g : lp E ∞} (hg : ‖g‖ < r) (i : ι) :
    ‖N' i (g (ψ i))‖ ≤ K + nu * r := by
  have hgi : ‖g (ψ i)‖ < r := lt_of_le_of_lt (lp_norm_apply_le g _) hg
  have h1 := hLip i (g (ψ i)) 0 hgi (by simpa using hr)
  rw [sub_zero] at h1
  have h2 : ‖N' i (g (ψ i))‖ ≤ ‖N' i (g (ψ i)) - N' i 0‖ + ‖N' i 0‖ := by
    have := norm_add_le (N' i (g (ψ i)) - N' i 0) (N' i 0)
    simpa using this
  have h3 : nu * ‖g (ψ i)‖ ≤ nu * r := mul_le_mul_of_nonneg_left hgi.le hnu
  linarith [hK i]

include hN hLip hK h0 hr hnu in
/-- Uniform bound for the values along `g`. -/
theorem nem_value_bound {g : lp E ∞} (hg : ‖g‖ < r) (i : ι) :
    ‖N i (g (ψ i))‖ ≤ K0 + K * r + nu / 2 * r ^ 2 := by
  have hgi : ‖g (ψ i)‖ < r := lt_of_le_of_lt (lp_norm_apply_le g _) hg
  have h1 := nem_taylor hN hLip i hgi (by simpa using hr : ‖(0 : E (ψ i))‖ < r)
  rw [sub_zero] at h1
  have h2 : ‖N i (g (ψ i))‖
      ≤ ‖N i (g (ψ i)) - N i 0 - N' i 0 (g (ψ i))‖ + ‖N i 0‖ + ‖N' i 0 (g (ψ i))‖ := by
    have e : N i (g (ψ i))
        = (N i (g (ψ i)) - N i 0 - N' i 0 (g (ψ i))) + N i 0 + N' i 0 (g (ψ i)) := by abel
    calc ‖N i (g (ψ i))‖ = ‖(N i (g (ψ i)) - N i 0 - N' i 0 (g (ψ i))) + N i 0
          + N' i 0 (g (ψ i))‖ := by rw [← e]
      _ ≤ _ := norm_add₃_le
  have hK0' : 0 ≤ K := (norm_nonneg _).trans (hK i)
  have h3 : ‖N' i 0 (g (ψ i))‖ ≤ K * r :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hK i) hgi.le (norm_nonneg _) hK0')
  have h4 : nu / 2 * ‖g (ψ i)‖ ^ 2 ≤ nu / 2 * r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgi.le 2) (by positivity)
  linarith [h0 i]

include hN hLip hK h0 hr hnu in
theorem lpNem_apply {g : lp E ∞} (hg : ‖g‖ < r) (i : ι) : lpNem ψ N g i = N i (g (ψ i)) :=
  lpOfFun_apply (nem_value_bound hN hLip hK h0 hr hnu hg) i

include hN hLip hK h0 hr hnu in
/-- **Fréchet differentiability of the superposition operator in the sup norm.** -/
theorem lpNem_hasFDerivAt {g : lp E ∞} (hg : ‖g‖ < r) :
    HasFDerivAt (lpNem ψ N) (lpComp ψ fun i => N' i (g (ψ i))) g := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < min (r - ‖g‖) (ε / (nu / 2 + 1)) :=
    lt_min (sub_pos.mpr hg) (div_pos hε (by positivity))
  have hev : ∀ᶠ h : lp E ∞ in 𝓝 0, ‖h‖ < min (r - ‖g‖) (ε / (nu / 2 + 1)) := by
    have := Metric.ball_mem_nhds (0 : lp E ∞) hδ
    filter_upwards [this] with h hh
    simpa using hh
  filter_upwards [hev] with h hh
  have hh1 : ‖h‖ < r - ‖g‖ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : ‖h‖ < ε / (nu / 2 + 1) := lt_of_lt_of_le hh (min_le_right _ _)
  have hgh : ‖g + h‖ < r := lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hKb := nem_deriv_bound hLip hK hr hnu hg
  have hc : nu / 2 * ‖h‖ ≤ ε := by
    have h5 : ‖h‖ * (nu / 2 + 1) < ε := (lt_div_iff₀ (by positivity)).mp hh2
    nlinarith [norm_nonneg h]
  refine lp.norm_le_of_forall_le (mul_nonneg hε.le (norm_nonneg _)) fun i => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply,
    lpNem_apply hN hLip hK h0 hr hnu hgh, lpNem_apply hN hLip hK h0 hr hnu hg,
    lpComp_apply hKb, lp.coeFn_add, Pi.add_apply]
  have hgi : ‖g (ψ i)‖ < r := lt_of_le_of_lt (lp_norm_apply_le g _) hg
  have hghi : ‖g (ψ i) + h (ψ i)‖ < r := by
    have := lp_norm_apply_le (g + h) (ψ i)
    rw [lp.coeFn_add, Pi.add_apply] at this
    exact lt_of_le_of_lt this hgh
  have ht := nem_taylor hN hLip i hghi hgi
  rw [add_sub_cancel_left] at ht
  have hhi : ‖h (ψ i)‖ ≤ ‖h‖ := lp_norm_apply_le h _
  calc _ ≤ nu / 2 * ‖h (ψ i)‖ ^ 2 := ht
    _ ≤ nu / 2 * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hhi 2) (by positivity)
    _ = (nu / 2 * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)

include hLip hK hr hnu in
/-- **The derivative of the superposition operator is Lipschitz** with the constant `ν` of the
pointwise derivatives. -/
theorem lpNem_deriv_lipschitz {g g' : lp E ∞} (hg : ‖g‖ < r) (hg' : ‖g'‖ < r) :
    ‖lpComp ψ (fun i => N' i (g (ψ i))) - lpComp ψ (fun i => N' i (g' (ψ i)))‖
      ≤ nu * ‖g - g'‖ := by
  refine norm_lpComp_sub_le (nem_deriv_bound hLip hK hr hnu hg)
    (nem_deriv_bound hLip hK hr hnu hg') (mul_nonneg hnu (norm_nonneg _)) fun i => ?_
  have hgi : ‖g (ψ i)‖ < r := lt_of_le_of_lt (lp_norm_apply_le g _) hg
  have hgi' : ‖g' (ψ i)‖ < r := lt_of_le_of_lt (lp_norm_apply_le g' _) hg'
  refine (hLip i _ _ hgi hgi').trans (mul_le_mul_of_nonneg_left ?_ hnu)
  have := lp_norm_apply_le (g - g') (ψ i)
  rwa [lp.coeFn_sub, Pi.sub_apply] at this

include hN hLip hK h0 hr hnu in
/-- `‖lpNem ψ N 0‖ ≤ sup_i ‖N i 0‖`. -/
theorem norm_lpNem_zero_le (hK0 : 0 ≤ K0) : ‖lpNem ψ N 0‖ ≤ K0 := by
  refine lp.norm_le_of_forall_le hK0 fun i => ?_
  rw [lpNem_apply hN hLip hK h0 hr hnu (by simpa using hr)]
  simpa using h0 i

end Nemytskii

end QPFoliation
