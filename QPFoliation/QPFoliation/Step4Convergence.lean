import Mathlib

/-!
# Step 4 of the proof of Theorem 7: convergence of the formal conjugacy `T_f`

This file formalises the last paragraph of Step 4 ("It remains to show that `T_f` converges ...").

The order-by-order induction of Step 4 produces, for every order `j`, a polynomial `T^{≤j}` with
`U' - T^{≤j} ∘ U = O(|x|^{j+1})`. Here this output of the induction is a **hypothesis**
(`hformal`); no regularity of the truncations `T^{≤j}` is needed. From it we prove

* `flat_of_formal`: `U' - (U' ∘ S) ∘ U = O(|x|^{j+1})` for every `j`, where `S` is a right inverse
  of `U` (this is "`T_f` is the Taylor series of `T = U' ∘ S`" without formal series);
* `eventually_zero_of_flat`, `eventually_zero_of_fibre_flat`: an analytic function that is flat
  at `0` (flat at `x = 0` in every fibre) vanishes near `0` (near `(0, θ₀)`);
* `step4_convergence`, `step4_convergence_param`: `U' = T ∘ U` near `0` (near `(0, θ₀)`, i.e.
  on a neighbourhood that is uniform in `θ` near `θ₀`) with the analytic map `T = U' ∘ S`;
* `step4_levelSets`: `U'` and `U` have the same level sets near `0`;
* `step4_conjugacy`: `R' ∘ T = T ∘ R` near `0`;
* `exists_analytic_rightInverse`: the right inverse `S = W z + O(|z|^2)` exists (analytic inverse
  function theorem).

The scalar field `𝕜` is `ℝ` or `ℂ` (`RCLike`); the purely asymptotic statements hold over any
nontrivially normed field.
-/

namespace QPFoliation

open Filter Topology Asymptotics Metric Set

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- A one-variable analytic function that is `O(|t|^{j+1})` at `0` for every `j` vanishes near
`0`. (Otherwise `h(t) = t^n k(t)` with `k(0) ≠ 0`, contradicting `h = O(|t|^{n+1})`.) -/
theorem eventually_zero_of_flat_one_dim {h : 𝕜 → Z} (hh : AnalyticAt 𝕜 h 0)
    (hflat : ∀ j : ℕ, h =O[𝓝 0] fun t : 𝕜 => ‖t‖ ^ (j + 1)) : ∀ᶠ t in 𝓝 0, h t = 0 := by
  by_contra hne
  obtain ⟨n, k, hk, hk0, hev⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  obtain ⟨C, hC⟩ := (hflat n).bound
  apply hk0
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : 𝕜), ‖k t‖ ≤ C * ‖t‖ := by
    filter_upwards [nhdsWithin_le_nhds (hev.and hC), self_mem_nhdsWithin] with t ht ht0
    obtain ⟨e1, e2⟩ := ht
    have ht' : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    rw [e1, sub_zero, norm_smul, norm_pow, norm_pow, norm_norm, pow_succ] at e2
    have hp : 0 < ‖t‖ ^ n := pow_pos ht' n
    have : ‖t‖ ^ n * ‖k t‖ ≤ ‖t‖ ^ n * (C * ‖t‖) := by linarith [mul_left_comm C (‖t‖ ^ n) ‖t‖]
    exact le_of_mul_le_mul_left this hp
  have h2 : Tendsto k (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' h1 ?_
    have := (tendsto_norm_zero (E := 𝕜)).const_mul C
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto k (𝓝[≠] 0) (𝓝 (k 0)) := hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h3 h2

/-- **"`T_f` is the Taylor series of `T`" without formal series.** If `S` is a right inverse of
`U` near `0` and the truncation `T_j` satisfies `U' - T_j ∘ U = O(|x|^{j+1})` (first identity of
(FOIL-unique-tr) up to order `j`), then composing with `S` gives `U' ∘ S - T_j = O(|z|^{j+1})`,
and therefore `U' - (U' ∘ S) ∘ U = O(|x|^{j+1})`. No regularity of `T_j` is used; `U'` is
arbitrary; `U` and `S` only need to be differentiable at `0`. -/
theorem flat_of_formal {U U' : X → Z} {S : Z → X}
    (hU0 : U 0 = 0) (hU : DifferentiableAt 𝕜 U 0) (hS0 : S 0 = 0) (hS : DifferentiableAt 𝕜 S 0)
    (hUS : ∀ᶠ z in 𝓝 0, U (S z) = z) {j : ℕ} {Tj : Z → Z}
    (hT : (fun x => U' x - Tj (U x)) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1)) :
    (fun x => U' x - U' (S (U x))) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1) := by
  have hSO : (fun z => ‖S z‖) =O[𝓝 0] fun z : Z => ‖z‖ := by
    have := hS.hasFDerivAt.isBigO_sub
    simp only [hS0, sub_zero] at this
    exact this.norm_norm
  have hUO : (fun x => ‖U x‖) =O[𝓝 0] fun x : X => ‖x‖ := by
    have := hU.hasFDerivAt.isBigO_sub
    simp only [hU0, sub_zero] at this
    exact this.norm_norm
  have hSt : Tendsto S (𝓝 0) (𝓝 0) := by
    have := hS.continuousAt
    rwa [ContinuousAt, hS0] at this
  have hUt : Tendsto U (𝓝 0) (𝓝 0) := by
    have := hU.continuousAt
    rwa [ContinuousAt, hU0] at this
  -- `U' ∘ S - T_j = O(|z|^{j+1})`
  have hd : (fun z => U' (S z) - Tj z) =O[𝓝 0] fun z : Z => ‖z‖ ^ (j + 1) := by
    have h1 := hT.comp_tendsto hSt
    have h2 : (fun z => ‖S z‖ ^ (j + 1)) =O[𝓝 0] fun z : Z => ‖z‖ ^ (j + 1) := hSO.pow (j + 1)
    have h3 : (fun z => U' (S z) - Tj z) =ᶠ[𝓝 0] ((fun x => U' x - Tj (U x)) ∘ S) :=
      hUS.mono fun z hz => by simp [hz]
    exact (h3.trans_isBigO h1).trans h2
  have hdU : (fun x => U' (S (U x)) - Tj (U x)) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1) :=
    (hd.comp_tendsto hUt).trans (hUO.pow (j + 1))
  exact (hT.sub hdU).congr_left fun x => by simp

/-- **Conjugacy of the leaf dynamics** (last sentence of Step 4): from
`R'(T(U)) = U' ∘ F = T(R(U))` and the fact that `U` is a submersion (`z = U(S z)`), we get
`R' ∘ T = T ∘ R` near `0`. The maps `U₁, U₁', T₁` are the fibre maps at `θ + ω` and
`U, U', S, T₀` those at `θ`; the invariance equation (FOIL-invariance) reads
`U₁(F x) = R(U x)` and `U₁'(F x) = R'(U' x)`. -/
theorem step4_conjugacy {U U' U₁ U₁' : X → Z} {S : Z → X} {T₀ T₁ R R' : Z → Z} {F : X → X}
    (hS : ContinuousAt S 0) (hS0 : S 0 = 0) (hUS : ∀ᶠ z in 𝓝 0, U (S z) = z)
    (hF : ContinuousAt F 0) (hF0 : F 0 = 0)
    (hconj₀ : ∀ᶠ x in 𝓝 0, U' x = T₀ (U x)) (hconj₁ : ∀ᶠ x in 𝓝 0, U₁' x = T₁ (U₁ x))
    (hinv : ∀ᶠ x in 𝓝 0, U₁ (F x) = R (U x)) (hinv' : ∀ᶠ x in 𝓝 0, U₁' (F x) = R' (U' x)) :
    ∀ᶠ z in 𝓝 0, R' (T₀ z) = T₁ (R z) := by
  have hSt : Tendsto S (𝓝 0) (𝓝 0) := by rwa [ContinuousAt, hS0] at hS
  have hFt : Tendsto F (𝓝 0) (𝓝 0) := by rwa [ContinuousAt, hF0] at hF
  filter_upwards [hUS, hSt.eventually hconj₀, hSt.eventually hinv, hSt.eventually hinv',
    hSt.eventually (hFt.eventually hconj₁)] with z h1 h2 h3 h4 h5
  calc R' (T₀ z) = R' (T₀ (U (S z))) := by rw [h1]
    _ = R' (U' (S z)) := by rw [h2]
    _ = U₁' (F (S z)) := h4.symm
    _ = T₁ (U₁ (F (S z))) := h5
    _ = T₁ (R (U (S z))) := by rw [h3]
    _ = T₁ (R z) := by rw [h1]

omit [NormedSpace 𝕜 X] in
/-- **Same level sets** ("Therefore `U'` and `U` have the same level sets"): if `U' = T ∘ U` near
`0` and `D T(0)` is invertible (in the paper `D₁T(0,θ) = I`), then for `x, y` near `0` we have
`U' x = U' y ↔ U x = U y`. -/
theorem step4_levelSets [CompleteSpace Z] {U U' : X → Z} {T : Z → Z} {T' : Z ≃L[𝕜] Z}
    (hU : ContinuousAt U 0) (hU0 : U 0 = 0)
    (hT : HasStrictFDerivAt T (T' : Z →L[𝕜] Z) 0)
    (hconj : ∀ᶠ x in 𝓝 0, U' x = T (U x)) :
    ∃ V ∈ 𝓝 (0 : X), ∀ x ∈ V, ∀ y ∈ V, (U' x = U' y ↔ U x = U y) := by
  set e := hT.toOpenPartialHomeomorph T with he
  have hsrc : e.source ∈ 𝓝 (0 : Z) := e.open_source.mem_nhds hT.mem_toOpenPartialHomeomorph_source
  have hpre : U ⁻¹' e.source ∈ 𝓝 (0 : X) := hU.preimage_mem_nhds (by rwa [hU0])
  refine ⟨{x | U' x = T (U x)} ∩ U ⁻¹' e.source, inter_mem hconj hpre, ?_⟩
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
  have hx1' : U' x = T (U x) := hx1
  have hy1' : U' y = T (U y) := hy1
  rw [hx1', hy1']
  constructor
  · intro h
    have h' : e (U x) = e (U y) := by simpa [he] using h
    exact e.injOn hx2 hy2 h'
  · intro h
    rw [h]

end General

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Z Eθ : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Z]
  [NormedSpace 𝕜 Z] [NormedAddCommGroup Eθ] [NormedSpace 𝕜 Eθ]

/-- A function of `t ∈ 𝕜` that is analytic on the disc `|t| < 2` and flat at `0` vanishes at
`t = 1` (identity theorem on the connected disc). -/
theorem eq_zero_of_flat_on_ball {h : 𝕜 → Z} (hh : AnalyticOnNhd 𝕜 h (ball 0 2))
    (hflat : ∀ j : ℕ, h =O[𝓝 0] fun t : 𝕜 => ‖t‖ ^ (j + 1)) : h 1 = 0 := by
  have h0 := eventually_zero_of_flat_one_dim (hh 0 (mem_ball_self two_pos)) hflat
  have := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : 𝕜) 2).isPreconnected (mem_ball_self two_pos) h0
  exact this (by simp)

/-- **Flatness in the fibres implies vanishing, uniformly in the parameter.** Let `g(x, θ)` be
jointly analytic at `(0, θ₀)` and let `x ↦ g(x, θ)` be `O(|x|^{j+1})` for every `j`, for all `θ`
near `θ₀`. Then `g` vanishes on a neighbourhood of `(0, θ₀)`. This is the step "`U' - T ∘ U` is
analytic in `x` for every `θ` and has the zero Taylor series, hence `U' = T ∘ U` near the torus":
the neighbourhood in `x` does not shrink as `θ` varies near `θ₀`. -/
theorem eventually_zero_of_fibre_flat [CompleteSpace Z] {g : X × Eθ → Z} {θ₀ : Eθ}
    (hg : AnalyticAt 𝕜 g (0, θ₀))
    (hflat : ∀ᶠ θ in 𝓝 θ₀, ∀ j : ℕ,
      (fun x : X => g (x, θ)) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1)) :
    ∀ᶠ p in 𝓝 ((0 : X), θ₀), g p = 0 := by
  obtain ⟨r₁, hr₁, han⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hfl⟩ := Metric.eventually_nhds_iff_ball.mp hflat
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  filter_upwards [ball_mem_nhds ((0 : X), θ₀) (half_pos hr)] with p hp
  obtain ⟨v, θ⟩ := p
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hp
  obtain ⟨hv, hθ⟩ := hp
  have hθ₂ : θ ∈ ball θ₀ r₂ := by
    rw [mem_ball]; linarith [min_le_right r₁ r₂]
  have hh : AnalyticOnNhd 𝕜 (fun t : 𝕜 => g (t • v, θ)) (ball 0 2) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht
    have hmem : (t • v, θ) ∈ ball ((0 : X), θ₀) r₁ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul]
      constructor
      · have : ‖t‖ * ‖v‖ ≤ 2 * ‖v‖ := by gcongr
        linarith [min_le_left r₁ r₂]
      · linarith [min_le_left r₁ r₂]
    have hlin : AnalyticAt 𝕜 (fun t : 𝕜 => (t • v, θ)) t := by fun_prop
    exact AnalyticAt.comp (g := g) (f := fun t : 𝕜 => (t • v, θ)) (han _ hmem) hlin
  have hfl' : ∀ j : ℕ, (fun t : 𝕜 => g (t • v, θ)) =O[𝓝 0] fun t : 𝕜 => ‖t‖ ^ (j + 1) := by
    intro j
    have hk : Tendsto (fun t : 𝕜 => t • v) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : 𝕜 => t • v) := by fun_prop
      simpa using hc.tendsto 0
    have h1 := (hfl θ hθ₂ j).comp_tendsto hk
    refine h1.trans (IsBigO.of_bound (‖v‖ ^ (j + 1)) (Eventually.of_forall fun t => ?_))
    simp [norm_smul, mul_pow, mul_comm]
  simpa using eq_zero_of_flat_on_ball hh hfl'

/-- **Flatness implies vanishing.** An analytic function with `g = O(|x|^{j+1})` for every `j`
(zero Taylor series) vanishes near `0`. -/
theorem eventually_zero_of_flat [CompleteSpace Z] {g : X → Z} (hg : AnalyticAt 𝕜 g 0)
    (hflat : ∀ j : ℕ, g =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1)) : ∀ᶠ x in 𝓝 0, g x = 0 := by
  have hg' : AnalyticAt 𝕜 (fun p : X × 𝕜 => g p.1) (0, 0) :=
    AnalyticAt.comp (g := g) (f := fun p : X × 𝕜 => p.1) hg analyticAt_fst
  have h := eventually_zero_of_fibre_flat (g := fun p : X × 𝕜 => g p.1) (θ₀ := (0 : 𝕜)) hg'
    (Eventually.of_forall fun _ j => hflat j)
  have hι : Tendsto (fun x : X => (x, (0 : 𝕜))) (𝓝 0) (𝓝 (0, 0)) :=
    (by fun_prop : Continuous fun x : X => (x, (0 : 𝕜))).tendsto 0
  exact hι.eventually h

/-- **Convergence of `T_f` (Step 4, last paragraph).** Let `U, U'` be analytic at `0` with
`U 0 = 0`, let `S` be an analytic right inverse of `U` (`U(S z) = z`, `S 0 = 0`; it exists by the
implicit function theorem, see `exists_analytic_rightInverse`), and assume the output of the
formal induction: for every `j` there is a truncation `T_j` with
`U' - T_j ∘ U = O(|x|^{j+1})`. Then `T := U' ∘ S` is analytic and `U' = T ∘ U` near `0`. -/
theorem step4_convergence [CompleteSpace Z] {U U' : X → Z} {S : Z → X}
    (hU : AnalyticAt 𝕜 U 0) (hU0 : U 0 = 0) (hU' : AnalyticAt 𝕜 U' 0)
    (hS : AnalyticAt 𝕜 S 0) (hS0 : S 0 = 0) (hUS : ∀ᶠ z in 𝓝 0, U (S z) = z)
    (hformal : ∀ j : ℕ, ∃ Tj : Z → Z,
      (fun x => U' x - Tj (U x)) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1)) :
    AnalyticAt 𝕜 (U' ∘ S) 0 ∧ ∀ᶠ x in 𝓝 0, U' x = (U' ∘ S) (U x) := by
  have hU'S : AnalyticAt 𝕜 U' (S 0) := by rwa [hS0]
  have hT : AnalyticAt 𝕜 (U' ∘ S) 0 := hU'S.comp hS
  have hT' : AnalyticAt 𝕜 (U' ∘ S) (U 0) := by rwa [hU0]
  have hg : AnalyticAt 𝕜 (fun x => U' x - U' (S (U x))) 0 := hU'.sub (hT'.comp hU)
  refine ⟨hT, ?_⟩
  have hflat : ∀ j : ℕ, (fun x => U' x - U' (S (U x))) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1) := by
    intro j
    obtain ⟨Tj, hTj⟩ := hformal j
    exact flat_of_formal hU0 hU.differentiableAt hS0 hS.differentiableAt hUS hTj
  filter_upwards [eventually_zero_of_flat hg hflat] with x hx
  exact sub_eq_zero.mp hx

/-- **Convergence of `T_f`, uniformly near the torus.** Parametrised version of
`step4_convergence`: `U, U' : X × Eθ → Z` and the right inverse `S : Z × Eθ → X` are jointly
analytic at `(0, θ₀)`, and the formal identity holds in every fibre `θ` near `θ₀`. Then
`T(z, θ) := U'(S(z, θ), θ)` is jointly analytic at `(0, θ₀)` and
`U'(x, θ) = T(U(x, θ), θ)` on a neighbourhood of `(0, θ₀)` in `X × Eθ`. -/
theorem step4_convergence_param [CompleteSpace X] [CompleteSpace Z] {U U' : X × Eθ → Z}
    {S : Z × Eθ → X} {θ₀ : Eθ}
    (hU : AnalyticAt 𝕜 U (0, θ₀)) (hU0 : ∀ᶠ θ in 𝓝 θ₀, U (0, θ) = 0)
    (hU' : AnalyticAt 𝕜 U' (0, θ₀))
    (hS : AnalyticAt 𝕜 S (0, θ₀)) (hS0 : ∀ᶠ θ in 𝓝 θ₀, S (0, θ) = 0)
    (hUS : ∀ᶠ p in 𝓝 ((0 : Z), θ₀), U (S p, p.2) = p.1)
    (hformal : ∀ᶠ θ in 𝓝 θ₀, ∀ j : ℕ, ∃ Tj : Z → Z,
      (fun x => U' (x, θ) - Tj (U (x, θ))) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1)) :
    AnalyticAt 𝕜 (fun p : Z × Eθ => U' (S p, p.2)) (0, θ₀) ∧
      ∀ᶠ p in 𝓝 ((0 : X), θ₀), U' p = U' (S (U p, p.2), p.2) := by
  have hU00 : U (0, θ₀) = 0 := hU0.self_of_nhds
  have hS00 : S (0, θ₀) = 0 := hS0.self_of_nhds
  -- analyticity of `T` and of `g = U' - T ∘ U`
  have hSp : AnalyticAt 𝕜 (fun p : Z × Eθ => (S p, p.2)) (0, θ₀) := hS.prod analyticAt_snd
  have hU'1 : AnalyticAt 𝕜 U' ((fun p : Z × Eθ => (S p, p.2)) (0, θ₀)) := by
    simpa [hS00] using hU'
  have hT : AnalyticAt 𝕜 (fun p : Z × Eθ => U' (S p, p.2)) (0, θ₀) :=
    AnalyticAt.comp (g := U') (f := fun p : Z × Eθ => (S p, p.2)) hU'1 hSp
  have hUp : AnalyticAt 𝕜 (fun p : X × Eθ => (U p, p.2)) (0, θ₀) := hU.prod analyticAt_snd
  have hT1 : AnalyticAt 𝕜 (fun p : Z × Eθ => U' (S p, p.2))
      ((fun p : X × Eθ => (U p, p.2)) (0, θ₀)) := by
    simpa [hU00] using hT
  have hg : AnalyticAt 𝕜 (fun p : X × Eθ => U' p - U' (S (U p, p.2), p.2)) (0, θ₀) :=
    hU'.sub (AnalyticAt.comp (g := fun p : Z × Eθ => U' (S p, p.2))
      (f := fun p : X × Eθ => (U p, p.2)) hT1 hUp)
  refine ⟨hT, ?_⟩
  -- fibrewise data for `θ` near `θ₀`
  have hιX : Tendsto (fun θ : Eθ => ((0 : X), θ)) (𝓝 θ₀) (𝓝 (0, θ₀)) :=
    (by fun_prop : Continuous fun θ : Eθ => ((0 : X), θ)).tendsto θ₀
  have hιZ : Tendsto (fun θ : Eθ => ((0 : Z), θ)) (𝓝 θ₀) (𝓝 (0, θ₀)) :=
    (by fun_prop : Continuous fun θ : Eθ => ((0 : Z), θ)).tendsto θ₀
  have hUan : ∀ᶠ θ in 𝓝 θ₀, AnalyticAt 𝕜 U (0, θ) := hιX.eventually hU.eventually_analyticAt
  have hSan : ∀ᶠ θ in 𝓝 θ₀, AnalyticAt 𝕜 S (0, θ) := hιZ.eventually hS.eventually_analyticAt
  have hUS' : ∀ᶠ θ in 𝓝 θ₀, ∀ᶠ z in 𝓝 (0 : Z), U (S (z, θ), θ) = z := by
    have hsw : Tendsto (Prod.swap : Eθ × Z → Z × Eθ) (𝓝 (θ₀, 0)) (𝓝 (0, θ₀)) :=
      continuous_swap.tendsto (θ₀, (0 : Z))
    exact (hsw.eventually hUS).curry_nhds
  have hflat : ∀ᶠ θ in 𝓝 θ₀, ∀ j : ℕ,
      (fun x : X => U' (x, θ) - U' (S (U (x, θ), θ), θ)) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1) := by
    filter_upwards [hU0, hS0, hUan, hSan, hUS', hformal] with θ h1 h2 h3 h4 h5 h6 j
    obtain ⟨Tj, hTj⟩ := h6 j
    have hUd : DifferentiableAt 𝕜 (fun x : X => U (x, θ)) 0 :=
      DifferentiableAt.comp (0 : X) (g := U) (f := fun x : X => (x, θ)) h3.differentiableAt
        (by fun_prop)
    have hSd : DifferentiableAt 𝕜 (fun z : Z => S (z, θ)) 0 :=
      DifferentiableAt.comp (0 : Z) (g := S) (f := fun z : Z => (z, θ)) h4.differentiableAt
        (by fun_prop)
    exact flat_of_formal (U := fun x => U (x, θ)) (U' := fun x => U' (x, θ))
      (S := fun z => S (z, θ)) h1 hUd h2 hSd h5 hTj
  filter_upwards [eventually_zero_of_fibre_flat hg hflat] with p hp
  exact sub_eq_zero.mp hp

/-- **Existence of the right inverse `S`** ("By the implicit function theorem there is an
analytic `S(z,θ) = W^𝓘(θ) z + O(|z|^2)` with `U(S(z,θ),θ) = z`"), for a fixed fibre: if `U` is
analytic at `0`, `U 0 = 0` and `W` is a continuous linear right inverse of `D U(0)`
(`U¹ W^𝓘 = I`), then there is an analytic `S` with `S 0 = 0`, `D S(0) = W` and `U(S z) = z`
near `0`. -/
theorem exists_analytic_rightInverse [CompleteSpace X] [CompleteSpace Z] {U : X → Z}
    (hU : AnalyticAt 𝕜 U 0) (hU0 : U 0 = 0) {W : Z →L[𝕜] X}
    (hW : (fderiv 𝕜 U 0).comp W = ContinuousLinearMap.id 𝕜 Z) :
    ∃ S : Z → X, AnalyticAt 𝕜 S 0 ∧ S 0 = 0 ∧ (∀ᶠ z in 𝓝 0, U (S z) = z) ∧
      HasFDerivAt S W 0 := by
  set h : Z → Z := fun z => U (W z) with hdef
  have hh0 : h 0 = 0 := by simp [hdef, hU0]
  have hUW : AnalyticAt 𝕜 U (W 0) := by simpa using hU
  have hh : AnalyticAt 𝕜 h 0 := hUW.comp (W.analyticAt 0)
  obtain ⟨p, hp⟩ := hh
  have hd : HasFDerivAt h ((fderiv 𝕜 U 0).comp W) 0 := by
    have hUd : HasFDerivAt U (fderiv 𝕜 U 0) (W 0) := by
      simpa using hU.differentiableAt.hasFDerivAt
    exact hUd.comp 0 W.hasFDerivAt
  have hp1' : continuousMultilinearCurryFin1 𝕜 Z Z (p 1)
      = ((ContinuousLinearEquiv.refl 𝕜 Z : Z ≃L[𝕜] Z) : Z →L[𝕜] Z) := by
    rw [hp.hasFDerivAt.unique hd, hW]; rfl
  have hp1 : p 1 = (continuousMultilinearCurryFin1 𝕜 Z Z).symm
      ((ContinuousLinearEquiv.refl 𝕜 Z : Z ≃L[𝕜] Z) : Z →L[𝕜] Z) := by
    rw [← hp1']; simp
  have hstrict : HasStrictFDerivAt h
      ((ContinuousLinearEquiv.refl 𝕜 Z : Z ≃L[𝕜] Z) : Z →L[𝕜] Z) 0 := by
    rw [← hp1']; exact hp.hasStrictFDerivAt
  set e := hstrict.toOpenPartialHomeomorph h with he
  have hpe : HasFPowerSeriesAt e p 0 := by
    rw [he, hstrict.toOpenPartialHomeomorph_coe]; exact hp
  have hσ : HasFPowerSeriesAt e.symm (p.leftInv (ContinuousLinearEquiv.refl 𝕜 Z) 0) (e 0) :=
    e.hasFPowerSeriesAt_symm hstrict.mem_toOpenPartialHomeomorph_source hpe hp1
  have he0 : e 0 = 0 := by rw [he, hstrict.toOpenPartialHomeomorph_coe]; exact hh0
  rw [he0] at hσ
  have hσ0 : e.symm 0 = 0 := by
    have := hstrict.localInverse_apply_image
    rwa [hh0] at this
  have hright : ∀ᶠ z in 𝓝 0, h (e.symm z) = z := by
    have := hstrict.eventually_right_inverse
    rwa [hh0] at this
  have hσd : HasFDerivAt e.symm ((ContinuousLinearMap.id 𝕜 Z)) 0 := by
    have h2 := hstrict.to_localInverse.hasFDerivAt
    rw [hh0] at h2
    have h3 : HasFDerivAt (e.symm : Z → Z)
        (((ContinuousLinearEquiv.refl 𝕜 Z).symm : Z ≃L[𝕜] Z) : Z →L[𝕜] Z) 0 := h2
    simpa using h3
  refine ⟨fun z => W (e.symm z), ?_, by simp [hσ0], hright, ?_⟩
  · exact (W.analyticAt _).comp hσ.analyticAt
  · have hWd : HasFDerivAt W W (e.symm 0) := W.hasFDerivAt
    have h4 : HasFDerivAt ((W : Z → X) ∘ (e.symm : Z → Z)) W 0 := by
      simpa using hWd.comp 0 hσd
    exact h4

/-- **Step 4, conclusion for one fibre.** Putting the pieces together: with the right inverse
`W` of `D U(0)`, the formal identity and `D T(0) = I` for `T = U' ∘ S` (which follows from the
normalisation `D U'(0) = D U(0) = U¹`), the maps `U'` and `U` have the same level sets near `0`:
the foliation is unique. -/
theorem step4_unique_foliation [CompleteSpace X] [CompleteSpace Z] {U U' : X → Z}
    (hU : AnalyticAt 𝕜 U 0) (hU0 : U 0 = 0) (hU' : AnalyticAt 𝕜 U' 0)
    {W : Z →L[𝕜] X} (hW : (fderiv 𝕜 U 0).comp W = ContinuousLinearMap.id 𝕜 Z)
    (hnorm : fderiv 𝕜 U' 0 = fderiv 𝕜 U 0)
    (hformal : ∀ j : ℕ, ∃ Tj : Z → Z,
      (fun x => U' x - Tj (U x)) =O[𝓝 0] fun x : X => ‖x‖ ^ (j + 1)) :
    ∃ T : Z → Z, AnalyticAt 𝕜 T 0 ∧ HasFDerivAt T (ContinuousLinearMap.id 𝕜 Z) 0 ∧
      (∀ᶠ x in 𝓝 0, U' x = T (U x)) ∧
      ∃ V ∈ 𝓝 (0 : X), ∀ x ∈ V, ∀ y ∈ V, (U' x = U' y ↔ U x = U y) := by
  obtain ⟨S, hS, hS0, hUS, hSd⟩ := exists_analytic_rightInverse hU hU0 hW
  obtain ⟨hT, hconj⟩ := step4_convergence hU hU0 hU' hS hS0 hUS hformal
  have hTd : HasFDerivAt (U' ∘ S) (ContinuousLinearMap.id 𝕜 Z) 0 := by
    have hU'd : HasFDerivAt U' (fderiv 𝕜 U 0) (S 0) := by
      rw [hS0, ← hnorm]; exact hU'.differentiableAt.hasFDerivAt
    have := hU'd.comp 0 hSd
    rwa [hW] at this
  have hstrict : HasStrictFDerivAt (U' ∘ S)
      ((ContinuousLinearEquiv.refl 𝕜 Z : Z ≃L[𝕜] Z) : Z →L[𝕜] Z) 0 := by
    have := hT.hasStrictFDerivAt
    rwa [hTd.fderiv] at this
  exact ⟨U' ∘ S, hT, hTd, hconj,
    step4_levelSets hU.continuousAt hU0 hstrict hconj⟩

end RCLike

end QPFoliation
