import QPFoliationAnalytic.AnalyticLemma3
import QPFoliationAnalytic.AnalyticKantorovich
import QPFoliation.Step3

/-!
# Step 3 of Theorem 7: the correction term `U^>` is holomorphic

`Step3.lean` solves `𝓗(U^>) = 0` in the space of *all* families with finite weighted norm
`sup |x|_θ^{-σ} |Δ(x,θ)|_θ`. Here the domain is `D = ↥W` for an open set `W` of a complex normed
space `𝔻` (in the paper `W = D_ρ ⊂ X_ℂ × Γ_δ`), and the fibres `E p` (the space `Z_ℂ` with the
adapted norm `|·|_θ`) are identified with one fixed complex Banach space `Z` through uniformly
bounded real-linear maps `ι p : E p → Z` (in the paper the identity, with `|z| ≤ |z|_θ`,
Lemma C.2). A family `Δ` is holomorphic if `p ↦ ι p (Δ p)` is holomorphic on `W`.

The functions `Δ = w^σ g` with `Δ` holomorphic form a closed subspace of `lp E ∞`
(`isClosed_step3Hol`), which is invariant under `𝓗`, `D𝓗(g)` and `D𝓗(0)⁻¹` (Neumann series). By
`kantorovich_zero_mem_subspace` the solution `U^>` of Step 3 is holomorphic:
`step3_exists_unique_holOn`.

**Assumed** (`Step3Hol`): `F` (i.e. `Φ`), `U^≤`, `R⁻¹` and `D₁R⁻¹` are holomorphic, expressed
through ambient maps `Φc`, `ac`, `Gc`, `G'c` on `𝔻` and `Z` that are intertwined by `ι`.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

section Step3

variable {𝔻 Z : Type*} [NormedAddCommGroup 𝔻] [NormedSpace ℂ 𝔻]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {W : Set 𝔻}
  {E : W → Type*} [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
  {Φ : W → W} {w : W → ℝ} {σ : ℕ} {a : ∀ p, E p} {Rm : ∀ p, E p → E (Φ p)}
  {G : ∀ p, E (Φ p) → E p} {G' : ∀ p, E (Φ p) → E (Φ p) →L[ℝ] E p}
  {ρ βh αt L0 L1 L2 Cr CU rZ Cι : ℝ}
  {ι : ∀ p, E p →L[ℝ] Z} {Φc : 𝔻 → 𝔻} {ac : 𝔻 → Z} {Gc : Z → 𝔻 → Z}
  {G'c : Z → 𝔻 → Z →L[ℂ] Z}

/-- The holomorphy hypotheses of Step 3. -/
structure Step3Hol (Φ : W → W) (a : ∀ p, E p) (G : ∀ p, E (Φ p) → E p)
    (G' : ∀ p, E (Φ p) → E (Φ p) →L[ℝ] E p) (ι : ∀ p, E p →L[ℝ] Z) (Φc : 𝔻 → 𝔻) (ac : 𝔻 → Z)
    (Gc : Z → 𝔻 → Z) (G'c : Z → 𝔻 → Z →L[ℂ] Z) (rZ Cι : ℝ) : Prop where
  isOpen : IsOpen W
  /-- `(x,θ) ↦ (F(x,θ), θ+ω)` is the restriction of a holomorphic map -/
  hΦ : ∀ p : W, ((Φ p : W) : 𝔻) = Φc p
  hΦc : DifferentiableOn ℂ Φc W
  /-- `U^≤` is holomorphic -/
  hac : DifferentiableOn ℂ ac W
  ι_a : ∀ p : W, ι p (a p) = ac p
  /-- the identifications of the fibres with `Z` are uniformly bounded -/
  ι_bound : ∀ p, ‖ι p‖ ≤ Cι
  /-- `R⁻¹` is the restriction of a jointly holomorphic map -/
  ι_G : ∀ (p : W) (u : E (Φ p)), ‖u‖ < rZ → ι p (G p u) = Gc (ι (Φ p) u) p
  hGc : ∀ (p : W) (u : E (Φ p)), ‖u‖ < rZ →
    DifferentiableAt ℂ (fun q : Z × 𝔻 => Gc q.1 q.2) (ι (Φ p) u, (p : 𝔻))
  /-- and so is `D₁R⁻¹` -/
  ι_G' : ∀ (p : W) (u v : E (Φ p)), ‖u‖ < rZ →
    ι p (G' p u v) = G'c (ι (Φ p) u) p (ι (Φ p) v)
  hG'c : ∀ (p : W) (u : E (Φ p)), ‖u‖ < rZ →
    DifferentiableAt ℂ (fun q : Z × 𝔻 => G'c q.1 q.2) (ι (Φ p) u, (p : 𝔻))

/-- `Δ = w^σ g` read in `Z`. -/
noncomputable def scaled (w : W → ℝ) (σ : ℕ) (ι : ∀ p, E p →L[ℝ] Z) (g : ∀ p, E p) (p : W) : Z :=
  w p ^ σ • ι p (g p)

/-- The subspace of those `g` for which `Δ = w^σ g` is holomorphic on `W`. -/
noncomputable def step3HolSub (w : W → ℝ) (σ : ℕ) (ι : ∀ p, E p →L[ℝ] Z) : Submodule ℝ (lp E ∞) where
  carrier := {g | HolOn W (scaled w σ ι fun p => g p)}
  zero_mem' := by
    show HolOn W (scaled w σ ι fun p => (0 : lp E ∞) p)
    have e : (scaled w σ ι fun p => (0 : lp E ∞) p) = fun _ => (0 : Z) := by
      funext p; simp [scaled]
    rw [e]
    exact holOn_zero
  add_mem' := fun {f g} hf hg => by
    show HolOn W (scaled w σ ι fun p => (f + g) p)
    have e : (scaled w σ ι fun p => (f + g) p)
        = fun p => scaled w σ ι (fun p => f p) p + scaled w σ ι (fun p => g p) p := by
      funext p; simp [scaled]
    rw [e]
    exact HolOn.add hf hg
  smul_mem' := fun c g hg => by
    show HolOn W (scaled w σ ι fun p => (c • g) p)
    refine holOn_of_eqOn (g := fun p => (c : ℂ) • ext0 W (scaled w σ ι fun p => g p) p)
      (DifferentiableOn.const_smul hg (c : ℂ)) fun p => ?_
    rw [ext0_apply, Complex.coe_smul]
    simp [scaled, smul_comm c]

theorem mem_step3HolSub {g : lp E ∞} :
    g ∈ step3HolSub w σ ι ↔ HolOn W (scaled w σ ι fun p => g p) := Iff.rfl

/-- **The holomorphic subspace of `X_{σ,ρ}` is closed.** -/
theorem isClosed_step3HolSub [CompleteSpace Z] (hW : IsOpen W) (hρ : 0 ≤ ρ)
    (hw0 : ∀ p, 0 ≤ w p) (hwρ : ∀ p, w p ≤ ρ) (hι : ∀ p, ‖ι p‖ ≤ Cι) :
    IsClosed (step3HolSub w σ ι : Set (lp E ∞)) := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hg
  show HolOn W (scaled w σ ι fun p => g p)
  refine TendstoUniformlyOn.differentiableOn
    (F := fun n => ext0 W (scaled w σ ι fun p => u n p)) (l := atTop) ?_
    (Eventually.of_forall hu) hW
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hK : 0 ≤ ρ ^ σ * max Cι 0 := mul_nonneg (pow_nonneg hρ _) (le_max_right _ _)
  have hK1 : 0 < ρ ^ σ * max Cι 0 + 1 := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / (ρ ^ σ * max Cι 0 + 1)) (div_pos hε hK1)
  filter_upwards [eventually_ge_atTop N] with n hn θ hθ
  rw [ext0_of_mem _ _ hθ, ext0_of_mem _ _ hθ, dist_eq_norm]
  have h2 : ‖g - u n‖ < ε / (ρ ^ σ * max Cι 0 + 1) := by
    rw [← dist_eq_norm, dist_comm]
    exact hN n hn
  have e : scaled w σ ι (fun p => g p) ⟨θ, hθ⟩ - scaled w σ ι (fun p => u n p) ⟨θ, hθ⟩
      = w ⟨θ, hθ⟩ ^ σ • ι ⟨θ, hθ⟩ ((g - u n) ⟨θ, hθ⟩) := by
    simp [scaled, smul_sub]
  rw [e, norm_smul, Real.norm_of_nonneg (pow_nonneg (hw0 _) _)]
  have h3 : ‖ι ⟨θ, hθ⟩ ((g - u n) ⟨θ, hθ⟩)‖ ≤ max Cι 0 * ‖g - u n‖ :=
    ((ι ⟨θ, hθ⟩).le_opNorm _).trans (mul_le_mul ((hι _).trans (le_max_left _ _))
      (lp_norm_apply_le (g - u n) ⟨θ, hθ⟩) (norm_nonneg _) (le_max_right _ _))
  have h4 : w ⟨θ, hθ⟩ ^ σ ≤ ρ ^ σ := pow_le_pow_left₀ (hw0 _) (hwρ _) σ
  have h5 : w ⟨θ, hθ⟩ ^ σ * ‖ι ⟨θ, hθ⟩ ((g - u n) ⟨θ, hθ⟩)‖
      ≤ ρ ^ σ * (max Cι 0 * ‖g - u n‖) :=
    mul_le_mul h4 h3 (norm_nonneg _) (pow_nonneg hρ _)
  have h6 : ‖g - u n‖ * (ρ ^ σ * max Cι 0 + 1) < ε := (lt_div_iff₀ hK1).mp h2
  nlinarith [norm_nonneg (g - u n)]


section Main

variable [CompleteSpace Z] [∀ p, CompleteSpace (E p)]
  (A : Step3Hol Φ a G G' ι Φc ac Gc G'c rZ Cι)
  (S : Step3Hyp Φ w σ a Rm G G' ρ βh αt L0 L1 L2 Cr CU rZ)

include A in
theorem Step3Hol.mapsTo : MapsTo Φc W W := fun q hq => by
  rw [← A.hΦ ⟨q, hq⟩]
  exact (Φ ⟨q, hq⟩).2

include A in
theorem Step3Hol.ι_arg (w : W → ℝ) (σ : ℕ) (p : W) (u : E (Φ p)) :
    ι (Φ p) (a (Φ p) + w (Φ p) ^ σ • u) = ac (Φc p) + w (Φ p) ^ σ • ι (Φ p) u := by
  rw [map_add, map_smul, A.ι_a, A.hΦ]

include A in
theorem Step3Hol.inner_differentiableAt {Δ : W → Z} (hΔ : HolOn W Δ) (p : W) :
    DifferentiableAt ℂ (fun q : 𝔻 => (ac (Φc q) + ext0 W Δ (Φc q), q)) p :=
  ((((A.hac.comp A.hΦc A.mapsTo) p p.2).differentiableAt (A.isOpen.mem_nhds p.2)).add
    (((DifferentiableOn.comp hΔ A.hΦc A.mapsTo) p p.2).differentiableAt
      (A.isOpen.mem_nhds p.2))).prodMk differentiableAt_id

include S in
omit [∀ p, CompleteSpace (E p)] [CompleteSpace Z] in
/-- At points of zero weight (`x = 0`) the weight of the image vanishes and `U^≤` is a fixed
point. -/
theorem step3_zero_weight (p : W) (h0 : w p ^ σ = 0) :
    w (Φ p) ^ σ = 0 ∧ a p = G p (a (Φ p)) := by
  have hc : w (Φ p) ^ σ = 0 :=
    le_antisymm (by have := S.cW_le p; rw [h0, mul_zero] at this; exact this) (S.cW_nonneg p)
  refine ⟨hc, ?_⟩
  have h2 := S.H_zero_pointwise p
  rw [pow_succ, h0, zero_mul, mul_zero] at h2
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

include A S in
/-- **`𝓗` preserves holomorphy.** -/
theorem step3H_mem_holSub {g : lp E ∞} (hgM : ‖g‖ < step3M σ ρ rZ)
    (hg : g ∈ step3HolSub w σ ι) : step3H Φ w σ a G g ∈ step3HolSub w σ ι := by
  have hg' : HolOn W (scaled w σ ι fun p => g p) := hg
  have happ : ∀ p, step3H Φ w σ a G g p = g p - step3N Φ w σ a G p (g (Φ p)) := fun p => by
    show g p - lpNem Φ (step3N Φ w σ a G) g p = _
    rw [lpNem_apply S.N_hasFDerivAt S.N_lip S.N'_zero_le S.N_zero_le S.M_pos S.nu_pos.le hgM]
  have hgu : ∀ p, ‖g (Φ p)‖ < step3M σ ρ rZ := fun p =>
    lt_of_le_of_lt (lp_norm_apply_le g _) hgM
  have key : ∀ p : W, scaled w σ ι (fun p => step3H Φ w σ a G g p) p
      = scaled w σ ι (fun p => g p) p
        - (Gc (ac (Φc p) + scaled w σ ι (fun p => g p) (Φ p)) p - ac p) := by
    intro p
    have harg := S.arg_lt p (hgu p)
    have hGι := A.ι_G p _ harg
    rw [A.ι_arg w σ p] at hGι
    by_cases h0 : w p ^ σ = 0
    · obtain ⟨hc, hap⟩ := step3_zero_weight S p h0
      have e1 : scaled w σ ι (fun p => g p) (Φ p) = 0 := by simp [scaled, hc]
      have e2 : Gc (ac (Φc p)) p = ac p := by
        have h := A.ι_G p _ (S.a_lt p)
        rw [← hap, A.ι_a, A.ι_a, A.hΦ] at h
        exact h.symm
      rw [e1, add_zero, e2]
      simp [scaled, h0]
    · simp only [scaled]
      rw [happ, step3N, map_sub, map_smul, smul_sub, smul_smul, mul_inv_cancel₀ h0, one_smul,
        map_sub, hGι, A.ι_a]
  refine holOn_of_eqOn (g := fun q => ext0 W (scaled w σ ι fun p => g p) q
    - (Gc (ac (Φc q) + ext0 W (scaled w σ ι fun p => g p) (Φc q)) q - ac q)) ?_ fun p => ?_
  · refine DifferentiableOn.sub hg' (DifferentiableOn.sub ?_ A.hac)
    intro q hq
    have hΦq : Φc q = ((Φ ⟨q, hq⟩ : W) : 𝔻) := (A.hΦ ⟨q, hq⟩).symm
    have hpt : (ac (Φc q) + ext0 W (scaled w σ ι fun p => g p) (Φc q), q)
        = (ι (Φ ⟨q, hq⟩) (a (Φ ⟨q, hq⟩) + w (Φ ⟨q, hq⟩) ^ σ • g (Φ ⟨q, hq⟩)), q) := by
      rw [A.ι_arg w σ ⟨q, hq⟩]
      show (ac (Φc q) + _, q) = (ac (Φc q) + _, q)
      rw [hΦq, ext0_apply]
      rfl
    have hG := A.hGc ⟨q, hq⟩ _ (S.arg_lt ⟨q, hq⟩ (hgu _))
    rw [← hpt] at hG
    exact (DifferentiableAt.comp q (g := fun r : Z × 𝔻 => Gc r.1 r.2)
      (f := fun q => (ac (Φc q) + ext0 W (scaled w σ ι fun p => g p) (Φc q), q)) hG
      (A.inner_differentiableAt hg' ⟨q, hq⟩)).differentiableWithinAt
  · show _ = scaled w σ ι (fun p => step3H Φ w σ a G g p) p
    rw [key, ← A.hΦ p, ext0_apply, ext0_apply]

include A S in
/-- **`D𝓗(g)` preserves holomorphy.** -/
theorem step3DH_mem_holSub {g κ : lp E ∞} (hgM : ‖g‖ < step3M σ ρ rZ)
    (hg : g ∈ step3HolSub w σ ι) (hκ : κ ∈ step3HolSub w σ ι) :
    step3DH Φ w σ a G' g κ ∈ step3HolSub w σ ι := by
  have hg' : HolOn W (scaled w σ ι fun p => g p) := hg
  have hκ' : HolOn W (scaled w σ ι fun p => κ p) := hκ
  have hb := nem_deriv_bound (ψ := Φ) (N' := step3N' Φ w σ a G') S.N_lip S.N'_zero_le S.M_pos
    S.nu_pos.le hgM
  have happ : ∀ p, step3DH Φ w σ a G' g κ p
      = κ p - step3N' Φ w σ a G' p (g (Φ p)) (κ (Φ p)) := fun p => by
    show κ p - lpComp Φ _ κ p = _
    congr 1
    exact lpComp_apply hb κ p
  have hgu : ∀ p, ‖g (Φ p)‖ < step3M σ ρ rZ := fun p =>
    lt_of_le_of_lt (lp_norm_apply_le g _) hgM
  have key : ∀ p : W, scaled w σ ι (fun p => step3DH Φ w σ a G' g κ p) p
      = scaled w σ ι (fun p => κ p) p
        - G'c (ac (Φc p) + scaled w σ ι (fun p => g p) (Φ p)) p
            (scaled w σ ι (fun p => κ p) (Φ p)) := by
    intro p
    have harg := S.arg_lt p (hgu p)
    by_cases h0 : w p ^ σ = 0
    · obtain ⟨hc, -⟩ := step3_zero_weight S p h0
      simp [scaled, h0, hc]
    · simp only [scaled]
      rw [happ, step3N', smul_apply, map_sub, map_smul, smul_sub, smul_smul,
        ← mul_assoc, mul_inv_cancel₀ h0, one_mul, A.ι_G' p _ _ harg, A.ι_arg w σ p,
        ContinuousLinearMap.map_smul_of_tower]
  refine holOn_of_eqOn (g := fun q => ext0 W (scaled w σ ι fun p => κ p) q
    - G'c (ac (Φc q) + ext0 W (scaled w σ ι fun p => g p) (Φc q)) q
        (ext0 W (scaled w σ ι fun p => κ p) (Φc q))) ?_ fun p => ?_
  · refine DifferentiableOn.sub hκ' (DifferentiableOn.clm_apply ?_
      (DifferentiableOn.comp hκ' A.hΦc A.mapsTo))
    intro q hq
    have hΦq : Φc q = ((Φ ⟨q, hq⟩ : W) : 𝔻) := (A.hΦ ⟨q, hq⟩).symm
    have hpt : (ac (Φc q) + ext0 W (scaled w σ ι fun p => g p) (Φc q), q)
        = (ι (Φ ⟨q, hq⟩) (a (Φ ⟨q, hq⟩) + w (Φ ⟨q, hq⟩) ^ σ • g (Φ ⟨q, hq⟩)), q) := by
      rw [A.ι_arg w σ ⟨q, hq⟩]
      show (ac (Φc q) + _, q) = (ac (Φc q) + _, q)
      rw [hΦq, ext0_apply]
      rfl
    have hG := A.hG'c ⟨q, hq⟩ _ (S.arg_lt ⟨q, hq⟩ (hgu _))
    rw [← hpt] at hG
    exact (DifferentiableAt.comp q (g := fun r : Z × 𝔻 => G'c r.1 r.2)
      (f := fun q => (ac (Φc q) + ext0 W (scaled w σ ι fun p => g p) (Φc q), q)) hG
      (A.inner_differentiableAt hg' ⟨q, hq⟩)).differentiableWithinAt
  · show _ = scaled w σ ι (fun p => step3DH Φ w σ a G' g κ p) p
    rw [key, ← A.hΦ p, ext0_apply, ext0_apply, ext0_apply]

include A S in
/-- **`D𝓗(0)⁻¹` preserves holomorphy** (the Neumann series converges in the closed holomorphic
subspace). -/
theorem step3_inverse_mem_holSub (hq : step3q σ ρ βh αt L1 CU < 1)
    (L : lp E ∞ ≃L[ℝ] lp E ∞) (hL : (L : lp E ∞ →L[ℝ] lp E ∞) = step3DH Φ w σ a G' 0)
    {y : lp E ∞} (hy : y ∈ step3HolSub w σ ι) : L.symm y ∈ step3HolSub w σ ι := by
  set H0 := step3H0 Φ w σ a G' with hH0def
  have hq0 := S.q_nonneg
  have h0M : ‖(0 : lp E ∞)‖ < step3M σ ρ rZ := by simpa using S.M_pos
  have hDH : ∀ κ : lp E ∞, step3DH Φ w σ a G' 0 κ = κ - H0 κ := fun κ => rfl
  have hH0 : ∀ κ ∈ step3HolSub w σ ι, H0 κ ∈ step3HolSub w σ ι := fun κ hκ => by
    have h := sub_mem hκ (step3DH_mem_holSub A S h0M (zero_mem _) hκ)
    rwa [hDH, sub_sub_cancel] at h
  set x := L.symm y with hx
  have hxy : x = y + H0 x := by
    have h : step3DH Φ w σ a G' 0 x = y := by
      rw [← hL]
      exact L.apply_symm_apply y
    rw [hDH] at h
    rw [← h]
    abel
  let s : ℕ → lp E ∞ := fun n => Nat.rec 0 (fun _ t => y + H0 t) n
  have hs_succ : ∀ n, s (n + 1) = y + H0 (s n) := fun n => rfl
  have hs_mem : ∀ n, s n ∈ step3HolSub w σ ι := by
    intro n
    induction n with
    | zero => exact zero_mem _
    | succ n ih => rw [hs_succ]; exact add_mem hy (hH0 _ ih)
  have hdiff : ∀ n, x - s n = H0^[n] x := by
    intro n
    induction n with
    | zero => show x - 0 = x; simp
    | succ n ih =>
      rw [hs_succ, Function.iterate_succ_apply', ← ih, map_sub]
      nth_rewrite 1 [hxy]
      abel
  have hnorm : ∀ n, ‖H0^[n] x‖ ≤ step3q σ ρ βh αt L1 CU ^ n * ‖x‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc ‖H0 (H0^[n] x)‖ ≤ ‖H0‖ * ‖H0^[n] x‖ := H0.le_opNorm _
        _ ≤ step3q σ ρ βh αt L1 CU * (step3q σ ρ βh αt L1 CU ^ n * ‖x‖) :=
          mul_le_mul (step3_H0_norm_le S) ih (norm_nonneg _) hq0
        _ = _ := by ring
  have htend : Tendsto s atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const ‖x‖)
    rw [norm_sub_rev, hdiff]
    exact hnorm n
  exact (isClosed_step3HolSub A.isOpen S.ρ_pos.le S.w_nonneg S.w_le A.ι_bound).mem_of_tendsto
    htend (Eventually.of_forall hs_mem)

include A S in
/-- **Every root of `𝓗` in the Kantorovich uniqueness region lies in the holomorphic subspace.** -/
theorem step3_zero_mem_holSub (hq : step3q σ ρ βh αt L1 CU < 1)
    (hh : step3lam σ ρ βh αt L0 L1 Cr CU * step3mu σ ρ βh αt L1 CU * step3nu σ ρ βh L2 < 1 / 2)
    (hM : 2 * step3lam σ ρ βh αt L0 L1 Cr CU < step3M σ ρ rZ) {g : lp E ∞}
    (hg : g ∈ closedBall (0 : lp E ∞) (rhoMinus (step3lam σ ρ βh αt L0 L1 Cr CU)
        (step3mu σ ρ βh αt L1 CU) (step3nu σ ρ βh L2)) ∨
      g ∈ ball (0 : lp E ∞) (step3M σ ρ rZ) ∩ ball (0 : lp E ∞)
        (rhoPlus (step3lam σ ρ βh αt L0 L1 Cr CU) (step3mu σ ρ βh αt L1 CU)
          (step3nu σ ρ βh L2)))
    (hT : step3H Φ w σ a G g = 0) : g ∈ step3HolSub w σ ι := by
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
  exact kantorovich_zero_mem_subspace (T := step3H Φ w σ a G) (T' := step3DH Φ w σ a G') hΩ
    isOpen_ball (fun x hx => step3_H_hasFDerivAt S (mem_ball_zero_iff.mp hx))
    (mem_ball_self S.M_pos) L hL hmu hnu h1 hLsymm
    (fun x hx y hy => step3_DH_lipschitz S (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy))
    hh.le hball (step3HolSub w σ ι) (step3HolSub w σ ι)
    (isClosed_step3HolSub A.isOpen S.ρ_pos.le S.w_nonneg S.w_le A.ι_bound) (zero_mem _)
    (fun x hx hxH => step3H_mem_holSub A S (mem_ball_zero_iff.mp hx) hxH)
    (fun x hx hxH v hv => step3DH_mem_holSub A S (mem_ball_zero_iff.mp hx) hxH hv)
    (fun y hy => step3_inverse_mem_holSub A S hq L hL hy) hg hT

include A S in
/-- **Step 3, analyticity.** Every solution `Δ` of `U^≤ + Δ = R⁻¹(U^≤∘F + Δ∘F)` with
`|Δ(x,θ)| ≤ ρ₋ |x|^σ`, or with `|Δ(x,θ)| ≤ M' |x|^σ` for some `M' < min(M, ρ₊)`, is holomorphic
on `W`. -/
theorem step3_solution_holOn (hq : step3q σ ρ βh αt L1 CU < 1)
    (hh : step3lam σ ρ βh αt L0 L1 Cr CU * step3mu σ ρ βh αt L1 CU * step3nu σ ρ βh L2 < 1 / 2)
    (hM : 2 * step3lam σ ρ βh αt L0 L1 Cr CU < step3M σ ρ rZ) {Δ : ∀ p, E p}
    (hbd : (∀ p, ‖Δ p‖ ≤ rhoMinus (step3lam σ ρ βh αt L0 L1 Cr CU) (step3mu σ ρ βh αt L1 CU)
        (step3nu σ ρ βh L2) * w p ^ σ) ∨
      ∃ M', M' < step3M σ ρ rZ ∧
        M' < rhoPlus (step3lam σ ρ βh αt L0 L1 Cr CU) (step3mu σ ρ βh αt L1 CU)
          (step3nu σ ρ βh L2) ∧ ∀ p, ‖Δ p‖ ≤ M' * w p ^ σ)
    (hroot : ∀ p, a p + Δ p = G p (a (Φ p) + Δ (Φ p))) :
    HolOn W (fun p => ι p (Δ p)) := by
  set mu := step3mu σ ρ βh αt L1 CU with hmudef
  set lam := step3lam σ ρ βh αt L0 L1 Cr CU with hlamdef
  set nu := step3nu σ ρ βh L2 with hnudef
  set M := step3M σ ρ rZ with hMdef
  have hmu : 0 < mu := inv_pos.mpr (by linarith)
  have hnu : 0 < nu := S.nu_pos
  have hlam : 0 ≤ lam :=
    mul_nonneg hmu.le (mul_nonneg (mul_nonneg S.L0_nonneg S.Cr_nonneg) S.ρ_pos.le)
  have hρle : rhoMinus lam mu nu ≤ 2 * lam := rhoMinus_le_two_mul hlam hmu hnu hh.le
  have hρplus : 0 < rhoPlus lam mu nu :=
    lt_of_lt_of_le (by have := mul_pos hmu hnu; positivity) (one_div_le_rhoPlus hmu hnu)
  -- a common bound `‖Δ p‖ ≤ Mb w^σ` with `0 ≤ Mb < M`
  obtain ⟨Mb, hMb0, hMbM, hΔb, hcase⟩ : ∃ Mb : ℝ, 0 ≤ Mb ∧ Mb < M ∧
      (∀ p, ‖Δ p‖ ≤ Mb * w p ^ σ) ∧ (Mb ≤ rhoMinus lam mu nu ∨ Mb < rhoPlus lam mu nu) := by
    rcases hbd with h | ⟨M', h1, h2, h3⟩
    · exact ⟨_, rhoMinus_nonneg hlam hmu hnu, lt_of_le_of_lt hρle hM, h, Or.inl le_rfl⟩
    · refine ⟨max M' 0, le_max_right _ _, max_lt h1 S.M_pos, fun p => (h3 p).trans ?_,
        Or.inr (max_lt h2 hρplus)⟩
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (S.w_nonneg _) _)
  have hbound : ∀ p, ‖(w p ^ σ)⁻¹ • Δ p‖ ≤ Mb := by
    intro p
    rw [norm_smul, Real.norm_of_nonneg (S.sW_nonneg p)]
    by_cases h0 : w p ^ σ = 0
    · rw [h0, inv_zero, zero_mul]; exact hMb0
    · have hpos : 0 < w p ^ σ := lt_of_le_of_ne (pow_nonneg (S.w_nonneg _) _) (Ne.symm h0)
      rw [inv_mul_le_iff₀ hpos, mul_comm]
      exact hΔb p
  have hΔzero : ∀ p, w p ^ σ = 0 → Δ p = 0 := by
    intro p h0
    have := hΔb p
    rw [h0, mul_zero] at this
    exact norm_le_zero_iff.mp this
  set g : lp E ∞ := lpOfFun fun p => (w p ^ σ)⁻¹ • Δ p with hg
  have hgapply : ∀ p, g p = (w p ^ σ)⁻¹ • Δ p := lpOfFun_apply hbound
  have hgnorm : ‖g‖ ≤ Mb := norm_lpOfFun_le hMb0 hbound
  have hgM : ‖g‖ < M := lt_of_le_of_lt hgnorm hMbM
  have hback : ∀ p, w p ^ σ • g p = Δ p := by
    intro p
    rw [hgapply]
    by_cases h0 : w p ^ σ = 0
    · rw [hΔzero p h0, smul_zero, smul_zero]
    · rw [smul_inv_smul₀ h0]
  have hTg : step3H Φ w σ a G g = 0 := by
    rw [step3H_eq_zero_iff S hgM]
    intro p
    unfold step3N
    rw [hback (Φ p), ← hroot p, add_sub_cancel_left, hgapply]
  have hmem : g ∈ step3HolSub w σ ι := by
    refine step3_zero_mem_holSub A S hq hh hM ?_ hTg
    rcases hcase with h | h
    · exact Or.inl (mem_closedBall_zero_iff.mpr (hgnorm.trans h))
    · exact Or.inr ⟨mem_ball_zero_iff.mpr hgM, mem_ball_zero_iff.mpr (lt_of_le_of_lt hgnorm h)⟩
  have e : (scaled w σ ι fun p => g p) = fun p => ι p (Δ p) := by
    funext p
    show w p ^ σ • ι p (g p) = _
    rw [← map_smul, hback]
  rw [← e]
  exact hmem

include A S in
/-- **Step 3 (d) with analyticity: existence, uniqueness and holomorphy of `U^>`.** In addition to
the conclusions of `step3_exists_unique`, the solution `Δ = U^>` is holomorphic on `W` (and so is
every solution in the uniqueness class, by `step3_solution_holOn`). -/
theorem step3_exists_unique_holOn (hq : step3q σ ρ βh αt L1 CU < 1)
    (hh : step3lam σ ρ βh αt L0 L1 Cr CU * step3mu σ ρ βh αt L1 CU * step3nu σ ρ βh L2 < 1 / 2)
    (hM : 2 * step3lam σ ρ βh αt L0 L1 Cr CU < step3M σ ρ rZ) :
    ∃ Δ : ∀ p, E p,
      (∀ p, ‖Δ p‖ ≤ rhoMinus (step3lam σ ρ βh αt L0 L1 Cr CU) (step3mu σ ρ βh αt L1 CU)
        (step3nu σ ρ βh L2) * w p ^ σ) ∧
      (∀ p, a p + Δ p = G p (a (Φ p) + Δ (Φ p))) ∧
      (∀ p, Rm p (a p + Δ p) = a (Φ p) + Δ (Φ p)) ∧
      HolOn W (fun p => ι p (Δ p)) ∧
      ∀ Δ' : ∀ p, E p,
        (∃ M', M' < step3M σ ρ rZ ∧
          M' < rhoPlus (step3lam σ ρ βh αt L0 L1 Cr CU) (step3mu σ ρ βh αt L1 CU)
            (step3nu σ ρ βh L2) ∧ ∀ p, ‖Δ' p‖ ≤ M' * w p ^ σ) →
        (∀ p, a p + Δ' p = G p (a (Φ p) + Δ' (Φ p))) → Δ' = Δ := by
  obtain ⟨Δ, h1, h2, h3, h4⟩ := step3_exists_unique S hq hh hM
  exact ⟨Δ, h1, h2, h3, step3_solution_holOn A S hq hh hM (Or.inl h1) h2, h4⟩

end Main

end Step3

end QPFoliation
