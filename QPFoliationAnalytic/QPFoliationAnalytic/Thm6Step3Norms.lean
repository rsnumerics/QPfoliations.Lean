import QPFoliationAnalytic.Thm6Step3Poly
import QPFoliationAnalytic.Thm6Step3Fibre
import QPFoliationAnalytic.StripDichotomySeq

/-!
# Step 3 in the setting of Theorem 7: rates, adapted norms and the domain `D_ρ`
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace QPFoliation

open Set Metric Filter Topology Asymptotics

/-! ## Choice of the rates -/

/-- Step 0: since `s > ℶ`, there are `α̃ < α_min` and `β̂ ∈ (β_m, 1)` with `β̂^s < α̃`. -/
theorem exists_rates {amin bm : ℝ} (ha : 0 < amin) (hab : amin ≤ bm) (hb : bm < 1) {s : ℕ}
    (hs : beth amin bm < s) :
    ∃ αt βh : ℝ, 0 < αt ∧ αt < amin ∧ bm < βh ∧ βh < 1 ∧ αt⁻¹ * βh ^ s < 1 := by
  have hb0 : 0 < bm := ha.trans_le hab
  have h1 : bm ^ s < amin := by
    have := (step2_iff ha hb0 hb s).mpr hs
    rwa [inv_mul_lt_iff₀ ha, mul_one] at this
  set αt := (bm ^ s + amin) / 2 with hαt
  have hαt0 : 0 < αt := by have := pow_pos hb0 s; positivity
  have h2 : bm ^ s < αt := by rw [hαt]; linarith
  have e1 : ∀ᶠ x in 𝓝[>] bm, x ^ s < αt :=
    nhdsWithin_le_nhds ((continuous_pow s).continuousAt.eventually (gt_mem_nhds h2))
  have e2 : ∀ᶠ x in 𝓝[>] bm, x < 1 := nhdsWithin_le_nhds (gt_mem_nhds hb)
  have e3 : ∀ᶠ x in 𝓝[>] bm, bm < x := self_mem_nhdsWithin
  obtain ⟨βh, h3, h4, h5⟩ := (e1.and (e2.and e3)).exists
  refine ⟨αt, βh, hαt0, by rw [hαt]; linarith, h5, h4, ?_⟩
  rwa [inv_mul_lt_iff₀ hαt0, mul_one]

/-! ## Adapted norms with bounds on an invariant set -/

section OnSet

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {τ : Θ → Θ}
  {A : Θ → X →L[ℂ] X} {S : Set Θ} {bt b' C : ℝ} {K : ℕ}

theorem adaptedNorm_comap {Θ' : Type*} (τ' : Θ' → Θ') (φ : Θ' → Θ)
    (hφ : ∀ θ', φ (τ' θ') = τ (φ θ')) (θ' : Θ') (x : X) :
    adaptedNorm τ' (fun θ' => A (φ θ')) bt K θ' x = adaptedNorm τ A bt K (φ θ') x := by
  unfold adaptedNorm
  simp only [propagator_comap_x τ τ' φ hφ]

theorem adaptedNorm_le_on (hS : ∀ θ ∈ S, τ θ ∈ S) (hb' : 0 ≤ b') (hbt : 0 < bt) (hlt : b' ≤ bt)
    (hΦ : ∀ θ ∈ S, ∀ k, ‖propagator τ A θ k‖ ≤ C * b' ^ k) {θ : Θ} (hθ : θ ∈ S) (x : X) :
    adaptedNorm τ A bt K θ x ≤ C * ‖x‖ := by
  let τ' : S → S := fun θ => ⟨τ θ, hS θ θ.2⟩
  have := adaptedNorm_le (τ := τ') (A := fun θ : S => A θ) (K := K) hb' hbt hlt
    (fun θ k => by
      rw [propagator_comap_x τ τ' Subtype.val (fun _ => rfl)]
      exact hΦ θ θ.2 k) ⟨θ, hθ⟩ x
  rwa [adaptedNorm_comap τ' Subtype.val (fun _ => rfl)] at this

theorem adaptedNorm_contraction_on (hS : ∀ θ ∈ S, τ θ ∈ S) (hb' : 0 ≤ b') (hbt : 0 < bt)
    (hΦ : ∀ θ ∈ S, ∀ k, ‖propagator τ A θ k‖ ≤ C * b' ^ k) (hK : C * (b' / bt) ^ (K + 1) ≤ 1)
    {θ : Θ} (hθ : θ ∈ S) (x : X) :
    adaptedNorm τ A bt K (τ θ) (A θ x) ≤ bt * adaptedNorm τ A bt K θ x := by
  let τ' : S → S := fun θ => ⟨τ θ, hS θ θ.2⟩
  have := adaptedNorm_contraction (τ := τ') (A := fun θ : S => A θ) (K := K) hb' hbt
    (fun θ k => by
      rw [propagator_comap_x τ τ' Subtype.val (fun _ => rfl)]
      exact hΦ θ θ.2 k) hK ⟨θ, hθ⟩ x
  rwa [adaptedNorm_comap τ' Subtype.val (fun _ => rfl),
    adaptedNorm_comap τ' Subtype.val (fun _ => rfl)] at this

theorem adaptedNorm_zero (θ : Θ) : adaptedNorm τ A bt K θ (0 : X) = 0 := by
  unfold adaptedNorm
  refine le_antisymm (Finset.sup'_le _ _ fun k _ => by simp) ?_
  have := Finset.le_sup' (fun k => (bt ^ k)⁻¹ * ‖propagator τ A θ k (0 : X)‖)
    (show 0 ∈ Finset.range (K + 1) by simp)
  simpa using this

theorem adaptedNorm_nonneg (θ : Θ) (x : X) : 0 ≤ adaptedNorm τ A bt K θ x :=
  (norm_nonneg _).trans (norm_le_adaptedNorm θ x)

theorem continuousOn_propagator [TopologicalSpace Θ] (hS : ∀ θ ∈ S, τ θ ∈ S)
    (hτ : ContinuousOn τ S) (hA : ContinuousOn A S) (k : ℕ) :
    ContinuousOn (fun θ => propagator τ A θ k) S := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    have h1 : ContinuousOn (fun θ => propagator τ A (τ θ) k) S := ih.comp hτ hS
    exact h1.clm_comp hA

/-- The adapted norm is jointly continuous. -/
theorem continuousOn_adaptedNorm [TopologicalSpace Θ] (hS : ∀ θ ∈ S, τ θ ∈ S)
    (hτ : ContinuousOn τ S) (hA : ContinuousOn A S) :
    ContinuousOn (fun q : X × Θ => adaptedNorm τ A bt K q.2 q.1) (univ ×ˢ S) := by
  unfold adaptedNorm
  refine ContinuousOn.finset_sup'_apply _ fun k _ => ?_
  have h1 : ContinuousOn (fun q : X × Θ => propagator τ A q.2 k) (univ ×ˢ S) :=
    (continuousOn_propagator hS hτ hA k).comp continuousOn_snd fun q hq => hq.2
  exact continuousOn_const.mul (h1.clm_apply continuousOn_fst).norm

end OnSet

/-! ## The setting of Theorem 7 -/

section Setting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
  [∀ i, CompleteSpace (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

/-- The linearised map `A(θ) = diag(Λ_i(θ))`. -/
def stA (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (θ : E) : (∀ i, Xb i) →L[ℂ] (∀ i, Xb i) :=
  blockDiag fun i => Λ i θ

/-- The adapted norm `|x|_θ` on the state space. -/
noncomputable def stNorm (ω : E) (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (bt : ℝ) (K : ℕ) (θ : E)
    (x : ∀ i, Xb i) : ℝ :=
  adaptedNorm (fun θ => θ + ω) (stA Λ) bt K θ x

/-- The cocycle `θ ↦ R¹(θ-ω)⁻¹`. -/
def lfB (ω : E) (Λinv : ∀ i, E → Xb i →L[ℂ] Xb i) (I : Finset ι) (θ : E) :
    LeafSp Xb I →L[ℂ] LeafSp Xb I :=
  leafDiag I fun i => Λinv i (θ - ω)

/-- The adapted norm `|z|_θ` on the leaf space. -/
noncomputable def lfNorm (ω : E) (Λinv : ∀ i, E → Xb i →L[ℂ] Xb i) (I : Finset ι) (αt : ℝ)
    (K : ℕ) (θ : E) (z : LeafSp Xb I) : ℝ :=
  adaptedNorm (fun θ => θ - ω) (lfB ω Λinv I) αt⁻¹ K θ z

namespace Thm6Hyp

variable (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF)
include H

theorem shift' {θ : E} (hθ : θ ∈ S) : θ + ω ∈ S := (H.shift θ).mp hθ

theorem shift_sub {θ : E} (hθ : θ ∈ S) : θ - ω ∈ S := (H.shift _).mpr (by simpa using hθ)

theorem amin_le_bm : amin ≤ bm := by
  obtain ⟨i, hi, rfl⟩ := H.amin_attained
  exact (H.α_le_β i).trans (H.β_le i)

theorem bm_pos : 0 < bm := H.amin_pos.trans_le H.amin_le_bm

/-- (ED-straight-bound) for the whole state space. -/
theorem st_bound {βp : ℝ} (hβp : bm < βp) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ θ ∈ S, ∀ k, ‖propagator (fun θ => θ + ω) (stA Λ) θ k‖ ≤ Cs * βp ^ k := by
  choose C hC using fun i => H.straight i βp (lt_of_le_of_lt (H.β_le i) hβp)
  have hβ0 : 0 < βp := H.bm_pos.trans hβp
  refine ⟨1 + ∑ i, |C i|, by
    have : 0 ≤ ∑ i, |C i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith, fun θ hθ k => ?_⟩
  have hsum : 0 ≤ ∑ i, |C i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  unfold stA
  rw [propagator_blockDiag]
  refine norm_blockDiag_le (by positivity) fun i => ?_
  refine (hC i θ hθ k).trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hβ0 k).le)
  have : |C i| ≤ ∑ i, |C i| := Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i)
  linarith [le_abs_self (C i)]

/-- (ED-inverse-bound) for the leaf space. -/
theorem lf_bound {αp : ℝ} (h0 : 0 < αp) (hαp : αp < amin) :
    ∃ Cz : ℝ, 1 ≤ Cz ∧ ∀ θ ∈ S, ∀ k,
      ‖propagator (fun θ => θ - ω) (lfB ω Λinv I) θ k‖ ≤ Cz * αp⁻¹ ^ k := by
  have hαi : ∀ i ∈ I, 0 < α i := fun i hi => H.amin_pos.trans_le (H.amin_le i hi)
  have hex : ∀ i : ι, ∃ C : ℝ, i ∈ I → ∀ θ ∈ S, ∀ k,
      ‖propagator (fun θ => θ - ω) (fun θ => Λinv i (θ - ω)) θ k‖ ≤ C * (αp ^ k)⁻¹ := fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨C, hC⟩ := H.inverse i (hαi i hi) αp h0 (hαp.trans_le (H.amin_le i hi))
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose C hC using hex
  have hsum : 0 ≤ ∑ i, |C i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 + ∑ i, |C i|, by linarith, fun θ hθ k => ?_⟩
  unfold lfB
  rw [propagator_leafDiag I (fun θ => θ - ω) (fun i θ => Λinv i (θ - ω))]
  refine norm_leafDiag_le (by positivity) fun i hi => ?_
  rw [inv_pow]
  refine (hC i hi θ hθ k).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have : |C i| ≤ ∑ i, |C i| := Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i)
  linarith [le_abs_self (C i)]

/-- `R¹(θ)⁻¹` is uniformly bounded. -/
theorem Li_bound : ∃ CLi : ℝ, 0 < CLi ∧ ∀ θ ∈ S, ‖leafDiag I fun i => Λinv i θ‖ ≤ CLi := by
  have h0 : 0 < amin / 2 := half_pos H.amin_pos
  obtain ⟨Cz, hCz, hb⟩ := H.lf_bound h0 (half_lt_self H.amin_pos)
  refine ⟨Cz * (amin / 2)⁻¹, by positivity, fun θ hθ => ?_⟩
  have := hb (θ + ω) (H.shift' hθ) 1
  simpa [propagator, lfB] using this

/-- The linearisation `θ ↦ A(θ)` is holomorphic. -/
theorem stA_holo : DifferentiableOn ℂ (stA Λ) S := by
  have hopen : IsOpen (ball (0 : ∀ i, Xb i) r ×ˢ S) := isOpen_ball.prod H.isOpen
  have hg := holo_fderiv_differentiableOn hopen H.F_holo
  have h1 : DifferentiableOn ℂ (fun θ : E => ((0 : ∀ i, Xb i), θ)) S :=
    ((differentiable_const _).prodMk differentiable_id).differentiableOn
  have h2 : DifferentiableOn ℂ (fun θ : E =>
      fderiv ℂ (fun p : (∀ i, Xb i) × E => F p.1 p.2) (0, θ)) S :=
    hg.comp h1 fun θ hθ => ⟨mem_ball_self H.r_pos, hθ⟩
  have h3 : DifferentiableOn ℂ (fun θ : E =>
      (fderiv ℂ (fun p : (∀ i, Xb i) × E => F p.1 p.2) (0, θ)).comp
        (ContinuousLinearMap.inl ℂ (∀ i, Xb i) E)) S :=
    h2.clm_comp (differentiableOn_const _)
  refine h3.congr fun θ hθ => ?_
  have hp : ((0 : ∀ i, Xb i), θ) ∈ ball (0 : ∀ i, Xb i) r ×ˢ S := ⟨mem_ball_self H.r_pos, hθ⟩
  have h4 : HasFDerivAt (fun p : (∀ i, Xb i) × E => F p.1 p.2)
      (fderiv ℂ (fun p : (∀ i, Xb i) × E => F p.1 p.2) (0, θ)) (0, θ) :=
    ((H.F_holo _ hp).differentiableAt (hopen.mem_nhds hp)).hasFDerivAt
  have h5 : HasFDerivAt (fun x : ∀ i, Xb i => (x, θ)) (ContinuousLinearMap.inl ℂ (∀ i, Xb i) E) 0 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const θ _)
  exact (H.F_deriv θ hθ).unique
    (HasFDerivAt.comp (g := fun p : (∀ i, Xb i) × E => F p.1 p.2) 0 h4 h5)

/-- Uniform second order bound for `F`: `|F(x,θ) - A(θ)x| ≤ K_F |x|²`. -/
theorem F_taylor {θ : E} (hθ : θ ∈ S) {x : ∀ i, Xb i} (hx : ‖x‖ < r / 2) :
    ‖F x θ - stA Λ θ x‖ ≤ 16 * |MF| / r ^ 2 * ‖x‖ ^ 2 := by
  have hd : DifferentiableOn ℂ (fun x => F x θ) (ball 0 r) := by
    have h1 : DifferentiableOn ℂ (fun x : ∀ i, Xb i => (x, θ)) (ball 0 r) :=
      (differentiable_id.prodMk (differentiable_const θ)).differentiableOn
    exact H.F_holo.comp h1 fun z hz => ⟨hz, hθ⟩
  have := holo_taylor_bound (f := fun x => F x θ) (c := 0) (M := |MF|) H.r_pos hd
    (fun y hy => (H.F_bound θ hθ y (by simpa using hy)).trans (le_abs_self _)) (h := x) hx
  rw [(H.F_deriv θ hθ).fderiv, H.F_zero θ hθ] at this
  simpa [stA] using this

/-- `|F(x,θ)| ≤ |M_F| |x| / r`. -/
theorem F_schwarz {θ : E} (hθ : θ ∈ S) {x : ∀ i, Xb i} (hx : ‖x‖ < r) :
    ‖F x θ‖ ≤ |MF| * (‖x‖ / r) := by
  have hd : DifferentiableOn ℂ (fun x => F x θ) (ball 0 r) := by
    have h1 : DifferentiableOn ℂ (fun x : ∀ i, Xb i => (x, θ)) (ball 0 r) :=
      (differentiable_id.prodMk (differentiable_const θ)).differentiableOn
    exact H.F_holo.comp h1 fun z hz => ⟨hz, hθ⟩
  have hO : (fun x => F x θ) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ ^ 1 := by
    have := (H.F_deriv θ hθ).isBigO_sub
    simp only [H.F_zero θ hθ, sub_zero] at this
    simpa using this.norm_right
  have := schwarz_order (j := 1) hd
    (fun y hy => (H.F_bound θ hθ y hy).trans (le_abs_self _)) hO hx
  simpa using this

end Thm6Hyp

end Setting

end QPFoliation
