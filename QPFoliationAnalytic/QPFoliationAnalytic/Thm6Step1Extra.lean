import Mathlib
import QPFoliationAnalytic.Thm6Step1
import QPFoliationAnalytic.Thm6Step3Poly

/-!
# Theorem 7, Step 1: one more order (`σ + 1 > ℶ`)

Step 3 needs the residual of the invariance equation to be `O(‖x‖^{σ+2})`, `σ = ⌊ℶ_I⌋`, while `R`
keeps degree `σ`. At the order `j = σ + 1 > ℶ` every index tuple is non-resonant (Step 2 of the
paper, `nonResonant_of_beth_lt`), so the order-`j` term of the residual is removed by a
correction of `U^≤` alone (`Thm6Hyp.full_solver`, `Thm6Hyp.step1_extra`).
`Thm6Hyp.step1_full` is the final output of Steps 1 and 2 in the form `Thm6Approx`; it also records
that every symmetry `Thm6Sym S ω F Λ r γ φ J` of the data (realness, periodicity) is inherited by
`U^≤` and `R` (`Thm6SymConcl`), by uniqueness of the normalised order-by-order solution
(`Thm6Hyp.order_equivariant`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace QPFoliation

open Filter Topology Set Metric Asymptotics

section Extra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

namespace Thm6Hyp

variable (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) [∀ i, CompleteSpace (Xb i)]
include H

/-- **Full order-`j` solver.** If *all* tuples of order `j` are non-resonant, the homological
equation `u(θ+ω)(Λ(θ)m₁,…,Λ(θ)m_j) - R¹(θ) u(θ)(m) = e(θ)(m)` has a bounded holomorphic
solution (no term of `R` is needed). -/
theorem full_solver {j : ℕ}
    (hnr : ∀ i0 ∈ I, ∀ i : Fin j → ι, NonResonant α β i0 i)
    {e : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I)}
    (he : DifferentiableOn ℂ e S) {Me : ℝ} (heb : ∀ θ ∈ S, ‖e θ‖ ≤ Me) :
    ∃ u : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I),
      DifferentiableOn ℂ u S ∧ (∃ M, ∀ θ ∈ S, ‖u θ‖ ≤ M) ∧
      ∀ θ ∈ S, ∀ m : Fin j → ∀ i, Xb i, u (θ + ω) (fun s => blockDiag (fun i => Λ i θ) (m s))
        - leafDiag I (fun i => Λ i θ) (u θ m) = e θ m := by
  classical
  have hex : ∀ (i0 : I) (i : Fin j → ι),
      ∃ uc : E → ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0),
        DifferentiableOn ℂ uc S ∧ (∃ M, ∀ θ ∈ S, ‖uc θ‖ ≤ M) ∧
        (∀ θ ∈ S, ∀ m : ∀ s, Xb (i s),
          uc (θ + ω) (fun s => Λ (i s) θ (m s)) - Λ i0 θ (uc θ m) = blkComp (e θ) i m i0) := by
    intro i0 i
    set T : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) :=
      (ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun s => Xb (i s)) (LeafSp Xb I)
        (Xb i0) (ContinuousLinearMap.proj i0)).comp (blkCompL Xb (LeafSp Xb I) i) with hT
    have hΓ : DifferentiableOn ℂ (fun θ => T (e θ)) S :=
      T.differentiable.comp_differentiableOn he
    have hΓb : ∀ θ ∈ S, ‖T (e θ)‖ ≤ ‖T‖ * max Me 0 := fun θ hθ =>
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((heb θ hθ).trans (le_max_left _ _))
        (norm_nonneg _))
    obtain ⟨uc, hd, hb, heq⟩ := H.homological_holo H.Λ_holo (i0 : ι) i
      (H.amin_pos.trans_le (H.amin_le i0 i0.2)) (hnr i0 i0.2 i) hΓ hΓb
    refine ⟨uc, hd, hb, fun θ hθ m => ?_⟩
    have := congrArg (fun w : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) => w m)
      (heq θ hθ)
    simpa [hT] using this
  choose uc huc_d huc_b huc_eq using hex
  choose Mb hMb using huc_b
  set T2 : ∀ (i0 : I) (i : Fin j → ι),
      ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (Xb i0) :=
    fun i0 i => ContinuousMultilinearMap.compContinuousLinearMapL fun s =>
      (ContinuousLinearMap.proj (i s) : (∀ i, Xb i) →L[ℂ] Xb (i s)) with hT2
  set T1 : ∀ i0 : I, ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (Xb i0) →L[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) :=
    fun i0 => ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin j => ∀ i, Xb i)
      (Xb i0) (LeafSp Xb I) (ContinuousLinearMap.single ℂ (fun i : I => Xb i) i0) with hT1
  set u : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) :=
    fun θ => ∑ i0 : I, T1 i0 (∑ i : Fin j → ι, T2 i0 i (uc i0 i θ)) with hu
  have hu_apply : ∀ θ (m : Fin j → ∀ i, Xb i) (i0 : I),
      u θ m i0 = ∑ i : Fin j → ι, uc i0 i θ fun s => m s (i s) := by
    intro θ m i0
    have h1 : u θ m = ∑ i0' : I, Pi.single i0' (∑ i : Fin j → ι, uc i0' i θ fun s => m s (i s)) := by
      have hA : ∀ (i0' : I) (c : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (Xb i0')),
          (T1 i0' c) m = Pi.single i0' (c m) := fun _ _ => rfl
      have hB : ∀ (i0' : I) (i : Fin j → ι)
          (c : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0')),
          (T2 i0' i c) m = c fun s => m s (i s) := fun _ _ _ => rfl
      simp only [hu, ContinuousMultilinearMap.sum_apply, hA, hB]
    rw [h1, Finset.univ_sum_single]
  refine ⟨u, ?_, ?_, ?_⟩
  · exact DifferentiableOn.fun_sum fun i0 _ => (T1 i0).differentiable.comp_differentiableOn
      (DifferentiableOn.fun_sum fun i _ =>
        (T2 i0 i).differentiable.comp_differentiableOn (huc_d i0 i))
  · refine ⟨∑ i0 : I, ‖T1 i0‖ * ∑ i : Fin j → ι, ‖T2 i0 i‖ * Mb i0 i, fun θ hθ => ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i0 _ => ?_)
    refine ((T1 i0).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact ((T2 i0 i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hMb i0 i θ hθ) (norm_nonneg _))
  · intro θ hθ m
    funext i0
    have hE : e θ m i0 = ∑ i : Fin j → ι, blkComp (e θ) i (fun s => m s (i s)) i0 := by
      rw [sum_blkComp, Finset.sum_apply]
    simp only [Pi.sub_apply, leafDiag_apply, hu_apply, hE, map_sum, blockDiag_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => huc_eq i0 i θ hθ _

/-- **Step 1, extra step at an order where all tuples are non-resonant**: the residual order is
raised from `s` to `s + 1` by a correction of `U^≤` only; `R` is unchanged. -/
theorem step1_extra {σ s : ℕ} (hs1 : 1 ≤ s) (hσ1 : 1 ≤ σ)
    (hnr : ∀ i0 ∈ I, ∀ i : Fin (s + 1) → ι, NonResonant α β i0 i)
    {r₁ M₁ : ℝ} {Uap : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (A : Thm6Approx1 S ω F Λ I σ s r₁ M₁ Uap c)
    (hS : ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
      Thm6SymConcl S I r₁ γ J Uap c) :
    ∃ (r₁' M₁' : ℝ) (Uap' : (∀ i, Xb i) → E → LeafSp Xb I),
      Thm6Approx1 S ω F Λ I σ (s + 1) r₁' M₁' Uap' c ∧
        ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
          Thm6SymConcl S I r₁' γ J Uap' c := by
  classical
  -- estimates on `F`
  have hFlin : ∀ θ ∈ S, (fun x => F x θ) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ := fun θ hθ =>
    isBigO_norm_of_hasFDerivAt (H.F_deriv θ hθ) (H.F_zero θ hθ)
  have hFslice : ∀ θ ∈ S, DifferentiableOn ℂ (fun x => F x θ) (ball 0 r) := fun θ hθ =>
    differentiableOn_slice H.F_holo hθ
  have hFsch : ∀ θ ∈ S, ∀ x, ‖x‖ < r → ‖F x θ‖ ≤ MF * (‖x‖ / r) ^ 1 := fun θ hθ x hx =>
    schwarz_order_param (j := 1) hFslice H.F_bound
      (fun θ hθ => by simpa using hFlin θ hθ) hθ hx
  set r₂ := min (min r r₁) (r * r₁ / (|MF| + 1)) with hr₂
  have hMF1 : 0 < |MF| + 1 := by positivity
  have hr₂pos : 0 < r₂ :=
    lt_min (lt_min H.r_pos A.r₁_pos) (div_pos (mul_pos H.r_pos A.r₁_pos) hMF1)
  have hr₂r : r₂ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂r₁ : r₂ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hFmap : ∀ θ ∈ S, ∀ x, ‖x‖ < r₂ → ‖F x θ‖ < r₁ := by
    intro θ hθ x hx
    have h1 := hFsch θ hθ x (hx.trans_le hr₂r)
    rw [pow_one] at h1
    have h2 : MF * (‖x‖ / r) ≤ |MF| * (‖x‖ / r) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (div_nonneg (norm_nonneg _) H.r_pos.le)
    have h3 : ‖x‖ < r * r₁ / (|MF| + 1) := hx.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hMF1] at h3
    have h4 : |MF| * (‖x‖ / r) < r₁ := by
      rw [← mul_div_assoc, div_lt_iff₀ H.r_pos]
      nlinarith [abs_nonneg MF, norm_nonneg x]
    linarith
  -- the residual
  set G : (∀ i, Xb i) → E → LeafSp Xb I :=
    fun x θ => polyR σ c (Uap x θ) θ - Uap (F x θ) (θ + ω) with hG
  have hU2 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => Uap p.1 p.2) (ball 0 r₂ ×ˢ S) :=
    A.U_holo.mono (prod_mono (ball_subset_ball hr₂r₁) subset_rfl)
  have hGholo : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => G p.1 p.2) (ball 0 r₂ ×ˢ S) := by
    have h1 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => polyR σ c (Uap p.1 p.2) p.2)
        (ball 0 r₂ ×ˢ S) :=
      (s1_polyR_differentiableOn (σ := σ) A.c_holo).comp
        (f := fun p : (∀ i, Xb i) × E => (Uap p.1 p.2, p.2))
        (hU2.prodMk differentiableOn_snd) (fun p hp => ⟨mem_univ _, hp.2⟩)
    have hF2 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => (F p.1 p.2, p.2 + ω))
        (ball 0 r₂ ×ˢ S) :=
      (H.F_holo.mono (prod_mono (ball_subset_ball hr₂r) subset_rfl)).prodMk
        (differentiableOn_snd.add_const ω)
    have h2 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => Uap (F p.1 p.2) (p.2 + ω))
        (ball 0 r₂ ×ˢ S) :=
      A.U_holo.comp (f := fun p : (∀ i, Xb i) × E => (F p.1 p.2, p.2 + ω)) hF2
        (fun p hp => ⟨by simpa using hFmap p.2 hp.2 p.1 (by simpa using hp.1),
          (H.shift _).mp hp.2⟩)
    exact h1.sub h2
  choose Mc hMc using A.c_bound
  have hGb : ∀ θ ∈ S, ∀ x, ‖x‖ < r₂ →
      ‖G x θ‖ ≤ (∑ k ∈ Finset.Icc 1 σ, |Mc k| * M₁ ^ k) + M₁ := by
    intro θ hθ x hx
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact s1_norm_polyR_le hMc hθ (A.U_bound θ hθ x (hx.trans_le hr₂r₁))
    · exact A.U_bound (θ + ω) ((H.shift θ).mp hθ) _ (hFmap θ hθ x hx)
  have he := taylorCoeff_differentiableOn (G := G) H.isOpen hr₂pos hGholo (s + 1)
  obtain ⟨Me, hMe⟩ := taylorCoeff_bound (G := G) hr₂pos hGholo hGb (s + 1)
  have hrem : ∀ θ ∈ S, (fun x => G x θ - taylorCoeff G (s + 1) θ fun _ => x) =O[𝓝 0]
      fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1 + 1) := fun θ hθ =>
    taylorCoeff_isBigO hr₂pos (differentiableOn_slice hGholo hθ) (A.residual θ hθ)
  obtain ⟨u, hu, ⟨Mu, hMu⟩, hsol⟩ := H.full_solver hnr he hMe
  refine ⟨r₂, M₁ + Mu * r₂ ^ (s + 1), fun x θ => Uap x θ + u θ fun _ => x,
    ⟨hr₂pos, ?_, ?_, ?_, ?_, A.c_holo, A.c_bound, A.c_one, ?_⟩, ?_⟩
  · -- holomorphy
    refine hU2.add ?_
    have h1 : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => (u p.2, p.1)) (ball 0 r₂ ×ˢ S) :=
      (hu.comp differentiableOn_snd
        fun p (hp : p ∈ ball (0 : ∀ i, Xb i) r₂ ×ˢ S) => hp.2).prodMk differentiableOn_fst
    exact (differentiable_cmm_diag' (s + 1)).comp_differentiableOn h1
  · -- bound
    intro θ hθ x hx
    refine (norm_add_le _ _).trans (add_le_add (A.U_bound θ hθ x (hx.trans_le hr₂r₁)) ?_)
    have h0 : ‖u θ fun _ => x‖ ≤ ‖u θ‖ * ‖x‖ ^ (s + 1) := by
      have := (u θ).le_opNorm fun _ => x
      simpa using this
    exact h0.trans (mul_le_mul (hMu θ hθ) (pow_le_pow_left₀ (norm_nonneg _) hx.le _)
      (by positivity) ((norm_nonneg _).trans (hMu θ hθ)))
  · intro θ hθ
    have : (u θ fun _ => (0 : ∀ i, Xb i)) = 0 := (u θ).map_coord_zero 0 rfl
    simp [A.U_zero θ hθ, this]
  · intro θ hθ
    have h1 : HasFDerivAt (fun x => u θ fun _ => x)
        (0 : (∀ i, Xb i) →L[ℂ] LeafSp Xb I) 0 :=
      IsBigO.hasFDerivAt (n := s + 1) (by simpa using isBigO_multilinear_diag (u θ)) (by omega)
    have h2 := (A.U_deriv θ hθ).add h1
    rw [add_zero] at h2
    exact h2
  · -- the new residual
    intro θ hθ
    have ha : (fun x => Uap x θ) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ :=
      isBigO_norm_of_hasFDerivAt (A.U_deriv θ hθ) (A.U_zero θ hθ)
    have hh : (fun x => u θ fun _ => x) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1) :=
      isBigO_multilinear_diag (u θ)
    have hh1 : (fun x => u θ fun _ => x) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ :=
      hh.trans (isBigO_norm_pow_one (by omega))
    have hah : (fun x => Uap x θ + u θ fun _ => x) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ :=
      ha.add hh1
    have T1 := hrem θ hθ
    have hFsq : (fun x => F x θ - blockDiag (fun i => Λ i θ) x) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ 2 :=
      isBigO_sub_linear_sq H.r_pos (hFslice θ hθ) (H.F_zero θ hθ) (H.F_deriv θ hθ)
    have T4 : (fun x => u (θ + ω) (fun _ => F x θ)
        - u (θ + ω) (fun _ => blockDiag (fun i => Λ i θ) x)) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1 + 1) :=
      isBigO_cmm_diag_sub (k := s) (p := 2) (u (θ + ω)) (hFlin θ hθ) (isBigO_norm_clm _) hFsq
    have hUsq : (fun x => Uap x θ - leafProj Xb I x) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ 2 :=
      isBigO_sub_linear_sq A.r₁_pos (differentiableOn_slice A.U_holo hθ) (A.U_zero θ hθ)
        (A.U_deriv θ hθ)
    have hU'sq : (fun x => (Uap x θ + u θ fun _ => x) - leafProj Xb I x) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ 2 := by
      have h := hUsq.add (hh.trans (isBigO_norm_pow_of_le (by omega : 2 ≤ s + 1)))
      refine h.congr_left fun x => ?_
      abel
    have T2 : (fun x => polyR σ c (Uap x θ + u θ fun _ => x) θ - polyR σ c (Uap x θ) θ
        - leafDiag I (fun i => Λ i θ) (u θ fun _ => x)) =O[𝓝 0]
        fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1 + 1) := by
      have hterm : ∀ k ∈ Finset.Icc 1 σ,
          (fun x => c k θ (fun _ => Uap x θ + u θ fun _ => x) - c k θ (fun _ => Uap x θ)
            - (if k = 1 then leafDiag I (fun i => Λ i θ) (u θ fun _ => x) else 0)) =O[𝓝 0]
          fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1 + 1) := by
        intro k hk
        rcases eq_or_ne k 1 with rfl | hk1
        · have hz : ∀ x : ∀ i, Xb i, c 1 θ (fun _ => Uap x θ + u θ fun _ => x)
              - c 1 θ (fun _ => Uap x θ)
              - (if (1 : ℕ) = 1 then leafDiag I (fun i => Λ i θ) (u θ fun _ => x) else 0) = 0 := by
            intro x
            rw [if_pos rfl, A.c_one θ hθ, A.c_one θ hθ, map_add]
            abel
          exact (isBigO_zero _ _).congr_left fun x => (hz x).symm
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 :=
            ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
          have hd : (fun x => (Uap x θ + u θ fun _ => x) - Uap x θ) =O[𝓝 0]
              fun x : ∀ i, Xb i => ‖x‖ ^ (s + 1) :=
            hh.congr_left fun x => by abel
          have h := isBigO_cmm_diag_sub (k := k') (p := s + 1) (c (k' + 1) θ) hah ha hd
          simp only [if_neg hk1, sub_zero]
          exact h.trans (isBigO_norm_pow_of_le (by omega))
      have hsum := IsBigO.sum hterm
      refine hsum.congr_left fun x => ?_
      simp only [polyR, Finset.sum_apply]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hσ1⟩)]
    refine ((T1.add T2).sub T4).congr_left fun x => ?_
    have hs := hsol θ hθ fun _ => x
    beta_reduce at hs
    rw [hG, ← hs]
    beta_reduce
    generalize polyR σ c (Uap x θ) θ = p1
    generalize polyR σ c (Uap x θ + u θ fun _ => x) θ = p2
    generalize Uap (F x θ) (θ + ω) = p3
    generalize (u (θ + ω) fun _ => F x θ) = p5
    generalize (u (θ + ω) fun _ => blockDiag (fun i => Λ i θ) x) = p6
    generalize leafDiag I (fun i => Λ i θ) (u θ fun _ => x) = p7
    abel
  · -- symmetries: the correction `u` is equivariant, `R` is unchanged
    intro γ φ J HS
    obtain ⟨hUs, hcs⟩ := hS γ φ J HS
    have hGs : ∀ θ ∈ S, ∀ x, ‖x‖ < r₂ → G (symJ J x) (γ θ) = symJI I J (G x θ) :=
      fun θ hθ x hx => H.residual_sym HS hUs hcs hFmap hr₂r₁ hr₂r hθ hx
    have hes : ∀ θ ∈ S, ∀ m : Fin (s + 1) → ∀ i, Xb i,
        taylorCoeff G (s + 1) (γ θ) (fun t => symJ J (m t))
          = symJI I J (taylorCoeff G (s + 1) θ m) := fun θ hθ m =>
      taylorCoeff_symJ HS.J_smul hr₂pos (differentiableOn_slice hGholo hθ)
        (differentiableOn_slice hGholo (HS.γ_mem θ hθ)) (hGs θ hθ) m
    obtain ⟨huS, -⟩ := H.order_equivariant (rr := fun _ => 0) HS
      (fun i0 hi0 i _ => hnr i0 hi0 i) hes hMu
      (fun θ _ i0 i hres => absurd (hnr i0 i0.2 _) hres) (fun _ _ _ _ _ _ => by simp)
      (fun θ hθ m => by
        simp only [ContinuousMultilinearMap.zero_apply, sub_zero]
        exact hsol θ hθ m)
    unfold Thm6SymConcl
    refine ⟨fun θ hθ x hx => ?_, hcs⟩
    have h1 := huS θ hθ fun _ => x
    beta_reduce at h1 ⊢
    rw [hUs θ hθ x (hx.trans_le hr₂r₁), h1, symJI_add]

/-- Step 1 with the invariant that `R` has degree at most `σ = ⌊ℶ⌋` (residual order `σ`). -/
theorem step1_aux :
    ∃ (r₁ M₁ : ℝ) (Uap : (∀ i, Xb i) → E → LeafSp Xb I)
      (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
      Thm6Approx1 S ω F Λ I ⌊beth amin bm⌋₊ ⌊beth amin bm⌋₊ r₁ M₁ Uap c ∧
        RSimplest α β I ⌊beth amin bm⌋₊ S c ∧
        ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
          Thm6SymConcl S I r₁ γ J Uap c := H.step1

/-- **Steps 1 and 2 of the proof of Theorem 7.** A polynomial `R` of degree at most
`σ = ⌊ℶ_I⌋` and a holomorphic `U^≤` for which the invariance equation holds up to
`O(‖x‖^{σ+2})`; the residual order `σ + 1` exceeds `ℶ_I`, as Step 3 requires. `R` is in the
simplest form (`RSimplest`). Every symmetry `(γ, φ, J)` of the data (realness, periodicity) is
inherited: `U^≤` is equivariant on the ball of radius `r₁` and all coefficients of `R` are
equivariant on `S` (`Thm6SymConcl`). -/
theorem step1_full :
    ∃ (r₁ M₁ : ℝ) (Uap : (∀ i, Xb i) → E → LeafSp Xb I)
      (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
      Thm6Approx S ω F Λ I ⌊beth amin bm⌋₊ (⌊beth amin bm⌋₊ + 1) r₁ M₁ Uap c ∧
        RSimplest α β I ⌊beth amin bm⌋₊ S c ∧
        ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
          Thm6SymConcl S I r₁ γ J Uap c := by
  obtain ⟨i, hi, hia⟩ := H.amin_attained
  have hab : amin ≤ bm := hia ▸ (H.α_le_β i).trans (H.β_le i)
  have hb1 : 1 ≤ beth amin bm := one_le_beth H.amin_pos hab H.bm_lt_one
  have hσ1 : 1 ≤ ⌊beth amin bm⌋₊ := Nat.le_floor (by simpa using hb1)
  obtain ⟨r₁, M₁, Uap, c, A, hR, hS⟩ := H.step1
  have hnr : ∀ i0 ∈ I, ∀ i : Fin (⌊beth amin bm⌋₊ + 1) → ι, NonResonant α β i0 i := by
    intro i0 hi0 i
    refine nonResonant_of_beth_lt H.amin_pos (H.amin_pos.trans_le hab) H.bm_lt_one
      (fun k => (H.α_nonneg k).trans (H.α_le_β k)) H.β_le (H.amin_le i0 hi0) i ?_
    push_cast
    exact Nat.lt_floor_add_one _
  obtain ⟨r₁', M₁', Uap', A', hS'⟩ := H.step1_extra hσ1 hσ1 hnr A hS
  exact ⟨r₁', M₁', Uap', c, ⟨A'.r₁_pos, A'.U_holo, A'.U_bound, A'.U_zero, A'.U_deriv, A'.c_holo,
    A'.c_bound, A'.c_one, A'.residual⟩, hR, hS'⟩

end Thm6Hyp

end Extra

end QPFoliation
