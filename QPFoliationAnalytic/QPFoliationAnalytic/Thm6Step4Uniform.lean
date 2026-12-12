import Mathlib
import QPFoliationAnalytic.Thm6Step3Inverse
import QPFoliationAnalytic.Thm6InfraTaylor

/-!
# Theorem 7, part 3: uniformity in the phase

The per-fibre uniqueness argument (`Thm6Hyp.step4_pointwise`, giving `Thm6UniqueAt`) produces,
for each phase `θ` separately, a map `T_θ` with `U' = T_θ ∘ U` near `0`. Here we follow the
paper and construct a single map

  `T(z,θ) = U'(S(z,θ),θ)`,

where `S(·,θ)` is a right inverse of `U(·,θ)` obtained from the uniform parametric inverse
function theorem of `Thm6Step3Inverse.lean` (applied to `z ↦ U(W^I z,θ)`, whose linear part is
`U¹ W^I = id`). Then:

* `T` is jointly holomorphic and bounded on a ball of radius independent of `θ`;
* `T(·,θ) = T_θ` near `0`, so `D₁T(0,θ) = M(θ)`;
* `U' = T(U,θ)` on a ball of radius independent of `θ` (identity theorem; the radius comes from
  the Schwarz bound `‖U(x,θ)‖ ≤ M_U ‖x‖/ρ'`);
* `T(·,θ)` has a jointly holomorphic inverse on a ball of uniform radius (again the uniform
  inverse function theorem, with `‖M(θ)⁻¹‖ ≤ B'`), so `U = T⁻¹(U',θ)` and `U`, `U'` have the
  same leaves on the uniform ball.

Main results: `uniform_local_inverse` (rescaled version of the uniform inverse function theorem)
and `Thm6Sol.unique_of_uniqueAt : Thm6UniqueAt → Thm6Unique`.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Metric Filter Topology Asymptotics

section UniformInverse

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Uniform parametric inverse function theorem (on a ball of radius `s`).** A family
`f(·,θ)`, jointly holomorphic and bounded on `{‖z‖ < s} × S`, with `f(0,θ) = 0` and invertible
linear part `L(θ)` with `‖L(θ)⁻¹‖ ≤ C`, has a jointly holomorphic local inverse `g` defined on a
ball of radius `b` independent of `θ`, with values in the ball of radius `a ≤ s`, and
`g(f(z,θ),θ) = z` for `‖z‖ < a`. (Rescaling of `LeafMapHyp.lgInv`.) -/
theorem uniform_local_inverse {S : Set E} (hS : IsOpen S) {f : Z → E → Z} {s MR CLi : ℝ}
    {L Li : E → Z →L[ℂ] Z} (hs : 0 < s)
    (hholo : DifferentiableOn ℂ (fun q : Z × E => f q.1 q.2) (ball 0 s ×ˢ S))
    (hbound : ∀ θ ∈ S, ∀ z, ‖z‖ < s → ‖f z θ‖ ≤ MR) (hMR : 0 ≤ MR)
    (hzero : ∀ θ ∈ S, f 0 θ = 0)
    (hderiv : ∀ θ ∈ S, HasFDerivAt (fun z => f z θ) (L θ) 0)
    (hleft : ∀ θ ∈ S, ∀ z, Li θ (L θ z) = z) (hright : ∀ θ ∈ S, ∀ z, L θ (Li θ z) = z)
    (hLi : ∀ θ ∈ S, ‖Li θ‖ ≤ CLi) (hCLi : 0 < CLi) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ s ∧ 0 < b ∧ ∃ g : Z → E → Z,
      DifferentiableOn ℂ (fun q : Z × E => g q.1 q.2) (ball 0 b ×ˢ S) ∧
      (∀ θ ∈ S, ∀ w, ‖w‖ < b → ‖g w θ‖ < a ∧ f (g w θ) θ = w) ∧
      (∀ θ ∈ S, ∀ z, ‖z‖ < a → g (f z θ) θ = z) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hns : ∀ w : Z, ‖(s : ℂ) • w‖ = s * ‖w‖ := fun w => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hnsi : ∀ w : Z, ‖(s : ℂ)⁻¹ • w‖ = s⁻¹ * ‖w‖ := fun w => by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  set R : Z → E → Z := fun w θ => (s : ℂ)⁻¹ • f ((s : ℂ) • w) θ with hR
  have HR : LeafMapHyp S R L Li (s⁻¹ * MR) CLi :=
    { isOpen := hS
      holo := by
        have hmap : MapsTo (fun q : Z × E => ((s : ℂ) • q.1, q.2)) (ball 0 1 ×ˢ S)
            (ball 0 s ×ˢ S) := by
          rintro ⟨w, θ⟩ ⟨hw, hθ⟩
          refine ⟨?_, hθ⟩
          rw [mem_ball_zero_iff] at hw ⊢
          rw [hns]
          nlinarith
        have h1 : DifferentiableOn ℂ (fun q : Z × E => ((s : ℂ) • q.1, q.2))
            (ball 0 1 ×ˢ S) :=
          ((differentiable_fst.const_smul (s : ℂ)).prodMk differentiable_snd).differentiableOn
        exact (hholo.comp h1 hmap).const_smul ((s : ℂ)⁻¹)
      bound := fun θ hθ z hz => by
        show ‖(s : ℂ)⁻¹ • f ((s : ℂ) • z) θ‖ ≤ s⁻¹ * MR
        rw [hnsi]
        refine mul_le_mul_of_nonneg_left (hbound θ hθ _ ?_) (inv_nonneg.mpr hs.le)
        rw [hns]; nlinarith
      MR_nonneg := mul_nonneg (inv_nonneg.mpr hs.le) hMR
      zero := fun θ hθ => by
        show (s : ℂ)⁻¹ • f ((s : ℂ) • (0 : Z)) θ = 0
        rw [smul_zero, hzero θ hθ, smul_zero]
      deriv := fun θ hθ => by
        have h1 : HasFDerivAt (fun z : Z => (s : ℂ) • z) ((s : ℂ) • ContinuousLinearMap.id ℂ Z)
            0 := (hasFDerivAt_id (0 : Z)).const_smul (s : ℂ)
        have h2 : HasFDerivAt (fun z => f z θ) (L θ) ((s : ℂ) • (0 : Z)) := by
          rw [smul_zero]; exact hderiv θ hθ
        have h3 := (h2.comp (0 : Z) h1).const_smul ((s : ℂ)⁻¹)
        refine h3.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
        rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul,
          inv_mul_cancel₀ hsC, one_smul]
      left := hleft
      right := hright
      Li_bound := hLi
      CLi_pos := hCLi }
  set rin := lgRin (s⁻¹ * MR) CLi with hrin
  set rZ := lgRZ (s⁻¹ * MR) CLi with hrZ
  have hrin0 : 0 < rin := HR.rin_pos
  have hrin1 : rin ≤ 1 := HR.rin_le.trans (by norm_num)
  have hrZ0 : 0 < rZ := HR.rZ_pos
  refine ⟨s * rin, s * rZ, mul_pos hs hrin0, ?_, mul_pos hs hrZ0,
    fun w θ => (s : ℂ) • lgInv R rin ((s : ℂ)⁻¹ • w) θ, ?_, ?_, ?_⟩
  · calc s * rin ≤ s * 1 := mul_le_mul_of_nonneg_left hrin1 hs.le
      _ = s := mul_one s
  · rintro ⟨w, θ⟩ ⟨hw, hθ⟩
    have hw' : ‖(s : ℂ)⁻¹ • w‖ < rZ := by
      rw [mem_ball_zero_iff] at hw
      rw [hnsi, inv_mul_lt_iff₀ hs]; exact hw
    have h1 := HR.lgInv_differentiableAt hθ hw'
    have h2 : DifferentiableAt ℂ (fun q : Z × E => ((s : ℂ)⁻¹ • q.1, q.2)) (w, θ) :=
      (differentiableAt_fst.const_smul _).prodMk differentiableAt_snd
    exact ((DifferentiableAt.comp (w, θ)
      (g := fun q : Z × E => lgInv R rin q.1 q.2) h1 h2).const_smul (s : ℂ)).differentiableWithinAt
  · intro θ hθ w hw
    have hw' : ‖(s : ℂ)⁻¹ • w‖ < rZ := by
      rw [hnsi, inv_mul_lt_iff₀ hs]; exact hw
    obtain ⟨h1, h2⟩ := HR.lgInv_spec hθ hw'
    refine ⟨?_, ?_⟩
    · rw [hns]; exact mul_lt_mul_of_pos_left h1 hs
    · have h3 : (s : ℂ)⁻¹ • f ((s : ℂ) • lgInv R rin ((s : ℂ)⁻¹ • w) θ) θ
          = (s : ℂ)⁻¹ • w := h2
      have h4 := congrArg (fun v : Z => (s : ℂ) • v) h3
      simp only [smul_smul, mul_inv_cancel₀ hsC, one_smul] at h4
      exact h4
  · intro θ hθ z hz
    have hz' : ‖(s : ℂ)⁻¹ • z‖ < rin := by
      rw [hnsi, inv_mul_lt_iff₀ hs]; exact hz
    have hR' : R ((s : ℂ)⁻¹ • z) θ = (s : ℂ)⁻¹ • f z θ := by
      show (s : ℂ)⁻¹ • f ((s : ℂ) • (s : ℂ)⁻¹ • z) θ = (s : ℂ)⁻¹ • f z θ
      rw [smul_smul, mul_inv_cancel₀ hsC, one_smul]
    have := HR.lgInv_eq hθ hz' hR'
    show (s : ℂ) • lgInv R rin ((s : ℂ)⁻¹ • f z θ) θ = z
    rw [this, smul_smul, mul_inv_cancel₀ hsC, one_smul]

end UniformInverse

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]

/-- `‖W^I z‖ ≤ ‖z‖`. -/
theorem norm_leafIncl_le (I : Finset ι) (z : LeafSp Xb I) : ‖leafIncl Xb I z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  by_cases h : k ∈ I
  · rw [leafIncl_apply_mem z h]; exact norm_le_pi_norm z ⟨k, h⟩
  · rw [leafIncl_apply_not_mem z h, norm_zero]; exact norm_nonneg _

variable [∀ i, CompleteSpace (Xb i)]

/-- **Part 3 of Theorem 7: from the pointwise to the uniform statement.** If `U` solves the
invariance equation (`Thm6Sol`) on an open phase set `S` and satisfies the pointwise uniqueness
statement `Thm6UniqueAt`, then it satisfies the uniform statement `Thm6Unique`: the conjugacy is
`T(z,θ) = U'(W^I S(z,θ),θ)` with `S` the uniform right inverse of `z ↦ U(W^I z,θ)`. -/
theorem Thm6Sol.unique_of_uniqueAt {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
    {Λ : ∀ i, E → Xb i →L[ℂ] Xb i} {I : Finset ι} {σ : ℕ} {ρ ρ' MU : ℝ}
    {U : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (hsol : Thm6Sol S ω F Λ I σ ρ ρ' MU U c) (hS : IsOpen S)
    (hat : Thm6UniqueAt S ω F I U) : Thm6Unique S ω F I U := by
  intro U' R' M r' B' hr' hU' hU'b hR' hR'b hU'0 hinv hU'd hMinv
  have hρ' : 0 < ρ' := hsol.ρ_pos.trans_le hsol.ρ_le
  set s₀ := min ρ' r' with hs₀def
  have hs₀ : 0 < s₀ := lt_min hρ' hr'
  have hopenX : IsOpen (ball (0 : ∀ i, Xb i) ρ' ×ˢ S) := isOpen_ball.prod hS
  have hopenX' : IsOpen (ball (0 : ∀ i, Xb i) r' ×ˢ S) := isOpen_ball.prod hS
  -- Step 1: the uniform right inverse `S` of `U`
  obtain ⟨aS, bS, haS, haSs, hbS, Sg, hSholo, hSspec, hSleft⟩ :=
    uniform_local_inverse (Z := LeafSp Xb I) (f := fun z θ => U (leafIncl Xb I z) θ)
      (L := fun _ => ContinuousLinearMap.id ℂ _) (Li := fun _ => ContinuousLinearMap.id ℂ _)
      (MR := max MU 0) (CLi := 1) hS hs₀
      (by
        rintro ⟨z, θ⟩ ⟨hz, hθ⟩
        have hz' : ‖leafIncl Xb I z‖ < ρ' :=
          ((norm_leafIncl_le I z).trans_lt (mem_ball_zero_iff.mp hz)).trans_le (min_le_left _ _)
        have hp : (leafIncl Xb I z, θ) ∈ ball (0 : ∀ i, Xb i) ρ' ×ˢ S :=
          ⟨mem_ball_zero_iff.mpr hz', hθ⟩
        have h1 := (hsol.U_holo _ hp).differentiableAt (hopenX.mem_nhds hp)
        have h2 : DifferentiableAt ℂ (fun q : LeafSp Xb I × E => (leafIncl Xb I q.1, q.2))
            (z, θ) :=
          ((leafIncl Xb I).differentiableAt.comp _ differentiableAt_fst).prodMk
            differentiableAt_snd
        exact (DifferentiableAt.comp (z, θ) (g := fun p : (∀ i, Xb i) × E => U p.1 p.2)
          h1 h2).differentiableWithinAt)
      (fun θ hθ z hz => (hsol.U_bound θ hθ _ (((norm_leafIncl_le I z).trans_lt hz).trans_le
        (min_le_left _ _))).trans (le_max_left _ _))
      (le_max_right _ _)
      (fun θ hθ => by simpa using hsol.U_zero θ hθ)
      (fun θ hθ => by
        have h1 : HasFDerivAt (fun x => U x θ) (leafProj Xb I) (leafIncl Xb I 0) := by
          rw [map_zero]; exact hsol.U_deriv θ hθ
        refine (h1.comp (0 : LeafSp Xb I) (leafIncl Xb I).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun z => ?_)
        simp)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => ContinuousLinearMap.norm_id_le) one_pos
  have hSnorm : ∀ θ ∈ S, ∀ z : LeafSp Xb I, ‖z‖ < bS → ‖leafIncl Xb I (Sg z θ)‖ < s₀ :=
    fun θ hθ z hz => ((norm_leafIncl_le I _).trans_lt (hSspec θ hθ z hz).1).trans_le haSs
  have hSr' : ∀ θ ∈ S, ∀ z : LeafSp Xb I, ‖z‖ < bS → ‖leafIncl Xb I (Sg z θ)‖ < r' :=
    fun θ hθ z hz => (hSnorm θ hθ z hz).trans_le (min_le_right _ _)
  have hSzero : ∀ θ ∈ S, Sg 0 θ = 0 := fun θ hθ => by
    have := hSleft θ hθ 0 (by simpa using haS)
    simpa [hsol.U_zero θ hθ] using this
  -- Step 2: `T(z,θ) = U'(W^I S(z,θ),θ)`
  set T : LeafSp Xb I → E → LeafSp Xb I := fun z θ => U' (leafIncl Xb I (Sg z θ)) θ with hTdef
  have hTholo : DifferentiableOn ℂ (fun p : LeafSp Xb I × E => T p.1 p.2) (ball 0 bS ×ˢ S) := by
    rintro ⟨z, θ⟩ ⟨hz, hθ⟩
    have hz' : ‖z‖ < bS := mem_ball_zero_iff.mp hz
    have hp : (leafIncl Xb I (Sg z θ), θ) ∈ ball (0 : ∀ i, Xb i) r' ×ˢ S :=
      ⟨mem_ball_zero_iff.mpr (hSr' θ hθ z hz'), hθ⟩
    have h1 := (hU' _ hp).differentiableAt (hopenX'.mem_nhds hp)
    have hq : (z, θ) ∈ ball (0 : LeafSp Xb I) bS ×ˢ S := ⟨hz, hθ⟩
    have hSd : DifferentiableAt ℂ (fun q : LeafSp Xb I × E => Sg q.1 q.2) (z, θ) :=
      (hSholo _ hq).differentiableAt ((isOpen_ball.prod hS).mem_nhds hq)
    have h2 : DifferentiableAt ℂ
        (fun q : LeafSp Xb I × E => (leafIncl Xb I (Sg q.1 q.2), q.2)) (z, θ) :=
      ((leafIncl Xb I).differentiableAt.comp _ hSd).prodMk differentiableAt_snd
    exact (DifferentiableAt.comp (z, θ) (g := fun p : (∀ i, Xb i) × E => U' p.1 p.2)
      h1 h2).differentiableWithinAt
  have hTbound : ∀ θ ∈ S, ∀ z : LeafSp Xb I, ‖z‖ < bS → ‖T z θ‖ ≤ B' :=
    fun θ hθ z hz => hU'b θ hθ _ (hSr' θ hθ z hz)
  have hTzero : ∀ θ ∈ S, T 0 θ = 0 := fun θ hθ => by
    show U' (leafIncl Xb I (Sg 0 θ)) θ = 0
    rw [hSzero θ hθ, map_zero, hU'0 θ hθ]
  -- `T(·,θ)` agrees with the pointwise conjugacy `T_θ` near `0`
  have hTloc : ∀ θ ∈ S, ∃ Tθ : LeafSp Xb I → LeafSp Xb I,
      HasFDerivAt Tθ (M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I) 0 ∧
      (∀ᶠ x in 𝓝 0, U' x θ = Tθ (U x θ)) ∧ (fun z => T z θ) =ᶠ[𝓝 0] Tθ := by
    intro θ hθ
    obtain ⟨Tθ, -, hTd, hconj, -⟩ :=
      hat U' R' M r' B' hr' hU' hU'b hR' hR'b hU'0 hinv hU'd hMinv θ hθ
    refine ⟨Tθ, hTd, hconj, ?_⟩
    have hq : ((0 : LeafSp Xb I), θ) ∈ ball (0 : LeafSp Xb I) bS ×ˢ S :=
      ⟨mem_ball_self hbS, hθ⟩
    have hSc : ContinuousAt (fun z : LeafSp Xb I => Sg z θ) 0 := by
      have h1 := ((hSholo _ hq).differentiableAt
        ((isOpen_ball.prod hS).mem_nhds hq)).continuousAt
      exact h1.comp (f := fun z : LeafSp Xb I => (z, θ))
        (continuous_id.prodMk continuous_const).continuousAt
    have htend : Tendsto (fun z : LeafSp Xb I => leafIncl Xb I (Sg z θ)) (𝓝 0) (𝓝 0) := by
      have := ((leafIncl Xb I).continuous.continuousAt.comp hSc).tendsto
      simpa [Function.comp_def, hSzero θ hθ] using this
    have hball : ∀ᶠ z in 𝓝 (0 : LeafSp Xb I), ‖z‖ < bS := by
      filter_upwards [ball_mem_nhds (0 : LeafSp Xb I) hbS] with z hz
      exact mem_ball_zero_iff.mp hz
    filter_upwards [htend.eventually hconj, hball] with z hz hzb
    show U' (leafIncl Xb I (Sg z θ)) θ = Tθ z
    rw [hz, (hSspec θ hθ z hzb).2]
  have hTderiv : ∀ θ ∈ S,
      HasFDerivAt (fun z => T z θ) (M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I) 0 := by
    intro θ hθ
    obtain ⟨Tθ, hTd, -, heq⟩ := hTloc θ hθ
    exact hTd.congr_of_eventuallyEq heq
  -- Step 3: the uniform inverse of `T`
  obtain ⟨aI, bI, haI, haIb, hbI, Tinv, hTiholo, hTispec, hTileft⟩ :=
    uniform_local_inverse (Z := LeafSp Xb I) (f := T)
      (L := fun θ => (M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I))
      (Li := fun θ => ((M θ).symm : LeafSp Xb I →L[ℂ] LeafSp Xb I))
      (MR := max B' 0) (CLi := max B' 1) hS hbS hTholo
      (fun θ hθ z hz => (hTbound θ hθ z hz).trans (le_max_left _ _)) (le_max_right _ _)
      hTzero hTderiv (fun θ _ z => by simp) (fun θ _ z => by simp)
      (fun θ hθ => (hMinv θ hθ).trans (le_max_left _ _))
      (lt_of_lt_of_le one_pos (le_max_right _ _))
  -- Step 4: the uniform radius and the identity theorem
  set m := max MU 0 with hmdef
  have hm : 0 ≤ m := le_max_right _ _
  set ρU := min (min r' ρ') (ρ' * aI / (m + 1)) with hρUdef
  have hρU : 0 < ρU := lt_min (lt_min hr' hρ') (by positivity)
  have hρUr' : ρU ≤ r' := (min_le_left _ _).trans (min_le_left _ _)
  have hρUρ' : ρU ≤ ρ' := (min_le_left _ _).trans (min_le_right _ _)
  have hUsmall : ∀ θ ∈ S, ∀ x : ∀ i, Xb i, ‖x‖ < ρU → ‖U x θ‖ < aI := by
    intro θ hθ x hx
    have hsch := schwarz_order_param (G := U) (S := S) (r := ρ') (M := m) (j := 1)
      (fun θ hθ => differentiableOn_slice hsol.U_holo hθ)
      (fun θ hθ x hx => (hsol.U_bound θ hθ x hx).trans (le_max_left _ _))
      (fun θ hθ => by
        have h0 := (hsol.U_deriv θ hθ).isBigO_sub
        simp only [hsol.U_zero θ hθ, sub_zero] at h0
        simpa using h0.norm_right) hθ (hx.trans_le hρUρ')
    have h1 : ‖x‖ / ρ' < aI / (m + 1) := by
      rw [div_lt_iff₀ hρ']
      calc ‖x‖ < ρ' * aI / (m + 1) := hx.trans_le (min_le_right _ _)
        _ = aI / (m + 1) * ρ' := by ring
    calc ‖U x θ‖ ≤ m * (‖x‖ / ρ') ^ 1 := hsch
      _ = m * (‖x‖ / ρ') := by rw [pow_one]
      _ ≤ m * (aI / (m + 1)) := mul_le_mul_of_nonneg_left h1.le hm
      _ < aI := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have hconj : ∀ θ ∈ S, ∀ x : ∀ i, Xb i, ‖x‖ < ρU → U' x θ = T (U x θ) θ := by
    intro θ hθ x hx
    obtain ⟨Tθ, -, hc, heq⟩ := hTloc θ hθ
    set h : (∀ i, Xb i) → LeafSp Xb I := fun x => U' x θ - T (U x θ) θ with hhdef
    have hd : DifferentiableOn ℂ h (ball 0 ρU) := by
      have h1 : DifferentiableOn ℂ (fun x => U' x θ) (ball 0 ρU) :=
        (differentiableOn_slice hU' hθ).mono (ball_subset_ball hρUr')
      have h2 : DifferentiableOn ℂ (fun x => U x θ) (ball 0 ρU) :=
        (differentiableOn_slice hsol.U_holo hθ).mono (ball_subset_ball hρUρ')
      have h3 : DifferentiableOn ℂ (fun z => T z θ) (ball 0 bS) :=
        differentiableOn_slice hTholo hθ
      have h4 : DifferentiableOn ℂ (fun x => T (U x θ) θ) (ball 0 ρU) :=
        h3.comp h2 fun y hy => mem_ball_zero_iff.mpr
          ((hUsmall θ hθ y (mem_ball_zero_iff.mp hy)).trans_le haIb)
      exact h1.sub h4
    have han : AnalyticOnNhd ℂ h (ball 0 ρU) := hd.analyticOnNhd_of_completeSpace isOpen_ball
    have hev : h =ᶠ[𝓝 0] 0 := by
      have hUc : Tendsto (fun x => U x θ) (𝓝 0) (𝓝 0) := by
        have := (hsol.U_deriv θ hθ).continuousAt.tendsto
        rwa [hsol.U_zero θ hθ] at this
      filter_upwards [hc, hUc.eventually heq] with y hy1 hy2
      show U' y θ - T (U y θ) θ = 0
      rw [hy1, hy2, sub_self]
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ∀ i, Xb i) ρU).isPreconnected (mem_ball_self hρU) hev
      (mem_ball_zero_iff.mpr hx)
    exact sub_eq_zero.mp this
  have hconj' : ∀ θ ∈ S, ∀ x : ∀ i, Xb i, ‖x‖ < ρU → U x θ = Tinv (U' x θ) θ := by
    intro θ hθ x hx
    rw [hconj θ hθ x hx, hTileft θ hθ _ (hUsmall θ hθ x hx)]
  refine ⟨ρU, aI, bI, T, Tinv, hρU, haI, hbI,
    hTholo.mono (prod_mono (ball_subset_ball haIb) subset_rfl),
    fun θ hθ z hz => hTbound θ hθ z (hz.trans_le haIb),
    fun θ hθ => ⟨hTzero θ hθ, hTderiv θ hθ⟩, hTiholo, hTispec, hTileft,
    fun θ hθ x hx => ⟨hUsmall θ hθ x hx, hconj θ hθ x hx, hconj' θ hθ x hx⟩, ?_⟩
  intro θ hθ x y hx hy
  constructor
  · intro h
    rw [hconj' θ hθ x hx, hconj' θ hθ y hy, h]
  · intro h
    rw [hconj θ hθ x hx, hconj θ hθ y hy, h]

end Main

end QPFoliation
