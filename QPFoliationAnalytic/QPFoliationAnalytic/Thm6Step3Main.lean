import QPFoliationAnalytic.Thm6Step3Norms
import QPFoliationAnalytic.Thm6Step3Bridge
import QPFoliationAnalytic.Thm6Step3Sym

/-!
# Theorem 7, Step 3 in the setting of `Thm6Setting`

`thm6_step3`: under `Thm6Hyp`, an approximate solution `(U^≤, R)` of the invariance equation
(`Thm6Approx`, the output of Steps 1 and 2) whose residual is `O(|x|^{s+1})` with `s > ℶ` can be
corrected to an exact solution `U = U^≤ + U^>` with the same polynomial `R`
(`Thm6Sol`), and `U^> = O(|x|^s)`. Moreover `U` inherits every symmetry (`Thm6Sym`, e.g. realness
or periodicity) of the data that `U^≤` and `R` have (`Thm6SymConcl`): conjugating `U^>` by the
symmetry gives another fixed point of the Newton–Kantorovich problem with the same bound (the
adapted norms and `R⁻¹` are equivariant, `Thm6Step3Sym`), so it is `U^>` by uniqueness.

All constants of the abstract Step 3 (`Step3Hyp`, `Step3Hol`) are derived here: the adapted norms
(Lemma C.2) from (ED-straight-bound) and (ED-inverse-bound), the constants `L₀, L₁, L₂` from the
quantitative inverse function theorem `Thm6Step3Inverse`, `C_r` and `C_U` from the Schwarz lemma.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace QPFoliation

open Set Metric Filter Topology Asymptotics

theorem ev_lt {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f 0) (h : f 0 < c) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), f ρ < c :=
  (hf.tendsto.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

theorem ev_lin (k : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), k * ρ < c :=
  ev_lt (f := fun ρ => k * ρ) (by fun_prop) (by simpa using hc)

/-- For small `ρ` the three smallness conditions of Step 3 hold, provided `α̃⁻¹ β̂^s < 1`. -/
theorem step3_small {s : ℕ} {βh αt rZ : ℝ} (L0 L1 L2 Cr CU : ℝ) (hα : 0 < αt)
    (h0 : αt⁻¹ * βh ^ s < 1) (hrZ : 0 < rZ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), step3q s ρ βh αt L1 CU < 1 ∧
      step3lam s ρ βh αt L0 L1 Cr CU * step3mu s ρ βh αt L1 CU * step3nu s ρ βh L2 < 1 / 2 ∧
      2 * step3lam s ρ βh αt L0 L1 Cr CU < step3M s ρ rZ := by
  have hq : ContinuousAt (fun ρ : ℝ => step3q s ρ βh αt L1 CU) 0 := by unfold step3q; fun_prop
  have hq0 : step3q s 0 βh αt L1 CU = αt⁻¹ * βh ^ s := by simp [step3q]
  have hne : (1 : ℝ) - step3q s 0 βh αt L1 CU ≠ 0 := by rw [hq0]; exact (sub_pos.mpr h0).ne'
  have hmu : ContinuousAt (fun ρ : ℝ => step3mu s ρ βh αt L1 CU) 0 := by
    unfold step3mu
    exact (continuousAt_const.sub hq).inv₀ hne
  have hlam : ContinuousAt (fun ρ : ℝ => step3lam s ρ βh αt L0 L1 Cr CU) 0 := by
    unfold step3lam
    exact hmu.mul (by fun_prop)
  have hnu : ContinuousAt (fun ρ : ℝ => step3nu s ρ βh L2) 0 := by unfold step3nu; fun_prop
  have hlam0 : step3lam s 0 βh αt L0 L1 Cr CU = 0 := by simp [step3lam]
  have e1 := ev_lt hq (c := 1) (by rw [hq0]; exact h0)
  have e2 := ev_lt ((hlam.mul hmu).mul hnu) (c := 1 / 2) (by simp [hlam0])
  have e3 := ev_lt (f := fun ρ => 2 * step3lam s ρ βh αt L0 L1 Cr CU * (2 * ρ ^ s))
    ((continuousAt_const.mul hlam).mul (by fun_prop)) (c := rZ) (by simpa [hlam0] using hrZ)
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with ρ h1 h2 h3 h4
  have h4' : (0 : ℝ) < ρ := h4
  refine ⟨h1, h2, ?_⟩
  unfold step3M
  rw [lt_div_iff₀ (by positivity)]
  exact h3

theorem schwarz_one {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : X → Y} {r M : ℝ}
    (hd : DifferentiableOn ℂ f (ball 0 r)) (hM : ∀ x, ‖x‖ < r → ‖f x‖ ≤ M) (h0 : f 0 = 0)
    {f' : X →L[ℂ] Y} (hf : HasFDerivAt f f' 0) {x : X} (hx : ‖x‖ < r) :
    ‖f x‖ ≤ M * (‖x‖ / r) := by
  have hO : f =O[𝓝 0] fun x : X => ‖x‖ ^ 1 := by
    have := hf.isBigO_sub
    simp only [h0, sub_zero] at this
    simpa using this.norm_right
  simpa using schwarz_order (j := 1) hd hM hO hx

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
  [∀ i, CompleteSpace (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

open Classical in
/-- The adapted norm on the leaf space as an `EqNorm` (the given norm for `θ ∉ S`). -/
noncomputable def lfEq (S : Set E) (ω : E) (Λinv : ∀ i, E → Xb i →L[ℂ] Xb i) (I : Finset ι)
    (αt : ℝ) (K : ℕ) (Cz : ℝ) (hα : 0 < αt)
    (h : ∀ θ ∈ S, ∀ z : LeafSp Xb I, lfNorm ω Λinv I αt K θ z ≤ Cz * ‖z‖) (θ : E) :
    EqNorm (LeafSp Xb I) :=
  if hθ : θ ∈ S then
    { n := lfNorm ω Λinv I αt K θ
      C := Cz
      le := fun z => norm_le_adaptedNorm θ z
      ge := h θ hθ
      add := fun x y => adaptedNorm_add_le (inv_pos.mpr hα) θ x y
      smul := fun c x => by
        have := adaptedNorm_smul_le (τ := fun θ => θ - ω) (A := lfB ω Λinv I) (K := K)
          (inv_pos.mpr hα) θ (c : ℂ) x
        rw [Complex.coe_smul, Complex.norm_real, Real.norm_eq_abs] at this
        exact this }
  else
    { n := fun z => ‖z‖
      C := 1
      le := fun _ => le_rfl
      ge := fun z => by rw [one_mul]
      add := norm_add_le
      smul := fun c x => by rw [norm_smul, Real.norm_eq_abs] }

theorem lfEq_n {αt : ℝ} {K : ℕ} {Cz : ℝ} {hα : 0 < αt}
    {h : ∀ θ ∈ S, ∀ z : LeafSp Xb I, lfNorm ω Λinv I αt K θ z ≤ Cz * ‖z‖} {θ : E} (hθ : θ ∈ S) :
    (lfEq S ω Λinv I αt K Cz hα h θ).n = lfNorm ω Λinv I αt K θ := by
  unfold lfEq
  rw [dif_pos hθ]

set_option maxHeartbeats 4000000 in
/-- **Step 3 of Theorem 7.** An approximate solution with residual of order `s + 1`, `s > ℶ`,
is corrected to an exact solution `U = U^≤ + U^>` of the invariance equation with the same
polynomial `R`, and `U^> = O(|x|^s)`. Every symmetry of the data shared by `U^≤` and `R` is
inherited by `U`. -/
theorem thm6_step3 {σ s : ℕ} {r₁ M₁ : ℝ} {Uap : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF)
    (Ap : Thm6Approx S ω F Λ I σ s r₁ M₁ Uap c) (hσ : 1 ≤ σ) (hs : beth amin bm < s) :
    ∃ (ρ ρ' MU : ℝ) (U : (∀ i, Xb i) → E → LeafSp Xb I),
      Thm6Sol S ω F Λ I σ ρ ρ' MU U c ∧
      (∀ θ ∈ S, (fun x => U x θ - Uap x θ) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ ^ s) ∧
      ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
        Thm6SymConcl S I r₁ γ J Uap c → Thm6SymConcl S I ρ' γ J U c := by
  classical
  have hab := H.amin_le_bm
  have hbm0 := H.bm_pos
  have hr := H.r_pos
  have hr₁ := Ap.r₁_pos
  have hs2 : 1 < s := by
    have h1 := one_le_beth H.amin_pos hab H.bm_lt_one
    have h2 : ((1 : ℕ) : ℝ) < (s : ℝ) := by push_cast; exact lt_of_le_of_lt h1 hs
    exact_mod_cast h2
  obtain ⟨αt, βh, hαt0, hαt, hbβ, hβh1, hrate⟩ := exists_rates H.amin_pos hab H.bm_lt_one hs
  have hβh0 : 0 < βh := hbm0.trans hbβ
  -- the adapted norm on the state space
  obtain ⟨βt, hβt1, hβt2⟩ : ∃ βt, bm < βt ∧ βt < βh := ⟨(bm + βh) / 2, by linarith, by linarith⟩
  obtain ⟨βp, hβp1, hβp2⟩ : ∃ βp, bm < βp ∧ βp < βt := ⟨(bm + βt) / 2, by linarith, by linarith⟩
  have hβp0 : 0 < βp := hbm0.trans hβp1
  have hβt0 : 0 < βt := hβp0.trans hβp2
  obtain ⟨Cs, hCs1, hCs⟩ := H.st_bound hβp1
  have hCs0 : 0 < Cs := by linarith
  obtain ⟨Ks, hKs⟩ := exists_k0 hβp0.le hβp2 Cs
  have hSp : ∀ θ ∈ S, (fun θ => θ + ω) θ ∈ S := fun θ hθ => H.shift' hθ
  have hSm : ∀ θ ∈ S, (fun θ => θ - ω) θ ∈ S := fun θ hθ => H.shift_sub hθ
  obtain ⟨wn, hwn⟩ : ∃ wn : E → (∀ i, Xb i) → ℝ, wn = stNorm ω Λ βt Ks := ⟨_, rfl⟩
  have hw_ge : ∀ θ x, ‖x‖ ≤ wn θ x := fun θ x => by
    subst hwn; exact norm_le_adaptedNorm θ x
  have hw0 : ∀ θ x, 0 ≤ wn θ x := fun θ x => (norm_nonneg _).trans (hw_ge θ x)
  have hw_le : ∀ θ ∈ S, ∀ x, wn θ x ≤ Cs * ‖x‖ := fun θ hθ x => by
    subst hwn
    exact adaptedNorm_le_on (τ := fun θ => θ + ω) (A := stA Λ) hSp hβp0.le hβt0 hβp2.le hCs hθ x
  have hw_con : ∀ θ ∈ S, ∀ x, wn (θ + ω) (stA Λ θ x) ≤ βt * wn θ x := fun θ hθ x => by
    subst hwn
    exact adaptedNorm_contraction_on (τ := fun θ => θ + ω) (A := stA Λ) hSp hβp0.le hβt0 hCs
      hKs hθ x
  have hw_add : ∀ θ x y, wn θ (x + y) ≤ wn θ x + wn θ y := fun θ x y => by
    subst hwn; exact adaptedNorm_add_le hβt0 θ x y
  have hw_zero : ∀ θ, wn θ 0 = 0 := fun θ => by subst hwn; exact adaptedNorm_zero θ
  have hw_cont : ContinuousOn (fun q : (∀ i, Xb i) × E => wn q.2 q.1) (univ ×ˢ S) := by
    subst hwn
    exact continuousOn_adaptedNorm (τ := fun θ => θ + ω) (A := stA Λ) hSp
      (by fun_prop) H.stA_holo.continuousOn
  -- the adapted norm on the leaf space
  obtain ⟨αp, hαp1, hαp2⟩ : ∃ αp, αt < αp ∧ αp < amin :=
    ⟨(αt + amin) / 2, by linarith, by linarith⟩
  have hαp0 : 0 < αp := hαt0.trans hαp1
  obtain ⟨Cz, hCz1, hCz⟩ := H.lf_bound hαp0 hαp2
  have hCz0 : 0 < Cz := by linarith
  have hinv : αp⁻¹ < αt⁻¹ := (inv_lt_inv₀ hαp0 hαt0).mpr hαp1
  have hαpi : 0 ≤ αp⁻¹ := inv_nonneg.mpr hαp0.le
  have hαti : 0 < αt⁻¹ := inv_pos.mpr hαt0
  obtain ⟨Kz, hKz⟩ := exists_k0 hαpi hinv Cz
  have hl_le : ∀ θ ∈ S, ∀ z : LeafSp Xb I, lfNorm ω Λinv I αt Kz θ z ≤ Cz * ‖z‖ :=
    fun θ hθ z => adaptedNorm_le_on (τ := fun θ => θ - ω) (A := lfB ω Λinv I) hSm hαpi hαti
      hinv.le hCz hθ z
  have hl_con : ∀ θ ∈ S, ∀ z : LeafSp Xb I,
      lfNorm ω Λinv I αt Kz θ (leafDiag I (fun i => Λinv i θ) z)
        ≤ αt⁻¹ * lfNorm ω Λinv I αt Kz (θ + ω) z := fun θ hθ z => by
    have := adaptedNorm_contraction_on (τ := fun θ => θ - ω) (A := lfB ω Λinv I) hSm hαpi hαti
      hCz hKz (H.shift' hθ) z
    simp only [lfB, add_sub_cancel_right] at this
    exact this
  obtain ⟨N, hNd⟩ : ∃ N : E → EqNorm (LeafSp Xb I), N = lfEq S ω Λinv I αt Kz Cz hαt0 hl_le :=
    ⟨_, rfl⟩
  have hN : ∀ θ ∈ S, ∀ z, (N θ).n z = lfNorm ω Λinv I αt Kz θ z := fun θ hθ z => by
    subst hNd; rw [lfEq_n hθ]
  have hN_ge : ∀ (θ : E) (z : LeafSp Xb I), ‖z‖ ≤ (N θ).n z := fun θ z => (N θ).le z
  have hN_le : ∀ θ ∈ S, ∀ z, (N θ).n z ≤ Cz * ‖z‖ := fun θ hθ z => by
    rw [hN θ hθ]; exact hl_le θ hθ z
  have hN_con : ∀ θ ∈ S, ∀ z, (N θ).n (leafDiag I (fun i => Λinv i θ) z)
      ≤ αt⁻¹ * (N (θ + ω)).n z := fun θ hθ z => by
    rw [hN θ hθ, hN _ (H.shift' hθ)]; exact hl_con θ hθ z
  -- the polynomial `R` and its inverse
  choose Mc hMc using Ap.c_bound
  obtain ⟨MR, hMRd⟩ : ∃ MR : ℝ, MR = ∑ j ∈ Finset.Icc 1 σ, |Mc j| * (1 : ℝ) ^ j := ⟨_, rfl⟩
  have hMR0 : 0 ≤ MR := by
    rw [hMRd]; exact Finset.sum_nonneg fun j _ => by positivity
  obtain ⟨CLi, hCLi0, hCLi⟩ := H.Li_bound
  have hαI : ∀ i ∈ I, 0 < α i := fun i hi => H.amin_pos.trans_le (H.amin_le i hi)
  have HL : LeafMapHyp S (polyR σ c) (fun θ => leafDiag I fun i => Λ i θ)
      (fun θ => leafDiag I fun i => Λinv i θ) MR CLi :=
    { isOpen := H.isOpen
      holo := (polyR_differentiableOn Ap.c_holo).mono (prod_mono (subset_univ _) subset_rfl)
      bound := fun θ hθ z hz => by rw [hMRd]; exact norm_polyR_le hMc hθ hz.le
      MR_nonneg := hMR0
      zero := fun θ _ => polyR_zero θ
      deriv := fun θ hθ => polyR_hasFDerivAt_zero hσ (Ap.c_one θ hθ)
      left := fun θ hθ z => by
        funext i
        have := H.Λinv_left i (hαI i i.2) θ hθ
        exact congrArg (fun T : Xb i →L[ℂ] Xb i => T (z i)) this
      right := fun θ hθ z => by
        funext i
        have := H.Λinv_right i (hαI i i.2) θ hθ
        exact congrArg (fun T : Xb i →L[ℂ] Xb i => T (z i)) this
      Li_bound := hCLi
      CLi_pos := hCLi0 }
  have hrin0 : 0 < lgRin MR CLi := HL.rin_pos
  have hrZ0 : 0 < lgRZ MR CLi := HL.rZ_pos
  have hK2 := lgK2_pos hMR0
  obtain ⟨LD, hLD⟩ : ∃ LD : ℝ, LD = 8 * CLi ^ 3 * lgK2 MR := ⟨_, rfl⟩
  have hLD0 : 0 < LD := by rw [hLD]; positivity
  obtain ⟨m₁, hm₁d⟩ : ∃ m₁ : ℝ, m₁ = |M₁| / r₁ := ⟨_, rfl⟩
  have hm₁ : 0 ≤ m₁ := by rw [hm₁d]; positivity
  obtain ⟨KF, hKFd⟩ : ∃ KF : ℝ, KF = 16 * |MF| / r ^ 2 := ⟨_, rfl⟩
  have hKF : 0 ≤ KF := by rw [hKFd]; positivity
  obtain ⟨rres, hrres⟩ : ∃ rres : ℝ, rres = min (min r₁ (r / 2)) (r₁ * r / (|MF| + 1)) :=
    ⟨_, rfl⟩
  have hrres0 : 0 < rres := by
    rw [hrres]
    exact lt_min (lt_min hr₁ (half_pos hr)) (div_pos (mul_pos hr₁ hr) (by positivity))
  obtain ⟨Mres, hMresd⟩ : ∃ Mres : ℝ,
      Mres = (∑ j ∈ Finset.Icc 1 σ, |Mc j| * |M₁| ^ j) + |M₁| := ⟨_, rfl⟩
  have hMres : 0 ≤ Mres := by
    rw [hMresd]
    have : 0 ≤ ∑ j ∈ Finset.Icc 1 σ, |Mc j| * |M₁| ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    positivity
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = Cz * (Mres / rres ^ (s + 1)) := ⟨_, rfl⟩
  obtain ⟨CU, hCU⟩ : ∃ CU : ℝ, CU = Cz * m₁ := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = Cz * (2 * CLi) := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ, L1 = Cz * LD := ⟨_, rfl⟩
  have hL10 : 0 < L1 := by rw [hL1]; positivity
  -- Schwarz bounds
  have hU1 : ∀ θ ∈ S, ∀ x : ∀ i, Xb i, ‖x‖ < r₁ → ‖Uap x θ‖ ≤ m₁ * ‖x‖ := fun θ hθ x hx => by
    have g1 : DifferentiableOn ℂ (fun x : ∀ i, Xb i => (x, θ)) (ball 0 r₁) :=
      (differentiable_id.prodMk (differentiable_const θ)).differentiableOn
    have hd : DifferentiableOn ℂ (fun x => Uap x θ) (ball 0 r₁) :=
      Ap.U_holo.comp g1 fun z hz => ⟨hz, hθ⟩
    have := schwarz_one hd (fun y hy => (Ap.U_bound θ hθ y hy).trans (le_abs_self _))
      (Ap.U_zero θ hθ) (Ap.U_deriv θ hθ) hx
    calc ‖Uap x θ‖ ≤ |M₁| * (‖x‖ / r₁) := this
      _ = m₁ * ‖x‖ := by rw [hm₁d]; ring
  have hR1 : ∀ θ ∈ S, ∀ z : LeafSp Xb I, ‖z‖ < 1 → ‖polyR σ c z θ‖ ≤ MR * ‖z‖ :=
    fun θ hθ z hz => by
      have := schwarz_one (HL.fib_diff hθ) (fun y hy => HL.bound θ hθ y hy) (HL.zero θ hθ)
        (HL.deriv θ hθ) hz
      simpa using this
  have hin : ∀ θ ∈ S, ∀ x : ∀ i, Xb i, ‖x‖ < rres → ‖x‖ < r₁ ∧ ‖x‖ < r ∧ ‖F x θ‖ < r₁ :=
    fun θ hθ x hx => by
      rw [hrres] at hx
      obtain ⟨h12, a3⟩ := lt_min_iff.mp hx
      obtain ⟨a1, a2'⟩ := lt_min_iff.mp h12
      have a2 : ‖x‖ < r := by linarith
      refine ⟨a1, a2, ?_⟩
      have hF := H.F_schwarz hθ a2
      have h1 : ‖x‖ * (|MF| + 1) < r₁ * r := (lt_div_iff₀ (by positivity)).mp a3
      have h2 : |MF| * (‖x‖ / r) < r₁ := by
        rw [← mul_div_assoc, div_lt_iff₀ hr]
        nlinarith [norm_nonneg x, abs_nonneg MF]
      linarith
  have hres : ∀ θ ∈ S, ∀ x : ∀ i, Xb i, ‖x‖ < rres →
      ‖polyR σ c (Uap x θ) θ - Uap (F x θ) (θ + ω)‖ ≤ Mres * (‖x‖ / rres) ^ (s + 1) := by
    intro θ hθ x hx
    refine schwarz_order_param
      (G := fun (x : ∀ i, Xb i) (θ : E) => polyR σ c (Uap x θ) θ - Uap (F x θ) (θ + ω))
      (S := S) ?_ ?_ Ap.residual hθ hx
    · intro θ hθ
      have g1 : DifferentiableOn ℂ (fun x : ∀ i, Xb i => (x, θ)) (ball 0 rres) :=
        (differentiable_id.prodMk (differentiable_const θ)).differentiableOn
      have d1 : DifferentiableOn ℂ (fun x => Uap x θ) (ball 0 rres) :=
        Ap.U_holo.comp g1 fun z hz =>
          ⟨mem_ball_zero_iff.mpr (hin θ hθ z (mem_ball_zero_iff.mp hz)).1, hθ⟩
      have d2 : DifferentiableOn ℂ (fun x => (Uap x θ, θ)) (ball 0 rres) :=
        d1.prodMk (differentiableOn_const θ)
      have d3 : DifferentiableOn ℂ (fun x => polyR σ c (Uap x θ) θ) (ball 0 rres) :=
        (polyR_differentiableOn Ap.c_holo).comp d2 fun z _ => ⟨mem_univ _, hθ⟩
      have d4 : DifferentiableOn ℂ (fun x => F x θ) (ball 0 rres) :=
        H.F_holo.comp g1 fun z hz =>
          ⟨mem_ball_zero_iff.mpr (hin θ hθ z (mem_ball_zero_iff.mp hz)).2.1, hθ⟩
      have d5 : DifferentiableOn ℂ (fun x => (F x θ, θ + ω)) (ball 0 rres) :=
        d4.prodMk (differentiableOn_const _)
      have d6 : DifferentiableOn ℂ (fun x => Uap (F x θ) (θ + ω)) (ball 0 rres) :=
        Ap.U_holo.comp d5 fun z hz =>
          ⟨mem_ball_zero_iff.mpr (hin θ hθ z (mem_ball_zero_iff.mp hz)).2.2, H.shift' hθ⟩
      exact d3.sub d6
    · intro θ hθ x hx
      obtain ⟨a1, a2, a3⟩ := hin θ hθ x hx
      have b1 := Ap.U_bound θ hθ x a1
      have b2 := norm_polyR_le (σ := σ) hMc hθ (b1.trans (le_abs_self _))
      have b3 := Ap.U_bound (θ + ω) (H.shift' hθ) (F x θ) a3
      rw [hMresd]
      exact (norm_sub_le _ _).trans (add_le_add b2 (b3.trans (le_abs_self _)))
  -- the choice of `ρ`
  have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < rres := by simpa using ev_lin 1 hrres0
  have e2 := ev_lin (Cs * KF) (sub_pos.mpr hβt2)
  have e3 := ev_lin CU (half_pos hrZ0)
  have e4 := ev_lin m₁ hrin0
  have e5 := ev_lin (Cz * MR * m₁) hrZ0
  have e6 := step3_small (s := s) (βh := βh) L0 L1 L1 Cr CU hαt0 hrate hrZ0
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρ4, hρ5, ⟨hq, hh, hM⟩, hρ0'⟩ :=
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and self_mem_nhdsWithin)))))).exists
  have hρ0 : 0 < ρ := hρ0'
  have hρr₁ : ρ < r₁ := by
    rw [hrres] at hρ1
    exact (lt_min_iff.mp (lt_min_iff.mp hρ1).1).1
  have hρr : ρ < r / 2 := by
    rw [hrres] at hρ1
    exact (lt_min_iff.mp (lt_min_iff.mp hρ1).1).2
  have hxw : ∀ θ x, wn θ x < ρ → ‖x‖ < ρ := fun θ x h => lt_of_le_of_lt (hw_ge θ x) h
  have hcon : ∀ θ ∈ S, ∀ x, wn θ x < ρ → wn (θ + ω) (F x θ) ≤ βh * wn θ x :=
    fun θ hθ x hx => by
      have hxρ := hxw θ x hx
      have hT := H.F_taylor hθ (hxρ.trans hρr)
      rw [← hKFd] at hT
      have h1 : wn (θ + ω) (F x θ)
          ≤ wn (θ + ω) (stA Λ θ x) + wn (θ + ω) (F x θ - stA Λ θ x) := by
        have := hw_add (θ + ω) (stA Λ θ x) (F x θ - stA Λ θ x)
        rwa [add_sub_cancel] at this
      have h2 := hw_con θ hθ x
      have h3 := hw_le (θ + ω) (H.shift' hθ) (F x θ - stA Λ θ x)
      have h4 : ‖x‖ ^ 2 ≤ ρ * wn θ x := by
        rw [sq]; exact mul_le_mul hxρ.le (hw_ge θ x) (norm_nonneg _) hρ0.le
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hCs0.le hKF)
      have h6 := mul_le_mul_of_nonneg_left hT hCs0.le
      have h7 := mul_le_mul_of_nonneg_right hρ2.le (hw0 θ x)
      linarith
  have hcon_lt : ∀ θ ∈ S, ∀ x, wn θ x < ρ → wn (θ + ω) (F x θ) ≤ wn θ x := fun θ hθ x hx =>
    (hcon θ hθ x hx).trans (mul_le_of_le_one_left (hw0 θ x) hβh1.le)
  have hFρ : ∀ θ ∈ S, ∀ x, wn θ x < ρ → ‖F x θ‖ < ρ := fun θ hθ x hx =>
    lt_of_le_of_lt ((hw_ge _ _).trans (hcon_lt θ hθ x hx)) hx
  have hUρ : ∀ θ ∈ S, ∀ x, wn θ x < ρ → ‖Uap x θ‖ ≤ m₁ * ρ := fun θ hθ x hx =>
    (hU1 θ hθ x ((hxw θ x hx).trans hρr₁)).trans
      (mul_le_mul_of_nonneg_left (hxw θ x hx).le hm₁)
  have hopenW : IsOpen (brW S wn ρ) := by
    have := hw_cont.isOpen_inter_preimage (isOpen_univ.prod H.isOpen) (isOpen_Iio (a := ρ))
    have e : brW S wn ρ
        = (univ ×ˢ S) ∩ (fun q : (∀ i, Xb i) × E => wn q.2 q.1) ⁻¹' Iio ρ := by
      ext q; simp [brW]
    rw [e]; exact this
  have h0Z : ‖(0 : LeafSp Xb I)‖ < lgRZ MR CLi := by simpa using hrZ0
  have hDlip : ∀ θ ∈ S, ∀ u v : LeafSp Xb I, ‖u‖ < lgRZ MR CLi → ‖v‖ < lgRZ MR CLi →
      ∀ x : LeafSp Xb I,
      (N θ).n ((lgInvD (polyR σ c) (lgRin MR CLi) u θ - lgInvD (polyR σ c) (lgRin MR CLi) v θ) x)
        ≤ L1 * (N (θ + ω)).n (u - v) * (N (θ + ω)).n x := fun θ hθ u v hu hv x => by
    have h1 := hN_le θ hθ
      ((lgInvD (polyR σ c) (lgRin MR CLi) u θ - lgInvD (polyR σ c) (lgRin MR CLi) v θ) x)
    have h2 := HL.lgInvD_lip hθ hu hv
    rw [← hLD] at h2
    have h3 := ContinuousLinearMap.le_opNorm
      (lgInvD (polyR σ c) (lgRin MR CLi) u θ - lgInvD (polyR σ c) (lgRin MR CLi) v θ) x
    have h4 := hN_ge (θ + ω) (u - v)
    have h5 := hN_ge (θ + ω) x
    have h6 : (0 : ℝ) ≤ LD * (N (θ + ω)).n (u - v) :=
      mul_nonneg hLD0.le ((norm_nonneg _).trans h4)
    calc _ ≤ Cz * ‖(lgInvD (polyR σ c) (lgRin MR CLi) u θ
            - lgInvD (polyR σ c) (lgRin MR CLi) v θ) x‖ := h1
      _ ≤ Cz * (LD * (N (θ + ω)).n (u - v) * (N (θ + ω)).n x) := by
          refine mul_le_mul_of_nonneg_left ?_ hCz0.le
          exact h3.trans (mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h4 hLD0.le)) h5
            (norm_nonneg _) h6)
      _ = L1 * (N (θ + ω)).n (u - v) * (N (θ + ω)).n x := by rw [hL1]; ring
  have hB : BridgeHyp S ω wn N F Uap (polyR σ c)
      (fun u θ => lgInv (polyR σ c) (lgRin MR CLi) u θ)
      (fun u θ => lgInvD (polyR σ c) (lgRin MR CLi) u θ) s ρ βh αt L0 L1 L1 Cr CU
      (lgRZ MR CLi) :=
    { isOpenW := hopenW
      shift := fun θ hθ => H.shift' hθ
      ρ_pos := hρ0
      rZ_pos := hrZ0
      βh_pos := hβh0
      βh_le := hβh1.le
      αt_pos := hαt0
      L0_nonneg := by rw [hL0]; positivity
      L1_nonneg := hL10.le
      L2_pos := hL10
      Cr_nonneg := by rw [hCr]; positivity
      CU_nonneg := by rw [hCU]; positivity
      w_nonneg := hw0
      contract := hcon
      F_holo := H.F_holo.mono fun q hq =>
        ⟨mem_ball_zero_iff.mpr ((hxw _ _ hq.2).trans (by linarith)), hq.1⟩
      U_holo := Ap.U_holo.mono fun q hq =>
        ⟨mem_ball_zero_iff.mpr ((hxw _ _ hq.2).trans hρr₁), hq.1⟩
      Gi_holo := fun θ hθ u hu => HL.lgInv_differentiableAt hθ hu
      GiD_holo := fun θ hθ u hu => HL.lgInvD_differentiableAt hθ hu
      hasFDeriv := fun θ hθ u hu => HL.lgInv_hasFDerivAt hθ hu
      lip0 := fun θ hθ u v hu hv => by
        have h1 := hN_le θ hθ
          (lgInv (polyR σ c) (lgRin MR CLi) u θ - lgInv (polyR σ c) (lgRin MR CLi) v θ)
        have h2 := HL.lgInv_lip hθ hu hv
        have h3 := hN_ge (θ + ω) (u - v)
        calc _ ≤ Cz * ‖lgInv (polyR σ c) (lgRin MR CLi) u θ
              - lgInv (polyR σ c) (lgRin MR CLi) v θ‖ := h1
          _ ≤ Cz * (2 * CLi * (N (θ + ω)).n (u - v)) :=
              mul_le_mul_of_nonneg_left
                (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hCz0.le
          _ = L0 * (N (θ + ω)).n (u - v) := by rw [hL0]; ring
      lip1 := fun θ hθ u hu x => by
        have := hDlip θ hθ u 0 hu h0Z x
        rw [sub_zero] at this
        exact this
      lip2 := fun θ hθ u v hu hv x => hDlip θ hθ u v hu hv x
      adapted := fun θ hθ x => by
        show (N θ).n (lgInvD (polyR σ c) (lgRin MR CLi) 0 θ x) ≤ _
        rw [HL.lgInvD_zero hθ]
        exact hN_con θ hθ x
      a_bound := fun θ hθ x hx => by
        have hF := hFρ θ hθ x hx
        have h1 := hN_le (θ + ω) (H.shift' hθ) (Uap (F x θ) (θ + ω))
        have h2 := hU1 (θ + ω) (H.shift' hθ) (F x θ) (hF.trans hρr₁)
        calc _ ≤ Cz * ‖Uap (F x θ) (θ + ω)‖ := h1
          _ ≤ Cz * (m₁ * ρ) := mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left hF.le hm₁)) hCz0.le
          _ = CU * ρ := by rw [hCU]; ring
      a_small := hρ3.le
      R_left := fun θ hθ x hx =>
        HL.lgInv_eq hθ (lt_of_le_of_lt (hUρ θ hθ x hx) hρ4) rfl
      R_small := fun θ hθ x hx => by
        have hu := hUρ θ hθ x hx
        have hu1 : ‖Uap x θ‖ < 1 :=
          lt_of_le_of_lt hu (hρ4.trans (lt_of_le_of_lt HL.rin_le (by norm_num)))
        have h1 := hN_le (θ + ω) (H.shift' hθ) (polyR σ c (Uap x θ) θ)
        have h2 := hR1 θ hθ _ hu1
        calc _ ≤ Cz * ‖polyR σ c (Uap x θ) θ‖ := h1
          _ ≤ Cz * (MR * (m₁ * ρ)) := mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left hu hMR0)) hCz0.le
          _ = Cz * MR * m₁ * ρ := by ring
          _ < lgRZ MR CLi := hρ5
      R_right := fun θ hθ u hu => (HL.lgInv_spec hθ hu).2
      residual := fun θ hθ x hx => by
        have hx' := hxw θ x hx
        have h1 := hN_le (θ + ω) (H.shift' hθ)
          (polyR σ c (Uap x θ) θ - Uap (F x θ) (θ + ω))
        have h2 := hres θ hθ x (hx'.trans hρ1)
        have h3 : (‖x‖ / rres) ^ (s + 1) ≤ wn θ x ^ (s + 1) / rres ^ (s + 1) := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hw_ge θ x) _) (by positivity)
        calc _ ≤ Cz * ‖polyR σ c (Uap x θ) θ - Uap (F x θ) (θ + ω)‖ := h1
          _ ≤ Cz * (Mres * (wn θ x ^ (s + 1) / rres ^ (s + 1))) :=
              mul_le_mul_of_nonneg_left
                (h2.trans (mul_le_mul_of_nonneg_left h3 hMres)) hCz0.le
          _ = Cr * wn θ x ^ (s + 1) := by rw [hCr]; ring }
  obtain ⟨D, hD1, hD2, hD3, hD4, hD5⟩ := step3_bridge hB hq hh hM
  obtain ⟨hrmM, hrmP⟩ := hB.rhoMinus_lt hq hh hM
  obtain ⟨rm, hrm⟩ : ∃ rm : ℝ, rm = rhoMinus (step3lam s ρ βh αt L0 L1 Cr CU)
      (step3mu s ρ βh αt L1 CU) (step3nu s ρ βh L1) := ⟨_, rfl⟩
  rw [← hrm] at hD1 hrmM hrmP
  have hρ'ρ : ρ / Cs ≤ ρ := div_le_self hρ0.le hCs1
  have hW : ∀ θ ∈ S, ∀ x : ∀ i, Xb i, ‖x‖ < ρ / Cs → wn θ x < ρ := fun θ hθ x hx => by
    rw [lt_div_iff₀ hCs0] at hx
    exact lt_of_le_of_lt (hw_le θ hθ x) (by linarith)
  have hDn : ∀ θ ∈ S, ∀ x, wn θ x < ρ → ‖D x θ‖ ≤ |rm| * wn θ x ^ s := fun θ hθ x hx =>
    (hN_ge θ _).trans ((hD1 θ hθ x hx).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hw0 θ x) _)))
  have hDO : ∀ θ ∈ S, (fun x => D x θ) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x‖ ^ s := fun θ hθ => by
    refine IsBigO.of_bound (|rm| * Cs ^ s) ?_
    have hev : ∀ᶠ x : ∀ i, Xb i in 𝓝 0, ‖x‖ < ρ / Cs := by
      have h0 : ‖(0 : ∀ i, Xb i)‖ < ρ / Cs := by simpa using div_pos hρ0 hCs0
      exact (continuous_norm.tendsto (0 : ∀ i, Xb i)).eventually (gt_mem_nhds h0)
    filter_upwards [hev] with x hx
    have h1 := hDn θ hθ x (hW θ hθ x hx)
    have h2 : wn θ x ^ s ≤ (Cs * ‖x‖) ^ s := pow_le_pow_left₀ (hw0 θ x) (hw_le θ hθ x) s
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    calc ‖D x θ‖ ≤ |rm| * wn θ x ^ s := h1
      _ ≤ |rm| * (Cs * ‖x‖) ^ s := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |rm| * Cs ^ s * ‖x‖ ^ s := by rw [mul_pow]; ring
  have hD0 : ∀ θ ∈ S, D 0 θ = 0 := fun θ hθ => by
    have := hDn θ hθ 0 (by rw [hw_zero]; exact hρ0)
    rw [hw_zero, zero_pow (by omega), mul_zero] at this
    exact norm_le_zero_iff.mp this
  have hsub1 : ball (0 : ∀ i, Xb i) (ρ / Cs) ×ˢ S ⊆ ball (0 : ∀ i, Xb i) r₁ ×ˢ S :=
    prod_mono (ball_subset_ball (hρ'ρ.trans hρr₁.le)) subset_rfl
  have hsub2 : ball (0 : ∀ i, Xb i) (ρ / Cs) ×ˢ S ⊆ brW S wn ρ := fun q hq =>
    ⟨hq.2, hW _ hq.2 _ (mem_ball_zero_iff.mp hq.1)⟩
  refine ⟨ρ / Cs / Cs, ρ / Cs, |M₁| + |rm| * ρ ^ s, fun x θ => Uap x θ + D x θ, ?_, ?_, ?_⟩
  · exact
      { ρ_pos := by positivity
        ρ_le := div_le_self (by positivity) hCs1
        U_holo := (Ap.U_holo.mono hsub1).add (hD3.mono hsub2)
        U_bound := fun θ hθ x hx => by
          have hw := hW θ hθ x hx
          have h1 := Ap.U_bound θ hθ x (hx.trans_le (hρ'ρ.trans hρr₁.le))
          have h2 := hDn θ hθ x hw
          have h3 : wn θ x ^ s ≤ ρ ^ s := pow_le_pow_left₀ (hw0 θ x) hw.le s
          exact (norm_add_le _ _).trans (add_le_add (h1.trans (le_abs_self _))
            (h2.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))))
        c_holo := Ap.c_holo
        c_bound := Ap.c_bound
        c_one := Ap.c_one
        U_zero := fun θ hθ => by
          show Uap 0 θ + D 0 θ = 0
          rw [Ap.U_zero θ hθ, hD0 θ hθ, add_zero]
        U_deriv := fun θ hθ => by
          have h1 : (fun x => D x θ) =O[𝓝 0] fun x : ∀ i, Xb i => ‖x - 0‖ ^ s := by
            simpa using hDO θ hθ
          have h2 : HasFDerivAt (fun x => Uap x θ + D x θ) (leafProj Xb I + 0) 0 :=
            (Ap.U_deriv θ hθ).add (h1.hasFDerivAt hs2)
          rwa [add_zero] at h2
        maps := fun θ hθ x hx => by
          rw [lt_div_iff₀ hCs0] at hx
          have hx1 : wn θ x < ρ / Cs := lt_of_le_of_lt (hw_le θ hθ x) (by linarith)
          have hw := hx1.trans_le hρ'ρ
          exact lt_of_le_of_lt ((hw_ge _ _).trans (hcon_lt θ hθ x hw)) hx1
        invariance := fun θ hθ x hx => by
          have hx1 : ‖x‖ < ρ / Cs := hx.trans_le (div_le_self (by positivity) hCs1)
          exact hD2 θ hθ x (hW θ hθ x hx1) }
  · intro θ hθ
    refine (hDO θ hθ).congr_left fun x => ?_
    simp
  · -- symmetries: `J⁻¹ ∘ U^> ∘ (J, γ)` is another fixed point, hence `U^>` by uniqueness
    intro γ φ J Hs hUap
    obtain ⟨hUa, hc⟩ := hUap
    have hwS : ∀ θ ∈ S, ∀ x, wn (γ θ) (symJ J x) = wn θ x := fun θ hθ x => by
      subst hwn; exact H.stNorm_sym Hs βt Ks hθ x
    have hNS : ∀ θ ∈ S, ∀ z, (N (γ θ)).n (symJI I J z) = (N θ).n z := fun θ hθ z => by
      rw [hN _ (Hs.γ_mem θ hθ), hN θ hθ]; exact H.lfNorm_sym Hs αt Kz hθ z
    have hGS : ∀ θ ∈ S, ∀ u, lgInv (polyR σ c) (lgRin MR CLi) (symJI I J u) (γ θ)
        = symJI I J (lgInv (polyR σ c) (lgRin MR CLi) u θ) := fun θ hθ u =>
      HL.lgInv_polyR_sym Hs.γ_mem hθ (fun j m => hc j θ hθ m) u
    let D' : (∀ i, Xb i) → E → LeafSp Xb I := fun x θ =>
      symJI I (fun i => (J i).symm) (D (symJ J x) (γ θ))
    have hD'J : ∀ x θ, symJI I J (D' x θ) = D (symJ J x) (γ θ) := fun x θ => symJI_symm' _
    have hxr : ∀ θ x, wn θ x < ρ → ‖x‖ < r₁ := fun θ x h => (hxw θ x h).trans hρr₁
    have hb' : ∀ θ ∈ S, ∀ x, wn θ x < ρ → (N θ).n (D' x θ) ≤ rm * wn θ x ^ s :=
      fun θ hθ x hx => by
        have hw' : wn (γ θ) (symJ J x) < ρ := by rw [hwS θ hθ x]; exact hx
        rw [← hNS θ hθ, hD'J, ← hwS θ hθ x]
        exact hD1 _ (Hs.γ_mem θ hθ) _ hw'
    have hf' : ∀ θ ∈ S, ∀ x, wn θ x < ρ → Uap x θ + D' x θ
        = lgInv (polyR σ c) (lgRin MR CLi) (Uap (F x θ) (θ + ω) + D' (F x θ) (θ + ω)) θ :=
      fun θ hθ x hx => by
        have hw' : wn (γ θ) (symJ J x) < ρ := by rw [hwS θ hθ x]; exact hx
        have hθ' := H.shift' hθ
        have hy : wn (θ + ω) (F x θ) < ρ := lt_of_le_of_lt (hcon_lt θ hθ x hx) hx
        have h1 := hD4 _ (Hs.γ_mem θ hθ) _ hw'
        rw [Hs.F_sym θ hθ x ((hxw θ x hx).trans (by linarith [hρr, H.r_pos])), ← Hs.γ_add θ, hUa _ hθ' _ (hxr _ _ hy), ← hD'J (F x θ) (θ + ω),
          ← symJI_add, hGS _ hθ, hUa _ hθ x (hxr _ _ hx), ← hD'J x θ, ← symJI_add] at h1
        exact symJI_injective h1
    have huniq := hD5 D' rm hrmM hrmP hb' hf'
    have hDsym : ∀ θ ∈ S, ∀ x, wn θ x < ρ → D (symJ J x) (γ θ) = symJI I J (D x θ) :=
      fun θ hθ x hx => by rw [← hD'J, huniq θ hθ x hx]
    refine ⟨fun θ hθ x hx => ?_, hc⟩
    have hx1 : ‖x‖ < ρ := hx.trans_le hρ'ρ
    show Uap (symJ J x) (γ θ) + D (symJ J x) (γ θ) = symJI I J (Uap x θ + D x θ)
    rw [symJI_add, hUa θ hθ x (hx1.trans hρr₁), hDsym θ hθ x (hW θ hθ x hx)]

end Main

end QPFoliation
