import QPFoliationAnalytic.StripDichotomyAlg

/-!
# Lemma C.1, part 6: the dichotomy bounds on a strip (hyperbolic case)

The products `Φ(θ,n) P(θ)` and `N(θ)⋯N(θ+(n-1)ω)(I - P(θ+nω))` are holomorphic and bounded on the
thin strip, and for one large `n₀` they are small at the real points. By the Schwarz estimate they
are still small on a thinner strip, and sub-multiplicativity gives exponential bounds there, with
any rates `a' > a`, `b' > b`.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

/-- From a block estimate `w n₀ ≤ ρ^{n₀}` and sub-multiplicativity to `w k ≤ C' ρ^k`. -/
theorem geom_bound_of_block {T : Type*} {S : Set T} {w : ℕ → T → ℝ} {B ρ : ℝ} {n₀ : ℕ}
    (hw0 : ∀ n θ, 0 ≤ w n θ)
    (hmul : ∀ θ ∈ S, ∀ n m, ∃ θ₁ ∈ S, ∃ θ₂ ∈ S, w (n + m) θ ≤ w n θ₁ * w m θ₂)
    (hB1 : 1 ≤ B) (hB : ∀ θ ∈ S, ∀ n ≤ n₀, w n θ ≤ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hn0 : 0 < n₀) (hn₀ : ∀ θ ∈ S, w n₀ θ ≤ ρ ^ n₀) :
    ∀ θ ∈ S, ∀ k, w k θ ≤ B * B * (ρ ^ n₀)⁻¹ * ρ ^ k := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hρn : 0 < ρ ^ n₀ := pow_pos hρ0 _
  have step1 : ∀ q, ∀ θ ∈ S, w ((q + 1) * n₀) θ ≤ (ρ ^ n₀) ^ (q + 1) := by
    intro q
    induction q with
    | zero => intro θ hθ; simpa using hn₀ θ hθ
    | succ q ih =>
      intro θ hθ
      have e : (q + 1 + 1) * n₀ = (q + 1) * n₀ + n₀ := by ring
      obtain ⟨θ₁, h₁, θ₂, h₂, hle⟩ := hmul θ hθ ((q + 1) * n₀) n₀
      rw [e]
      calc w ((q + 1) * n₀ + n₀) θ ≤ w ((q + 1) * n₀) θ₁ * w n₀ θ₂ := hle
        _ ≤ (ρ ^ n₀) ^ (q + 1) * ρ ^ n₀ :=
            mul_le_mul (ih θ₁ h₁) (hn₀ θ₂ h₂) (hw0 _ _) (by positivity)
        _ = (ρ ^ n₀) ^ (q + 1 + 1) := (pow_succ _ _).symm
  have step2 : ∀ q, ∀ θ ∈ S, w (q * n₀) θ ≤ B * (ρ ^ n₀) ^ q := by
    intro q θ hθ
    cases q with
    | zero => simpa using hB θ hθ 0 (Nat.zero_le _)
    | succ q =>
      refine (step1 q θ hθ).trans ?_
      have : 0 ≤ (ρ ^ n₀) ^ (q + 1) := by positivity
      nlinarith
  intro θ hθ k
  obtain ⟨θ₁, h₁, θ₂, h₂, hle⟩ := hmul θ hθ (k / n₀ * n₀) (k % n₀)
  rw [Nat.div_add_mod'] at hle
  have hr : k % n₀ ≤ n₀ := (Nat.mod_lt k hn0).le
  have h3 := step2 (k / n₀) θ₁ h₁
  have h4 := hB θ₂ h₂ (k % n₀) hr
  have h5 : (ρ ^ n₀) ^ (k / n₀) ≤ (ρ ^ n₀)⁻¹ * ρ ^ k := by
    have e : ρ ^ k = (ρ ^ n₀) ^ (k / n₀) * ρ ^ (k % n₀) := by
      rw [← pow_mul, ← pow_add, mul_comm n₀, Nat.div_add_mod']
    have h6 : ρ ^ n₀ ≤ ρ ^ (k % n₀) := pow_le_pow_of_le_one hρ0.le hρ1 hr
    rw [e, ← mul_assoc, mul_comm (ρ ^ n₀)⁻¹, mul_assoc]
    have h7 : 1 ≤ (ρ ^ n₀)⁻¹ * ρ ^ (k % n₀) := by
      rw [inv_mul_eq_div, one_le_div hρn]; exact h6
    have : 0 ≤ (ρ ^ n₀) ^ (k / n₀) := by positivity
    nlinarith
  calc w k θ ≤ w (k / n₀ * n₀) θ₁ * w (k % n₀) θ₂ := hle
    _ ≤ (B * (ρ ^ n₀) ^ (k / n₀)) * B := mul_le_mul h3 h4 (hw0 _ _) (by positivity)
    _ ≤ (B * ((ρ ^ n₀)⁻¹ * ρ ^ k)) * B := by gcongr
    _ = B * B * (ρ ^ n₀)⁻¹ * ρ ^ k := by ring

/-- For `a < a'` eventually `C a^n ≤ a'^n / 2`. -/
theorem eventually_block {C a a' : ℝ} (ha0 : 0 ≤ a) (haa : a < a') :
    ∀ᶠ n : ℕ in atTop, C * a ^ n ≤ a' ^ n / 2 := by
  have ha' : 0 < a' := ha0.trans_lt haa
  have hr : a / a' < 1 := (div_lt_one ha').mpr haa
  have hr0 : 0 ≤ a / a' := div_nonneg ha0 ha'.le
  have ht : Tendsto (fun n : ℕ => C * (a / a') ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have hpos := pow_pos ha' n
  have e : C * a ^ n = C * (a / a') ^ n * a' ^ n := by rw [div_pow]; field_simp
  rw [e]
  have hn' : C * (a / a') ^ n < 1 / 2 := hn
  nlinarith

section Generic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] {ω : E}

theorem differentiableAt_propagator {A : E → X →L[ℂ] X} {S : Set E}
    (hS : ∀ θ ∈ S, θ + ω ∈ S) (hd : ∀ θ ∈ S, DifferentiableAt ℂ A θ) (n : ℕ) :
    ∀ θ ∈ S, DifferentiableAt ℂ (fun θ => propagator (fun θ : E => θ + ω) A θ n) θ := by
  induction n with
  | zero => intro θ _; exact differentiableAt_const _
  | succ n ih =>
    intro θ hθ
    have h1 : DifferentiableAt ℂ (fun θ : E => propagator (fun θ : E => θ + ω) A (θ + ω) n) θ :=
      DifferentiableAt.comp θ (g := fun θ => propagator (fun θ : E => θ + ω) A θ n)
        (f := fun θ : E => θ + ω) (ih _ (hS θ hθ)) (by fun_prop)
    exact h1.clm_comp (hd θ hθ)

theorem differentiableAt_cocC {Nc : E → X →L[ℂ] X} {S : Set E}
    (hS : ∀ θ ∈ S, θ + ω ∈ S) (hd : ∀ θ ∈ S, DifferentiableAt ℂ Nc θ) (n : ℕ) :
    ∀ θ ∈ S, DifferentiableAt ℂ (fun θ => cocC Nc ω θ n) θ := by
  induction n with
  | zero => intro θ _; exact differentiableAt_const _
  | succ n ih =>
    intro θ hθ
    have h1 : DifferentiableAt ℂ (fun θ : E => cocC Nc ω (θ + ω) n) θ :=
      DifferentiableAt.comp θ (g := fun θ => cocC Nc ω θ n)
        (f := fun θ : E => θ + ω) (ih _ (hS θ hθ)) (by fun_prop)
    exact (hd θ hθ).clm_comp h1

theorem norm_propagator_le {A : E → X →L[ℂ] X} {S : Set E} {K : ℝ}
    (hS : ∀ θ ∈ S, θ + ω ∈ S) (hK1 : 1 ≤ K) (hK : ∀ θ ∈ S, ‖A θ‖ ≤ K) (n : ℕ) :
    ∀ θ ∈ S, ‖propagator (fun θ : E => θ + ω) A θ n‖ ≤ K ^ n := by
  induction n with
  | zero =>
    intro θ _
    show ‖ContinuousLinearMap.id ℂ X‖ ≤ K ^ 0
    rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    intro θ hθ
    show ‖(propagator (fun θ : E => θ + ω) A (θ + ω) n).comp (A θ)‖ ≤ K ^ (n + 1)
    calc _ ≤ ‖propagator (fun θ : E => θ + ω) A (θ + ω) n‖ * ‖A θ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K ^ n * K := mul_le_mul (ih _ (hS θ hθ)) (hK θ hθ) (norm_nonneg _) (by positivity)
      _ = K ^ (n + 1) := (pow_succ _ _).symm

theorem norm_cocC_le {Nc : E → X →L[ℂ] X} {S : Set E} {K : ℝ}
    (hS : ∀ θ ∈ S, θ + ω ∈ S) (hK1 : 1 ≤ K) (hK : ∀ θ ∈ S, ‖Nc θ‖ ≤ K) (n : ℕ) :
    ∀ θ ∈ S, ‖cocC Nc ω θ n‖ ≤ K ^ n := by
  induction n with
  | zero =>
    intro θ _
    show ‖ContinuousLinearMap.id ℂ X‖ ≤ K ^ 0
    rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    intro θ hθ
    show ‖(Nc θ).comp (cocC Nc ω (θ + ω) n)‖ ≤ K ^ (n + 1)
    calc _ ≤ ‖Nc θ‖ * ‖cocC Nc ω (θ + ω) n‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * K ^ n := mul_le_mul (hK θ hθ) (ih _ (hS θ hθ)) (norm_nonneg _) (by positivity)
      _ = K ^ (n + 1) := (pow_succ' _ _).symm

end Generic

section Bounds

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {conj : E → E} {ω : E} {A : E → X →L[ℂ] X} {δ₀ M : ℝ}

/-- `Φ(θ,n) P(θ)` with the extended projection. -/
noncomputable def stabFam (A : E → X →L[ℂ] X) (ω : E) (n : ℕ) (θ : E) : X →L[ℂ] X :=
  (propagator (fun θ : E => θ + ω) A θ n).comp (Pext A ω θ)

/-- `N(θ)⋯N(θ+(n-1)ω) (I - P(θ+nω))` with the extended `N` and `P`. -/
noncomputable def unstFam (A : E → X →L[ℂ] X) (ω : E) (n : ℕ) (θ : E) : X →L[ℂ] X :=
  (cocC (Next A ω) ω θ n).comp (ContinuousLinearMap.id ℂ X - Pext A ω (θ + n • ω))

namespace StripHyp

variable (H : StripHyp conj ω A δ₀ M) {P N : realPts conj → X →L[ℝ] X} {C a b : ℝ}
  (hD : IsDichotomyGen (realShift H.isConj H.omega) (fun θ => (A θ).restrictScalars ℝ) P N C a b)
  (ha0 : 0 ≤ a) (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1)
include H hD ha0 ha hb0 hb

local notation "δ₁" => thinWidth δ₀ M (lemma3Const C a b)

theorem mem_add_nsmul {δ : ℝ} {θ : E} (hθ : θ ∈ strip conj δ) (n : ℕ) :
    θ + n • ω ∈ strip conj δ := by
  have := H.isConj.add_zsmul_mem_strip hθ H.omega (n : ℤ)
  rwa [natCast_zsmul] at this

theorem propagator_comp_Pext {θ : E} (hθ : θ ∈ strip conj δ₁) (n : ℕ) :
    (propagator (fun θ : E => θ + ω) A θ n).comp (Pext A ω θ)
      = (Pext A ω (θ + n • ω)).comp (propagator (fun θ : E => θ + ω) A θ n) := by
  induction n generalizing θ with
  | zero => simp [propagator]
  | succ n ih =>
    have e2 : θ + (n + 1) • ω = (θ + ω) + n • ω := by rw [add_smul, one_smul]; abel
    have hinv := (H.ext_identities hD ha0 ha hb0 hb hθ).2.1
    show ((propagator (fun θ : E => θ + ω) A (θ + ω) n).comp (A θ)).comp (Pext A ω θ)
      = (Pext A ω (θ + (n + 1) • ω)).comp
          ((propagator (fun θ : E => θ + ω) A (θ + ω) n).comp (A θ))
    rw [e2, ContinuousLinearMap.comp_assoc, ← hinv, ← ContinuousLinearMap.comp_assoc,
      ih (H.isConj.add_mem_strip hθ H.omega), ContinuousLinearMap.comp_assoc]

theorem stabFam_add {θ : E} (hθ : θ ∈ strip conj δ₁) (n m : ℕ) :
    stabFam A ω (n + m) θ = (stabFam A ω m (θ + n • ω)).comp (stabFam A ω n θ) := by
  have h1 := H.propagator_comp_Pext hD ha0 ha hb0 hb hθ n
  have h2 := (H.ext_identities hD ha0 ha hb0 hb hθ).1
  ext v
  have h1v := DFunLike.congr_fun h1 (Pext A ω θ v)
  have h2v := DFunLike.congr_fun h2 v
  simp only [ContinuousLinearMap.comp_apply] at h1v h2v
  simp only [stabFam, propagator_add, ContinuousLinearMap.comp_apply]
  rw [← h1v, h2v]

theorem Pext_comp_unstFam {θ : E} (hθ : θ ∈ strip conj δ₁) (m : ℕ) :
    (Pext A ω θ).comp (unstFam A ω m θ) = 0 := by
  obtain ⟨h1, -, -, -, -, h6⟩ := H.ext_identities hD ha0 ha hb0 hb hθ
  cases m with
  | zero =>
    ext v
    have := DFunLike.congr_fun h1 v
    simp only [ContinuousLinearMap.comp_apply] at this
    simp [unstFam, cocC, this]
  | succ m =>
    ext v
    show Pext A ω θ (Next A ω θ _) = 0
    exact DFunLike.congr_fun h6 _

theorem unstFam_add {θ : E} (hθ : θ ∈ strip conj δ₁) (n m : ℕ) :
    unstFam A ω (n + m) θ = (unstFam A ω n θ).comp (unstFam A ω m (θ + n • ω)) := by
  have hZ := H.Pext_comp_unstFam hD ha0 ha hb0 hb
    (H.mem_add_nsmul hD ha0 ha hb0 hb hθ n) m
  have e : θ + (n + m) • ω = θ + n • ω + m • ω := by rw [add_smul, add_assoc]
  ext v
  have hZv := DFunLike.congr_fun hZ v
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hZv
  simp only [unstFam, cocC_add, e, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.id_apply] at hZv ⊢
  rw [hZv, sub_zero]

theorem thin_sub {θ : E} (hθ : θ ∈ strip conj δ₁) : θ ∈ strip conj δ₀ :=
  lt_of_lt_of_le hθ (H.thinWidth_le hD ha0 ha hb0 hb)

theorem norm_stabFam_le {θ : E} (hθ : θ ∈ strip conj δ₁) (n : ℕ) :
    ‖stabFam A ω n θ‖ ≤ max M 1 ^ n * (2 * lemma3Const C a b) := by
  have hμ := H.mu_nonneg hD ha0 ha hb0 hb
  have h1 := norm_propagator_le (A := A) (S := strip conj δ₀) (K := max M 1)
    (fun θ hθ => H.isConj.add_mem_strip hθ H.omega) (le_max_right _ _)
    (fun θ hθ => (H.bound θ hθ).trans (le_max_left _ _)) n θ (H.thin_sub hD ha0 ha hb0 hb hθ)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h1 (H.norm_Pext_le hD ha0 ha hb0 hb hθ) (norm_nonneg _) (by positivity))

theorem norm_unstFam_le {θ : E} (hθ : θ ∈ strip conj δ₁) (n : ℕ) :
    ‖unstFam A ω n θ‖ ≤ max (2 * lemma3Const C a b) 1 ^ n * (2 * lemma3Const C a b + 1) := by
  have hμ := H.mu_nonneg hD ha0 ha hb0 hb
  have h1 := norm_cocC_le (Nc := Next A ω) (S := strip conj δ₁)
    (K := max (2 * lemma3Const C a b) 1)
    (fun θ hθ => H.isConj.add_mem_strip hθ H.omega) (le_max_right _ _)
    (fun θ hθ => (H.norm_Next_le hD ha0 ha hb0 hb hθ).trans (le_max_left _ _)) n θ hθ
  have h2 : ‖ContinuousLinearMap.id ℂ X - Pext A ω (θ + n • ω)‖
      ≤ 2 * lemma3Const C a b + 1 := by
    have := H.norm_Pext_le hD ha0 ha hb0 hb (H.mem_add_nsmul hD ha0 ha hb0 hb hθ n)
    calc _ ≤ ‖ContinuousLinearMap.id ℂ X‖ + ‖Pext A ω (θ + n • ω)‖ := norm_sub_le _ _
      _ ≤ 1 + 2 * lemma3Const C a b := add_le_add ContinuousLinearMap.norm_id_le this
      _ = _ := by ring
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))

theorem norm_stabFam_real {θ : E} (hθ : conj θ = θ) (n : ℕ) :
    ‖stabFam A ω n θ‖ ≤ C * a ^ n := by
  have e : (stabFam A ω n θ).restrictScalars ℝ
      = (propagator (realShift H.isConj H.omega) (fun θ => (A θ).restrictScalars ℝ) ⟨θ, hθ⟩ n).comp
          (P ⟨θ, hθ⟩) := by
    ext v
    have h1 := H.Pext_real hD ha0 ha hb0 hb hθ v
    have h2 : propagator (realShift H.isConj H.omega) (fun θ => (A θ).restrictScalars ℝ)
        ⟨θ, hθ⟩ n = (propagator (fun θ : E => θ + ω) A θ n).restrictScalars ℝ :=
      propagator_shiftOn A (⟨θ, hθ⟩ : realPts conj) n
    show propagator (fun θ : E => θ + ω) A θ n (Pext A ω θ v) = _
    rw [h1, ContinuousLinearMap.comp_apply, h2]; rfl
  have := hD.stable ⟨θ, hθ⟩ n
  rwa [← e, ContinuousLinearMap.norm_restrictScalars] at this

theorem norm_unstFam_real {θ : E} (hθ : conj θ = θ) (n : ℕ) :
    ‖unstFam A ω n θ‖ ≤ C * b ^ n := by
  have hN : ∀ (θ : realPts conj) (v : X), N θ v = Next A ω θ v := fun θ v =>
    (H.Next_real hD ha0 ha hb0 hb θ.2 v).symm
  have hc : cocycle (realShift H.isConj H.omega) N ⟨θ, hθ⟩ n
      = (cocC (Next A ω) ω θ n).restrictScalars ℝ :=
    cocycle_shiftOn hN (⟨θ, hθ⟩ : realPts conj) n
  have hi : ((((realShift H.isConj H.omega)^[n]) ⟨θ, hθ⟩ : realPts conj) : E) = θ + n • ω :=
    coe_iterate_shiftOn (⟨θ, hθ⟩ : realPts conj) n
  have e : (unstFam A ω n θ).restrictScalars ℝ
      = (cocycle (realShift H.isConj H.omega) N ⟨θ, hθ⟩ n).comp
          (1 - P (((realShift H.isConj H.omega)^[n]) ⟨θ, hθ⟩)) := by
    ext v
    have hP : Pext A ω (θ + n • ω) v = P (((realShift H.isConj H.omega)^[n]) ⟨θ, hθ⟩) v := by
      have := H.Pext_real hD ha0 ha hb0 hb (((realShift H.isConj H.omega)^[n]) ⟨θ, hθ⟩).2 v
      rw [← hi]; exact this
    show cocC (Next A ω) ω θ n (v - Pext A ω (θ + n • ω) v) = _
    rw [hP, ContinuousLinearMap.comp_apply, hc]; rfl
  have := hD.unstable ⟨θ, hθ⟩ n
  rwa [← e, ContinuousLinearMap.norm_restrictScalars] at this

/-- **Lemma C.1, hyperbolic case.** Let `A` be holomorphic and bounded on the strip of width `δ₀`
and assume a dichotomy `(P, N)` with rates `a, b < 1` over the real points. For all rates
`a' ∈ (a, 1]`, `b' ∈ (b, 1]` there are `δ > 0` and `C'` such that the holomorphic maps `Pext`,
`Next` (which agree with `P`, `N` at the real points, see `Pext_real`, `Next_real`) form a
dichotomy of `A` over the strip of width `δ`, with constants `C'`, `a'`, `b'`. -/
theorem strip_dichotomy_hyperbolic {a' b' : ℝ} (haa : a < a') (ha'1 : a' ≤ 1) (hbb : b < b')
    (hb'1 : b' ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ C' : ℝ,
      (∀ θ ∈ strip conj δ, DifferentiableAt ℂ (Pext A ω) θ ∧ DifferentiableAt ℂ (Next A ω) θ) ∧
      IsDichotomyGen (stripShift H.isConj H.omega δ) (fun θ => (A θ).restrictScalars ℝ)
        (fun θ => (Pext A ω θ).restrictScalars ℝ) (fun θ => (Next A ω θ).restrictScalars ℝ)
        C' a' b' := by
  have hμ := H.mu_nonneg hD ha0 ha hb0 hb
  have hδ₁ := H.thinWidth_pos hD ha0 ha hb0 hb
  have ha' : 0 < a' := ha0.trans_lt haa
  have hb' : 0 < b' := hb0.trans_lt hbb
  obtain ⟨n₀, hnA, hnB, hn0⟩ := ((eventually_block (C := C) ha0 haa).and
    ((eventually_block (C := C) hb0 hbb).and (eventually_gt_atTop 0))).exists
  set Bc : ℝ := max M 1 ^ n₀ * max (2 * lemma3Const C a b) 1 ^ n₀ * (2 * lemma3Const C a b + 1)
    with hBc
  have hM1 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  have hK1 : (1 : ℝ) ≤ max (2 * lemma3Const C a b) 1 := le_max_right _ _
  have hMp : (1 : ℝ) ≤ max M 1 ^ n₀ := one_le_pow₀ hM1
  have hKp : (1 : ℝ) ≤ max (2 * lemma3Const C a b) 1 ^ n₀ := one_le_pow₀ hK1
  have hBc1 : 1 ≤ Bc := by
    have h3 : (1 : ℝ) ≤ 2 * lemma3Const C a b + 1 := by linarith
    have h4 : (1 : ℝ) ≤ max M 1 ^ n₀ * max (2 * lemma3Const C a b) 1 ^ n₀ := by nlinarith
    rw [hBc]; nlinarith
  have hBc0 : 0 < Bc := zero_lt_one.trans_le hBc1
  set ρm : ℝ := min (a' ^ n₀) (b' ^ n₀) with hρm
  have hρm0 : 0 < ρm := lt_min (pow_pos ha' _) (pow_pos hb' _)
  have hρm1 : ρm ≤ 1 := (min_le_left _ _).trans (pow_le_one₀ ha'.le ha'1)
  set δ₂ : ℝ := thinWidth δ₀ M (lemma3Const C a b) * ρm / (4 * Bc) with hδ₂
  have hδ₂0 : 0 < δ₂ := by rw [hδ₂]; positivity
  have hδ₂le : δ₂ ≤ thinWidth δ₀ M (lemma3Const C a b) := by
    rw [hδ₂, div_le_iff₀ (by positivity)]
    nlinarith
  have hsub : ∀ {θ : E}, θ ∈ strip conj δ₂ → θ ∈ strip conj δ₁ := fun hθ =>
    lt_of_lt_of_le hθ hδ₂le
  have hshift : ∀ θ ∈ strip conj δ₁, θ + ω ∈ strip conj δ₁ := fun θ hθ =>
    H.isConj.add_mem_strip hθ H.omega
  -- the Schwarz step: `(2 Bc / δ₁) |dev θ| ≤ ρm / 2` on the thinner strip
  have hsmall : ∀ {θ : E}, θ ∈ strip conj δ₂ →
      2 * Bc / thinWidth δ₀ M (lemma3Const C a b) * ‖dev conj θ‖ ≤ ρm / 2 := by
    intro θ hθ
    have h1 : ‖dev conj θ‖ < thinWidth δ₀ M (lemma3Const C a b) * ρm / (4 * Bc) := hθ
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Bc)).mp h1
    have e : 2 * Bc / thinWidth δ₀ M (lemma3Const C a b) * ‖dev conj θ‖
        = (2 * Bc * ‖dev conj θ‖) / thinWidth δ₀ M (lemma3Const C a b) := by ring
    rw [e, div_le_iff₀ hδ₁]
    nlinarith
  -- bounds for `n ≤ n₀` on the thin strip
  have hSB : ∀ θ ∈ strip conj δ₁, ∀ n ≤ n₀, ‖stabFam A ω n θ‖ ≤ Bc := by
    intro θ hθ n hn
    refine (H.norm_stabFam_le hD ha0 ha hb0 hb hθ n).trans ?_
    have h1 : max M 1 ^ n ≤ max M 1 ^ n₀ := pow_le_pow_right₀ hM1 hn
    have h0 : (0 : ℝ) ≤ max M 1 ^ n := by positivity
    calc max M 1 ^ n * (2 * lemma3Const C a b)
        ≤ max M 1 ^ n₀ * (2 * lemma3Const C a b + 1) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ ≤ max M 1 ^ n₀ * max (2 * lemma3Const C a b) 1 ^ n₀ * (2 * lemma3Const C a b + 1) := by
          have : (0 : ℝ) ≤ 2 * lemma3Const C a b + 1 := by positivity
          nlinarith
  have hUB : ∀ θ ∈ strip conj δ₁, ∀ n ≤ n₀, ‖unstFam A ω n θ‖ ≤ Bc := by
    intro θ hθ n hn
    refine (H.norm_unstFam_le hD ha0 ha hb0 hb hθ n).trans ?_
    have h1 : max (2 * lemma3Const C a b) 1 ^ n ≤ max (2 * lemma3Const C a b) 1 ^ n₀ :=
      pow_le_pow_right₀ hK1 hn
    calc max (2 * lemma3Const C a b) 1 ^ n * (2 * lemma3Const C a b + 1)
        ≤ max (2 * lemma3Const C a b) 1 ^ n₀ * (2 * lemma3Const C a b + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ max M 1 ^ n₀ * max (2 * lemma3Const C a b) 1 ^ n₀ * (2 * lemma3Const C a b + 1) := by
          have : (0 : ℝ) ≤ max (2 * lemma3Const C a b) 1 ^ n₀ * (2 * lemma3Const C a b + 1) := by
            positivity
          nlinarith
  -- holomorphy of the two families on the thin strip
  have dP : ∀ θ ∈ strip conj δ₁, DifferentiableAt ℂ (Pext A ω) θ := fun θ hθ =>
    H.differentiableAt_Pext hD ha0 ha hb0 hb hθ
  have dN : ∀ θ ∈ strip conj δ₁, DifferentiableAt ℂ (Next A ω) θ := fun θ hθ =>
    H.differentiableAt_Next hD ha0 ha hb0 hb hθ
  have dA : ∀ θ ∈ strip conj δ₁, DifferentiableAt ℂ A θ := fun θ hθ =>
    H.differentiableAt_A_thin hD ha0 ha hb0 hb hθ
  have dS : DifferentiableOn ℂ (stabFam A ω n₀) (strip conj δ₁) := fun θ hθ =>
    ((differentiableAt_propagator hshift dA n₀ θ hθ).clm_comp (dP θ hθ)).differentiableWithinAt
  have dU : DifferentiableOn ℂ (unstFam A ω n₀) (strip conj δ₁) := fun θ hθ => by
    have h1 : DifferentiableAt ℂ (fun θ : E => Pext A ω (θ + n₀ • ω)) θ :=
      DifferentiableAt.comp θ (g := Pext A ω) (f := fun θ : E => θ + n₀ • ω)
        (dP _ (H.mem_add_nsmul hD ha0 ha hb0 hb hθ n₀)) (by fun_prop)
    exact ((differentiableAt_cocC hshift dN n₀ θ hθ).clm_comp
      ((differentiableAt_const _).sub h1)).differentiableWithinAt
  -- block estimates on the thinner strip
  have hSblock : ∀ θ ∈ strip conj δ₂, ‖stabFam A ω n₀ θ‖ ≤ a' ^ n₀ := by
    intro θ hθ
    have h1 := H.isConj.schwarz_strip hδ₁ dS (fun θ hθ => hSB θ hθ n₀ le_rfl) (hsub hθ)
    have h2 := H.norm_stabFam_real hD ha0 ha hb0 hb (H.isConj.conj_rePart θ) n₀
    have h3 := hsmall hθ
    have h4 : ρm ≤ a' ^ n₀ := min_le_left _ _
    calc ‖stabFam A ω n₀ θ‖
        ≤ ‖stabFam A ω n₀ (rePart conj θ)‖
          + ‖stabFam A ω n₀ θ - stabFam A ω n₀ (rePart conj θ)‖ := by
          have := norm_add_le (stabFam A ω n₀ (rePart conj θ))
            (stabFam A ω n₀ θ - stabFam A ω n₀ (rePart conj θ))
          simpa using this
      _ ≤ a' ^ n₀ := by linarith
  have hUblock : ∀ θ ∈ strip conj δ₂, ‖unstFam A ω n₀ θ‖ ≤ b' ^ n₀ := by
    intro θ hθ
    have h1 := H.isConj.schwarz_strip hδ₁ dU (fun θ hθ => hUB θ hθ n₀ le_rfl) (hsub hθ)
    have h2 := H.norm_unstFam_real hD ha0 ha hb0 hb (H.isConj.conj_rePart θ) n₀
    have h3 := hsmall hθ
    have h4 : ρm ≤ b' ^ n₀ := min_le_right _ _
    calc ‖unstFam A ω n₀ θ‖
        ≤ ‖unstFam A ω n₀ (rePart conj θ)‖
          + ‖unstFam A ω n₀ θ - unstFam A ω n₀ (rePart conj θ)‖ := by
          have := norm_add_le (unstFam A ω n₀ (rePart conj θ))
            (unstFam A ω n₀ θ - unstFam A ω n₀ (rePart conj θ))
          simpa using this
      _ ≤ b' ^ n₀ := by linarith
  -- exponential bounds
  have hSexp := geom_bound_of_block (S := strip conj δ₂) (w := fun n θ => ‖stabFam A ω n θ‖)
    (B := Bc) (ρ := a') (n₀ := n₀) (fun _ _ => norm_nonneg _)
    (fun θ hθ n m => ⟨θ, hθ, θ + n • ω, H.mem_add_nsmul hD ha0 ha hb0 hb hθ n, by
      show ‖stabFam A ω (n + m) θ‖ ≤ ‖stabFam A ω n θ‖ * ‖stabFam A ω m (θ + n • ω)‖
      rw [H.stabFam_add hD ha0 ha hb0 hb (hsub hθ), mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le _ _⟩)
    hBc1 (fun θ hθ n hn => hSB θ (hsub hθ) n hn) ha' ha'1 hn0 hSblock
  have hUexp := geom_bound_of_block (S := strip conj δ₂) (w := fun n θ => ‖unstFam A ω n θ‖)
    (B := Bc) (ρ := b') (n₀ := n₀) (fun _ _ => norm_nonneg _)
    (fun θ hθ n m => ⟨θ, hθ, θ + n • ω, H.mem_add_nsmul hD ha0 ha hb0 hb hθ n, by
      show ‖unstFam A ω (n + m) θ‖ ≤ ‖unstFam A ω n θ‖ * ‖unstFam A ω m (θ + n • ω)‖
      rw [H.unstFam_add hD ha0 ha hb0 hb (hsub hθ)]
      exact ContinuousLinearMap.opNorm_comp_le _ _⟩)
    hBc1 (fun θ hθ n hn => hUB θ (hsub hθ) n hn) hb' hb'1 hn0 hUblock
  have hCa : 0 ≤ Bc * Bc * (a' ^ n₀)⁻¹ := by positivity
  have hCb : 0 ≤ Bc * Bc * (b' ^ n₀)⁻¹ := by positivity
  refine ⟨δ₂, hδ₂0, hδ₂le.trans (H.thinWidth_le hD ha0 ha hb0 hb),
    Bc * Bc * (a' ^ n₀)⁻¹ + Bc * Bc * (b' ^ n₀)⁻¹,
    fun θ hθ => ⟨dP θ (hsub hθ), dN θ (hsub hθ)⟩, ?_⟩
  refine
    { idem := fun θ x => ?_
      inv := fun θ x => ?_
      right_inv := fun θ y => ?_
      left_inv := fun θ x => ?_
      N_P := fun θ y => ?_
      stable := fun θ k => ?_
      unstable := fun θ k => ?_ }
  · exact DFunLike.congr_fun (H.ext_identities hD ha0 ha hb0 hb (hsub θ.2)).1 x
  · exact DFunLike.congr_fun (H.ext_identities hD ha0 ha hb0 hb (hsub θ.2)).2.1 x
  · exact DFunLike.congr_fun (H.ext_identities hD ha0 ha hb0 hb (hsub θ.2)).2.2.1 y
  · exact DFunLike.congr_fun (H.ext_identities hD ha0 ha hb0 hb (hsub θ.2)).2.2.2.1 x
  · exact DFunLike.congr_fun (H.ext_identities hD ha0 ha hb0 hb (hsub θ.2)).2.2.2.2.1 y
  · have e : (propagator (stripShift H.isConj H.omega δ₂) (fun θ => (A θ).restrictScalars ℝ)
        θ k).comp ((Pext A ω θ).restrictScalars ℝ) = (stabFam A ω k θ).restrictScalars ℝ := by
      have h2 : propagator (stripShift H.isConj H.omega δ₂) (fun θ => (A θ).restrictScalars ℝ)
          θ k = (propagator (fun θ : E => θ + ω) A (θ : E) k).restrictScalars ℝ :=
        propagator_shiftOn A θ k
      rw [h2]; rfl
    rw [e, ContinuousLinearMap.norm_restrictScalars]
    refine (hSexp θ θ.2 k).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCb) (by positivity)
  · have hc : cocycle (stripShift H.isConj H.omega δ₂)
        (fun θ => (Next A ω θ).restrictScalars ℝ) θ k
        = (cocC (Next A ω) ω (θ : E) k).restrictScalars ℝ :=
      cocycle_shiftOn (N' := fun θ : strip conj δ₂ => (Next A ω θ).restrictScalars ℝ)
        (NC := Next A ω) (fun _ _ => rfl) θ k
    have hi : ((((stripShift H.isConj H.omega δ₂)^[k]) θ : strip conj δ₂) : E) = θ + k • ω :=
      coe_iterate_shiftOn θ k
    have e : (cocycle (stripShift H.isConj H.omega δ₂)
        (fun θ => (Next A ω θ).restrictScalars ℝ) θ k).comp
          (1 - (Pext A ω (((stripShift H.isConj H.omega δ₂)^[k]) θ)).restrictScalars ℝ)
        = (unstFam A ω k θ).restrictScalars ℝ := by
      rw [hc, hi]; rfl
    rw [e, ContinuousLinearMap.norm_restrictScalars]
    refine (hUexp θ θ.2 k).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCa) (by positivity)

end StripHyp

end Bounds

end QPFoliation
