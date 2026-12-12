import QPFoliationAnalytic.Thm6OrigSetting
import QPFoliationAnalytic.StripDichotomyBounds

/-!
# Theorem 7 from real-phase hypotheses, part 2: Lemma C.1 for one block

For a holomorphic bounded cocycle generator `A` on a strip:

* `real_strip_extend`: an exponential bound `C a^k` for the cocycle at the real phases gives a
  bound `C' ρ^k`, for any `ρ > a`, on a thinner strip (finite-time Schwarz estimate and
  sub-multiplicativity);
* `real_inverse_strip`: if `A(θ)` is invertible at the real phases with a uniformly bounded
  inverse, then `A(θ)` is invertible on a thinner strip with a bounded inverse (Neumann series);
* `real_block_strip`: the two combined, for a block `Λ_i` of Theorem 7.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Metric Filter Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {conj : E → E}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem real_strip_mono {δ δ' : ℝ} (h : δ' ≤ δ) : strip conj δ' ⊆ strip conj δ :=
  fun _ hθ => lt_of_lt_of_le hθ h

theorem real_propagator_holo (hc : IsConj conj) {v : E} (hv : conj v = v)
    {A : E → X →L[ℂ] X} {δ : ℝ} (hA : DifferentiableOn ℂ A (strip conj δ)) (n : ℕ) :
    DifferentiableOn ℂ (fun θ => propagator (fun θ : E => θ + v) A θ n) (strip conj δ) := by
  induction n with
  | zero =>
    change DifferentiableOn ℂ (fun _ : E => ContinuousLinearMap.id ℂ X) _
    exact differentiableOn_const _
  | succ n ih =>
    have h1 : DifferentiableOn ℂ
        (fun θ => propagator (fun θ : E => θ + v) A (θ + v) n) (strip conj δ) :=
      ih.comp (f := fun θ : E => θ + v) (by fun_prop) (fun θ hθ => hc.add_mem_strip hθ hv)
    exact h1.clm_comp hA

theorem real_propagator_bound (hc : IsConj conj) {v : E} (hv : conj v = v)
    {A : E → X →L[ℂ] X} {δ M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ θ ∈ strip conj δ, ‖A θ‖ ≤ M) (n : ℕ) :
    ∀ θ ∈ strip conj δ, ‖propagator (fun θ : E => θ + v) A θ n‖ ≤ M ^ n := by
  induction n with
  | zero =>
    intro θ _
    change ‖ContinuousLinearMap.id ℂ X‖ ≤ M ^ 0
    rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    intro θ hθ
    change ‖(propagator (fun θ : E => θ + v) A (θ + v) n).comp (A θ)‖ ≤ _
    calc ‖(propagator (fun θ : E => θ + v) A (θ + v) n).comp (A θ)‖
        ≤ ‖propagator (fun θ : E => θ + v) A (θ + v) n‖ * ‖A θ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M ^ n * M :=
          mul_le_mul (ih _ (hc.add_mem_strip hθ hv)) (hM θ hθ) (norm_nonneg _) (pow_nonneg hM0 n)
      _ = M ^ (n + 1) := (pow_succ _ _).symm

theorem real_propagator_congr (hc : IsConj conj) {v : E} (hv : conj v = v)
    {A B : E → X →L[ℂ] X} (h : ∀ θ, conj θ = θ → A θ = B θ) (n : ℕ) :
    ∀ θ, conj θ = θ →
      propagator (fun θ : E => θ + v) A θ n = propagator (fun θ : E => θ + v) B θ n := by
  induction n with
  | zero => intro θ _; rfl
  | succ n ih =>
    intro θ hθ
    change (propagator (fun θ : E => θ + v) A (θ + v) n).comp (A θ)
      = (propagator (fun θ : E => θ + v) B (θ + v) n).comp (B θ)
    rw [ih (θ + v) (by rw [hc.map_add, hθ, hv]), h θ hθ]

/-- **Lemma C.1, bounds.** A bound `C a^k` at the real phases gives `C' ρ^k` on a thinner strip,
for any `ρ > a`. -/
theorem real_strip_extend (hc : IsConj conj) {v : E} (hv : conj v = v)
    {A : E → X →L[ℂ] X} {δ M C a ρ : ℝ} (hδ : 0 < δ)
    (hA : DifferentiableOn ℂ A (strip conj δ)) (hM : ∀ θ ∈ strip conj δ, ‖A θ‖ ≤ M)
    (ha0 : 0 ≤ a) (haρ : a < ρ)
    (hreal : ∀ θ, conj θ = θ → ∀ k, ‖propagator (fun θ : E => θ + v) A θ k‖ ≤ C * a ^ k) :
    ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ ∃ C', 0 ≤ C' ∧ ∀ θ ∈ strip conj δ', ∀ k,
      ‖propagator (fun θ : E => θ + v) A θ k‖ ≤ C' * ρ ^ k := by
  have hρ : 0 < ρ := ha0.trans_lt haρ
  set M' := max M 1 with hM'def
  have hM'1 : 1 ≤ M' := le_max_right _ _
  have hM'0 : 0 ≤ M' := zero_le_one.trans hM'1
  have hM' : ∀ θ ∈ strip conj δ, ‖A θ‖ ≤ M' := fun θ hθ => (hM θ hθ).trans (le_max_left _ _)
  obtain ⟨n₀, hn₀, hn0⟩ := ((eventually_block (C := C) ha0 haρ).and (eventually_gt_atTop 0)).exists
  set B₀ := M' ^ n₀ with hB₀def
  have hB₀1 : 1 ≤ B₀ := one_le_pow₀ hM'1
  have hB₀0 : 0 < B₀ := zero_lt_one.trans_le hB₀1
  have hρn : 0 < ρ ^ n₀ := pow_pos hρ _
  set δ' := min δ (δ * ρ ^ n₀ / (4 * B₀)) with hδ'def
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hsub : strip conj δ' ⊆ strip conj δ := real_strip_mono hδ'δ
  set P := fun (n : ℕ) (θ : E) => propagator (fun θ : E => θ + v) A θ n with hPdef
  have hPb : ∀ n, ∀ θ ∈ strip conj δ, ‖P n θ‖ ≤ M' ^ n := fun n =>
    real_propagator_bound hc hv hM'0 hM' n
  -- the block estimate on the thin strip
  have hblock : ∀ θ ∈ strip conj δ', ‖P n₀ θ‖ ≤ ρ ^ n₀ := by
    intro θ hθ
    have h1 := hc.schwarz_strip hδ (real_propagator_holo hc hv hA n₀) (hPb n₀) (hsub hθ)
    have hdev : ‖dev conj θ‖ ≤ δ * ρ ^ n₀ / (4 * B₀) := (le_of_lt hθ).trans (min_le_right _ _)
    have h2 : 2 * B₀ / δ * ‖dev conj θ‖ ≤ ρ ^ n₀ / 2 := by
      calc 2 * B₀ / δ * ‖dev conj θ‖ ≤ 2 * B₀ / δ * (δ * ρ ^ n₀ / (4 * B₀)) :=
            mul_le_mul_of_nonneg_left hdev (by positivity)
        _ = ρ ^ n₀ / 2 := by field_simp; ring
    have h3 := hreal (rePart conj θ) (hc.conj_rePart θ) n₀
    have h4 : ‖P n₀ θ‖ ≤ ‖P n₀ θ - P n₀ (rePart conj θ)‖ + ‖P n₀ (rePart conj θ)‖ := by
      have := norm_add_le (P n₀ θ - P n₀ (rePart conj θ)) (P n₀ (rePart conj θ))
      simpa using this
    have h5 : ‖P n₀ θ - P n₀ (rePart conj θ)‖ ≤ ρ ^ n₀ / 2 := h1.trans h2
    have h6 : ‖P n₀ (rePart conj θ)‖ ≤ ρ ^ n₀ / 2 := h3.trans hn₀
    linarith
  set R := max ρ⁻¹ 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hρi : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have key := geom_bound_of_block (T := E) (S := strip conj δ')
    (w := fun n θ => ‖P n θ‖ * (ρ⁻¹) ^ n) (B := B₀ * R ^ n₀) (ρ := 1) (n₀ := n₀)
    (fun n θ => by positivity)
    (fun θ hθ n m => by
      refine ⟨θ, hθ, θ + n • v, ?_, ?_⟩
      · have := hc.add_zsmul_mem_strip hθ hv (n : ℤ)
        rwa [natCast_zsmul] at this
      · have e : P (n + m) θ = (P m (θ + n • v)).comp (P n θ) := propagator_add A θ n m
        change ‖P (n + m) θ‖ * (ρ⁻¹) ^ (n + m)
          ≤ (‖P n θ‖ * (ρ⁻¹) ^ n) * (‖P m (θ + n • v)‖ * (ρ⁻¹) ^ m)
        rw [e, pow_add]
        have h1 : ‖(P m (θ + n • v)).comp (P n θ)‖ ≤ ‖P m (θ + n • v)‖ * ‖P n θ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        have h2 : 0 ≤ (ρ⁻¹) ^ n * (ρ⁻¹) ^ m := by positivity
        calc ‖(P m (θ + n • v)).comp (P n θ)‖ * ((ρ⁻¹) ^ n * (ρ⁻¹) ^ m)
            ≤ (‖P m (θ + n • v)‖ * ‖P n θ‖) * ((ρ⁻¹) ^ n * (ρ⁻¹) ^ m) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ = (‖P n θ‖ * (ρ⁻¹) ^ n) * (‖P m (θ + n • v)‖ * (ρ⁻¹) ^ m) := by ring)
    (one_le_mul_of_one_le_of_one_le hB₀1 (one_le_pow₀ hR1))
    (fun θ hθ n hn => by
      change ‖P n θ‖ * (ρ⁻¹) ^ n ≤ B₀ * R ^ n₀
      have h1 : ‖P n θ‖ ≤ B₀ := (hPb n θ (hsub hθ)).trans (pow_le_pow_right₀ hM'1 hn)
      have h2 : (ρ⁻¹) ^ n ≤ R ^ n₀ :=
        (pow_le_pow_left₀ hρi.le (le_max_left _ _) n).trans (pow_le_pow_right₀ hR1 hn)
      exact mul_le_mul h1 h2 (by positivity) hB₀0.le)
    one_pos le_rfl hn0
    (fun θ hθ => by
      change ‖P n₀ θ‖ * (ρ⁻¹) ^ n₀ ≤ 1 ^ n₀
      rw [one_pow, inv_pow]
      calc ‖P n₀ θ‖ * (ρ ^ n₀)⁻¹ ≤ ρ ^ n₀ * (ρ ^ n₀)⁻¹ :=
            mul_le_mul_of_nonneg_right (hblock θ hθ) (inv_nonneg.mpr hρn.le)
        _ = 1 := mul_inv_cancel₀ hρn.ne')
  refine ⟨δ', hδ'0, hδ'δ, (B₀ * R ^ n₀) * (B₀ * R ^ n₀), by positivity, ?_⟩
  intro θ hθ k
  have h := key θ hθ k
  simp only [one_pow, inv_one, mul_one] at h
  have hρk : 0 < ρ ^ k := pow_pos hρ k
  have e : ‖P k θ‖ = ‖P k θ‖ * (ρ⁻¹) ^ k * ρ ^ k := by
    rw [inv_pow, mul_assoc, inv_mul_cancel₀ hρk.ne', mul_one]
  change ‖P k θ‖ ≤ _
  rw [e]
  exact mul_le_mul_of_nonneg_right h hρk.le

variable [CompleteSpace X]

/-- **Lemma C.1, inverses.** Invertibility with a uniformly bounded inverse at the real phases
gives invertibility with a bounded inverse on a thinner strip. -/
theorem real_inverse_strip (hc : IsConj conj) {A J : E → X →L[ℂ] X} {δ M K : ℝ} (hδ : 0 < δ)
    (hA : DifferentiableOn ℂ A (strip conj δ)) (hM : ∀ θ ∈ strip conj δ, ‖A θ‖ ≤ M)
    (hl : ∀ θ, conj θ = θ → (J θ).comp (A θ) = ContinuousLinearMap.id ℂ X)
    (hr : ∀ θ, conj θ = θ → (A θ).comp (J θ) = ContinuousLinearMap.id ℂ X)
    (hK : ∀ θ, conj θ = θ → ‖J θ‖ ≤ K) :
    ∃ δ₁, 0 < δ₁ ∧ δ₁ ≤ δ ∧ (∀ θ ∈ strip conj δ₁, IsUnit (A θ)) ∧
      ∃ K', 0 ≤ K' ∧ ∀ θ ∈ strip conj δ₁, ‖Ring.inverse (A θ)‖ ≤ K' := by
  set M' := max M 1 with hM'def
  have hM'1 : 1 ≤ M' := le_max_right _ _
  have hM'0 : 0 < M' := zero_lt_one.trans_le hM'1
  set K' := max K 1 with hK'def
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := zero_lt_one.trans_le hK'1
  set δ₁ := min δ (δ / (4 * M' * K')) with hδ₁def
  have hδ₁0 : 0 < δ₁ := lt_min hδ (by positivity)
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  have main : ∀ θ ∈ strip conj δ₁, IsUnit (A θ) ∧ ‖Ring.inverse (A θ)‖ ≤ 2 * K' := by
    intro θ hθ
    have hθδ : θ ∈ strip conj δ := real_strip_mono hδ₁δ hθ
    have hre : conj (rePart conj θ) = rePart conj θ := hc.conj_rePart θ
    set A₀ := A (rePart conj θ) with hA₀
    set J₀ := J (rePart conj θ) with hJ₀
    set D := A₀ - A θ with hD
    have hJA : J₀ * A₀ = 1 := hl _ hre
    have hAJ : A₀ * J₀ = 1 := hr _ hre
    have hJ₀K : ‖J₀‖ ≤ K' := (hK _ hre).trans (le_max_left _ _)
    have hDn : ‖D‖ ≤ 1 / (2 * K') := by
      have h1 := hc.schwarz_strip hδ hA
        (fun θ hθ => (hM θ hθ).trans (le_max_left M 1)) hθδ
      have hdev : ‖dev conj θ‖ ≤ δ / (4 * M' * K') := (le_of_lt hθ).trans (min_le_right _ _)
      have h2 : 2 * M' / δ * ‖dev conj θ‖ ≤ 1 / (2 * K') := by
        calc 2 * M' / δ * ‖dev conj θ‖ ≤ 2 * M' / δ * (δ / (4 * M' * K')) :=
              mul_le_mul_of_nonneg_left hdev (by positivity)
          _ = 1 / (2 * K') := by field_simp; ring
      rw [hD, norm_sub_rev]
      exact h1.trans h2
    have hDJ : ‖D‖ * ‖J₀‖ ≤ 1 / 2 := by
      calc ‖D‖ * ‖J₀‖ ≤ 1 / (2 * K') * K' :=
            mul_le_mul hDn hJ₀K (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp
    have hJD : ‖J₀ * D‖ < 1 := by
      have := norm_mul_le J₀ D
      rw [mul_comm] at this
      linarith
    have hfac : A θ = A₀ * (1 - J₀ * D) := by
      rw [mul_sub, mul_one, ← mul_assoc, hAJ, one_mul, hD]
      abel
    have hu0 : IsUnit A₀ := ⟨⟨A₀, J₀, hAJ, hJA⟩, rfl⟩
    have hu : IsUnit (A θ) := by
      rw [hfac]; exact hu0.mul (isUnit_one_sub_of_norm_lt_one hJD)
    refine ⟨hu, ?_⟩
    set Ai := Ring.inverse (A θ) with hAi
    have hAiA : Ai * A θ = 1 := Ring.inverse_mul_cancel _ hu
    have hAθ : A₀ = A θ + D := by rw [hD]; abel
    have e : Ai = J₀ + Ai * D * J₀ := by
      calc Ai = Ai * (A₀ * J₀) := by rw [hAJ, mul_one]
        _ = Ai * ((A θ + D) * J₀) := by rw [← hAθ]
        _ = (Ai * A θ) * J₀ + Ai * D * J₀ := by noncomm_ring
        _ = J₀ + Ai * D * J₀ := by rw [hAiA, one_mul]
    have h1 : ‖Ai‖ ≤ ‖J₀‖ + ‖Ai‖ * (‖D‖ * ‖J₀‖) := by
      calc ‖Ai‖ = ‖J₀ + Ai * D * J₀‖ := by rw [← e]
        _ ≤ ‖J₀‖ + ‖Ai * D * J₀‖ := norm_add_le _ _
        _ ≤ ‖J₀‖ + ‖Ai‖ * (‖D‖ * ‖J₀‖) := by
            have h2 : ‖Ai * D * J₀‖ ≤ ‖Ai‖ * ‖D‖ * ‖J₀‖ :=
              (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            linarith [mul_assoc ‖Ai‖ ‖D‖ ‖J₀‖]
    have h3 : ‖Ai‖ * (‖D‖ * ‖J₀‖) ≤ ‖Ai‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hDJ (norm_nonneg _)
    linarith
  exact ⟨δ₁, hδ₁0, hδ₁δ, fun θ hθ => (main θ hθ).1, 2 * K', by positivity,
    fun θ hθ => (main θ hθ).2⟩

/-- **Lemma C.1 for one block of Theorem 7.** From the real-phase bounds of rates `b` and `a` to
strip bounds of rates `b + ε` and `a (1 - ε)`, with the inverse cocycle built from
`Ring.inverse (A θ)`. -/
theorem real_block_strip (hc : IsConj conj) {ω : E} (hω : conj ω = ω)
    {A J : E → X →L[ℂ] X} {δ₀ M a b ε : ℝ} (hδ₀ : 0 < δ₀)
    (hA : DifferentiableOn ℂ A (strip conj δ₀)) (hM : ∀ θ ∈ strip conj δ₀, ‖A θ‖ ≤ M)
    (hb0 : 0 ≤ b) (hε : 0 < ε) (hε1 : ε < 1)
    (hstraight : ∀ b', b < b' → ∃ C, ∀ θ, conj θ = θ → ∀ k,
      ‖propagator (fun θ : E => θ + ω) A θ k‖ ≤ C * b' ^ k)
    (hl : 0 < a → ∀ θ, conj θ = θ → (J θ).comp (A θ) = ContinuousLinearMap.id ℂ X)
    (hr : 0 < a → ∀ θ, conj θ = θ → (A θ).comp (J θ) = ContinuousLinearMap.id ℂ X)
    (hinv : 0 < a → ∀ a', 0 < a' → a' < a → ∃ C, ∀ θ, conj θ = θ → ∀ k,
      ‖propagator (fun θ : E => θ - ω) (fun θ => J (θ - ω)) θ k‖ ≤ C * (a' ^ k)⁻¹) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∃ C, 0 ≤ C ∧ ∀ θ ∈ strip conj δ, ∀ k,
        ‖propagator (fun θ : E => θ + ω) A θ k‖ ≤ C * (b + ε) ^ k) ∧
      (0 < a → (∀ θ ∈ strip conj δ, IsUnit (A θ)) ∧
        ∃ C, 0 ≤ C ∧ ∀ θ ∈ strip conj δ, ∀ k,
          ‖propagator (fun θ : E => θ - ω) (fun θ => Ring.inverse (A (θ - ω))) θ k‖
            ≤ C * ((a * (1 - ε)) ^ k)⁻¹) := by
  -- forward bound
  obtain ⟨Cf, hCf⟩ := hstraight (b + ε / 2) (by linarith)
  obtain ⟨δf, hδf0, hδfδ, Cf', hCf'0, hCf'⟩ :=
    real_strip_extend hc hω hδ₀ hA hM (a := b + ε / 2) (ρ := b + ε) (by linarith) (by linarith)
      hCf
  by_cases ha : 0 < a
  swap
  · exact ⟨δf, hδf0, hδfδ, ⟨Cf', hCf'0, hCf'⟩, fun h => absurd h ha⟩
  have hnω : conj (-ω) = -ω := by rw [hc.map_neg, hω]
  have hshift : (fun θ : E => θ - ω) = fun θ : E => θ + -ω :=
    funext fun θ => sub_eq_add_neg θ ω
  -- uniform bound on the inverse at the real phases
  obtain ⟨C₁, hC₁⟩ := hinv ha (a / 2) (by linarith) (by linarith)
  have hK : ∀ θ, conj θ = θ → ‖J θ‖ ≤ C₁ * ((a / 2) ^ 1)⁻¹ := by
    intro θ hθ
    have h1 := hC₁ (θ + ω) (by rw [hc.map_add, hθ, hω]) 1
    have e : propagator (fun θ : E => θ - ω) (fun θ => J (θ - ω)) (θ + ω) 1 = J θ := by
      change (ContinuousLinearMap.id ℂ X).comp (J (θ + ω - ω)) = J θ
      rw [add_sub_cancel_right]; rfl
    rwa [e] at h1
  obtain ⟨δ₁, hδ₁0, hδ₁δ, hunit, K', hK'0, hK'⟩ :=
    real_inverse_strip hc hδ₀ hA hM (hl ha) (hr ha) hK
  -- the inverse generator on the strip of width δ₁
  set Bv : E → X →L[ℂ] X := fun θ => Ring.inverse (A (θ - ω)) with hBv
  have hBholo : DifferentiableOn ℂ Bv (strip conj δ₁) := by
    intro θ hθ
    have hθ' : θ - ω ∈ strip conj δ₁ := hc.sub_mem_strip hθ hω
    have h1 : DifferentiableWithinAt ℂ (fun θ : E => A (θ - ω)) (strip conj δ₁) θ :=
      ((hA.mono (real_strip_mono hδ₁δ)).comp (f := fun θ : E => θ - ω) (by fun_prop)
        (fun θ hθ => hc.sub_mem_strip hθ hω)) θ hθ
    exact (differentiableAt_inverse (𝕜 := ℂ) (hunit _ hθ')).comp_differentiableWithinAt θ h1
  have hBbound : ∀ θ ∈ strip conj δ₁, ‖Bv θ‖ ≤ K' := fun θ hθ =>
    hK' _ (hc.sub_mem_strip hθ hω)
  have hBreal : ∀ θ, conj θ = θ → Bv θ = J (θ - ω) := by
    intro θ hθ
    have hre : conj (θ - ω) = θ - ω := by rw [hc.map_sub, hθ, hω]
    have hu := hunit (θ - ω) (IsConj.real_mem_strip hδ₁0 hre)
    have h1 : Ring.inverse (A (θ - ω)) * A (θ - ω) = 1 := Ring.inverse_mul_cancel _ hu
    have h2 : A (θ - ω) * J (θ - ω) = 1 := hr ha _ hre
    calc Bv θ = Ring.inverse (A (θ - ω)) * (A (θ - ω) * J (θ - ω)) := by rw [h2, mul_one]
      _ = J (θ - ω) := by rw [← mul_assoc, h1, one_mul]
  have h1ε : 0 < 1 - ε := by linarith
  have h1ε2 : 0 < 1 - ε / 2 := by linarith
  obtain ⟨C₂, hC₂⟩ := hinv ha (a * (1 - ε / 2)) (mul_pos ha h1ε2) (by nlinarith)
  have hreal2 : ∀ θ, conj θ = θ → ∀ k,
      ‖propagator (fun θ : E => θ + -ω) Bv θ k‖ ≤ C₂ * ((a * (1 - ε / 2))⁻¹) ^ k := by
    intro θ hθ k
    rw [real_propagator_congr hc hnω hBreal k θ hθ, inv_pow, ← hshift]
    exact hC₂ θ hθ k
  obtain ⟨δ₂, hδ₂0, hδ₂δ, C₂', hC₂'0, hC₂'⟩ :=
    real_strip_extend hc hnω hδ₁0 hBholo hBbound (a := (a * (1 - ε / 2))⁻¹)
      (ρ := (a * (1 - ε))⁻¹) (inv_nonneg.mpr (mul_pos ha h1ε2).le)
      (inv_strictAnti₀ (mul_pos ha h1ε) (by nlinarith)) hreal2
  refine ⟨min δf δ₂, lt_min hδf0 hδ₂0, (min_le_left _ _).trans hδfδ,
    ⟨Cf', hCf'0, fun θ hθ k => hCf' θ (real_strip_mono (min_le_left _ _) hθ) k⟩, fun _ =>
    ⟨fun θ hθ => hunit θ (real_strip_mono ((min_le_right _ _).trans hδ₂δ) hθ),
      C₂', hC₂'0, fun θ hθ k => ?_⟩⟩
  have h := hC₂' θ (real_strip_mono (min_le_right _ _) hθ) k
  rw [inv_pow, ← hshift] at h
  exact h

end

end QPFoliation
