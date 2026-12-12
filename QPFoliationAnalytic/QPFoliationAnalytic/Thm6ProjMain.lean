import QPFoliationAnalytic.Thm6ProjAlg
import QPFoliationAnalytic.Thm6ProjSym

/-!
# Theorem 7 from the spectral projections

`theorem6_proj`: from the hypotheses `Thm6ProjHyp` (the hypotheses of Proposition 4, the invariant
torus, the growth bounds of the linearisation on the spectral bundles at the real phases and the
non-resonance conditions), Proposition 4 constructs the frames `W_i` and the blocks `Λ_i`, and
Theorem 7 holds with respect to these frames (`Thm6FullStatement`).
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {conj : E → E} {ω : E}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {d : ι → ℕ}
variable {A : E → Matrix n n ℂ} {P : ι → E → Matrix n n ℂ}
  {V W : ∀ i, E → Matrix n (Fin (d i)) ℂ} {δ : ℝ}

theorem proj_real_sub_nat (hc : IsConj conj) (hω : conj ω = ω) {θ : E} (hθ : conj θ = θ)
    (k : ℕ) : conj (θ - (k : ℂ) • ω) = θ - (k : ℂ) • ω := by
  rw [hc.map_sub, hc.map_smul, hθ, hω, Complex.conj_natCast]

theorem proj_strip_add_nat (hc : IsConj conj) (hω : conj ω = ω) {θ : E}
    (hθ : θ ∈ strip conj δ) (k : ℕ) : θ + (k : ℂ) • ω ∈ strip conj δ := by
  induction k with
  | zero => simpa using hθ
  | succ k ih =>
    have e : θ + ((k + 1 : ℕ) : ℂ) • ω = θ + (k : ℂ) • ω + ω := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [e]; exact hc.add_mem_strip ih hω

/-- `Φ_A(θ,k) W_i(θ) = W_i(θ+kω) Φ_{Λ_i}(θ,k)`. -/
theorem proj_matProp_W (hc : IsConj conj) (hω : conj ω = ω) (C : Prop4Concl conj ω δ A P V W)
    (i : ι) {θ : E} (hθ : θ ∈ strip conj δ) (k : ℕ) :
    matProp ω A θ k * W i θ
      = W i (θ + (k : ℂ) • ω) * matProp ω (prop4Lam ω A P W i) θ k := by
  induction k with
  | zero => simp [matProp]
  | succ k ih =>
    have hk := proj_strip_add_nat hc hω hθ k
    have e : θ + ((k + 1 : ℕ) : ℂ) • ω = θ + (k : ℂ) • ω + ω := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    show A (θ + (k : ℂ) • ω) * matProp ω A θ k * W i θ
      = W i (θ + ((k + 1 : ℕ) : ℂ) • ω)
        * (prop4Lam ω A P W i (θ + (k : ℂ) • ω) * matProp ω (prop4Lam ω A P W i) θ k)
    rw [e, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, C.block i _ hk, Matrix.mul_assoc]

theorem proj_Lam_cocycle (hc : IsConj conj) (hω : conj ω = ω)
    (C : Prop4Concl conj ω δ A P V W) (i : ι) {θ : E} (hθ : θ ∈ strip conj δ) (k : ℕ) :
    matProp ω (prop4Lam ω A P W i) θ k
      = prop4U P W i (θ + (k : ℂ) • ω) * (matProp ω A θ k * P i θ) * W i θ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc (matProp ω A θ k), C.PW i θ hθ,
    proj_matProp_W hc hω C i hθ, ← Matrix.mul_assoc,
    C.UW_self i _ (proj_strip_add_nat hc hω hθ k), Matrix.one_mul]

/-- (ED-straight-bound) for the block `Λ_i` from the forward bound on `rng P_i`. -/
theorem proj_straight (hc : IsConj conj) (hω : conj ω = ω) (hδ : 0 < δ)
    (C : Prop4Concl conj ω δ A P V W) (i : ι) {β' C0 : ℝ} (hβ' : 0 ≤ β')
    (h : ∀ θ, conj θ = θ → ∀ k a b, ‖(matProp ω A θ k * P i θ) a b‖ ≤ C0 * β' ^ k) :
    ∃ C1, ∀ θ, conj θ = θ → ∀ k,
      ‖propagator (fun θ => θ + ω) (fun θ => matCLM (prop4Lam ω A P W i θ)) θ k‖
        ≤ C1 * β' ^ k := by
  obtain ⟨cU, hcU0, hcU⟩ := proj_hol_norm (C.U_hol i)
  obtain ⟨cW, hcW0, hcW⟩ := proj_hol_norm (C.W_hol i)
  refine ⟨cU * (Fintype.card n * max C0 0) * cW, fun θ hθ k => ?_⟩
  have hθs : θ ∈ strip conj δ := IsConj.real_mem_strip hδ hθ
  rw [proj_propagator_matProp, proj_Lam_cocycle hc hω C i hθs, proj_matCLM_mul, proj_matCLM_mul]
  have hp : 0 ≤ β' ^ k := pow_nonneg hβ' k
  have hm : 0 ≤ (Fintype.card n : ℝ) * (max C0 0 * β' ^ k) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_max_right _ _) hp)
  have h1 : ‖matCLM (matProp ω A θ k * P i θ)‖ ≤ Fintype.card n * (max C0 0 * β' ^ k) :=
    proj_norm_matCLM_le _ (mul_nonneg (le_max_right _ _) hp) fun a b =>
      (h θ hθ k a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  calc _ ≤ ‖matCLM (prop4U P W i (θ + (k : ℂ) • ω))‖ * ‖matCLM (matProp ω A θ k * P i θ)‖
        * ‖matCLM (W i θ)‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ cU * (Fintype.card n * (max C0 0 * β' ^ k)) * cW :=
        mul_le_mul (mul_le_mul (hcU _ (proj_strip_add_nat hc hω hθs k)) h1 (norm_nonneg _) hcU0)
          (hcW θ hθs) (norm_nonneg _) (mul_nonneg hcU0 hm)
    _ = cU * (Fintype.card n * max C0 0) * cW * β' ^ k := by ring

/-- Backward invariance of `rng P_i` under the inverse `N`. -/
theorem proj_back_inv (hc : IsConj conj) (hω : conj ω = ω) (hδ : 0 < δ)
    (C : Prop4Concl conj ω δ A P V W) (i : ι) {N : E → Matrix n n ℂ}
    (hN : ∀ θ, conj θ = θ → P i θ * N θ * P i (θ + ω) = N θ * P i (θ + ω))
    {θ : E} (hθ : conj θ = θ) (k : ℕ) :
    P i (θ - (k : ℂ) • ω) * (matBack ω N θ k * P i θ) = matBack ω N θ k * P i θ := by
  have hθs : θ ∈ strip conj δ := IsConj.real_mem_strip hδ hθ
  induction k with
  | zero =>
    have := C.P_mul θ hθs i i
    rw [if_pos rfl] at this
    simpa [matBack] using this
  | succ k ih =>
    have e : θ - ((k : ℂ) + 1) • ω + ω = θ - (k : ℂ) • ω := by
      rw [add_smul, one_smul]; abel
    have e2 : θ - ((k + 1 : ℕ) : ℂ) • ω = θ - ((k : ℂ) + 1) • ω := by push_cast; rfl
    have hη : conj (θ - ((k : ℂ) + 1) • ω) = θ - ((k : ℂ) + 1) • ω := by
      rw [← e2]; exact proj_real_sub_nat hc hω hθ (k + 1)
    have h3 := hN _ hη
    rw [e] at h3
    show P i (θ - ((k + 1 : ℕ) : ℂ) • ω)
        * (N (θ - ((k : ℂ) + 1) • ω) * matBack ω N θ k * P i θ)
      = N (θ - ((k : ℂ) + 1) • ω) * matBack ω N θ k * P i θ
    rw [e2, Matrix.mul_assoc (N _)]
    generalize matBack ω N θ k * P i θ = X at ih ⊢
    calc P i (θ - ((k : ℂ) + 1) • ω) * (N (θ - ((k : ℂ) + 1) • ω) * X)
        = P i (θ - ((k : ℂ) + 1) • ω) * N (θ - ((k : ℂ) + 1) • ω) * P i (θ - (k : ℂ) • ω) * X := by
          conv_lhs => rw [← ih]
          simp only [Matrix.mul_assoc]
      _ = N (θ - ((k : ℂ) + 1) • ω) * X := by rw [h3, Matrix.mul_assoc, ih]

/-- The cocycle of the inverse blocks. -/
theorem proj_Linv_cocycle (hc : IsConj conj) (hω : conj ω = ω) (hδ : 0 < δ)
    (C : Prop4Concl conj ω δ A P V W) (i : ι) {N : E → Matrix n n ℂ}
    (hN : ∀ θ, conj θ = θ → P i θ * N θ * P i (θ + ω) = N θ * P i (θ + ω))
    {θ : E} (hθ : conj θ = θ) (k : ℕ) :
    matBack ω (fun η => prop4U P W i η * N η * W i (η + ω)) θ k
      = prop4U P W i (θ - (k : ℂ) • ω) * (matBack ω N θ k * P i θ) * W i θ := by
  have hθs : θ ∈ strip conj δ := IsConj.real_mem_strip hδ hθ
  induction k with
  | zero =>
    show (1 : Matrix _ _ ℂ) = prop4U P W i (θ - ((0 : ℕ) : ℂ) • ω) * (1 * P i θ) * W i θ
    rw [Nat.cast_zero, zero_smul, sub_zero, Matrix.one_mul, Matrix.mul_assoc, C.PW i θ hθs,
      C.UW_self i θ hθs]
  | succ k ih =>
    have e : θ - ((k : ℂ) + 1) • ω + ω = θ - (k : ℂ) • ω := by
      rw [add_smul, one_smul]; abel
    have e2 : θ - ((k + 1 : ℕ) : ℂ) • ω = θ - ((k : ℂ) + 1) • ω := by push_cast; rfl
    have hks : θ - (k : ℂ) • ω ∈ strip conj δ :=
      IsConj.real_mem_strip hδ (proj_real_sub_nat hc hω hθ k)
    have hWU := C.WU i _ hks
    have hinv := proj_back_inv hc hω hδ C i hN hθ k
    show prop4U P W i (θ - ((k : ℂ) + 1) • ω) * N (θ - ((k : ℂ) + 1) • ω)
          * W i (θ - ((k : ℂ) + 1) • ω + ω)
          * matBack ω (fun η => prop4U P W i η * N η * W i (η + ω)) θ k
      = prop4U P W i (θ - ((k + 1 : ℕ) : ℂ) • ω)
          * (N (θ - ((k : ℂ) + 1) • ω) * matBack ω N θ k * P i θ) * W i θ
    rw [ih, e, e2, Matrix.mul_assoc (N _)]
    generalize matBack ω N θ k * P i θ = X at hinv ⊢
    calc prop4U P W i (θ - ((k : ℂ) + 1) • ω) * N (θ - ((k : ℂ) + 1) • ω)
          * W i (θ - (k : ℂ) • ω) * (prop4U P W i (θ - (k : ℂ) • ω) * X * W i θ)
        = prop4U P W i (θ - ((k : ℂ) + 1) • ω) * N (θ - ((k : ℂ) + 1) • ω)
          * ((W i (θ - (k : ℂ) • ω) * prop4U P W i (θ - (k : ℂ) • ω)) * X) * W i θ := by
          simp only [Matrix.mul_assoc]
      _ = prop4U P W i (θ - ((k : ℂ) + 1) • ω) * (N (θ - ((k : ℂ) + 1) • ω) * X) * W i θ := by
          rw [hWU, hinv]; simp only [Matrix.mul_assoc]

theorem proj_Linv_left (hc : IsConj conj) (hω : conj ω = ω)
    (C : Prop4Concl conj ω δ A P V W) (i : ι) {N : E → Matrix n n ℂ} {θ : E}
    (hθ : θ ∈ strip conj δ) (h1 : N θ * A θ * P i θ = P i θ) :
    prop4U P W i θ * N θ * W i (θ + ω) * prop4Lam ω A P W i θ = 1 := by
  have hθ' := hc.add_mem_strip hθ hω
  unfold prop4Lam
  calc prop4U P W i θ * N θ * W i (θ + ω) * (prop4U P W i (θ + ω) * A θ * W i θ)
      = prop4U P W i θ * N θ * ((W i (θ + ω) * prop4U P W i (θ + ω)) * A θ) * W i θ := by
        simp only [Matrix.mul_assoc]
    _ = prop4U P W i θ * (N θ * A θ * P i θ) * W i θ := by
        rw [C.WU i _ hθ', C.P_inv θ hθ i]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_assoc, C.PW i θ hθ, C.UW_self i θ hθ]

theorem proj_Linv_right (hc : IsConj conj) (hω : conj ω = ω)
    (C : Prop4Concl conj ω δ A P V W) (i : ι) {N : E → Matrix n n ℂ} {θ : E}
    (hθ : θ ∈ strip conj δ) (h2 : A θ * N θ * P i (θ + ω) = P i (θ + ω))
    (h3 : P i θ * N θ * P i (θ + ω) = N θ * P i (θ + ω)) :
    prop4Lam ω A P W i θ * (prop4U P W i θ * N θ * W i (θ + ω)) = 1 := by
  have hθ' := hc.add_mem_strip hθ hω
  unfold prop4Lam
  calc prop4U P W i (θ + ω) * A θ * W i θ * (prop4U P W i θ * N θ * W i (θ + ω))
      = prop4U P W i (θ + ω) * A θ * ((W i θ * prop4U P W i θ) * N θ * W i (θ + ω)) := by
        simp only [Matrix.mul_assoc]
    _ = prop4U P W i (θ + ω) * A θ * ((P i θ * N θ * P i (θ + ω)) * W i (θ + ω)) := by
        rw [C.WU i θ hθ, Matrix.mul_assoc (P i θ * N θ), C.PW i _ hθ']
    _ = prop4U P W i (θ + ω) * (A θ * N θ * P i (θ + ω)) * W i (θ + ω) := by
        rw [h3]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, Matrix.mul_assoc, C.PW i _ hθ', C.UW_self i _ hθ']

/-- (ED-inverse-bound) for the block `Λ_i` from the backward bound on `rng P_i`. -/
theorem proj_inverse (hc : IsConj conj) (hω : conj ω = ω) (hδ : 0 < δ)
    (C : Prop4Concl conj ω δ A P V W) (i : ι) {N : E → Matrix n n ℂ}
    (hN : ∀ θ, conj θ = θ → P i θ * N θ * P i (θ + ω) = N θ * P i (θ + ω))
    {α' C0 : ℝ} (hα' : 0 < α')
    (h : ∀ θ, conj θ = θ → ∀ k a b, ‖(matBack ω N θ k * P i θ) a b‖ ≤ C0 * (α' ^ k)⁻¹) :
    ∃ C1, ∀ θ, conj θ = θ → ∀ k,
      ‖propagator (fun θ => θ - ω)
          (fun θ => matCLM (prop4U P W i (θ - ω) * N (θ - ω) * W i (θ - ω + ω))) θ k‖
        ≤ C1 * (α' ^ k)⁻¹ := by
  obtain ⟨cU, hcU0, hcU⟩ := proj_hol_norm (C.U_hol i)
  obtain ⟨cW, hcW0, hcW⟩ := proj_hol_norm (C.W_hol i)
  refine ⟨cU * (Fintype.card n * max C0 0) * cW, fun θ hθ k => ?_⟩
  have hθs : θ ∈ strip conj δ := IsConj.real_mem_strip hδ hθ
  have hks : θ - (k : ℂ) • ω ∈ strip conj δ :=
    IsConj.real_mem_strip hδ (proj_real_sub_nat hc hω hθ k)
  rw [proj_propagator_matBack ω (fun η => prop4U P W i η * N η * W i (η + ω)),
    proj_Linv_cocycle hc hω hδ C i hN hθ, proj_matCLM_mul, proj_matCLM_mul]
  have hp : 0 ≤ (α' ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg hα'.le k)
  have hm : 0 ≤ (Fintype.card n : ℝ) * (max C0 0 * (α' ^ k)⁻¹) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_max_right _ _) hp)
  have h1 : ‖matCLM (matBack ω N θ k * P i θ)‖ ≤ Fintype.card n * (max C0 0 * (α' ^ k)⁻¹) :=
    proj_norm_matCLM_le _ (mul_nonneg (le_max_right _ _) hp) fun a b =>
      (h θ hθ k a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  calc _ ≤ ‖matCLM (prop4U P W i (θ - (k : ℂ) • ω))‖ * ‖matCLM (matBack ω N θ k * P i θ)‖
        * ‖matCLM (W i θ)‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ cU * (Fintype.card n * (max C0 0 * (α' ^ k)⁻¹)) * cW :=
        mul_le_mul (mul_le_mul (hcU _ hks) h1 (norm_nonneg _) hcU0)
          (hcW θ hθs) (norm_nonneg _) (mul_nonneg hcU0 hm)
    _ = cU * (Fintype.card n * max C0 0) * cW * (α' ^ k)⁻¹ := by ring

variable {F : (n → ℂ) → E → (n → ℂ)} {K : E → (n → ℂ)} {α β : ι → ℝ} {I : Finset ι}
  {amin bm r MF δ₀ : ℝ}

/-- **Theorem 7 from the spectral projections**: the frames and blocks are constructed by
Proposition 4. -/
theorem theorem6_proj (H : Thm6ProjHyp conj ω F K A P V α β I amin bm r MF δ₀) :
    Thm6FullStatement conj ω F K A P V α β I ⌊beth amin bm⌋₊ δ₀ r := by
  classical
  have hc := H.prop4.isConj
  have hω := H.prop4.omega
  obtain ⟨δ, hδ, hδ₀, W, C⟩ := proposition4 H.prop4
  have hsub : strip conj δ ⊆ strip conj δ₀ := real_strip_mono hδ₀
  have h0 : (0 : E) ∈ strip conj δ := IsConj.real_mem_strip hδ hc.map_zero
  have hadd : ∀ θ ∈ strip conj δ, θ + ω ∈ strip conj δ := fun θ hθ => hc.add_mem_strip hθ hω
  have hre : ∀ θ, conj θ = θ → θ ∈ strip conj δ := fun θ hθ => IsConj.real_mem_strip hδ hθ
  -- the frame
  obtain ⟨Wq, hWq, hWqs⟩ : ∃ Wq : E → (∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ),
      (∀ θ ∈ strip conj δ, ((Wq θ : (∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ)) :
        (∀ i, Fin (d i) → ℂ) →L[ℂ] (n → ℂ)) = proj_WL fun i => W i θ) ∧
      (∀ θ ∈ strip conj δ, (((Wq θ).symm : (n → ℂ) ≃L[ℂ] (∀ i, Fin (d i) → ℂ)) :
        (n → ℂ) →L[ℂ] (∀ i, Fin (d i) → ℂ)) = proj_UL fun i => prop4U P W i θ) := by
    let mk : ∀ θ, θ ∈ strip conj δ → ((∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ)) := fun θ h =>
      proj_frameEquiv (fun i => W i θ) (fun i => prop4U P W i θ) (fun i => C.UW_self i θ h)
        (fun i k hik => C.UW_ne i k hik θ h) (C.sum_WU θ h)
    refine ⟨fun θ => if h : θ ∈ strip conj δ then mk θ h else mk 0 h0, fun θ h => ?_,
      fun θ h => ?_⟩
    · simp only [dif_pos h]; rfl
    · simp only [dif_pos h]; rfl
  -- the inverses along the bundles
  have hex : ∀ i, ∃ N : E → Matrix n n ℂ, 0 < α i →
      (∀ θ, conj θ = θ → N θ * A θ * P i θ = P i θ ∧
        A θ * N θ * P i (θ + ω) = P i (θ + ω) ∧
        P i θ * N θ * P i (θ + ω) = N θ * P i (θ + ω)) ∧
      ∀ α', 0 < α' → α' < α i → ∃ C, ∀ θ, conj θ = θ → ∀ k a b,
        ‖(matBack ω N θ k * P i θ) a b‖ ≤ C * (α' ^ k)⁻¹ := by
    intro i
    by_cases h : 0 < α i
    · obtain ⟨N, hN⟩ := H.inverse i h
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Nf hNf using hex
  -- bounds of the frame
  choose cw hcw0 hcw using fun i => proj_hol_norm (C.W_hol i)
  choose cu hcu0 hcu using fun i => proj_hol_norm (C.U_hol i)
  have hcW0 : 0 ≤ ∑ i, cw i := Finset.sum_nonneg fun i _ => hcw0 i
  have hcU0 : 0 ≤ ∑ i, cu i := Finset.sum_nonneg fun i _ => hcu0 i
  have hcW : ∀ θ ∈ strip conj δ, ‖proj_WL fun i => W i θ‖ ≤ ∑ i, cw i := fun θ hθ =>
    (proj_norm_WL_le _).trans (Finset.sum_le_sum fun i _ => hcw i θ hθ)
  have hcU : ∀ θ ∈ strip conj δ, ‖proj_UL fun i => prop4U P W i θ‖ ≤ ∑ i, cu i := fun θ hθ =>
    (proj_norm_UL_le _).trans (Finset.sum_le_sum fun i _ => hcu i θ hθ)
  have HO : Thm6OrigHyp (Xb := fun i => Fin (d i) → ℂ) conj ω F K (fun θ => matCLM (A θ)) Wq
      (fun i θ => matCLM (prop4Lam ω A P W i θ))
      (fun i θ => matCLM (prop4U P W i θ * Nf i θ * W i (θ + ω)))
      α β I amin bm r MF (∑ i, cw i + ∑ i, cu i) δ :=
    { isConj := hc
      omega := hω
      δ₀_pos := hδ
      r_pos := H.r_pos
      K_holo := H.K_holo.mono hsub
      F_holo := fun θ hθ => H.F_holo θ (hsub hθ)
      F_bound := fun θ hθ => H.F_bound θ (hsub hθ)
      K_bound := fun θ hθ => H.K_bound θ (hsub hθ)
      K_inv := H.K_inv
      F_deriv := H.F_deriv
      W_holo := by
        have hd : DifferentiableOn ℂ (fun θ => proj_WL fun i => W i θ) (strip conj δ) := by
          show DifferentiableOn ℂ
            (fun θ => ∑ i, (matCLM (W i θ)).comp (ContinuousLinearMap.proj i)) _
          exact DifferentiableOn.fun_sum fun i _ =>
            (proj_matCLM_diffOn (C.W_hol i).1).clm_comp (differentiableOn_const _)
        exact hd.congr fun θ hθ => hWq θ hθ
      W_bound := fun θ hθ => by
        rw [hWq θ hθ]; exact (hcW θ hθ).trans (le_add_of_nonneg_right hcU0)
      Wsymm_bound := fun θ hθ => by
        rw [hWqs θ hθ]; exact (hcU θ hθ).trans (le_add_of_nonneg_left hcW0)
      semiconj := fun θ hθ => by
        have hθs := hre θ hθ
        rw [hWq θ hθs, hWq _ (hadd θ hθs)]
        refine ContinuousLinearMap.ext fun y => ?_
        show matCLM (A θ) (proj_WL (fun i => W i θ) y)
          = proj_WL (fun i => W i (θ + ω))
            (blockDiag (fun i => matCLM (prop4Lam ω A P W i θ)) y)
        rw [proj_WL_apply, proj_WL_apply, proj_matCLM_apply, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        show A θ *ᵥ (W i θ *ᵥ y i) = W i (θ + ω) *ᵥ (prop4Lam ω A P W i θ *ᵥ y i)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, C.block i θ hθs]
      Λ_holo := fun i => proj_matCLM_diffOn (C.Lam_hol i).1
      Λ_bound := fun i => (proj_hol_norm (C.Lam_hol i)).imp fun _ h => h.2
      α_nonneg := H.α_nonneg
      α_le_β := H.α_le_β
      β_le := H.β_le
      bm_lt_one := H.bm_lt_one
      amin_pos := H.amin_pos
      amin_le := H.amin_le
      amin_attained := H.amin_attained
      I_proper := H.I_proper
      straight := fun i β' hβ' => by
        obtain ⟨C0, h⟩ := H.straight i β' hβ'
        exact proj_straight hc hω hδ C i
          (((H.α_nonneg i).trans (H.α_le_β i)).trans hβ'.le) h
      Λinv_left := fun i hi θ hθ => by
        rw [← proj_matCLM_mul, proj_Linv_left hc hω C i (hre θ hθ) ((hNf i hi).1 θ hθ).1,
          proj_matCLM_one]
      Λinv_right := fun i hi θ hθ => by
        rw [← proj_matCLM_mul, proj_Linv_right hc hω C i (hre θ hθ) ((hNf i hi).1 θ hθ).2.1
          ((hNf i hi).1 θ hθ).2.2, proj_matCLM_one]
      inverse := fun i hi α' hα' hα'i => by
        obtain ⟨C0, h⟩ := (hNf i hi).2 α' hα' hα'i
        exact proj_inverse hc hω hδ C i (fun θ hθ => ((hNf i hi).1 θ hθ).2.2) hα' h
      nonres := H.nonres }
  have h6 := theorem6_original HO
  have hWq' : ∀ θ ∈ strip conj δ, ∀ y, Wq θ y = ∑ i, W i θ *ᵥ y i := fun θ hθ y =>
    (congrArg (fun L : (∀ i, Fin (d i) → ℂ) →L[ℂ] (n → ℂ) => L y) (hWq θ hθ)).trans
      (proj_WL_apply _ y)
  exact ⟨δ, W, Wq, hδ, hδ₀, C, hWq', h6,
    fun hR => proj_sym_real hc hω hδ₀ C hWq' H.K_holo H.prop4.A_hol H.prop4.P_hol hR,
    fun p hp hR => proj_sym_periodic hc hp hω hδ₀ C hWq' H.K_holo H.prop4.A_hol H.prop4.P_hol
      H.prop4.V_hol hR⟩

end QPFoliation

#print axioms QPFoliation.theorem6_proj
