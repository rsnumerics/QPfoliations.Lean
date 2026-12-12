import QPFoliationAnalytic.Prop4GramSchmidt
import QPFoliationAnalytic.Thm6RealMain

/-!
# Proposition 4: analytic block-diagonalisation

Setting: phases in a complex normed space `E` with a conjugation `conj`; `strip conj δ` is the
complex strip of width `δ` around the real phases `conj θ = θ`. Matrices have complex entries and
`ᵀ` is the plain transpose, so that all objects are holomorphic in `θ`.

`Prop4Hyp`: `A`, the spectral projections `P_i` and frames `V_i` of their ranges (hypothesis (H2))
are holomorphic and bounded on the strip of width `δ₀`; at the real phases the `P_i` are a
complete family of orthogonal idempotents, invariant under `A`, and the frames are real, span
`rng P_i` and are uniformly linearly independent.

`proposition4`: on a thinner strip there are holomorphic bounded `W_i` with orthonormal columns
(`W_iᵀ W_i = I`) spanning the same spaces as `V_i`, real at the real phases, such that with
`U_i = W_iᵀ P_i` and `Λ_i(θ) = U_i(θ+ω) A(θ) W_i(θ)`:
`U_i W_k = δ_ik I`, `Σ W_i U_i = I`, `U_i(θ+ω) A(θ) W_k(θ) = 0` for `i ≠ k`,
`A(θ) W_k(θ) = W_k(θ+ω) Λ_k(θ)` and `A(θ) = Σ_k W_k(θ+ω) Λ_k(θ) U_k(θ)`.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {conj : E → E}

/-- A matrix-valued function that is entrywise holomorphic and bounded on `S`. -/
def Prop4Hol (S : Set E) {a b : Type*} (M : E → Matrix a b ℂ) : Prop :=
  (∀ i j, DifferentiableOn ℂ (fun θ => M θ i j) S) ∧ ∃ B, ∀ θ ∈ S, ∀ i j, ‖M θ i j‖ ≤ B

namespace Prop4Hol

variable {S S' : Set E} {a b c : Type*}

theorem mono {M : E → Matrix a b ℂ} (h : Prop4Hol S M) (hS : S' ⊆ S) : Prop4Hol S' M :=
  ⟨fun i j => (h.1 i j).mono hS, h.2.imp fun _ hB θ hθ => hB θ (hS hθ)⟩

theorem const (M : Matrix a b ℂ) [Finite a] [Finite b] : Prop4Hol S (fun _ : E => M) := by
  refine ⟨fun i j => differentiableOn_const _, ?_⟩
  haveI := Fintype.ofFinite a; haveI := Fintype.ofFinite b
  refine ⟨∑ i, ∑ j, ‖M i j‖, fun θ _ i j => ?_⟩
  calc ‖M i j‖ ≤ ∑ j, ‖M i j‖ :=
        Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, ‖M i j‖ :=
        Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem transpose {M : E → Matrix a b ℂ} (h : Prop4Hol S M) : Prop4Hol S (fun θ => (M θ)ᵀ) :=
  ⟨fun i j => h.1 j i, h.2.imp fun _ hB θ hθ i j => hB θ hθ j i⟩

theorem sub {M N : E → Matrix a b ℂ} (h : Prop4Hol S M) (h' : Prop4Hol S N) :
    Prop4Hol S (fun θ => M θ - N θ) := by
  obtain ⟨B, hB⟩ := h.2
  obtain ⟨B', hB'⟩ := h'.2
  exact ⟨fun i j => (h.1 i j).sub (h'.1 i j), B + B', fun θ hθ i j =>
    (norm_sub_le _ _).trans (add_le_add (hB θ hθ i j) (hB' θ hθ i j))⟩

theorem mul [Fintype b] {M : E → Matrix a b ℂ} {N : E → Matrix b c ℂ} (h : Prop4Hol S M)
    (h' : Prop4Hol S N) : Prop4Hol S (fun θ => M θ * N θ) := by
  obtain ⟨B, hB⟩ := h.2
  obtain ⟨B', hB'⟩ := h'.2
  refine ⟨fun i j => ?_, ∑ _k : b, max B 0 * B', fun θ hθ i j => ?_⟩
  · simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun k _ => (h.1 i k).mul (h'.1 k j)
  · show ‖(M θ * N θ) i j‖ ≤ _
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul ((hB θ hθ i k).trans (le_max_left _ _)) (hB' θ hθ k j) (norm_nonneg _)
      (le_max_right _ _)

theorem sum {ι : Type*} (s : Finset ι) {M : ι → E → Matrix a b ℂ}
    (h : ∀ i ∈ s, Prop4Hol S (M i)) : Prop4Hol S (fun θ => ∑ i ∈ s, M i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i j => ?_, 0, fun θ _ i j => ?_⟩ <;> simp
  | insert x s hx ih =>
    have h1 := h x (Finset.mem_insert_self x s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨B, hB⟩ := h1.2
    obtain ⟨B', hB'⟩ := h2.2
    refine ⟨fun i j => ?_, B + B', fun θ hθ i j => ?_⟩
    · simp only [Finset.sum_insert hx, Matrix.add_apply]
      exact (h1.1 i j).add (h2.1 i j)
    · simp only [Finset.sum_insert hx, Matrix.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (hB θ hθ i j) (hB' θ hθ i j))

theorem shift (hc : IsConj conj) {ω : E} (hω : conj ω = ω) {δ : ℝ} {M : E → Matrix a b ℂ}
    (h : Prop4Hol (strip conj δ) M) : Prop4Hol (strip conj δ) (fun θ => M (θ + ω)) := by
  have hmaps : MapsTo (fun θ : E => θ + ω) (strip conj δ) (strip conj δ) :=
    fun θ hθ => hc.add_mem_strip hθ hω
  refine ⟨fun i j => ?_, h.2.imp fun _ hB θ hθ => hB _ (hmaps hθ)⟩
  exact (h.1 i j).comp (f := fun θ : E => θ + ω)
    ((differentiable_id.add_const ω).differentiableOn) hmaps

/-- Identity principle: two holomorphic matrix functions on a strip that agree at the real
phases agree on the strip. -/
theorem eq_on_strip (hc : IsConj conj) {δ : ℝ} {M N : E → Matrix a b ℂ}
    (h : Prop4Hol (strip conj δ) M) (h' : Prop4Hol (strip conj δ) N)
    (hreal : ∀ θ, conj θ = θ → M θ = N θ) {θ : E} (hθ : θ ∈ strip conj δ) : M θ = N θ := by
  ext i j
  have := eq_zero_on_strip hc (F := fun θ => M θ i j - N θ i j) ((h.1 i j).sub (h'.1 i j))
    (fun θ hθ => by rw [hreal θ hθ, sub_self]) hθ
  exact sub_eq_zero.mp this

end Prop4Hol

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {d : ι → ℕ}

/-- Hypotheses of Proposition 4. -/
structure Prop4Hyp (conj : E → E) (ω : E) (δ₀ : ℝ) (A : E → Matrix n n ℂ)
    (P : ι → E → Matrix n n ℂ) (V : ∀ i, E → Matrix n (Fin (d i)) ℂ) : Prop where
  isConj : IsConj conj
  omega : conj ω = ω
  δ₀_pos : 0 < δ₀
  /-- `A`, the spectral projections and the frames are holomorphic and bounded on the strip -/
  A_hol : Prop4Hol (strip conj δ₀) A
  P_hol : ∀ i, Prop4Hol (strip conj δ₀) (P i)
  V_hol : ∀ i, Prop4Hol (strip conj δ₀) (V i)
  /-- `P_i P_k = δ_ik P_i` (real phases) -/
  P_mul : ∀ θ, conj θ = θ → ∀ i k, P i θ * P k θ = if i = k then P i θ else 0
  /-- `Σ P_i = I` (real phases) -/
  P_sum : ∀ θ, conj θ = θ → ∑ i, P i θ = 1
  /-- invariance `P_i(θ+ω) A(θ) = A(θ) P_i(θ)` (real phases) -/
  P_inv : ∀ θ, conj θ = θ → ∀ i, P i (θ + ω) * A θ = A θ * P i θ
  /-- (H2): the frames are real at the real phases, … -/
  V_real : ∀ i θ, conj θ = θ → ∀ a b, star (V i θ a b) = V i θ a b
  /-- … their columns lie in `rng P_i`, … -/
  PV : ∀ i θ, conj θ = θ → P i θ * V i θ = V i θ
  /-- … span `rng P_i`, … -/
  V_range : ∀ i θ, conj θ = θ → ∃ L : Matrix (Fin (d i)) n ℂ, P i θ = V i θ * L
  /-- … and are uniformly linearly independent (in the paper: compactness of the torus). -/
  V_indep : ∀ i, ∃ M : ℝ, ∀ θ, conj θ = θ → ∀ c : Fin (d i) → ℂ, ‖c‖ ≤ M * ‖V i θ *ᵥ c‖

/-- `U_i = W_iᵀ P_i`. -/
def prop4U (P : ι → E → Matrix n n ℂ) (W : ∀ i, E → Matrix n (Fin (d i)) ℂ) (i : ι) (θ : E) :
    Matrix (Fin (d i)) n ℂ := (W i θ)ᵀ * P i θ

/-- `Λ_i(θ) = U_i(θ+ω) A(θ) W_i(θ)`. -/
def prop4Lam (ω : E) (A : E → Matrix n n ℂ) (P : ι → E → Matrix n n ℂ)
    (W : ∀ i, E → Matrix n (Fin (d i)) ℂ) (i : ι) (θ : E) : Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  prop4U P W i (θ + ω) * A θ * W i θ

/-- Conclusions of Proposition 4 on the strip of width `δ`. -/
structure Prop4Concl (conj : E → E) (ω : E) (δ : ℝ) (A : E → Matrix n n ℂ)
    (P : ι → E → Matrix n n ℂ) (V W : ∀ i, E → Matrix n (Fin (d i)) ℂ) : Prop where
  /-- analyticity -/
  W_hol : ∀ i, Prop4Hol (strip conj δ) (W i)
  U_hol : ∀ i, Prop4Hol (strip conj δ) (prop4U P W i)
  Lam_hol : ∀ i, Prop4Hol (strip conj δ) (prop4Lam ω A P W i)
  W_real : ∀ i θ, conj θ = θ → ∀ a b, star (W i θ a b) = W i θ a b
  /-- orthonormal columns -/
  orth : ∀ i, ∀ θ ∈ strip conj δ, (W i θ)ᵀ * W i θ = 1
  /-- the columns of `W_i` and of `V_i` span the same space -/
  span : ∀ i, ∀ θ ∈ strip conj δ, ∃ T S : Matrix (Fin (d i)) (Fin (d i)) ℂ,
    W i θ = V i θ * T ∧ V i θ = W i θ * S ∧ T * S = 1 ∧ S * T = 1
  PW : ∀ i, ∀ θ ∈ strip conj δ, P i θ * W i θ = W i θ
  /-- `U_i W_k = δ_ik I` -/
  UW_self : ∀ i, ∀ θ ∈ strip conj δ, prop4U P W i θ * W i θ = 1
  UW_ne : ∀ i k, i ≠ k → ∀ θ ∈ strip conj δ, prop4U P W i θ * W k θ = 0
  /-- `W_i U_i = P_i` and `Σ W_i U_i = I` -/
  WU : ∀ i, ∀ θ ∈ strip conj δ, W i θ * prop4U P W i θ = P i θ
  sum_WU : ∀ θ ∈ strip conj δ, ∑ i, W i θ * prop4U P W i θ = 1
  /-- the off-diagonal blocks vanish -/
  offdiag : ∀ i k, i ≠ k → ∀ θ ∈ strip conj δ, prop4U P W i (θ + ω) * A θ * W k θ = 0
  /-- block-diagonal form -/
  block : ∀ k, ∀ θ ∈ strip conj δ, A θ * W k θ = W k (θ + ω) * prop4Lam ω A P W k θ
  decomp : ∀ θ ∈ strip conj δ,
    A θ = ∑ k, W k (θ + ω) * prop4Lam ω A P W k θ * prop4U P W k θ
  /-- the properties of the projections hold on the whole strip -/
  P_mul : ∀ θ ∈ strip conj δ, ∀ i k, P i θ * P k θ = if i = k then P i θ else 0
  P_sum : ∀ θ ∈ strip conj δ, ∑ i, P i θ = 1
  P_inv : ∀ θ ∈ strip conj δ, ∀ i, P i (θ + ω) * A θ = A θ * P i θ
  /-- the frames are constructed pointwise from `V` (used for periodicity) -/
  W_pointwise : ∀ i, ∀ θ ∈ strip conj δ, ∀ θ' ∈ strip conj δ, V i θ = V i θ' → W i θ = W i θ'

/-- Gram–Schmidt for one frame, in matrix form. -/
theorem prop4_frame (hc : IsConj conj) {δ₀ M : ℝ} (hδ₀ : 0 < δ₀) {m : ℕ}
    {V : E → Matrix n (Fin m) ℂ} (hV : Prop4Hol (strip conj δ₀) V)
    (hVr : ∀ θ, conj θ = θ → ∀ a b, star (V θ a b) = V θ a b)
    (hVi : ∀ θ, conj θ = θ → ∀ c : Fin m → ℂ, ‖c‖ ≤ M * ‖V θ *ᵥ c‖) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ W : E → Matrix n (Fin m) ℂ, Prop4Hol (strip conj δ) W ∧
      (∀ θ, conj θ = θ → ∀ a b, star (W θ a b) = W θ a b) ∧
      (∀ θ ∈ strip conj δ, (W θ)ᵀ * W θ = 1) ∧
      (∀ θ ∈ strip conj δ, ∃ T S : Matrix (Fin m) (Fin m) ℂ,
        W θ = V θ * T ∧ V θ = W θ * S ∧ T * S = 1 ∧ S * T = 1) ∧
      (∀ θ ∈ strip conj δ, ∀ θ' ∈ strip conj δ, V θ = V θ' → W θ = W θ') := by
  obtain ⟨B, hB⟩ := hV.2
  have hmv : ∀ θ (c : Fin m → ℂ), V θ *ᵥ c = ∑ j, c j • (fun a => V θ a j) := by
    intro θ c; ext a
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  obtain ⟨δ, hδ, hδ₀', u, G⟩ := prop4_gramSchmidt hc m (fun k θ a => V θ a k) δ₀ M hδ₀
    (fun k => differentiableOn_pi.mpr fun a => hV.1 a k)
    ⟨max B 0, fun k θ hθ => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun a =>
      (hB θ hθ a k).trans (le_max_left _ _)⟩
    (fun k θ hθ a => hVr θ hθ a k)
    (fun θ hθ c => by rw [← hmv]; exact hVi θ hθ c)
  obtain ⟨Bu, hBu⟩ := G.bound
  refine ⟨δ, hδ, hδ₀', fun θ => Matrix.of fun a k => u k θ a, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a k => differentiableOn_pi.mp (G.holo k) a,
      Bu, fun θ hθ a k => (norm_le_pi_norm (u k θ) a).trans (hBu k θ hθ)⟩
  · exact fun θ hθ a k => G.real k θ hθ a
  · intro θ hθ
    ext j k
    have := G.orth θ hθ j k
    simp only [dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact this
  · intro θ hθ
    have h1 : ∀ k, ∃ c : Fin m → ℂ, ∑ j, c j • (fun a => V θ a j) = u k θ := fun k =>
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp (G.span_u θ hθ k)
    have h2 : ∀ k, ∃ c : Fin m → ℂ, ∑ j, c j • u j θ = fun a => V θ a k := fun k =>
      (Submodule.mem_span_range_iff_exists_fun ℂ).mp (G.span_v θ hθ k)
    choose cT hcT using h1
    choose cS hcS using h2
    set W : Matrix n (Fin m) ℂ := Matrix.of fun a k => u k θ a with hW
    set T : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j k => cT k j with hT
    set S : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j k => cS k j with hS
    have hWV : W = V θ * T := by
      ext a k
      have := congrFun (hcT k) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [hW, hT, Matrix.mul_apply, Matrix.of_apply, ← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hVW : V θ = W * S := by
      ext a k
      have := congrFun (hcS k) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [hW, hS, Matrix.mul_apply, Matrix.of_apply, ← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have horth : Wᵀ * W = 1 := by
      ext j k
      have := G.orth θ hθ j k
      simp only [dotProduct] at this
      simp only [hW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply]
      exact this
    have hST : S * T = 1 := by
      calc S * T = (Wᵀ * W) * S * T := by rw [horth, Matrix.one_mul]
        _ = Wᵀ * ((W * S) * T) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [← hVW, ← hWV, horth]
    exact ⟨T, S, hWV, hVW, mul_eq_one_comm.mp hST, hST⟩
  · intro θ hθ θ' hθ' hVV
    ext a k
    simp only [Matrix.of_apply]
    rw [G.pointwise θ hθ θ' hθ' (fun k => by simp only [hVV]) k]

variable {ω : E} {δ₀ : ℝ} {A : E → Matrix n n ℂ} {P : ι → E → Matrix n n ℂ}
  {V : ∀ i, E → Matrix n (Fin (d i)) ℂ}

/-- **Proposition 4.** -/
theorem proposition4 (H : Prop4Hyp conj ω δ₀ A P V) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ W : ∀ i, E → Matrix n (Fin (d i)) ℂ,
      Prop4Concl conj ω δ A P V W := by
  have hc := H.isConj
  -- the projections on the strip of width `δ₀`
  have hPP : ∀ θ ∈ strip conj δ₀, ∀ i k, P i θ * P k θ = if i = k then P i θ else 0 := by
    intro θ hθ i k
    refine Prop4Hol.eq_on_strip hc (M := fun θ => P i θ * P k θ)
      (N := fun θ => if i = k then P i θ else 0) ((H.P_hol i).mul (H.P_hol k)) ?_
      (fun θ hθ => H.P_mul θ hθ i k) hθ
    by_cases hik : i = k
    · simp only [hik, ite_true]; exact H.P_hol k
    · simp only [hik, ite_false]; exact Prop4Hol.const 0
  have hPsum : ∀ θ ∈ strip conj δ₀, ∑ i, P i θ = 1 := fun θ hθ =>
    Prop4Hol.eq_on_strip hc (M := fun θ => ∑ i, P i θ) (N := fun _ => 1)
      (Prop4Hol.sum _ fun i _ => H.P_hol i) (Prop4Hol.const 1) H.P_sum hθ
  have hPinv : ∀ θ ∈ strip conj δ₀, ∀ i, P i (θ + ω) * A θ = A θ * P i θ := fun θ hθ i =>
    Prop4Hol.eq_on_strip hc (M := fun θ => P i (θ + ω) * A θ) (N := fun θ => A θ * P i θ)
      (((H.P_hol i).shift hc H.omega).mul H.A_hol) (H.A_hol.mul (H.P_hol i))
      (fun θ hθ => H.P_inv θ hθ i) hθ
  have hPV : ∀ i, ∀ θ ∈ strip conj δ₀, P i θ * V i θ = V i θ := fun i θ hθ =>
    Prop4Hol.eq_on_strip hc (M := fun θ => P i θ * V i θ) (N := V i)
      ((H.P_hol i).mul (H.V_hol i)) (H.V_hol i) (H.PV i) hθ
  -- Gram–Schmidt for every frame, on a common strip
  have hfr : ∀ i, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ W : E → Matrix n (Fin (d i)) ℂ,
      Prop4Hol (strip conj δ) W ∧
      (∀ θ, conj θ = θ → ∀ a b, star (W θ a b) = W θ a b) ∧
      (∀ θ ∈ strip conj δ, (W θ)ᵀ * W θ = 1) ∧
      (∀ θ ∈ strip conj δ, ∃ T S : Matrix (Fin (d i)) (Fin (d i)) ℂ,
        W θ = V i θ * T ∧ V i θ = W θ * S ∧ T * S = 1 ∧ S * T = 1) ∧
      (∀ θ ∈ strip conj δ, ∀ θ' ∈ strip conj δ, V i θ = V i θ' → W θ = W θ') := by
    intro i
    obtain ⟨M, hM⟩ := H.V_indep i
    exact prop4_frame hc H.δ₀_pos (H.V_hol i) (H.V_real i) hM
  choose δf hδf0 hδf W hWhol hWreal hWorth hWspan hWpw using hfr
  obtain ⟨δ, hδ, hδδ₀, hδle⟩ := real_common_width (ι := ι) H.δ₀_pos
    (Q := fun i δ => δ ≤ δf i) (fun i => ⟨δf i, hδf0 i, hδf i, le_rfl⟩)
    (fun i δ δ' h _ h' => h'.trans h)
  have hsub : ∀ i, strip conj δ ⊆ strip conj (δf i) := fun i => real_strip_mono (hδle i)
  have hsub₀ : strip conj δ ⊆ strip conj δ₀ := real_strip_mono hδδ₀
  have hshift : ∀ θ ∈ strip conj δ, θ + ω ∈ strip conj δ := fun θ hθ =>
    hc.add_mem_strip hθ H.omega
  have hWh : ∀ i, Prop4Hol (strip conj δ) (W i) := fun i => (hWhol i).mono (hsub i)
  have hPh : ∀ i, Prop4Hol (strip conj δ) (P i) := fun i => (H.P_hol i).mono hsub₀
  have hAh : Prop4Hol (strip conj δ) A := H.A_hol.mono hsub₀
  have hUh : ∀ i, Prop4Hol (strip conj δ) (prop4U P W i) := fun i =>
    (hWh i).transpose.mul (hPh i)
  have horth : ∀ i, ∀ θ ∈ strip conj δ, (W i θ)ᵀ * W i θ = 1 := fun i θ hθ =>
    hWorth i θ (hsub i hθ)
  have hPW : ∀ i, ∀ θ ∈ strip conj δ, P i θ * W i θ = W i θ := by
    intro i θ hθ
    obtain ⟨T, S, hT, -, -, -⟩ := hWspan i θ (hsub i hθ)
    rw [hT, ← Matrix.mul_assoc, hPV i θ (hsub₀ hθ)]
  have hWWP : ∀ i, ∀ θ ∈ strip conj δ, W i θ * ((W i θ)ᵀ * P i θ) = P i θ := by
    intro i θ hθ
    refine Prop4Hol.eq_on_strip hc (M := fun θ => W i θ * ((W i θ)ᵀ * P i θ)) (N := P i)
      ((hWh i).mul ((hWh i).transpose.mul (hPh i))) (hPh i) ?_ hθ
    intro θ hθr
    have hθs : θ ∈ strip conj δ := IsConj.real_mem_strip hδ hθr
    obtain ⟨T, S, -, hS, -, -⟩ := hWspan i θ (hsub i hθs)
    obtain ⟨L, hL⟩ := H.V_range i θ hθr
    have hPWSL : P i θ = W i θ * (S * L) := by rw [hL, hS, Matrix.mul_assoc]
    calc W i θ * ((W i θ)ᵀ * P i θ)
        = W i θ * (((W i θ)ᵀ * W i θ) * (S * L)) := by
          rw [hPWSL]; simp only [Matrix.mul_assoc]
      _ = P i θ := by rw [horth i θ hθs, Matrix.one_mul, ← hPWSL]
  have hsumWU : ∀ θ ∈ strip conj δ, ∑ i, W i θ * prop4U P W i θ = 1 := by
    intro θ hθ
    rw [← hPsum θ (hsub₀ hθ)]
    exact Finset.sum_congr rfl fun i _ => hWWP i θ hθ
  have hblock : ∀ k, ∀ θ ∈ strip conj δ,
      A θ * W k θ = W k (θ + ω) * prop4Lam ω A P W k θ := by
    intro k θ hθ
    have h1 := hWWP k (θ + ω) (hshift θ hθ)
    calc A θ * W k θ = A θ * (P k θ * W k θ) := by rw [hPW k θ hθ]
      _ = (P k (θ + ω) * A θ) * W k θ := by
          rw [hPinv θ (hsub₀ hθ) k, Matrix.mul_assoc]
      _ = (W k (θ + ω) * ((W k (θ + ω))ᵀ * P k (θ + ω))) * A θ * W k θ := by rw [h1]
      _ = W k (θ + ω) * prop4Lam ω A P W k θ := by
          simp only [prop4Lam, prop4U, Matrix.mul_assoc]
  refine ⟨δ, hδ, hδδ₀, W, ?_⟩
  refine
  { W_hol := hWh
    U_hol := hUh
    Lam_hol := fun i => (((hUh i).shift hc H.omega).mul hAh).mul (hWh i)
    W_real := hWreal
    orth := horth
    span := fun i θ hθ => hWspan i θ (hsub i hθ)
    PW := hPW
    UW_self := fun i θ hθ => by
      rw [prop4U, Matrix.mul_assoc, hPW i θ hθ, horth i θ hθ]
    UW_ne := fun i k hik θ hθ => by
      rw [prop4U, ← hPW k θ hθ, Matrix.mul_assoc, ← Matrix.mul_assoc (P i θ),
        hPP θ (hsub₀ hθ) i k, if_neg hik, Matrix.zero_mul, Matrix.mul_zero]
    WU := hWWP
    sum_WU := hsumWU
    offdiag := fun i k hik θ hθ => by
      rw [prop4U, Matrix.mul_assoc ((W i (θ + ω))ᵀ), hPinv θ (hsub₀ hθ) i,
        ← hPW k θ hθ]
      have : A θ * P i θ * (P k θ * W k θ) = A θ * ((P i θ * P k θ) * W k θ) := by
        simp only [Matrix.mul_assoc]
      rw [Matrix.mul_assoc, this, hPP θ (hsub₀ hθ) i k, if_neg hik, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.mul_zero]
    block := hblock
    decomp := fun θ hθ => by
      calc A θ = A θ * ∑ k, W k θ * prop4U P W k θ := by rw [hsumWU θ hθ, Matrix.mul_one]
        _ = ∑ k, (A θ * W k θ) * prop4U P W k θ := by
            rw [Matrix.mul_sum]; simp only [Matrix.mul_assoc]
        _ = ∑ k, W k (θ + ω) * prop4Lam ω A P W k θ * prop4U P W k θ :=
            Finset.sum_congr rfl fun k _ => by rw [hblock k θ hθ]
    P_mul := fun θ hθ => hPP θ (hsub₀ hθ)
    P_sum := fun θ hθ => hPsum θ (hsub₀ hθ)
    P_inv := fun θ hθ => hPinv θ (hsub₀ hθ)
    W_pointwise := fun i θ hθ θ' hθ' h => hWpw i θ (hsub i hθ) θ' (hsub i hθ') h }

end

end QPFoliation
