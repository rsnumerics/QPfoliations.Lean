import Mathlib
import QPFoliation.Bundles

/-!
# Complements to Section 1.1 / Proposition 4 and the algebraic identities of Section 3

* Section 1.1: `rng P⋆ = (ker P)^⊥`; what the projection invariance equation (ED-invariance) does
  and does not say about the bundle invariance equation (ED-inv-bundle);
* Proposition 4: the block form `Ã = diag(Λ_i)` as an identity of block matrices, and the stacked
  `U` being the two-sided inverse of the concatenated `W`;
* Section 3 (numerics, `d = 1`): the discretised shift operator, the Fourier-coefficient form of
  (NUM-ev-left) and (NUM-ev-right) and the fact that the two truncated problems have the same
  eigenvalues, the scalar homological equation with solutions (FOIL-pow-nonres), (FOIL-pow-res),
  the linear solution `U¹`, `R¹` of Section 3.2 and the fixed-point form (FOIL-manif-iter).

Trigonometric polynomials are written `∑_{j ∈ s} e^{ijθ} c_j` for a finite set `s ⊂ ℤ` of
harmonics (`s = {-ℓ,…,ℓ}` in the paper).
-/

namespace QPFoliation

open Matrix

/-! ## Section 1.1 -/

section Adjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Section 1.1 (line ~313): `rng P⋆ = (ker P)^⊥`. This holds for every linear map on a
finite-dimensional inner product space; idempotency of `P` is not needed. -/
theorem range_adjoint_eq_ker_orthogonal (P : E →L[ℝ] E) :
    (ContinuousLinearMap.adjoint P).range = P.kerᗮ := by
  have h := ContinuousLinearMap.orthogonal_range (ContinuousLinearMap.adjoint P)
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  rw [← h, Submodule.orthogonal_orthogonal]

/-- The adjoint of a projection is a projection. -/
theorem adjoint_idempotent {P : E →L[ℝ] E} (hP : P.comp P = P) :
    (ContinuousLinearMap.adjoint P).comp (ContinuousLinearMap.adjoint P)
      = ContinuousLinearMap.adjoint P := by
  rw [← ContinuousLinearMap.adjoint_comp, hP]

/-- The adjoint form of (ED-invariance): `A⋆(θ) P⋆(θ+ω) = P⋆(θ) A⋆(θ)`, which gives the inclusion
`A⋆(θ) E⋆(θ+ω) ⊂ E⋆(θ)` behind (ED-inv-adj-bundle). -/
theorem adjoint_invariance {P Pp A : E →L[ℝ] E} (h : Pp.comp A = A.comp P) :
    (ContinuousLinearMap.adjoint A).comp (ContinuousLinearMap.adjoint Pp)
      = (ContinuousLinearMap.adjoint P).comp (ContinuousLinearMap.adjoint A) := by
  rw [← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp, h]

end Adjoint

section BundleInvariance

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- From the projection invariance (ED-invariance) `P(θ+ω) A(θ) = A(θ) P(θ)` one gets
`A(θ) rng P(θ) = P(θ+ω) rng A(θ)`. -/
theorem map_range_eq_of_invariance {P Pp A : M →ₗ[R] M} (h : Pp ∘ₗ A = A ∘ₗ P) :
    (LinearMap.range P).map A = (LinearMap.range A).map Pp := by
  rw [← LinearMap.range_comp, ← LinearMap.range_comp, h]

/-- (ED-invariance) implies the inclusion `A(θ) E(θ) ⊂ E(θ+ω)` of (ED-inv-bundle). -/
theorem map_range_le_of_invariance {P Pp A : M →ₗ[R] M} (h : Pp ∘ₗ A = A ∘ₗ P) :
    (LinearMap.range P).map A ≤ LinearMap.range Pp := by
  rw [map_range_eq_of_invariance h, ← LinearMap.range_comp]
  exact LinearMap.range_comp_le_range _ _

/-- (ED-invariance) implies the *equality* `E(θ+ω) = A(θ) E(θ)` of (ED-inv-bundle) when `A(θ)` is
onto (e.g. invertible). -/
theorem map_range_eq_of_invariance_of_surjective {P Pp A : M →ₗ[R] M} (h : Pp ∘ₗ A = A ∘ₗ P)
    (hA : Function.Surjective A) : (LinearMap.range P).map A = LinearMap.range Pp := by
  rw [map_range_eq_of_invariance h, LinearMap.range_eq_top.mpr hA, Submodule.map_top]

/-- **The equality in (ED-inv-bundle) does not follow from (ED-invariance) for non-invertible
`A`.** With `A = 0` and `P = P⁺ = I` on `ℝ` the projection invariance equation holds, but
`A E = {0} ≠ ℝ = E⁺`. This is exactly the situation `A(θ) P(θ) = 0` allowed by the Remark after
Definition 1; there (ED-inv-bundle) must be read as the inclusion `A(θ) E_j(θ) ⊂ E_j(θ+ω)`. -/
theorem bundle_invariance_equality_fails :
    ∃ P Pp A : ℝ →ₗ[ℝ] ℝ, P ∘ₗ P = P ∧ Pp ∘ₗ Pp = Pp ∧ Pp ∘ₗ A = A ∘ₗ P ∧
      (LinearMap.range P).map A ≠ LinearMap.range Pp := by
  refine ⟨LinearMap.id, LinearMap.id, 0, rfl, rfl, by simp, ?_⟩
  intro h
  have h1 : (1 : ℝ) ∈ LinearMap.range (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := ⟨1, rfl⟩
  rw [← h] at h1
  obtain ⟨y, -, hy⟩ := h1
  simp at hy

end BundleInvariance

/-! ## Proposition 4: block form -/

section BlockForm

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
variable {r : ι → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]

/-- The concatenated matrix `(W_1 ⋯ W_m)`. -/
def Wcat (W : ∀ i, Matrix n (r i) ℝ) : Matrix n (Σ i, r i) ℝ :=
  Matrix.of fun a p => W p.1 a p.2

/-- The stacked matrix of the `U_i`. -/
def Ustack (U : ∀ i, Matrix (r i) n ℝ) : Matrix (Σ i, r i) n ℝ :=
  Matrix.of fun p a => U p.1 p.2 a

omit [DecidableEq n] [DecidableEq ι] [∀ i, DecidableEq (r i)] [Fintype ι] [∀ i, Fintype (r i)] in
theorem Ustack_mul_Wcat_apply (U : ∀ i, Matrix (r i) n ℝ) (W : ∀ i, Matrix n (r i) ℝ)
    (i k : ι) (a : r i) (b : r k) : (Ustack U * Wcat W) ⟨i, a⟩ ⟨k, b⟩ = (U i * W k) a b := by
  simp only [Matrix.mul_apply, Ustack, Wcat, Matrix.of_apply]

omit [DecidableEq n] [DecidableEq ι] [∀ i, DecidableEq (r i)] [Fintype ι] [∀ i, Fintype (r i)] in
theorem Ustack_mul_mul_Wcat_apply (U : ∀ i, Matrix (r i) n ℝ) (W : ∀ i, Matrix n (r i) ℝ)
    (A : Matrix n n ℝ) (i k : ι) (a : r i) (b : r k) :
    (Ustack U * A * Wcat W) ⟨i, a⟩ ⟨k, b⟩ = (U i * A * W k) a b := by
  simp only [Matrix.mul_apply, Ustack, Wcat, Matrix.of_apply]

omit [DecidableEq n] [DecidableEq ι] [∀ i, DecidableEq (r i)] [Fintype n] in
theorem Wcat_mul_Ustack (U : ∀ i, Matrix (r i) n ℝ) (W : ∀ i, Matrix n (r i) ℝ) :
    Wcat W * Ustack U = ∑ i, W i * U i := by
  ext a c
  simp only [Matrix.mul_apply, Ustack, Wcat, Matrix.of_apply, Matrix.sum_apply]
  rw [Fintype.sum_sigma]

variable {P Pp : ι → Matrix n n ℝ} {W Wp : ∀ i, Matrix n (r i) ℝ}

/-- Proposition 4 (proof, line ~523): "the stacked matrix of the `U_i` is the inverse of
`(W_1 ⋯ W_m)`" — left inverse. -/
theorem Frame.Ustack_mul_Wcat (h : Frame P W) : Ustack h.U * Wcat W = 1 := by
  ext ⟨i, a⟩ ⟨k, b⟩
  rw [Ustack_mul_Wcat_apply]
  rcases eq_or_ne i k with rfl | hik
  · rw [h.U_mul_W_self]
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne]
      intro hcontra
      exact hab (eq_of_heq (Sigma.mk.inj hcontra).2)
  · rw [h.U_mul_W_ne hik, Matrix.one_apply_ne]
    · rfl
    · intro hcontra
      exact hik (Sigma.mk.inj hcontra).1

/-- Proposition 4: right inverse, `(W_1 ⋯ W_m) · stack(U_i) = ∑ W_i U_i = I`. -/
theorem Frame.Wcat_mul_Ustack (h : Frame P W) : Wcat W * Ustack h.U = 1 := by
  rw [QPFoliation.Wcat_mul_Ustack, h.sum_W_mul_U]

/-- **Proposition 4, the displayed block form** (line ~510):
`stack(U_i(θ+ω)) · A(θ) · (W_1(θ) ⋯ W_m(θ)) = diag(Λ_1(θ),…,Λ_m(θ))` with
`Λ_i = U_i(θ+ω) A(θ) W_i(θ)`. Hypotheses: `Frame` at `θ` and at `θ+ω`, and invariance of all
`P_i`. -/
theorem Frame.block_form (h : Frame P W) (hp : Frame Pp Wp) {A : Matrix n n ℝ}
    (hinv : ∀ i, Pp i * A = A * P i) :
    Ustack hp.U * A * Wcat W = Matrix.blockDiagonal' fun i => hp.U i * A * W i := by
  ext ⟨i, a⟩ ⟨k, b⟩
  rw [Ustack_mul_mul_Wcat_apply]
  rcases eq_or_ne i k with rfl | hik
  · simp [Matrix.blockDiagonal'_apply]
  · rw [h.offdiag hp hinv hik, Matrix.blockDiagonal'_apply]
    simp [hik]

/-- Proposition 4: consequently `A = (W_1⁺ ⋯ W_m⁺) · Ã · stack(U_i)`, i.e. in the coordinates
`y = stack(U_i) x` the system (ED-linsys) becomes (ED-Jordan). -/
theorem Frame.conj_block_form (h : Frame P W) (hp : Frame Pp Wp) {A : Matrix n n ℝ}
    (hinv : ∀ i, Pp i * A = A * P i) :
    Wcat Wp * (Matrix.blockDiagonal' fun i => hp.U i * A * W i) * Ustack h.U = A := by
  rw [← h.block_form hp hinv]
  calc Wcat Wp * (Ustack hp.U * A * Wcat W) * Ustack h.U
      = (Wcat Wp * Ustack hp.U) * A * (Wcat W * Ustack h.U) := by
        simp only [Matrix.mul_assoc]
    _ = A := by rw [hp.Wcat_mul_Ustack, h.Wcat_mul_Ustack, Matrix.one_mul, Matrix.mul_one]

end BlockForm

/-! ## Section 3: Fourier representation -/

section Fourier

open Complex

/-- The trigonometric polynomial `∑_{j ∈ s} e^{ijθ} c_j`. -/
noncomputable def trigPoly {M : Type*} [AddCommMonoid M] [Module ℂ M] (s : Finset ℤ) (c : ℤ → M)
    (θ : ℝ) : M :=
  ∑ j ∈ s, Complex.exp (j * θ * I) • c j

/-- **Section 3, discretised shift operator** (line ~1031–1039):
`(𝒮^ω x)(θ) = x(θ-ω)` multiplies the `j`-th Fourier coefficient by `e^{-ijω}`,
i.e. `𝕊^ω_{jk} = δ_{jk} e^{-ijω}`. -/
theorem trigPoly_shift {M : Type*} [AddCommMonoid M] [Module ℂ M] (s : Finset ℤ) (c : ℤ → M)
    (θ ω : ℝ) :
    trigPoly s c (θ - ω) = trigPoly s (fun j => Complex.exp (-(j * ω * I)) • c j) θ := by
  unfold trigPoly
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The forward shift used in the torus equation `K_k e^{ikω} = [F(K(·),·)]_k` (line ~1044):
`x(θ+ω)` has coefficients `e^{ijω} x_j`. -/
theorem trigPoly_shift_add {M : Type*} [AddCommMonoid M] [Module ℂ M] (s : Finset ℤ) (c : ℤ → M)
    (θ ω : ℝ) :
    trigPoly s c (θ + ω) = trigPoly s (fun j => Complex.exp (j * ω * I) • c j) θ := by
  unfold trigPoly
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Collecting a double sum of harmonics into a convolution. -/
theorem conv_sum {M : Type*} [AddCommMonoid M] [Module ℂ M] (s t K : Finset ℤ) (e : ℤ → ℂ)
    (he : ∀ j m, e (j + m) = e j * e m) (g : ℤ → ℤ → M) (hg : ∀ j m, m ∉ t → g j m = 0)
    (hK : ∀ j ∈ s, ∀ m ∈ t, j + m ∈ K) :
    ∑ j ∈ s, ∑ m ∈ t, (e j * e m) • g j m = ∑ k ∈ K, e k • ∑ j ∈ s, g j (k - j) := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := K)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : ∑ m ∈ t, (e j * e m) • g j m
      = ∑ k ∈ t.map (addLeftEmbedding j), e k • g j (k - j) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [addLeftEmbedding, he]
  rw [h1]
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hk
    exact hK j hj m hm
  · intro k _ hk
    have : k - j ∉ t := by
      intro hmem
      exact hk (Finset.mem_map.mpr ⟨k - j, hmem, by simp [addLeftEmbedding]⟩)
    rw [hg j _ this, smul_zero]

theorem exp_harm_add (θ : ℝ) (j m : ℤ) :
    Complex.exp (((j + m : ℤ) : ℂ) * θ * I) = Complex.exp (j * θ * I) * Complex.exp (m * θ * I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

variable {a b c : Type*} [Fintype b]

/-- Product of two matrix-valued trigonometric polynomials: the `k`-th coefficient is the
convolution `∑_j P_j Q_{k-j}`. `K` is any finite set of harmonics containing `s + t`. -/
theorem trigPoly_mul (s t K : Finset ℤ) (P : ℤ → Matrix a b ℂ) (Q : ℤ → Matrix b c ℂ)
    (hQ : ∀ m ∉ t, Q m = 0) (hK : ∀ j ∈ s, ∀ m ∈ t, j + m ∈ K) (θ : ℝ) :
    trigPoly s P θ * trigPoly t Q θ = trigPoly K (fun k => ∑ j ∈ s, P j * Q (k - j)) θ := by
  unfold trigPoly
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  have := conv_sum s t K (fun k => Complex.exp (k * θ * I)) (exp_harm_add θ)
    (fun j m => P j * Q m) (fun j m hm => by rw [hQ m hm, Matrix.mul_zero]) hK
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The same with the factor supported on `t` on the left: coefficient `∑_j Q_{k-j} P_j`. -/
theorem trigPoly_mul' (s t K : Finset ℤ) (P : ℤ → Matrix b c ℂ) (Q : ℤ → Matrix a b ℂ)
    (hQ : ∀ m ∉ t, Q m = 0) (hK : ∀ j ∈ s, ∀ m ∈ t, j + m ∈ K) (θ : ℝ) :
    trigPoly t Q θ * trigPoly s P θ = trigPoly K (fun k => ∑ j ∈ s, Q (k - j) * P j) θ := by
  unfold trigPoly
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  rw [Finset.sum_comm]
  have := conv_sum s t K (fun k => Complex.exp (k * θ * I)) (exp_harm_add θ)
    (fun j m => Q m * P j) (fun j m hm => by rw [hQ m hm, Matrix.zero_mul]) hK
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem trigPoly_subset {M : Type*} [AddCommMonoid M] [Module ℂ M] {s K : Finset ℤ}
    (hsK : s ⊆ K) {c : ℤ → M} (hc : ∀ k ∉ s, c k = 0) (θ : ℝ) :
    trigPoly K c θ = trigPoly s c θ := by
  unfold trigPoly
  exact (Finset.sum_subset hsK fun k _ hk => by rw [hc k hk, smul_zero]).symm

variable {r : Type*} [Fintype r]

/-- **Equation (NUM-ev-left) is the Fourier-coefficient form of (ED-left-invariance).**
Let `U(θ) = ∑_{j∈s} U_j e^{ijθ}` (`r × n`), `A(θ) = ∑_{m∈t} A_m e^{imθ}` (coefficients vanishing
outside `s`, `t`). If for **every** harmonic `k ∈ ℤ`
`∑_j U_j A_{k-j} e^{ijω} = Λ U_k`
then `U(θ+ω) A(θ) = Λ U(θ)` for all `θ`. (The paper's truncated problem imposes the relation
only for `|k| ≤ ℓ`; then the functional equation holds only up to the discarded harmonics.) -/
theorem ev_left_of_coeff [Fintype a] (s t : Finset ℤ) (U : ℤ → Matrix r a ℂ)
    (A : ℤ → Matrix a a ℂ) (Lam : Matrix r r ℂ) (ω : ℝ)
    (hU : ∀ k ∉ s, U k = 0) (hA : ∀ m ∉ t, A m = 0)
    (h : ∀ k : ℤ, ∑ j ∈ s, (Complex.exp (j * ω * I) • U j) * A (k - j) = Lam * U k) (θ : ℝ) :
    trigPoly s U (θ + ω) * trigPoly t A θ = Lam * trigPoly s U θ := by
  classical
  set K : Finset ℤ := s ∪ (s ×ˢ t).image (fun p => p.1 + p.2) with hKdef
  have hK : ∀ j ∈ s, ∀ m ∈ t, j + m ∈ K := fun j hj m hm =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, m), Finset.mem_product.mpr ⟨hj, hm⟩, rfl⟩)
  rw [trigPoly_shift_add, trigPoly_mul s t K _ A hA hK]
  simp only [h]
  rw [← trigPoly_subset (K := K) Finset.subset_union_left hU θ]
  unfold trigPoly
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (Matrix.mul_smul _ _ _).symm

/-- **Equation (NUM-ev-right) is the Fourier-coefficient form of (ED-right-invariance).**
Let `W(θ) = ∑_{j∈s} W_j e^{ijθ}` (`n × r`). If for every harmonic `k ∈ ℤ`
`W_k Λ = e^{-ikω} ∑_j A_{k-j} W_j`
(the paper writes `λ w_k = e^{-ikω} A_{k-j} w_j`, the sum over `j` being understood), then
`W(θ+ω) Λ = A(θ) W(θ)`. -/
theorem ev_right_of_coeff [Fintype a] (s t : Finset ℤ) (W : ℤ → Matrix a r ℂ)
    (A : ℤ → Matrix a a ℂ) (Lam : Matrix r r ℂ) (ω : ℝ)
    (hW : ∀ k ∉ s, W k = 0) (hA : ∀ m ∉ t, A m = 0)
    (h : ∀ k : ℤ, W k * Lam = Complex.exp (-(k * ω * I)) • ∑ j ∈ s, A (k - j) * W j) (θ : ℝ) :
    trigPoly s W (θ + ω) * Lam = trigPoly t A θ * trigPoly s W θ := by
  classical
  set K : Finset ℤ := s ∪ (s ×ˢ t).image (fun p => p.1 + p.2) with hKdef
  have hK : ∀ j ∈ s, ∀ m ∈ t, j + m ∈ K := fun j hj m hm =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, m), Finset.mem_product.mpr ⟨hj, hm⟩, rfl⟩)
  rw [trigPoly_mul' s t K W A hA hK]
  have h' : ∀ k : ℤ, ∑ j ∈ s, A (k - j) * W j = Complex.exp (k * ω * I) • (W k * Lam) := by
    intro k
    rw [h k, smul_smul, ← Complex.exp_add]
    simp
  simp only [h']
  rw [trigPoly_shift_add,
    ← trigPoly_subset (K := K) Finset.subset_union_left
      (c := fun j => Complex.exp (j * ω * I) • W j) (fun k hk => by rw [hW k hk, smul_zero]) θ]
  unfold trigPoly
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul]

/-- **"(NUM-ev-right) has the same eigenvalues as (NUM-ev-left)"** (line ~1075), for the
*truncated* problems on a symmetric set of harmonics `s = -s` (e.g. `{-ℓ,…,ℓ}`).
The matrix of (NUM-ev-left) is `L_{jk} = e^{ijω} A_{k-j}` (acting on row vectors from the right),
that of (NUM-ev-right) is `M_{kj} = e^{-ikω} A_{k-j}`; they are conjugate by the flip `j ↦ -j`.
Concretely: if `w` is an eigenvector of (NUM-ev-right) with eigenvalue `λ`, then `v_j = w_{-j}` is
a *right* eigenvector of `L` with the same eigenvalue. (Left and right eigenvalues of a square
matrix coincide; that standard fact is not re-proved here.) -/
theorem ev_right_flip [Fintype a] (s : Finset ℤ) (hs : ∀ j ∈ s, -j ∈ s)
    (A : ℤ → Matrix a a ℂ) (w : ℤ → a → ℂ) (lam : ℂ) (ω : ℝ)
    (h : ∀ k ∈ s, lam • w k = Complex.exp (-(k * ω * I)) • ∑ j ∈ s, (A (k - j)).mulVec (w j)) :
    ∀ j ∈ s, ∑ k ∈ s, (Complex.exp (j * ω * I) • A (k - j)).mulVec (w (-k)) = lam • w (-j) := by
  intro j hj
  rw [h (-j) (hs j hj)]
  have e1 : Complex.exp (-(((-j : ℤ) : ℂ) * ω * I)) = Complex.exp (j * ω * I) := by
    congr 1; push_cast; ring
  rw [e1, Finset.smul_sum]
  refine Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun k hk => hs k hk)
    (fun k hk => hs k hk) (fun k _ => neg_neg k) (fun k _ => neg_neg k) fun k _ => ?_
  rw [Matrix.smul_mulVec]
  congr 3
  ring

end Fourier

/-! ## Section 3.2: the scalar homological equation -/

section PowerSeries

/-- Section 3.2: inserting the single harmonic `U^j(θ) = U e^{iqθ}`, `R^j(θ) = R e^{iqθ}` into
the order-`j` equation (FOIL-power-homological) with diagonal `Λ` gives the scalar equation
`λ_{i₀} U + R - λ_{i₁}⋯λ_{i_j} e^{iqω} U = Γ` times `e^{iqθ}` (`p = λ_{i₁}⋯λ_{i_j}`). -/
theorem pow_mode (l0 p U R : ℂ) (q : ℤ) (θ ω : ℝ) :
    l0 * (U * Complex.exp (q * θ * Complex.I)) + R * Complex.exp (q * θ * Complex.I)
        - (U * Complex.exp (q * (θ + ω) * Complex.I)) * p
      = (l0 * U + R - p * Complex.exp (q * ω * Complex.I) * U)
          * Complex.exp (q * θ * Complex.I) := by
  have : Complex.exp (q * (θ + ω) * Complex.I)
      = Complex.exp (q * θ * Complex.I) * Complex.exp (q * ω * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [this]; ring

/-- **(FOIL-pow-nonres).** If the divisor `λ_{i₀} - λ_{i₁}⋯λ_{i_j} e^{iqω}` is non-zero then
`U = Γ / (λ_{i₀} - λ_{i₁}⋯λ_{i_j} e^{iqω})`, `R = 0` solves
`λ_{i₀} U + R - λ_{i₁}⋯λ_{i_j} e^{iqω} U = Γ` (`e` stands for `e^{iqω}`). -/
theorem pow_nonres {l0 p e Γ : ℂ} (h : l0 - p * e ≠ 0) :
    l0 * (Γ / (l0 - p * e)) + 0 - p * e * (Γ / (l0 - p * e)) = Γ := by
  field_simp
  ring

/-- **(FOIL-pow-res).** `U = 0`, `R = Γ` always solves the equation. -/
theorem pow_res (l0 p e Γ : ℂ) : l0 * 0 + Γ - p * e * 0 = Γ := by ring

/-- When `R` "does not exist" (some index outside `𝓘`), (FOIL-pow-nonres) is the only solution. -/
theorem pow_nonres_unique {l0 p e Γ U : ℂ} (h : l0 - p * e ≠ 0) :
    l0 * U + 0 - p * e * U = Γ ↔ U = Γ / (l0 - p * e) := by
  rw [eq_div_iff h]
  constructor <;> intro h' <;> linear_combination h'

/-- Necessity of (FOIL-pow-rescon): if the divisor vanishes and `Γ ≠ 0`, there is no solution with
`R = 0`. -/
theorem pow_rescon_necessary {l0 p e Γ : ℂ} (h : l0 - p * e = 0) (hΓ : Γ ≠ 0) (U : ℂ) :
    l0 * U + 0 - p * e * U ≠ Γ := by
  intro h'
  apply hΓ
  linear_combination -h' + U * h

variable {n ν : Type*} [Fintype n] [DecidableEq n] [DecidableEq ν]

/-- Section 3.2, the linear solution (line ~1192): with `Λ = diag(d)` and the selection matrix
`U¹ = (e_{f 1} ⋯ e_{f ν})ᵀ`, the matrix `R¹ = U¹ Λ U¹ᵀ` is `diag(d ∘ f)`. -/
theorem linear_R1 (f : ν → n) (hf : Function.Injective f) (d : n → ℂ) :
    (1 : Matrix n n ℂ).submatrix f id * Matrix.diagonal d * ((1 : Matrix n n ℂ).submatrix f id)ᵀ
      = Matrix.diagonal (d ∘ f) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik; simp
  · have : f i ≠ f k := fun h => hik (hf h)
    simp [hik, this]

/-- Section 3.2: `U¹`, `R¹` satisfy the linear invariance equation `R¹ U¹ = U¹ Λ`
(FOIL-inv-linear with `A = Λ` constant diagonal). -/
theorem linear_invariance [Fintype ν] (f : ν → n) (d : n → ℂ) :
    Matrix.diagonal (d ∘ f) * (1 : Matrix n n ℂ).submatrix f id
      = (1 : Matrix n n ℂ).submatrix f id * Matrix.diagonal d := by
  ext i k
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply, id,
    Matrix.one_apply, Function.comp]
  by_cases h : f i = k
  · subst h; simp
  · simp [h]

end PowerSeries

/-! ## Section 3.3: the fixed-point form (FOIL-manif-iter) -/

section ManifoldIteration

variable {X Z Y : Type*} [AddGroup Z] [AddGroup Y]

/-- Section 3.3: with `U = U¹ + U^{nl}`, `V = V¹ + V^{nl}` and the linear parts combined into an
invertible map `L x = (U¹ x, V¹ x)`, the point `w` is a fixed point of (FOIL-manif-iter),
`w = L⁻¹ (z - U^{nl}(w), -V^{nl}(w))`, iff it solves (FOIL-manifold): `U(w) = z`, `V(w) = 0`. -/
theorem manif_iter_iff (L : X ≃ Z × Y) (Unl : X → Z) (Vnl : X → Y) (z : Z) (w : X) :
    w = L.symm (z - Unl w, -Vnl w) ↔ (L w).1 + Unl w = z ∧ (L w).2 + Vnl w = 0 := by
  rw [Equiv.eq_symm_apply, Prod.ext_iff]
  simp only
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]

end ManifoldIteration

end QPFoliation
