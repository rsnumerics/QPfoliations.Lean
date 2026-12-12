import QPFoliationAnalytic.Thm6Sym
import QPFoliationAnalytic.StripDichotomyStrip

/-!
# Theorem 7 in the original coordinates: setting and target statements

Two further layers on top of `Thm6Setting.lean`.

* `Thm6RealHyp`: normalised coordinates, but the exponential bounds, the invertibility of the
  blocks, `F(0,θ) = 0` and `D₁F(0,θ) = diag Λ_i(θ)` are only assumed at the **real** phases
  (`conj θ = θ`), with constants that are uniform over the real phases (in the paper: by
  compactness of the torus). Analyticity is assumed on a strip of width `δ₀`. The passage to a
  thinner strip is the content of Lemma C.1.
* `Thm6OrigHyp`: the original coordinates. `K` is the invariant torus, `W(θ)` the frame of
  hypothesis (H2) (its columns span the spectral bundles), and Proposition 4 is the relation
  `A(θ) W(θ) = W(θ+ω) diag Λ_i(θ)` with `A(θ) = D₁F(K(θ),θ)`.
-/

namespace QPFoliation

open Set Metric Filter Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Hypotheses of Theorem 7 in normalised coordinates with all dynamical information given at
the real phases only. -/
structure Thm6RealHyp (conj : E → E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i))
    (Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i) (α β : ι → ℝ) (I : Finset ι)
    (amin bm r MF δ₀ : ℝ) : Prop where
  isConj : IsConj conj
  omega : conj ω = ω
  δ₀_pos : 0 < δ₀
  r_pos : 0 < r
  /-- `F` is holomorphic and bounded on a complex neighbourhood of the torus -/
  F_holo : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => F p.1 p.2) (ball 0 r ×ˢ strip conj δ₀)
  F_bound : ∀ θ ∈ strip conj δ₀, ∀ x, ‖x‖ < r → ‖F x θ‖ ≤ MF
  /-- the blocks are holomorphic and bounded on the strip -/
  Λ_holo : ∀ i, DifferentiableOn ℂ (Λ i) (strip conj δ₀)
  Λ_bound : ∀ i, ∃ M, ∀ θ ∈ strip conj δ₀, ‖Λ i θ‖ ≤ M
  /-- the torus is `x = 0` (real phases) -/
  F_zero : ∀ θ, conj θ = θ → F 0 θ = 0
  /-- block diagonal linearisation (real phases) -/
  F_deriv : ∀ θ, conj θ = θ → HasFDerivAt (fun x => F x θ) (blockDiag fun i => Λ i θ) 0
  α_nonneg : ∀ i, 0 ≤ α i
  α_le_β : ∀ i, α i ≤ β i
  β_le : ∀ i, β i ≤ bm
  bm_lt_one : bm < 1
  amin_pos : 0 < amin
  amin_le : ∀ i ∈ I, amin ≤ α i
  amin_attained : ∃ i ∈ I, α i = amin
  I_proper : ∃ i, i ∉ I
  /-- (ED-straight-bound), uniformly over the real phases -/
  straight : ∀ i, ∀ β', β i < β' → ∃ C, ∀ θ, conj θ = θ → ∀ k,
    ‖propagator (fun θ => θ + ω) (Λ i) θ k‖ ≤ C * β' ^ k
  /-- blocks with `α_i > 0` are invertible at the real phases -/
  Λinv_left : ∀ i, 0 < α i → ∀ θ, conj θ = θ →
    (Λinv i θ).comp (Λ i θ) = ContinuousLinearMap.id ℂ _
  Λinv_right : ∀ i, 0 < α i → ∀ θ, conj θ = θ →
    (Λ i θ).comp (Λinv i θ) = ContinuousLinearMap.id ℂ _
  /-- (ED-inverse-bound), uniformly over the real phases -/
  inverse : ∀ i, 0 < α i → ∀ α', 0 < α' → α' < α i → ∃ C, ∀ θ, conj θ = θ → ∀ k,
    ‖propagator (fun θ => θ - ω) (fun θ => Λinv i (θ - ω)) θ k‖ ≤ C * (α' ^ k)⁻¹
  nonres : ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ beth amin bm → ∀ i0 ∈ I, ∀ i : Fin j → ι,
    (∃ s, i s ∉ I) → NonResonant α β i0 i

/-- The map `F` in the normalised coordinates `x = K(θ) + W(θ) y`:
`F̃(y,θ) = W(θ+ω)⁻¹ (F(K(θ) + W(θ) y, θ) - K(θ+ω))`. -/
def normF (ω : E) (F : X → E → X) (K : E → X) (W : E → (∀ i, Xb i) ≃L[ℂ] X)
    (y : ∀ i, Xb i) (θ : E) : ∀ i, Xb i :=
  (W (θ + ω)).symm (F (K θ + W θ y) θ - K (θ + ω))

/-- Hypotheses of Theorem 7 in the original coordinates. -/
structure Thm6OrigHyp (conj : E → E) (ω : E) (F : X → E → X) (K : E → X)
    (A : E → X →L[ℂ] X) (W : E → (∀ i, Xb i) ≃L[ℂ] X)
    (Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i) (α β : ι → ℝ) (I : Finset ι)
    (amin bm r MF MW δ₀ : ℝ) : Prop where
  isConj : IsConj conj
  omega : conj ω = ω
  δ₀_pos : 0 < δ₀
  r_pos : 0 < r
  /-- the torus `K` is holomorphic on the strip -/
  K_holo : DifferentiableOn ℂ K (strip conj δ₀)
  /-- `F` is holomorphic and bounded on a complex neighbourhood of the torus -/
  F_holo : ∀ θ ∈ strip conj δ₀, ∀ x, ‖x - K θ‖ < r →
    DifferentiableAt ℂ (fun p : X × E => F p.1 p.2) (x, θ)
  F_bound : ∀ θ ∈ strip conj δ₀, ∀ x, ‖x - K θ‖ < r → ‖F x θ‖ ≤ MF
  K_bound : ∀ θ ∈ strip conj δ₀, ‖K θ‖ ≤ MF
  /-- the torus is invariant (real phases), eq. (TOR-geometry) -/
  K_inv : ∀ θ, conj θ = θ → F (K θ) θ = K (θ + ω)
  /-- `A(θ) = D₁F(K(θ),θ)` (real phases), eq. (ED-linsys) -/
  F_deriv : ∀ θ, conj θ = θ → HasFDerivAt (fun x => F x θ) (A θ) (K θ)
  /-- (H2): holomorphic frames, bounded together with their inverses -/
  W_holo : DifferentiableOn ℂ (fun θ => (W θ : (∀ i, Xb i) →L[ℂ] X)) (strip conj δ₀)
  W_bound : ∀ θ ∈ strip conj δ₀, ‖(W θ : (∀ i, Xb i) →L[ℂ] X)‖ ≤ MW
  Wsymm_bound : ∀ θ ∈ strip conj δ₀, ‖((W θ).symm : X →L[ℂ] (∀ i, Xb i))‖ ≤ MW
  /-- Proposition 4: the frames block-diagonalise the linearisation (real phases) -/
  semiconj : ∀ θ, conj θ = θ →
    (A θ).comp (W θ : (∀ i, Xb i) →L[ℂ] X)
      = (W (θ + ω) : (∀ i, Xb i) →L[ℂ] X).comp (blockDiag fun i => Λ i θ)
  Λ_holo : ∀ i, DifferentiableOn ℂ (Λ i) (strip conj δ₀)
  Λ_bound : ∀ i, ∃ M, ∀ θ ∈ strip conj δ₀, ‖Λ i θ‖ ≤ M
  α_nonneg : ∀ i, 0 ≤ α i
  α_le_β : ∀ i, α i ≤ β i
  β_le : ∀ i, β i ≤ bm
  bm_lt_one : bm < 1
  amin_pos : 0 < amin
  amin_le : ∀ i ∈ I, amin ≤ α i
  amin_attained : ∃ i ∈ I, α i = amin
  I_proper : ∃ i, i ∉ I
  straight : ∀ i, ∀ β', β i < β' → ∃ C, ∀ θ, conj θ = θ → ∀ k,
    ‖propagator (fun θ => θ + ω) (Λ i) θ k‖ ≤ C * β' ^ k
  Λinv_left : ∀ i, 0 < α i → ∀ θ, conj θ = θ →
    (Λinv i θ).comp (Λ i θ) = ContinuousLinearMap.id ℂ _
  Λinv_right : ∀ i, 0 < α i → ∀ θ, conj θ = θ →
    (Λ i θ).comp (Λinv i θ) = ContinuousLinearMap.id ℂ _
  inverse : ∀ i, 0 < α i → ∀ α', 0 < α' → α' < α i → ∃ C, ∀ θ, conj θ = θ → ∀ k,
    ‖propagator (fun θ => θ - ω) (fun θ => Λinv i (θ - ω)) θ k‖ ≤ C * (α' ^ k)⁻¹
  nonres : ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ beth amin bm → ∀ i0 ∈ I, ∀ i : Fin j → ι,
    (∃ s, i s ∉ I) → NonResonant α β i0 i

/-- Parts 1 and 2 of Theorem 7 in the original coordinates, on the phase set `S`:
`U(K(θ),θ) = 0`, `D₁U(K(θ),θ) = U¹(θ) = π_I W(θ)⁻¹`, `R = polyR σ c` and the invariance
equation (FOIL-invariance) near the torus. -/
structure Thm6OrigSol (S : Set E) (ω : E) (F : X → E → X) (K : E → X)
    (W : E → (∀ i, Xb i) ≃L[ℂ] X) (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (I : Finset ι) (σ : ℕ)
    (ρ ρ' MU : ℝ) (U : X → E → LeafSp Xb I)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)) :
    Prop where
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ ρ'
  U_holo : ∀ θ ∈ S, ∀ x, ‖x - K θ‖ < ρ' →
    DifferentiableAt ℂ (fun p : X × E => U p.1 p.2) (x, θ)
  U_bound : ∀ θ ∈ S, ∀ x, ‖x - K θ‖ < ρ' → ‖U x θ‖ ≤ MU
  c_holo : ∀ j, DifferentiableOn ℂ (c j) S
  c_bound : ∀ j, ∃ M, ∀ θ ∈ S, ‖c j θ‖ ≤ M
  c_one : ∀ θ ∈ S, ∀ z, c 1 θ (fun _ => z) = leafDiag I (fun i => Λ i θ) z
  U_zero : ∀ θ ∈ S, U (K θ) θ = 0
  U_deriv : ∀ θ ∈ S, HasFDerivAt (fun x => U x θ)
    ((leafProj Xb I).comp ((W θ).symm : X →L[ℂ] (∀ i, Xb i))) (K θ)
  maps : ∀ θ ∈ S, ∀ x, ‖x - K θ‖ < ρ → ‖F x θ - K (θ + ω)‖ < ρ'
  invariance : ∀ θ ∈ S, ∀ x, ‖x - K θ‖ < ρ → polyR σ c (U x θ) θ = U (F x θ) (θ + ω)

/-- The conclusion of part 3 for one other solution `U'` with `D₁U'(K(θ),θ) = M(θ) π_I W(θ)⁻¹`:
`U' = T(U, θ)` and `U = T⁻¹(U', θ)` on a tube `‖x - K(θ)‖ < ρU` of radius independent of `θ`,
with `T`, `T⁻¹` jointly holomorphic, and `U`, `U'` have the same level sets there. -/
def Thm6OrigUniqueConcl (S : Set E) (K : E → X) (I : Finset ι) (U U' : X → E → LeafSp Xb I)
    (M : E → LeafSp Xb I ≃L[ℂ] LeafSp Xb I) (B' : ℝ) : Prop :=
  ∃ (ρU ρT ρI : ℝ) (T Tinv : LeafSp Xb I → E → LeafSp Xb I), 0 < ρU ∧ 0 < ρT ∧ 0 < ρI ∧
    DifferentiableOn ℂ (fun p : LeafSp Xb I × E => T p.1 p.2) (ball 0 ρT ×ˢ S) ∧
    (∀ θ ∈ S, ∀ z, ‖z‖ < ρT → ‖T z θ‖ ≤ B') ∧
    (∀ θ ∈ S, T 0 θ = 0 ∧
      HasFDerivAt (fun z => T z θ) (M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I) 0) ∧
    DifferentiableOn ℂ (fun p : LeafSp Xb I × E => Tinv p.1 p.2) (ball 0 ρI ×ˢ S) ∧
    (∀ θ ∈ S, ∀ w, ‖w‖ < ρI → ‖Tinv w θ‖ < ρT ∧ T (Tinv w θ) θ = w) ∧
    (∀ θ ∈ S, ∀ z, ‖z‖ < ρT → Tinv (T z θ) θ = z) ∧
    (∀ θ ∈ S, ∀ x, ‖x - K θ‖ < ρU →
      ‖U x θ‖ < ρT ∧ U' x θ = T (U x θ) θ ∧ U x θ = Tinv (U' x θ) θ) ∧
    (∀ θ ∈ S, ∀ x y, ‖x - K θ‖ < ρU → ‖y - K θ‖ < ρU →
      (U' x θ = U' y θ ↔ U x θ = U y θ))

/-- **Part 3 of Theorem 7 in the original coordinates**, uniform in the phase: as `Thm6Unique`,
with the ball `{‖x‖ < ρU}` replaced by the tube `{‖x - K(θ)‖ < ρU}` around the torus (`ρU`
independent of `θ`). -/
def Thm6OrigUnique (S : Set E) (ω : E) (F : X → E → X) (K : E → X)
    (W : E → (∀ i, Xb i) ≃L[ℂ] X) (I : Finset ι) (U : X → E → LeafSp Xb I) : Prop :=
  ∀ (U' : X → E → LeafSp Xb I) (R' : LeafSp Xb I → E → LeafSp Xb I)
    (M : E → LeafSp Xb I ≃L[ℂ] LeafSp Xb I) (r' B' : ℝ), 0 < r' →
    (∀ θ ∈ S, ∀ x, ‖x - K θ‖ < r' → DifferentiableAt ℂ (fun p : X × E => U' p.1 p.2) (x, θ)) →
    (∀ θ ∈ S, ∀ x, ‖x - K θ‖ < r' → ‖U' x θ‖ ≤ B') →
    DifferentiableOn ℂ (fun p : LeafSp Xb I × E => R' p.1 p.2) (ball 0 r' ×ˢ S) →
    (∀ θ ∈ S, ∀ z, ‖z‖ < r' → ‖R' z θ‖ ≤ B') →
    (∀ θ ∈ S, U' (K θ) θ = 0) →
    (∀ θ ∈ S, ∀ᶠ x in 𝓝 (K θ), R' (U' x θ) θ = U' (F x θ) (θ + ω)) →
    (∀ θ ∈ S, HasFDerivAt (fun x => U' x θ)
      ((M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).comp
        ((leafProj Xb I).comp ((W θ).symm : X →L[ℂ] (∀ i, Xb i)))) (K θ)) →
    (∀ θ ∈ S, ‖((M θ).symm : LeafSp Xb I →L[ℂ] LeafSp Xb I)‖ ≤ B') →
    Thm6OrigUniqueConcl S K I U U' M B'

/-- **A symmetry of the data in the original coordinates.** -/
structure Thm6OrigSym (conj : E → E) (ω : E) (δ₀ : ℝ) (F : X → E → X) (K : E → X)
    (W : E → (∀ i, Xb i) ≃L[ℂ] X) (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (rS : ℝ) (γ : E → E)
    (φ : ℂ →+* ℂ) (JX : X ≃ₗᵢ[ℝ] X) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i) : Prop where
  φ_invol : ∀ c, φ (φ c) = c
  J_smul : ∀ i (c : ℂ) (y : Xb i), J i (c • y) = φ c • J i y
  γ_strip : ∀ δ θ, θ ∈ strip conj δ → γ θ ∈ strip conj δ
  γ_add : ∀ θ, γ (θ + ω) = γ θ + ω
  /-- `F` is equivariant on the `rS`-neighbourhood of the torus -/
  F_sym : ∀ θ ∈ strip conj δ₀, ∀ x, ‖x - K θ‖ < rS → F (JX x) (γ θ) = JX (F x θ)
  K_sym : ∀ θ ∈ strip conj δ₀, K (γ θ) = JX (K θ)
  W_sym : ∀ θ ∈ strip conj δ₀, ∀ y, W (γ θ) (symJ J y) = JX (W θ y)
  Λ_sym : ∀ i, ∀ θ ∈ strip conj δ₀, ∀ y, Λ i (γ θ) (J i y) = J i (Λ i θ y)

/-- Equivariance of a solution in the original coordinates: `U(JX x, γ θ) = J (U(x,θ))` near the
torus and the coefficients of `R` are equivariant. -/
def Thm6OrigSymConcl (S : Set E) (K : E → X) (I : Finset ι) (ρ' : ℝ) (γ : E → E)
    (JX : X ≃ₗᵢ[ℝ] X) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i) (U : X → E → LeafSp Xb I)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)) :
    Prop :=
  (∀ θ ∈ S, ∀ x, ‖x - K θ‖ < ρ' → U (JX x) (γ θ) = symJI I J (U x θ)) ∧
  ∀ j, ∀ θ ∈ S, ∀ m : Fin j → LeafSp Xb I,
    c j (γ θ) (fun s => symJI I J (m s)) = symJI I J (c j θ m)

/-- **Theorem 7 in the original coordinates (target statement)**: on some strip of positive
width around the real phases. `RSimplest α β` is part 2: `R` has nonlinear terms only for the
internal resonances, with components taken in the frame `W`. The symmetries of the data are
needed only on the `r`-neighbourhood of the torus. -/
def Thm6OrigStatement (conj : E → E) (ω : E) (F : X → E → X) (K : E → X)
    (W : E → (∀ i, Xb i) ≃L[ℂ] X) (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (α β : ι → ℝ) (I : Finset ι)
    (σ : ℕ) (δ₀ r : ℝ) : Prop :=
  ∃ (δ ρ ρ' MU : ℝ) (U : X → E → LeafSp Xb I)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
    0 < δ ∧ δ ≤ δ₀ ∧
    Thm6OrigSol (strip conj δ) ω F K W Λ I σ ρ ρ' MU U c ∧ RSimplest α β I σ (strip conj δ) c ∧
    (∀ (γ : E → E) (φ : ℂ →+* ℂ) (JX : X ≃ₗᵢ[ℝ] X) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i),
      Thm6OrigSym conj ω δ₀ F K W Λ r γ φ JX J →
      Thm6OrigSymConcl (strip conj δ) K I ρ' γ JX J U c) ∧
    ∀ δ', 0 < δ' → δ' ≤ δ → Thm6OrigUnique (strip conj δ') ω F K W I U

end

end QPFoliation
