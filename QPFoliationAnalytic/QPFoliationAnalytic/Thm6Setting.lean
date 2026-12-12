import Mathlib
import QPFoliation.SpectralQuotient
import QPFoliation.AdaptedNorms

/-!
# Theorem 7: setting and target statement (normalised coordinates)

This file fixes the setting in which Theorem 7 is assembled into a single Lean theorem
(`Thm6Main.lean`). As at the start of the paper's proof we work in **normalised coordinates**:

* the invariant torus is `x = 0`, i.e. `F(0,θ) = 0`;
* the linearisation is block diagonal, `D₁F(0,θ) = diag(Λ_i(θ))`, where the blocks `i : ι`
  are the spectral intervals (this is the output of Proposition 4; the state space is the product
  `∀ i, Xb i` with the supremum norm);
* the phase `θ` ranges over an open set `S` of a complex normed space that is invariant under the
  rotation `θ ↦ θ + ω` (in the paper: the strip `Γ_δ`);
* the exponential bounds (ED-straight-bound), (ED-inverse-bound) hold on `S` (in the paper: by
  Lemma C.1; proved separately in `StripDichotomyMain.lean` for a single dichotomy).

The leaf coordinates are `z ∈ ∀ i : I, Xb i` and `U¹` is the coordinate projection.
-/

namespace QPFoliation

open Set Metric Filter Topology

section Setting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]

/-- The leaf space `Z = ⊕_{i ∈ I} X_i`. -/
abbrev LeafSp (Xb : ι → Type*) (I : Finset ι) := ∀ i : I, Xb i

/-- `U¹`: the coordinate projection onto the blocks in `I`. -/
def leafProj (Xb : ι → Type*) [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
    (I : Finset ι) : (∀ i, Xb i) →L[ℂ] LeafSp Xb I :=
  ContinuousLinearMap.pi fun i : I => ContinuousLinearMap.proj (i : ι)

/-- `W^I`: the inclusion of the leaf space, a right inverse of `U¹`. -/
def leafIncl (Xb : ι → Type*) [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
    (I : Finset ι) : LeafSp Xb I →L[ℂ] (∀ i, Xb i) :=
  ContinuousLinearMap.pi fun i : ι =>
    if h : i ∈ I then ContinuousLinearMap.proj (R := ℂ) (φ := fun i : I => Xb i) ⟨i, h⟩ else 0

/-- The block diagonal map `diag(L_i)` on the state space. -/
def blockDiag (L : ∀ i, Xb i →L[ℂ] Xb i) : (∀ i, Xb i) →L[ℂ] (∀ i, Xb i) :=
  ContinuousLinearMap.pi fun i => (L i).comp (ContinuousLinearMap.proj i)

/-- The block diagonal map `R¹ = diag(L_i)_{i ∈ I}` on the leaf space. -/
def leafDiag (I : Finset ι) (L : ∀ i, Xb i →L[ℂ] Xb i) : LeafSp Xb I →L[ℂ] LeafSp Xb I :=
  ContinuousLinearMap.pi fun i : I => (L i).comp (ContinuousLinearMap.proj i)

/-- A polynomial map `z ↦ ∑_{1 ≤ j ≤ σ} c_j(θ) z^{⊗ j}` on the leaf space. -/
noncomputable def polyR {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (σ : ℕ)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => Z) Z) (z : Z) (θ : E) : Z :=
  ∑ j ∈ Finset.Icc 1 σ, c j θ fun _ => z

/-- **Part 2 of Theorem 7: the simplest form of `R`.** For `2 ≤ j ≤ σ`, the component
`(i₀; i₁,…,i_j)` (all indices in `I`) of the order-`j` coefficient `c j` of `R` vanishes whenever
this internal tuple satisfies the non-resonance condition (FOIL-non-resonance-1). So `R` contains
nonlinear terms only for the internal resonances. -/
def RSimplest (α β : ι → ℝ) (I : Finset ι) (σ : ℕ) (S : Set E)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)) :
    Prop :=
  ∀ j, 2 ≤ j → j ≤ σ → ∀ θ ∈ S, ∀ (i0 : I) (i : Fin j → I),
    NonResonant α β (i0 : ι) (fun s => (i s : ι)) →
    ∀ m : ∀ s, Xb (i s), c j θ (fun s => Pi.single (i s) (m s)) i0 = 0

/-- **Hypotheses of Theorem 7 in normalised coordinates.**
`α i`, `β i` are the end points of the `i`-th spectral interval, `amin = min_{i ∈ I} α_i`,
`bm = max_i β_i = β_m`. -/
structure Thm6Hyp (S : Set E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i))
    (Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i) (α β : ι → ℝ) (I : Finset ι) (amin bm r MF : ℝ) :
    Prop where
  /-- the complex neighbourhood of the torus -/
  isOpen : IsOpen S
  shift : ∀ θ, θ ∈ S ↔ θ + ω ∈ S
  r_pos : 0 < r
  /-- `F` is holomorphic and bounded near the torus -/
  F_holo : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => F p.1 p.2) (ball 0 r ×ˢ S)
  F_bound : ∀ θ ∈ S, ∀ x, ‖x‖ < r → ‖F x θ‖ ≤ MF
  /-- the torus is `x = 0` -/
  F_zero : ∀ θ ∈ S, F 0 θ = 0
  /-- the linearisation about the torus is block diagonal (Proposition 4, (H2)) -/
  F_deriv : ∀ θ ∈ S, HasFDerivAt (fun x => F x θ) (blockDiag fun i => Λ i θ) 0
  /-- spectral intervals `[α_i, β_i]`, `β_m < 1` -/
  α_nonneg : ∀ i, 0 ≤ α i
  α_le_β : ∀ i, α i ≤ β i
  β_le : ∀ i, β i ≤ bm
  bm_lt_one : bm < 1
  /-- the selected blocks are invertible -/
  amin_pos : 0 < amin
  amin_le : ∀ i ∈ I, amin ≤ α i
  amin_attained : ∃ i ∈ I, α i = amin
  /-- `I` is a proper subset -/
  I_proper : ∃ i, i ∉ I
  /-- (ED-straight-bound) on the complex neighbourhood -/
  straight : ∀ i, ∀ β', β i < β' → ∃ C, ∀ θ ∈ S, ∀ k,
    ‖propagator (fun θ => θ + ω) (Λ i) θ k‖ ≤ C * β' ^ k
  /-- blocks with `α_i > 0` are invertible -/
  Λinv_left : ∀ i, 0 < α i → ∀ θ ∈ S, (Λinv i θ).comp (Λ i θ) = ContinuousLinearMap.id ℂ _
  Λinv_right : ∀ i, 0 < α i → ∀ θ ∈ S, (Λ i θ).comp (Λinv i θ) = ContinuousLinearMap.id ℂ _
  Λinv_holo : ∀ i, 0 < α i → DifferentiableOn ℂ (Λinv i) S
  /-- (ED-inverse-bound) on the complex neighbourhood:
  `|Λ_i⁻¹(θ-kω) ⋯ Λ_i⁻¹(θ-ω)| ≤ C α'^{-k}` -/
  inverse : ∀ i, 0 < α i → ∀ α', 0 < α' → α' < α i → ∃ C, ∀ θ ∈ S, ∀ k,
    ‖propagator (fun θ => θ - ω) (fun θ => Λinv i (θ - ω)) θ k‖ ≤ C * (α' ^ k)⁻¹
  /-- the non-resonance conditions (FOIL-non-resonance-1) for `2 ≤ j ≤ ℶ_I` -/
  nonres : ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ beth amin bm → ∀ i0 ∈ I, ∀ i : Fin j → ι,
    (∃ s, i s ∉ I) → NonResonant α β i0 i

/-- A solution `(U, R)` of the invariance equation near the torus, as in parts 1 and 2 of
Theorem 7. `R = polyR σ c` is a polynomial of degree at most `σ` in `z`. -/
structure Thm6Sol (S : Set E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i))
    (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (I : Finset ι) (σ : ℕ) (ρ ρ' MU : ℝ)
    (U : (∀ i, Xb i) → E → LeafSp Xb I)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)) :
    Prop where
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ ρ'
  /-- `U` is holomorphic and bounded near the torus -/
  U_holo : DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => U p.1 p.2) (ball 0 ρ' ×ˢ S)
  U_bound : ∀ θ ∈ S, ∀ x, ‖x‖ < ρ' → ‖U x θ‖ ≤ MU
  /-- the coefficients of `R` are holomorphic and bounded -/
  c_holo : ∀ j, DifferentiableOn ℂ (c j) S
  c_bound : ∀ j, ∃ M, ∀ θ ∈ S, ‖c j θ‖ ≤ M
  /-- the linear part of `R` is `diag(Λ_i)_{i ∈ I}` -/
  c_one : ∀ θ ∈ S, ∀ z, c 1 θ (fun _ => z) = leafDiag I (fun i => Λ i θ) z
  /-- `U(K(θ),θ) = 0` -/
  U_zero : ∀ θ ∈ S, U 0 θ = 0
  /-- `D₁U(K(θ),θ) = U¹(θ)` -/
  U_deriv : ∀ θ ∈ S, HasFDerivAt (fun x => U x θ) (leafProj Xb I) 0
  /-- the invariance equation (FOIL-invariance) -/
  maps : ∀ θ ∈ S, ∀ x, ‖x‖ < ρ → ‖F x θ‖ < ρ'
  invariance : ∀ θ ∈ S, ∀ x, ‖x‖ < ρ → polyR σ c (U x θ) θ = U (F x θ) (θ + ω)

/-- Part 3 of Theorem 7, **pointwise form** (an intermediate step, see `Thm6Unique` for the
statement that is proved): for each phase `θ ∈ S` separately, every other solution `(U', R')`
whose linear part has the same kernel is `T_θ ∘ U` near `0` with `T_θ` analytic at `0`, and has
the same level sets on some neighbourhood of `0` (which may depend on `θ`). -/
def Thm6UniqueAt (S : Set E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i)) (I : Finset ι)
    (U : (∀ i, Xb i) → E → LeafSp Xb I) : Prop :=
  ∀ (U' : (∀ i, Xb i) → E → LeafSp Xb I) (R' : LeafSp Xb I → E → LeafSp Xb I)
    (M : E → LeafSp Xb I ≃L[ℂ] LeafSp Xb I) (r' B' : ℝ), 0 < r' →
    DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => U' p.1 p.2) (ball 0 r' ×ˢ S) →
    (∀ θ ∈ S, ∀ x, ‖x‖ < r' → ‖U' x θ‖ ≤ B') →
    DifferentiableOn ℂ (fun p : LeafSp Xb I × E => R' p.1 p.2) (ball 0 r' ×ˢ S) →
    (∀ θ ∈ S, ∀ z, ‖z‖ < r' → ‖R' z θ‖ ≤ B') →
    (∀ θ ∈ S, U' 0 θ = 0) →
    (∀ θ ∈ S, ∀ᶠ x in 𝓝 0, R' (U' x θ) θ = U' (F x θ) (θ + ω)) →
    -- `ker D₁U'(0,θ) = ker U¹`: `D₁U'(0,θ) = M(θ) U¹` with `M(θ)` invertible, uniformly
    (∀ θ ∈ S, HasFDerivAt (fun x => U' x θ)
      ((M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).comp (leafProj Xb I)) 0) →
    (∀ θ ∈ S, ‖((M θ).symm : LeafSp Xb I →L[ℂ] LeafSp Xb I)‖ ≤ B') →
    ∀ θ ∈ S, ∃ T : LeafSp Xb I → LeafSp Xb I, AnalyticAt ℂ T 0 ∧
      HasFDerivAt T (M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I) 0 ∧
      (∀ᶠ x in 𝓝 0, U' x θ = T (U x θ)) ∧
      ∃ V ∈ 𝓝 (0 : ∀ i, Xb i), ∀ x ∈ V, ∀ y ∈ V, (U' x θ = U' y θ ↔ U x θ = U y θ)

/-- **Part 3 of Theorem 7 (uniqueness of the foliation)** for a given solution `U`, uniformly in
the phase: every other solution `(U', R')` (holomorphic and bounded, with `R'` holomorphic and
bounded) whose linear part has the same kernel, `D₁U'(0,θ) = M(θ) U¹` with `‖M(θ)⁻¹‖ ≤ B'`, is
`U' = T ∘ U` for a single map `T(z,θ)` that is jointly holomorphic and bounded on
`{‖z‖ < ρT} × S`, with `T(0,θ) = 0`, `D₁T(0,θ) = M(θ)`, and that has a jointly holomorphic
inverse `Tinv` on `{‖w‖ < ρI} × S`. On the ball `{‖x‖ < ρU}` (radius independent of `θ`) we have
`U' = T(U,θ)`, `U = Tinv(U',θ)` and the two maps have the same level sets (leaves). -/
def Thm6Unique (S : Set E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i)) (I : Finset ι)
    (U : (∀ i, Xb i) → E → LeafSp Xb I) : Prop :=
  ∀ (U' : (∀ i, Xb i) → E → LeafSp Xb I) (R' : LeafSp Xb I → E → LeafSp Xb I)
    (M : E → LeafSp Xb I ≃L[ℂ] LeafSp Xb I) (r' B' : ℝ), 0 < r' →
    DifferentiableOn ℂ (fun p : (∀ i, Xb i) × E => U' p.1 p.2) (ball 0 r' ×ˢ S) →
    (∀ θ ∈ S, ∀ x, ‖x‖ < r' → ‖U' x θ‖ ≤ B') →
    DifferentiableOn ℂ (fun p : LeafSp Xb I × E => R' p.1 p.2) (ball 0 r' ×ˢ S) →
    (∀ θ ∈ S, ∀ z, ‖z‖ < r' → ‖R' z θ‖ ≤ B') →
    (∀ θ ∈ S, U' 0 θ = 0) →
    (∀ θ ∈ S, ∀ᶠ x in 𝓝 0, R' (U' x θ) θ = U' (F x θ) (θ + ω)) →
    -- `ker D₁U'(0,θ) = ker U¹`: `D₁U'(0,θ) = M(θ) U¹` with `M(θ)` invertible, uniformly
    (∀ θ ∈ S, HasFDerivAt (fun x => U' x θ)
      ((M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I).comp (leafProj Xb I)) 0) →
    (∀ θ ∈ S, ‖((M θ).symm : LeafSp Xb I →L[ℂ] LeafSp Xb I)‖ ≤ B') →
    ∃ (ρU ρT ρI : ℝ) (T Tinv : LeafSp Xb I → E → LeafSp Xb I), 0 < ρU ∧ 0 < ρT ∧ 0 < ρI ∧
      -- `T` is jointly holomorphic and bounded, `T(0,θ) = 0`, `D₁T(0,θ) = M(θ)`
      DifferentiableOn ℂ (fun p : LeafSp Xb I × E => T p.1 p.2) (ball 0 ρT ×ˢ S) ∧
      (∀ θ ∈ S, ∀ z, ‖z‖ < ρT → ‖T z θ‖ ≤ B') ∧
      (∀ θ ∈ S, T 0 θ = 0 ∧
        HasFDerivAt (fun z => T z θ) (M θ : LeafSp Xb I →L[ℂ] LeafSp Xb I) 0) ∧
      -- `T(·,θ)` is invertible on balls of uniform radii, with jointly holomorphic inverse
      DifferentiableOn ℂ (fun p : LeafSp Xb I × E => Tinv p.1 p.2) (ball 0 ρI ×ˢ S) ∧
      (∀ θ ∈ S, ∀ w, ‖w‖ < ρI → ‖Tinv w θ‖ < ρT ∧ T (Tinv w θ) θ = w) ∧
      (∀ θ ∈ S, ∀ z, ‖z‖ < ρT → Tinv (T z θ) θ = z) ∧
      -- `U' = T ∘ U` and `U = Tinv ∘ U'` on a ball of uniform radius
      (∀ θ ∈ S, ∀ x, ‖x‖ < ρU →
        ‖U x θ‖ < ρT ∧ U' x θ = T (U x θ) θ ∧ U x θ = Tinv (U' x θ) θ) ∧
      -- same leaves on that ball
      (∀ θ ∈ S, ∀ x y, ‖x‖ < ρU → ‖y‖ < ρU → (U' x θ = U' y θ ↔ U x θ = U y θ))

end Setting

end QPFoliation
