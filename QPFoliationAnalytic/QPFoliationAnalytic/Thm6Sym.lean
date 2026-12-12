import QPFoliationAnalytic.Thm6Setting

/-!
# Symmetries of the invariance equation (realness and periodicity)

A *symmetry* of the normalised problem of Theorem 7 consists of

* a map `γ` of the phases that preserves the phase set `S` and commutes with the rotation,
  `γ (θ + ω) = γ θ + ω`;
* a ring homomorphism `φ : ℂ → ℂ` with `φ ∘ φ = id` (in practice the identity or complex
  conjugation);
* real-linear isometries `J i` of the blocks that are `φ`-semilinear, `J (c • y) = φ c • J y`,

such that `F` and the blocks `Λ i` are equivariant: `F (J x) (γ θ) = J (F x θ)`,
`Λ i (γ θ) (J y) = J (Λ i θ y)`.

The two cases used in the paper are

* **realness**: `γ = conj`, `φ = conj` and `J` the complex conjugation of the blocks; the
  equivariance says that `F` and `Λ` are real for real arguments;
* **periodicity**: `γ θ = θ + p` for a real period `p`, `φ = id`, `J = id`.

`Thm6SymConcl` is the corresponding property of a solution `U`, `R = polyR σ c`. Theorem 7
shows it for every symmetry of the data (by uniqueness), so the foliation constructed is real
and periodic whenever the data are.
-/

namespace QPFoliation

open Set

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]

/-- `J` acting blockwise on the state space `∏ X_i`. -/
def symJ (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i) (x : ∀ i, Xb i) : ∀ i, Xb i := fun i => J i (x i)

/-- `J` acting blockwise on the leaf space `∏_{i ∈ I} X_i`. -/
def symJI (I : Finset ι) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i) (z : LeafSp Xb I) : LeafSp Xb I :=
  fun i => J i (z i)

/-- **A symmetry of the normalised problem** (see the module docstring). -/
structure Thm6Sym (S : Set E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i))
    (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (rS : ℝ) (γ : E → E) (φ : ℂ →+* ℂ)
    (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i) : Prop where
  φ_invol : ∀ c, φ (φ c) = c
  J_smul : ∀ i (c : ℂ) (y : Xb i), J i (c • y) = φ c • J i y
  γ_mem : ∀ θ ∈ S, γ θ ∈ S
  γ_add : ∀ θ, γ (θ + ω) = γ θ + ω
  /-- `F` is equivariant near the torus, on the ball of radius `rS` -/
  F_sym : ∀ θ ∈ S, ∀ x, ‖x‖ < rS → F (symJ J x) (γ θ) = symJ J (F x θ)
  Λ_sym : ∀ i, ∀ θ ∈ S, ∀ y, Λ i (γ θ) (J i y) = J i (Λ i θ y)

/-- **Equivariance of a solution** `U`, `R = polyR σ c` under the symmetry `(γ, J)`: `U` on the
ball of radius `ρ'` and all the coefficients of `R`. -/
def Thm6SymConcl (S : Set E) (I : Finset ι) (ρ' : ℝ) (γ : E → E) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i)
    (U : (∀ i, Xb i) → E → LeafSp Xb I)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)) :
    Prop :=
  (∀ θ ∈ S, ∀ x, ‖x‖ < ρ' → U (symJ J x) (γ θ) = symJI I J (U x θ)) ∧
  ∀ j, ∀ θ ∈ S, ∀ m : Fin j → LeafSp Xb I,
    c j (γ θ) (fun s => symJI I J (m s)) = symJI I J (c j θ m)

variable {J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i} {I : Finset ι}

@[simp] theorem symJ_apply (x : ∀ i, Xb i) (i : ι) : symJ J x i = J i (x i) := rfl

@[simp] theorem symJI_apply (z : LeafSp Xb I) (i : I) : symJI I J z i = J i (z i) := rfl

theorem symJ_add (x y : ∀ i, Xb i) : symJ J (x + y) = symJ J x + symJ J y := by
  funext i; simp

theorem symJ_sub (x y : ∀ i, Xb i) : symJ J (x - y) = symJ J x - symJ J y := by
  funext i; simp

theorem symJ_zero : symJ J (0 : ∀ i, Xb i) = 0 := by
  funext i; simp

theorem symJI_add (z w : LeafSp Xb I) : symJI I J (z + w) = symJI I J z + symJI I J w := by
  funext i; simp

theorem symJI_sub (z w : LeafSp Xb I) : symJI I J (z - w) = symJI I J z - symJI I J w := by
  funext i; simp

theorem symJI_zero : symJI I J (0 : LeafSp Xb I) = 0 := by
  funext i; simp

theorem symJI_sum {κ : Type*} (s : Finset κ) (f : κ → LeafSp Xb I) :
    symJI I J (∑ k ∈ s, f k) = ∑ k ∈ s, symJI I J (f k) := by
  funext i; simp [Finset.sum_apply, map_sum]

theorem norm_symJ (x : ∀ i, Xb i) : ‖symJ J x‖ = ‖x‖ := by
  simp only [Pi.norm_def, symJ_apply, LinearIsometryEquiv.nnnorm_map]

theorem norm_symJI (z : LeafSp Xb I) : ‖symJI I J z‖ = ‖z‖ := by
  simp only [Pi.norm_def, symJI_apply, LinearIsometryEquiv.nnnorm_map]

/-- The inverse symmetry. -/
theorem symJ_symm (x : ∀ i, Xb i) : symJ (fun i => (J i).symm) (symJ J x) = x := by
  funext i; simp

theorem symJ_symm' (x : ∀ i, Xb i) : symJ J (symJ (fun i => (J i).symm) x) = x := by
  funext i; simp

theorem symJI_symm (z : LeafSp Xb I) : symJI I (fun i => (J i).symm) (symJI I J z) = z := by
  funext i; simp

theorem symJI_symm' (z : LeafSp Xb I) : symJI I J (symJI I (fun i => (J i).symm) z) = z := by
  funext i; simp

theorem symJ_injective : Function.Injective (symJ J : (∀ i, Xb i) → ∀ i, Xb i) := fun x y h => by
  rw [← symJ_symm (J := J) x, h, symJ_symm]

theorem symJI_injective : Function.Injective (symJI I J) := fun z w h => by
  rw [← symJI_symm (J := J) z, h, symJI_symm]

theorem leafProj_symJ (x : ∀ i, Xb i) : leafProj Xb I (symJ J x) = symJI I J (leafProj Xb I x) := by
  funext i; rfl

theorem leafIncl_symJI (z : LeafSp Xb I) : leafIncl Xb I (symJI I J z) = symJ J (leafIncl Xb I z) := by
  funext k
  by_cases h : k ∈ I
  · simp [leafIncl, h]
  · simp [leafIncl, h]

theorem symJ_single (k : ι) (y : Xb k) : symJ J (Pi.single k y) = Pi.single k (J k y) := by
  funext i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem symJI_single (k : I) (y : Xb k) :
    symJI I J (Pi.single k y : LeafSp Xb I) = Pi.single k (J k y) := by
  funext i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ : ∀ i, E → Xb i →L[ℂ] Xb i} {γ : E → E} {φ : ℂ →+* ℂ} {rS : ℝ}

namespace Thm6Sym

/-- A symmetry on a ball is one on any smaller ball. -/
theorem mono {rS' : ℝ} (H : Thm6Sym S ω F Λ rS γ φ J) (h : rS' ≤ rS) :
    Thm6Sym S ω F Λ rS' γ φ J where
  φ_invol := H.φ_invol
  J_smul := H.J_smul
  γ_mem := H.γ_mem
  γ_add := H.γ_add
  F_sym θ hθ x hx := H.F_sym θ hθ x (lt_of_lt_of_le hx h)
  Λ_sym := H.Λ_sym

variable (H : Thm6Sym S ω F Λ rS γ φ J)
include H

theorem γ_sub (θ : E) : γ (θ - ω) = γ θ - ω := by
  have := H.γ_add (θ - ω)
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem symJ_smul (c : ℂ) (x : ∀ i, Xb i) : symJ J (c • x) = φ c • symJ J x := by
  funext i; simp [H.J_smul]

theorem symJI_smul (c : ℂ) (z : LeafSp Xb I) : symJI I J (c • z) = φ c • symJI I J z := by
  funext i; simp [H.J_smul]

theorem blockDiag_sym {θ : E} (hθ : θ ∈ S) (x : ∀ i, Xb i) :
    blockDiag (fun i => Λ i (γ θ)) (symJ J x) = symJ J (blockDiag (fun i => Λ i θ) x) := by
  funext i; simp [blockDiag, H.Λ_sym i θ hθ]

theorem leafDiag_sym {θ : E} (hθ : θ ∈ S) (z : LeafSp Xb I) :
    leafDiag I (fun i => Λ i (γ θ)) (symJI I J z) = symJI I J (leafDiag I (fun i => Λ i θ) z) := by
  funext i; simp [leafDiag, H.Λ_sym i θ hθ]

end Thm6Sym

/-- `R = polyR σ c` is equivariant if its coefficients are. -/
theorem polyR_sym {σ : ℕ}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    {θ : E}
    (hc : ∀ j, ∀ m : Fin j → LeafSp Xb I,
      c j (γ θ) (fun s => symJI I J (m s)) = symJI I J (c j θ m)) (z : LeafSp Xb I) :
    polyR σ c (symJI I J z) (γ θ) = symJI I J (polyR σ c z θ) := by
  unfold polyR
  rw [symJI_sum]
  exact Finset.sum_congr rfl fun j _ => hc j fun _ => z

/-- **Theorem 7 (target statement).** Parts 1 and 2 (`Thm6Sol`, with `R` in the simplest form),
the symmetries of `U` and `R` inherited from any symmetry of the data (`Thm6Sym`; realness and
periodicity are the instances `γ = conj` and `γ = (· + p)`), and part 3 (`Thm6Unique`, uniform
in the phase), on `S` and on every smaller open invariant set. The symmetry of `F` is needed
only on the ball of radius `r` around the torus. -/
def Thm6Statement (S : Set E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i))
    (Λ : ∀ i, E → Xb i →L[ℂ] Xb i) (α β : ι → ℝ) (I : Finset ι) (σ : ℕ) (r : ℝ) : Prop :=
  ∃ (ρ ρ' MU : ℝ) (U : (∀ i, Xb i) → E → LeafSp Xb I)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
    Thm6Sol S ω F Λ I σ ρ ρ' MU U c ∧ RSimplest α β I σ S c ∧
      (∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
        Thm6SymConcl S I ρ' γ J U c) ∧
      ∀ S' ⊆ S, IsOpen S' → (∀ θ, θ ∈ S' ↔ θ + ω ∈ S') → Thm6Unique S' ω F I U

/-- The statement for a radius gives it for any larger radius. -/
theorem Thm6Statement.mono {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
    {Λ : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {σ : ℕ} {r r' : ℝ}
    (h : Thm6Statement S ω F Λ α β I σ r) (hr : r ≤ r') : Thm6Statement S ω F Λ α β I σ r' := by
  obtain ⟨ρ, ρ', MU, U, c, h1, h2, h3, h4⟩ := h
  exact ⟨ρ, ρ', MU, U, c, h1, h2, fun γ φ J HS => h3 γ φ J (HS.mono hr), h4⟩

end

end QPFoliation
