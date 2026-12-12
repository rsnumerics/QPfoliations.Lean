import Mathlib

/-!
# Fibres with an equivalent norm (for the adapted norms of Lemma C.2)

`Step3Hyp` works with fibres `E p` whose norm depends on the base point. Here a fibre is the
space `Z` with an equivalent norm `N.n` (`‖z‖ ≤ N.n z ≤ N.C ‖z‖`); `Fib N` is the corresponding
normed space and `Fib.toZ N : Fib N ≃L[ℝ] Z` the identity map.
-/

namespace QPFoliation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A norm on `Z` that is equivalent to the given one and dominates it. -/
structure EqNorm (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] where
  n : Z → ℝ
  C : ℝ
  le : ∀ z, ‖z‖ ≤ n z
  ge : ∀ z, n z ≤ C * ‖z‖
  add : ∀ x y, n (x + y) ≤ n x + n y
  smul : ∀ (c : ℝ) x, n (c • x) ≤ |c| * n x

namespace EqNorm

variable (N : EqNorm Z)

theorem nonneg (z : Z) : 0 ≤ N.n z := (norm_nonneg z).trans (N.le z)

theorem map_zero : N.n 0 = 0 :=
  le_antisymm (by simpa using N.ge 0) (N.nonneg 0)

theorem map_neg (z : Z) : N.n (-z) = N.n z := by
  have h : ∀ z, N.n (-z) ≤ N.n z := fun z => by
    have := N.smul (-1) z
    simpa using this
  exact le_antisymm (h z) (by simpa using h (-z))

/-- The group norm. -/
def toAddGroupNorm : AddGroupNorm Z where
  toFun := N.n
  map_zero' := N.map_zero
  add_le' := N.add
  neg' := N.map_neg
  eq_zero_of_map_eq_zero' := fun z hz => by
    have := N.le z
    rw [hz] at this
    exact norm_le_zero_iff.mp this

end EqNorm

/-- `Z` with the norm `N`. -/
def Fib (_N : EqNorm Z) : Type _ := Z

namespace Fib

variable (N : EqNorm Z)

noncomputable instance : NormedAddCommGroup (Fib N) :=
  @AddGroupNorm.toNormedAddCommGroup Z _ N.toAddGroupNorm

noncomputable instance : Module ℝ (Fib N) := inferInstanceAs (Module ℝ Z)

theorem norm_def (z : Fib N) : ‖z‖ = N.n z := rfl

noncomputable instance : NormedSpace ℝ (Fib N) :=
  { (inferInstance : Module ℝ (Fib N)) with norm_smul_le := fun c z => N.smul c z }

/-- The identity `Fib N → Z` as a linear equivalence. -/
noncomputable def toZₗ : Fib N ≃ₗ[ℝ] Z := LinearEquiv.refl ℝ Z

/-- The identity `Fib N → Z` as a continuous linear equivalence. -/
noncomputable def toZ : Fib N ≃L[ℝ] Z :=
  LinearEquiv.toContinuousLinearEquivOfBounds (toZₗ N) 1 (max N.C 0)
    (fun z => by rw [one_mul]; exact N.le z)
    (fun z => (N.ge z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

@[simp] theorem toZ_apply (z : Fib N) : toZ N z = (z : Z) := rfl

@[simp] theorem toZ_symm_apply (z : Z) : ((toZ N).symm z : Z) = z := rfl

theorem norm_toZ_le : ‖(toZ N : Fib N →L[ℝ] Z)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by rw [one_mul]; exact N.le z

theorem norm_toZ_symm_le : ‖((toZ N).symm : Z →L[ℝ] Fib N)‖ ≤ max N.C 0 :=
  ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun z =>
    (N.ge z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem norm_le (z : Fib N) : ‖toZ N z‖ ≤ ‖z‖ := N.le z

theorem norm_symm_le (z : Z) : ‖(toZ N).symm z‖ ≤ max N.C 0 * ‖z‖ :=
  (N.ge z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

instance [CompleteSpace Z] : CompleteSpace (Fib N) :=
  ((toZ N).isUniformEmbedding.isUniformInducing.completeSpace_congr (toZ N).surjective).mpr
    inferInstance

end Fib

end QPFoliation
