import Mathlib

/-!
# Theorem 7, Step 4: the order-`j` identity (FOIL-unique-order-j) and its consequences

Purely (multi)linear algebra; the dynamical input (vanishing of the external components of `D^j`)
is `QPFoliation.external_component_zero` in `Homological.lean`.

Notation: `D = D^j(θ)`, `Dp = D^j(θ+ω)`, `Ej = E^j(θ)`, `T = T^j(θ)`, `Tp = T^j(θ+ω)`,
`U1 = U¹(θ)`, `U1p = U¹(θ+ω)`, `A = A(θ)`, `R1 = R¹(θ)`, `W = W^𝓘(θ)`.
-/

namespace QPFoliation

section OrderJ

variable {ι X Z : Type*} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [Fintype ι] in
/-- **Step 4, consequence of (FOIL-unique-order-j).** Assume the order-`j` identity
`D^j(θ+ω)(A x)^{⊗j} = R¹ D^j(θ) x^{⊗j} + E^j (U¹ x)^{⊗j}` for all `x`, that `D^j` is read through
`z = U¹ x` (`D = T ∘ (U¹)^{⊗j}` at `θ` and at `θ+ω`), the linear invariance
`U¹(θ+ω) A(θ) = R¹(θ) U¹(θ)` (FOIL-inv-linear) and that `U¹(θ)` is onto. Then
`E^j z^{⊗j} + R¹ T^j z^{⊗j} - T^j(θ+ω)(R¹ z)^{⊗j} = 0` for all `z`, the order-`j` part of
`R' ∘ T = T ∘ R`. -/
theorem order_j_conjugacy {D Dp : ContinuousMultilinearMap ℝ (fun _ : ι => X) Z}
    {Ej T Tp : ContinuousMultilinearMap ℝ (fun _ : ι => Z) Z}
    {A : X →L[ℝ] X} {R1 : Z →L[ℝ] Z} {U1 U1p : X →L[ℝ] Z}
    (horder : ∀ x : X, Dp (fun _ => A x) = R1 (D fun _ => x) + Ej (fun _ => U1 x))
    (hD : D = T.compContinuousLinearMap fun _ => U1)
    (hDp : Dp = Tp.compContinuousLinearMap fun _ => U1p)
    (hlin : U1p.comp A = R1.comp U1) (hsurj : Function.Surjective U1) (z : Z) :
    Ej (fun _ => z) + R1 (T fun _ => z) - Tp (fun _ => R1 z) = 0 := by
  obtain ⟨x, rfl⟩ := hsurj z
  have h := horder x
  have e : U1p (A x) = R1 (U1 x) := congrArg (fun f : X →L[ℝ] Z => f x) hlin
  rw [hD, hDp] at h
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, e] at h
  rw [h]
  abel

variable [DecidableEq ι]

/-- **Step 4, "`D^j` has only internal components".** If a continuous multilinear map `D`
vanishes as soon as one of its arguments lies in `ker U¹ = ⊕_{j∉𝓘} E_j` and `W` is a right
inverse of `U¹` (`U¹ W^𝓘 = I`), then `D` depends on its arguments only through `z = U¹ x`. -/
theorem eq_of_vanish_on_ker {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (D : ContinuousMultilinearMap ℝ (fun _ : ι => X) Z) (U1 : X →L[ℝ] Z') (W : Z' →L[ℝ] X)
    (hUW : ∀ z, U1 (W z) = z)
    (hD : ∀ (m : ι → X) (s : ι), U1 (m s) = 0 → D m = 0) (m : ι → X) :
    D (fun s => W (U1 (m s))) = D m := by
  have key : ∀ S : Finset ι, D (S.piecewise (fun s => W (U1 (m s))) m) = D m := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.piecewise_insert]
      set n := S.piecewise (fun s => W (U1 (m s))) m with hn
      have hna : n a = m a := by simp [hn, ha]
      have h1 : D (Function.update n a (W (U1 (m a)) - m a)) = 0 :=
        hD _ a (by simp [hUW])
      have h2 := D.map_update_sub n a (W (U1 (m a))) (m a)
      rw [h1] at h2
      have h3 : Function.update n a (m a) = n := by rw [← hna]; exact Function.update_eq_self a n
      rw [h3] at h2
      rw [← ih]
      exact (sub_eq_zero.mp h2.symm)
  have := key Finset.univ
  simpa using this

/-- **Step 4, definition of `T^j`.** Under the hypotheses of `eq_of_vanish_on_ker`,
`D = T ∘ (U¹)^{⊗j}` with `T := D ∘ (W^𝓘)^{⊗j}`. -/
theorem factor_through_U1 {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (D : ContinuousMultilinearMap ℝ (fun _ : ι => X) Z) (U1 : X →L[ℝ] Z') (W : Z' →L[ℝ] X)
    (hUW : ∀ z, U1 (W z) = z)
    (hD : ∀ (m : ι → X) (s : ι), U1 (m s) = 0 → D m = 0) :
    D = (D.compContinuousLinearMap fun _ => W).compContinuousLinearMap fun _ => U1 := by
  ext m
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact (eq_of_vanish_on_ker D U1 W hUW hD m).symm

end OrderJ

end QPFoliation
