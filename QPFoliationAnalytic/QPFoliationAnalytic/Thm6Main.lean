import QPFoliationAnalytic.Thm6Existence
import QPFoliationAnalytic.Thm6Step4Main
import QPFoliationAnalytic.Thm6Consistent

/-!
# Theorem 7 as a single theorem (normalised coordinates)

`theorem6` assembles Step 1 and Step 2 (`Thm6Hyp.step1_full`), Step 3 (`thm6_step3`) and Step 4
(`Thm6Hyp.step4`). The hypotheses are the structure `Thm6Hyp` and the conclusion is
`Thm6Statement`, defined in `Thm6Setting.lean` and `Thm6Sym.lean`.
-/

namespace QPFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
  [∀ i, CompleteSpace (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

/-- The hypotheses restrict to a smaller open invariant set. -/
theorem Thm6Hyp.restrict (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) {S' : Set E}
    (hS' : S' ⊆ S) (ho : IsOpen S') (hsh : ∀ θ, θ ∈ S' ↔ θ + ω ∈ S') :
    Thm6Hyp S' ω F Λ Λinv α β I amin bm r MF :=
  { H with
    isOpen := ho
    shift := hsh
    F_holo := H.F_holo.mono (Set.prod_mono subset_rfl hS')
    F_bound := fun θ h => H.F_bound θ (hS' h)
    F_zero := fun θ h => H.F_zero θ (hS' h)
    F_deriv := fun θ h => H.F_deriv θ (hS' h)
    straight := fun i β' h => let ⟨C, hC⟩ := H.straight i β' h; ⟨C, fun θ hθ k => hC θ (hS' hθ) k⟩
    Λinv_left := fun i h θ hθ => H.Λinv_left i h θ (hS' hθ)
    Λinv_right := fun i h θ hθ => H.Λinv_right i h θ (hS' hθ)
    Λinv_holo := fun i h => (H.Λinv_holo i h).mono hS'
    inverse := fun i h α' h1 h2 => let ⟨C, hC⟩ := H.inverse i h α' h1 h2
      ⟨C, fun θ hθ k => hC θ (hS' hθ) k⟩ }

/-- A solution restricts to a smaller set. -/
theorem Thm6Sol.restrict {σ : ℕ} {ρ ρ' MU : ℝ} {U : (∀ i, Xb i) → E → LeafSp Xb I}
    {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (hsol : Thm6Sol S ω F Λ I σ ρ ρ' MU U c) {S' : Set E} (hS' : S' ⊆ S) :
    Thm6Sol S' ω F Λ I σ ρ ρ' MU U c :=
  { hsol with
    U_holo := hsol.U_holo.mono (Set.prod_mono subset_rfl hS')
    U_bound := fun θ h => hsol.U_bound θ (hS' h)
    c_holo := fun j => (hsol.c_holo j).mono hS'
    c_bound := fun j => let ⟨M, hM⟩ := hsol.c_bound j; ⟨M, fun θ h => hM θ (hS' h)⟩
    c_one := fun θ h => hsol.c_one θ (hS' h)
    U_zero := fun θ h => hsol.U_zero θ (hS' h)
    U_deriv := fun θ h => hsol.U_deriv θ (hS' h)
    maps := fun θ h => hsol.maps θ (hS' h)
    invariance := fun θ h => hsol.invariance θ (hS' h) }

/-- **Theorem 7** (existence and uniqueness of the invariant foliation), in normalised
coordinates. -/
theorem theorem6 (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) :
    Thm6Statement S ω F Λ α β I ⌊beth amin bm⌋₊ r := by
  obtain ⟨ρ, ρ', MU, U, c, hsol, hR, hsym⟩ := H.existence
  exact ⟨ρ, ρ', MU, U, c, hsol, hR, hsym, fun S' hS' ho hsh =>
    (H.restrict hS' ho hsh).step4 (hsol.restrict hS')⟩

end QPFoliation

#print axioms QPFoliation.theorem6

/-- Theorem 7 applied to the concrete nonlinear example of `Thm6Consistent.lean`
(`F(x,θ) = (x₀/2, x₁/5 + x₀²)`, foliation tangent to the fast block, `ℶ ≈ 2.32`). -/
theorem theorem6_example :
    QPFoliation.Thm6Statement (Xb := fun _ : Fin 2 => ℂ) (Set.univ : Set ℂ) (1 : ℂ)
      QPFoliation.Thm6Example.F QPFoliation.Thm6Example.Lam
      QPFoliation.Thm6Example.lam QPFoliation.Thm6Example.lam
      ({1} : Finset (Fin 2)) ⌊QPFoliation.beth (1 / 5) (1 / 2)⌋₊ 1 :=
  QPFoliation.theorem6 QPFoliation.thm6Hyp_consistent

#print axioms theorem6_example
