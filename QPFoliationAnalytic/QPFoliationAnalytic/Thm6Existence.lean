import QPFoliationAnalytic.Thm6Step3Main
import QPFoliationAnalytic.Thm6Step1Extra

/-!
# Theorem 7, parts 1 and 2 (existence), assembled from Step 1 (+ Step 2) and Step 3
-/

namespace QPFoliation

open Set Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
  [∀ i, CompleteSpace (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

/-- `ℶ_I ≥ 1`, hence `⌊ℶ_I⌋ ≥ 1`. -/
theorem Thm6Hyp.one_le_floor_beth (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) :
    1 ≤ ⌊beth amin bm⌋₊ := by
  obtain ⟨i, _, hi⟩ := H.amin_attained
  have hab : amin ≤ bm := hi ▸ (H.α_le_β i).trans (H.β_le i)
  exact Nat.le_floor (by simpa using one_le_beth H.amin_pos hab H.bm_lt_one)

/-- **Theorem 7, parts 1 and 2.** There are a holomorphic `U` and a polynomial `R` of degree at
most `⌊ℶ_I⌋` with holomorphic coefficients and linear part `diag(Λ_i)_{i∈I}` that satisfy the
invariance equation near the torus, with `U(0,θ) = 0`, `D₁U(0,θ) = U¹`; `R` is in the simplest
form (`RSimplest`), and `U`, `R` inherit every symmetry of the data (`Thm6Sym`). -/
theorem Thm6Hyp.existence (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) :
    ∃ (ρ ρ' MU : ℝ) (U : (∀ i, Xb i) → E → LeafSp Xb I)
      (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
      Thm6Sol S ω F Λ I ⌊beth amin bm⌋₊ ρ ρ' MU U c ∧ RSimplest α β I ⌊beth amin bm⌋₊ S c ∧
      ∀ (γ : E → E) (φ : ℂ →+* ℂ) (J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i), Thm6Sym S ω F Λ r γ φ J →
        Thm6SymConcl S I ρ' γ J U c := by
  obtain ⟨r₁, M₁, Uap, c, Ap, hR, hS1⟩ := H.step1_full
  obtain ⟨ρ, ρ', MU, U, hsol, -, hS3⟩ :=
    thm6_step3 H Ap H.one_le_floor_beth (by exact_mod_cast Nat.lt_floor_add_one (beth amin bm))
  exact ⟨ρ, ρ', MU, U, c, hsol, hR, fun γ φ J hs => hS3 γ φ J hs (hS1 γ φ J hs)⟩

end QPFoliation

#print axioms QPFoliation.Thm6Hyp.existence
