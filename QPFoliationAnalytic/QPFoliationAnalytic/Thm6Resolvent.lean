import QPFoliation.DichotomyUnique

/-!
# The dichotomy hypothesis of Theorem 7 from the paper's Definition 1

The paper defines the resolvent set as the set of rates `α > 0` at which the linearised system
has an exponential dichotomy (Definition 1: some projection `P`, constant `C` and rates
`α₋ < α < α₊`), and assumes that the dichotomy spectrum is the union of the intervals
`[α_i, β_i]`. The formal hypothesis `dich` of `Thm6SpecHyp` instead asks for one projection
`Q g` (and one inverse `Nd g`) valid for all rates of the gap `g`.

`dich_of_resolvent` derives the latter from the former: if every rate of every gap admits a
dichotomy in the sense of Definition 1 (`DichAt`), and `Q g`, `Nd g` are the projection and
inverse of a dichotomy at one rate of the gap, then `Q g`, `Nd g` work for every pair of rates of
the gap. This uses uniqueness of the dichotomy projection (`IsDichotomyGen.unique`) and
connectedness of the gaps (`exists_dich_of_resolvent`, in `QPFoliation/DichotomyUnique.lean`).
-/

namespace QPFoliation

open Set

variable {Θ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A dichotomy valid for all pairs of rates of the gap `g` is a dichotomy in the sense of
Definition 1 at every rate of the gap. -/
theorem dichAt_of_rates {m : ℕ} {τ : Θ ≃ Θ} {A : Θ → X →L[ℝ] X} {α β : Fin m → ℝ}
    (hβ0 : ∀ i, 0 ≤ β i) {g : Fin (m + 1)} {P N : Θ → X →L[ℝ] X}
    (hd : ∀ a b : ℝ, 0 < a → 0 < b → (∀ i : Fin m, g = i.succ → β i < a) →
      (∀ i : Fin m, g = i.castSucc → 1 < b * α i) → ∃ C, IsDichotomyGen τ A P N C a b) :
    ∀ r ∈ gapSet α β g, DichAt τ A r P N := by
  rintro r ⟨hr0, hlo, hhi⟩
  obtain ⟨am, ham0, hamr, hamlo⟩ : ∃ am, 0 < am ∧ am < r ∧ ∀ i : Fin m, g = i.succ → β i < am := by
    by_cases h : ∃ i : Fin m, g = i.succ
    · obtain ⟨i, rfl⟩ := h
      refine ⟨(β i + r) / 2, by linarith [hβ0 i], by linarith [hlo i rfl], fun j hj => ?_⟩
      obtain rfl := Fin.succ_injective _ hj
      linarith [hlo i rfl]
    · exact ⟨r / 2, by linarith, by linarith, fun i hi => absurd ⟨i, hi⟩ h⟩
  obtain ⟨ap, hrap, hapup⟩ : ∃ ap, r < ap ∧ ∀ i : Fin m, g = i.castSucc → ap < α i := by
    by_cases h : ∃ i : Fin m, g = i.castSucc
    · obtain ⟨i, rfl⟩ := h
      refine ⟨(r + α i) / 2, by linarith [hhi i rfl], fun j hj => ?_⟩
      obtain rfl := Fin.castSucc_injective _ hj
      linarith [hhi i rfl]
    · exact ⟨r + 1, by linarith, fun i hi => absurd ⟨i, hi⟩ h⟩
  have hap : 0 < ap := hr0.trans hrap
  obtain ⟨C, hC⟩ := hd am ap⁻¹ ham0 (inv_pos.mpr hap) hamlo fun i hi => by
    rw [inv_mul_eq_div, one_lt_div hap]; exact hapup i hi
  exact ⟨C, am, ap, ham0.le, hamr, hrap, hC⟩

/-- A gap that is present (`α_i > 0` for its upper end) contains a rate. -/
theorem gapSet_nonempty {m : ℕ} {α β : Fin m → ℝ} (hβ0 : ∀ i, 0 ≤ β i)
    (hgap : ∀ i j : Fin m, i.succ = j.castSucc → β i < α j) {g : Fin (m + 1)}
    (hg : ∀ i : Fin m, g = i.castSucc → 0 < α i) : (gapSet α β g).Nonempty := by
  by_cases hl : ∃ i : Fin m, g = i.succ
  · obtain ⟨i, rfl⟩ := hl
    by_cases hu : ∃ j : Fin m, i.succ = j.castSucc
    · obtain ⟨j, hj⟩ := hu
      have h := hgap i j hj
      refine ⟨(β i + α j) / 2, by linarith [hβ0 i], fun k hk => ?_, fun k hk => ?_⟩
      · obtain rfl := Fin.succ_injective _ hk; linarith
      · obtain rfl := Fin.castSucc_injective _ (hj.symm.trans hk); linarith
    · refine ⟨β i + 1, by linarith [hβ0 i], fun k hk => ?_, fun k hk => absurd ⟨k, hk⟩ hu⟩
      obtain rfl := Fin.succ_injective _ hk; linarith
  · by_cases hu : ∃ j : Fin m, g = j.castSucc
    · obtain ⟨j, rfl⟩ := hu
      have hj := hg j rfl
      refine ⟨α j / 2, by linarith, fun k hk => absurd ⟨k, hk⟩ hl, fun k hk => ?_⟩
      obtain rfl := Fin.castSucc_injective _ hk; linarith
    · exact ⟨1, one_pos, fun k hk => absurd ⟨k, hk⟩ hl, fun k hk => absurd ⟨k, hk⟩ hu⟩

/-- **The hypothesis `dich` of Theorem 7 from Definition 1.** If every rate of every gap admits
a dichotomy, and `Q g`, `Nd g` are the projection and inverse of a dichotomy at one rate of the
gap `g`, then they work for all pairs of rates of the gap. -/
theorem dich_of_resolvent {m : ℕ} (τ : Θ ≃ Θ) (A : Θ → X →L[ℝ] X) (α β : Fin m → ℝ)
    (hgap : ∀ i j : Fin m, i.succ = j.castSucc → β i < α j)
    (Q Nd : Fin (m + 1) → Θ → X →L[ℝ] X)
    (H : ∀ g : Fin (m + 1), ∀ r ∈ gapSet α β g, ∃ P N, DichAt τ A r P N)
    (hQ : ∀ g : Fin (m + 1), (∀ i : Fin m, g = i.castSucc → 0 < α i) →
      ∃ r ∈ gapSet α β g, DichAt τ A r (Q g) (Nd g)) :
    ∀ g : Fin (m + 1), (∀ i : Fin m, g = i.castSucc → 0 < α i) →
      ∀ a b : ℝ, 0 < a → 0 < b → (∀ i : Fin m, g = i.succ → β i < a) →
        (∀ i : Fin m, g = i.castSucc → 1 < b * α i) →
        ∃ C, IsDichotomyGen τ A (Q g) (Nd g) C a b := by
  obtain ⟨Q', Nd', huniq, hd⟩ := exists_dich_of_resolvent τ A α β hgap H
  intro g hg
  obtain ⟨r, hr, hdr⟩ := hQ g hg
  obtain ⟨h1, h2⟩ := huniq g r hr _ _ hdr
  rw [h1, h2]
  exact hd g hg

end QPFoliation
