import QPFoliationAnalytic.Thm6OrigSetting

/-!
# Theorem 7 from real-phase hypotheses, part 1: perturbation of the rates

Lemma C.1 extends the exponential bounds from the real torus to a thin complex strip only with a
small loss in the rates. This file shows that the loss is harmless: for small `ε > 0` the rates
`α_i (1 - ε)`, `β_i + ε` have the same integer part of the spectral quotient and satisfy the same
(finitely many) non-resonance conditions.
-/

namespace QPFoliation

open Set Filter Topology

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single non-resonance condition is stable under a small perturbation of the rates. -/
theorem real_rates_nonres_eventually {α β : ι → ℝ} {j : ℕ} (i0 : ι) (i : Fin j → ι)
    (ha : 0 < α i0) (hb : 0 < β i0) (h : NonResonant α β i0 i) :
    ∀ᶠ ε : ℝ in 𝓝 0, NonResonant (fun i => α i * (1 - ε)) (fun i => β i + ε) i0 i := by
  rw [nonResonant_iff] at h
  have hU : ContinuousAt (fun ε : ℝ => (α i0 * (1 - ε))⁻¹ * ∏ s, (β (i s) + ε)) 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => α i0 * (1 - ε)) 0 := by fun_prop
    have h2 : ContinuousAt (fun ε : ℝ => (α i0 * (1 - ε))⁻¹) 0 :=
      h1.inv₀ (by simpa using ha.ne')
    have h3 : Continuous (fun ε : ℝ => ∏ s, (β (i s) + ε)) :=
      by fun_prop
    exact h2.mul h3.continuousAt
  have hL : ContinuousAt (fun ε : ℝ => (β i0 + ε)⁻¹ * ∏ s, (α (i s) * (1 - ε))) 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => β i0 + ε) 0 := by fun_prop
    have h2 : ContinuousAt (fun ε : ℝ => (β i0 + ε)⁻¹) 0 :=
      h1.inv₀ (by simpa using hb.ne')
    have h3 : Continuous (fun ε : ℝ => ∏ s, (α (i s) * (1 - ε))) :=
      by fun_prop
    exact h2.mul h3.continuousAt
  rcases h with h | h
  · have h' : (fun ε : ℝ => (α i0 * (1 - ε))⁻¹ * ∏ s, (β (i s) + ε)) 0 < 1 := by
      simpa [resUpper] using h
    filter_upwards [hU.eventually_lt continuousAt_const h'] with ε hε
    rw [nonResonant_iff]
    exact Or.inl hε
  · have h' : 1 < (fun ε : ℝ => (β i0 + ε)⁻¹ * ∏ s, (α (i s) * (1 - ε))) 0 := by
      simpa [resLower] using h
    filter_upwards [ContinuousAt.eventually_lt continuousAt_const hL h'] with ε hε
    rw [nonResonant_iff]
    exact Or.inr hε

/-- **Perturbation of the rates.** There is `ε > 0` such that the rates `α_i (1 - ε)`,
`β_i + ε` (with `a_min (1 - ε)` and `b_max + ε`) have the same `⌊ℶ⌋` and satisfy the
non-resonance conditions of Theorem 7. Moreover every tuple of order `2 ≤ j ≤ ⌊ℶ⌋` with
`i₀ ∈ I` that is non-resonant for the original rates stays non-resonant (used for the internal
tuples in part 2 of Theorem 7). -/
theorem real_rates_exist {α β : ι → ℝ} {I : Finset ι} {amin bm : ℝ}
    (hamin : 0 < amin) (hle : ∀ i ∈ I, amin ≤ α i) (hαβ : ∀ i, α i ≤ β i) (hβ : ∀ i, β i ≤ bm)
    (hbm : bm < 1) (hatt : ∃ i ∈ I, α i = amin)
    (hnr : ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ beth amin bm → ∀ i0 ∈ I, ∀ i : Fin j → ι,
      (∃ s, i s ∉ I) → NonResonant α β i0 i) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ bm + ε < 1 ∧
      ⌊beth (amin * (1 - ε)) (bm + ε)⌋₊ = ⌊beth amin bm⌋₊ ∧
      (∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ beth (amin * (1 - ε)) (bm + ε) → ∀ i0 ∈ I, ∀ i : Fin j → ι,
        (∃ s, i s ∉ I) → NonResonant (fun i => α i * (1 - ε)) (fun i => β i + ε) i0 i) ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ ⌊beth amin bm⌋₊ → ∀ i0 ∈ I, ∀ i : Fin j → ι,
        NonResonant α β i0 i → NonResonant (fun i => α i * (1 - ε)) (fun i => β i + ε) i0 i := by
  obtain ⟨ia, hia, hiaeq⟩ := hatt
  have hab : amin ≤ bm := by rw [← hiaeq]; exact (hαβ ia).trans (hβ ia)
  have hbm0 : 0 < bm := hamin.trans_le hab
  have hbeth1 : 1 ≤ beth amin bm := one_le_beth hamin hab hbm
  have hbeth0 : 0 ≤ beth amin bm := zero_le_one.trans hbeth1
  set n := ⌊beth amin bm⌋₊ with hn
  have hnle : (n : ℝ) ≤ beth amin bm := Nat.floor_le hbeth0
  have hlt : beth amin bm < ((n + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hlt' : amin⁻¹ * bm ^ (n + 1) < 1 := (step2_iff hamin hbm0 hbm (n + 1)).2 hlt
  -- the three eventual conditions
  have E1 : ∀ᶠ ε : ℝ in 𝓝 0, (amin * (1 - ε))⁻¹ * (bm + ε) ^ (n + 1) < 1 := by
    have hc : ContinuousAt (fun ε : ℝ => (amin * (1 - ε))⁻¹ * (bm + ε) ^ (n + 1)) 0 := by
      have h1 : ContinuousAt (fun ε : ℝ => amin * (1 - ε)) 0 := by fun_prop
      have h2 : ContinuousAt (fun ε : ℝ => (amin * (1 - ε))⁻¹) 0 :=
        h1.inv₀ (by simpa using hamin.ne')
      have h3 : Continuous (fun ε : ℝ => (bm + ε) ^ (n + 1)) := by fun_prop
      exact h2.mul h3.continuousAt
    have h' : (fun ε : ℝ => (amin * (1 - ε))⁻¹ * (bm + ε) ^ (n + 1)) 0 < 1 := by
      simpa using hlt'
    exact hc.eventually_lt continuousAt_const h'
  have E2 : ∀ᶠ ε : ℝ in 𝓝 0, ε < min 1 (1 - bm) :=
    eventually_lt_nhds (lt_min one_pos (sub_pos.mpr hbm))
  have E3 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ j ∈ Finset.range (n + 1), ∀ i0 : ι, ∀ i : Fin j → ι,
      2 ≤ j → i0 ∈ I → NonResonant α β i0 i →
        NonResonant (fun i => α i * (1 - ε)) (fun i => β i + ε) i0 i := by
    rw [Filter.eventually_all_finset]
    intro j hj
    rw [Filter.eventually_all]
    intro i0
    rw [Filter.eventually_all]
    intro i
    by_cases hyp : 2 ≤ j ∧ i0 ∈ I ∧ NonResonant α β i0 i
    · obtain ⟨h2, hi0, hnr0⟩ := hyp
      have ha0 : 0 < α i0 := hamin.trans_le (hle i0 hi0)
      have hb0 : 0 < β i0 := ha0.trans_le (hαβ i0)
      filter_upwards [real_rates_nonres_eventually i0 i ha0 hb0 hnr0]
        with ε h _ _ _ using h
    · exact Filter.Eventually.of_forall fun ε h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hyp
  have Epos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε0, h1, h2, h3⟩ :=
    (Epos.and ((nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (E1.and (E2.and E3)))).exists
  have hε1 : ε < 1 := h2.trans_le (min_le_left _ _)
  have hbε : bm + ε < 1 := by
    have := h2.trans_le (min_le_right _ _); linarith
  have ha' : 0 < amin * (1 - ε) := mul_pos hamin (sub_pos.mpr hε1)
  have hb' : 0 < bm + ε := by linarith
  have hlt2 : beth (amin * (1 - ε)) (bm + ε) < (n : ℝ) + 1 := by
    have := (step2_iff ha' hb' hbε (n + 1)).1 h1
    push_cast at this; exact this
  have hge2 : (n : ℝ) ≤ beth (amin * (1 - ε)) (bm + ε) := by
    by_contra hcon
    rw [not_le] at hcon
    have h4 : (amin * (1 - ε))⁻¹ * (bm + ε) ^ n < 1 := (step2_iff ha' hb' hbε n).2 hcon
    have h5 : amin⁻¹ * bm ^ n ≤ (amin * (1 - ε))⁻¹ * (bm + ε) ^ n := by
      apply mul_le_mul
      · exact inv_anti₀ ha' (by nlinarith)
      · exact pow_le_pow_left₀ hbm0.le (by linarith) n
      · positivity
      · exact (inv_pos.mpr ha').le
    have h6 : beth amin bm < n := (step2_iff hamin hbm0 hbm n).1 (h5.trans_lt h4)
    linarith
  have hfloor : ⌊beth (amin * (1 - ε)) (bm + ε)⌋₊ = n :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hge2)).2 ⟨hge2, hlt2⟩
  refine ⟨ε, hε0, hε1, hbε, hfloor, ?_, fun j h2j hjn i0 hi0 i hnr0 =>
    h3 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) i0 i h2j hi0 hnr0⟩
  intro j h2j hj i0 hi0 i hext
  have hjn : j ≤ n := by
    rw [← hfloor]; exact Nat.le_floor hj
  have hjb : (j : ℝ) ≤ beth amin bm := le_trans (by exact_mod_cast hjn) hnle
  exact h3 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) i0 i h2j hi0
    (hnr j h2j hjb i0 hi0 i hext)

end

end QPFoliation
