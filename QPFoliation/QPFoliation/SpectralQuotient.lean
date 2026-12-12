import Mathlib

/-!
# Spectral quotient and non-resonance arithmetic (Theorem 7, Steps 0 and 2, Remarks (i),(ii))

Notation of the paper: the spectral intervals are `[α i, β i]`, `bm = β_m < 1` is the top of the
spectrum, `amin = min_{j ∈ I} α_j > 0`, and `ℶ = log amin / log bm`.
-/

namespace QPFoliation

open Real

/-- The spectral quotient `ℶ_I = (min_{j∈I} log α_j) / log β_m`. -/
noncomputable def beth (amin bm : ℝ) : ℝ := log amin / log bm

/-- Theorem 7, statement: `ℶ_I ≥ 1`. -/
theorem one_le_beth {amin bm : ℝ} (ha : 0 < amin) (hab : amin ≤ bm) (hb : bm < 1) :
    1 ≤ beth amin bm := by
  have hlb : log bm < 0 := log_neg (ha.trans_le hab) hb
  have h1 : log amin ≤ log bm := log_le_log ha hab
  unfold beth
  rw [le_div_iff_of_neg hlb]
  linarith

/-- Step 2, the chain of equivalences (eq. FOIL-sub-b):
`amin⁻¹ * bm^j < 1 ↔ j * log bm < log amin ↔ j > ℶ`. -/
theorem step2_iff {amin bm : ℝ} (ha : 0 < amin) (hb0 : 0 < bm) (hb : bm < 1) (j : ℕ) :
    amin⁻¹ * bm ^ j < 1 ↔ beth amin bm < j := by
  have hlb : log bm < 0 := log_neg hb0 hb
  unfold beth
  rw [div_lt_iff_of_neg hlb, inv_mul_lt_iff₀ ha, mul_one,
    ← log_lt_log_iff (pow_pos hb0 j) ha, log_pow]

theorem step2_iff_mid {amin bm : ℝ} (ha : 0 < amin) (hb0 : 0 < bm) (j : ℕ) :
    amin⁻¹ * bm ^ j < 1 ↔ j * log bm < log amin := by
  rw [inv_mul_lt_iff₀ ha, mul_one, ← log_lt_log_iff (pow_pos hb0 j) ha, log_pow]

section Tuples

variable {ι : Type*} (α β : ι → ℝ)

/-- Lower end of the resonance interval of (FOIL-non-resonance-1). -/
noncomputable def resLower {j : ℕ} (i0 : ι) (i : Fin j → ι) : ℝ := (β i0)⁻¹ * ∏ s, α (i s)

/-- Upper end of the resonance interval of (FOIL-non-resonance-1). -/
noncomputable def resUpper {j : ℕ} (i0 : ι) (i : Fin j → ι) : ℝ := (α i0)⁻¹ * ∏ s, β (i s)

/-- The non-resonance condition (FOIL-non-resonance-1) for one index tuple.

Caveat (junk values): Lean has `0⁻¹ = 0`. If `α i0 = 0` then `resUpper = 0` and the condition
`resUpper < 1` holds trivially, whereas in the paper the upper end is `+∞`; similarly `β i0 = 0`
makes `resLower = 0`. The definition agrees with the paper only when `0 < α i0` (the paper has
`i₀ ∈ 𝓘` with an invertible block). Theorems that use `NonResonant` dynamically
(`homological_of_nonResonant`) assume `0 < α i0` explicitly. -/
def NonResonant {j : ℕ} (i0 : ι) (i : Fin j → ι) : Prop :=
  (1 : ℝ) ∉ Set.Icc (resLower α β i0 i) (resUpper α β i0 i)

variable {α β}

/-- The interval in (FOIL-non-resonance-1) is well formed: lower end ≤ upper end. -/
theorem resLower_le_resUpper (hα : ∀ i, 0 ≤ α i) (hαβ : ∀ i, α i ≤ β i) {j : ℕ} {i0 : ι}
    (h0 : 0 < α i0) (i : Fin j → ι) : resLower α β i0 i ≤ resUpper α β i0 i := by
  unfold resLower resUpper
  have h1 : (β i0)⁻¹ ≤ (α i0)⁻¹ := inv_anti₀ h0 (hαβ i0)
  have h2 : ∏ s, α (i s) ≤ ∏ s, β (i s) :=
    Finset.prod_le_prod₀ (fun s _ => hα _) (fun s _ => hαβ _)
  have h3 : 0 ≤ ∏ s, α (i s) := Finset.prod_nonneg fun s _ => hα _
  have h4 : 0 ≤ (α i0)⁻¹ := (inv_pos.mpr h0).le
  exact mul_le_mul h1 h2 h3 h4

/-- Non-resonance is exactly the alternative used in Step 1: either the forward iteration
contracts (upper end `< 1`) or the inverse iteration contracts (lower end `> 1`). -/
theorem nonResonant_iff {j : ℕ} (i0 : ι) (i : Fin j → ι) :
    NonResonant α β i0 i ↔ resUpper α β i0 i < 1 ∨ 1 < resLower α β i0 i := by
  unfold NonResonant
  rw [Set.mem_Icc, not_and_or, not_le, not_le, or_comm]

/-- **Step 2 / Remark (i).** For every integer `j > ℶ` the upper end of the resonance interval is
below one, for *all* index tuples (internal or not). Hence (FOIL-non-resonance-1) holds
automatically and only finitely many conditions must be checked. -/
theorem resUpper_lt_one_of_beth_lt {amin bm : ℝ} (ha : 0 < amin) (hb0 : 0 < bm) (hb : bm < 1)
    (hβ0 : ∀ i, 0 ≤ β i) (hβ : ∀ i, β i ≤ bm) {j : ℕ} {i0 : ι} (h0 : amin ≤ α i0)
    (i : Fin j → ι) (hj : beth amin bm < j) : resUpper α β i0 i < 1 := by
  unfold resUpper
  have h1 : ∏ s, β (i s) ≤ bm ^ j := by
    calc ∏ s, β (i s) ≤ ∏ _s : Fin j, bm :=
          Finset.prod_le_prod₀ (fun s _ => hβ0 _) (fun s _ => hβ _)
      _ = bm ^ j := by simp
  have h2 : (α i0)⁻¹ ≤ amin⁻¹ := inv_anti₀ ha h0
  have h3 : 0 ≤ ∏ s, β (i s) := Finset.prod_nonneg fun s _ => hβ0 _
  calc (α i0)⁻¹ * ∏ s, β (i s) ≤ amin⁻¹ * bm ^ j :=
        mul_le_mul h2 h1 h3 (inv_pos.mpr ha).le
    _ < 1 := (step2_iff ha hb0 hb j).mpr hj

theorem nonResonant_of_beth_lt {amin bm : ℝ} (ha : 0 < amin) (hb0 : 0 < bm) (hb : bm < 1)
    (hβ0 : ∀ i, 0 ≤ β i) (hβ : ∀ i, β i ≤ bm) {j : ℕ} {i0 : ι} (h0 : amin ≤ α i0)
    (i : Fin j → ι) (hj : beth amin bm < j) : NonResonant α β i0 i :=
  (nonResonant_iff i0 i).mpr (Or.inl (resUpper_lt_one_of_beth_lt ha hb0 hb hβ0 hβ h0 i hj))

end Tuples

/-- Step 0: `σ = ⌊ℶ⌋ + 1` is an integer larger than `ℶ`. -/
theorem beth_lt_sigma (amin bm : ℝ) : beth amin bm < (⌊beth amin bm⌋₊ + 1 : ℕ) := by
  push_cast
  exact Nat.lt_floor_add_one _

/-- Step 0: `σ log β_m < min log α_j`, i.e. `β_m^σ < amin`. -/
theorem pow_sigma_lt {amin bm : ℝ} (ha : 0 < amin) (hb0 : 0 < bm) (hb : bm < 1) :
    bm ^ (⌊beth amin bm⌋₊ + 1) < amin := by
  have := (step2_iff ha hb0 hb (⌊beth amin bm⌋₊ + 1)).mpr (beth_lt_sigma amin bm)
  rwa [inv_mul_lt_iff₀ ha, mul_one] at this

/-- **Step 0, eq. (FOIL-choice-tilde).** There are `β̃ ∈ (β_m, 1)` and `α̃ ∈ (0, amin)` with
`β̃^σ < α̃`, where `σ = ⌊ℶ⌋ + 1`. -/
theorem exists_tilde {amin bm : ℝ} (ha : 0 < amin) (hb0 : 0 < bm) (hb : bm < 1) :
    ∃ αt βt : ℝ, bm < βt ∧ βt < 1 ∧ 0 < αt ∧ αt < amin ∧
      βt ^ (⌊beth amin bm⌋₊ + 1) < αt := by
  set σ := ⌊beth amin bm⌋₊ + 1
  have hσ : bm ^ σ < amin := pow_sigma_lt ha hb0 hb
  set αt := (bm ^ σ + amin) / 2 with hαt
  have h1 : bm ^ σ < αt := by rw [hαt]; linarith
  have h2 : αt < amin := by rw [hαt]; linarith
  have h3 : 0 < αt := lt_trans (pow_pos hb0 σ) h1
  have hcont : ContinuousAt (fun x : ℝ => x ^ σ) bm := (continuous_pow σ).continuousAt
  have hev : ∀ᶠ x in nhdsWithin bm (Set.Ioo bm 1), x ^ σ < αt :=
    nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds h1))
  have hne : (nhdsWithin bm (Set.Ioo bm 1)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo hb.ne]
    exact Set.left_mem_Icc.mpr hb.le
  obtain ⟨βt, hβt, hmem⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨αt, βt, hmem.1, hmem.2, h3, h2, hβt⟩

/-- **Remark (ii).** `ℶ = 1` iff `min_{j∈I} α_j = β_m`. -/
theorem beth_eq_one_iff {amin bm : ℝ} (ha : 0 < amin) (hb0 : 0 < bm) (hb : bm < 1) :
    beth amin bm = 1 ↔ amin = bm := by
  have hlb : log bm ≠ 0 := (log_neg hb0 hb).ne
  unfold beth
  rw [div_eq_one_iff_eq hlb]
  constructor
  · intro h; exact log_injOn_pos ha hb0 h
  · intro h; rw [h]

/-- **Remark (ii).** With the ordering `α_i ≤ β_i`, `β_i < α_k` for `i < k`, an index `j` with
`α_j = β_m` must be the last one, and then `α_m = β_m` (the top spectral interval is a point). -/
theorem index_eq_last_of_alpha_eq {m : ℕ} {α β : Fin (m + 1) → ℝ} (hαβ : ∀ i, α i ≤ β i)
    (hord : ∀ i k, i < k → β i < α k) {j : Fin (m + 1)} (h : α j = β (Fin.last m)) :
    j = Fin.last m := by
  by_contra hne
  have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hne
  have h1 := hord j (Fin.last m) hlt
  have h2 := hαβ (Fin.last m)
  have h3 := hαβ j
  linarith

/-- For `2 ≤ j ≤ ℶ = 1` there is no condition at all. -/
theorem no_condition_of_beth_eq_one {amin bm : ℝ} (h : beth amin bm = 1) (j : ℕ) (h2 : 2 ≤ j) :
    ¬ ((j : ℝ) ≤ beth amin bm) := by
  rw [h]
  have : (2 : ℝ) ≤ j := by exact_mod_cast h2
  linarith

/-- An example of a resonance in terms of moduli: if `α₁ = β₁ = a`, `α₂ = β₂ = a²` (decay rates in
ratio 2:1, as in the unforced planar oscillator of Section 4.1 with `c₂ = 2 c₁`), then `ℶ_{2} = 2`
and the condition (FOIL-non-resonance-1) fails for `i₀ = 2`, `(i₁,i₂) = (1,1)`. -/
theorem planar_oscillator_resonant {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    beth (a ^ 2) a = 2 ∧
    ¬ NonResonant (fun i : Fin 2 => if i = 0 then a else a ^ 2)
        (fun i : Fin 2 => if i = 0 then a else a ^ 2) 1 (fun _ : Fin 2 => 0) := by
  constructor
  · unfold beth
    have : log a ≠ 0 := (log_neg ha ha1).ne
    rw [log_pow]; field_simp; norm_num
  · unfold NonResonant resLower resUpper
    have hne : a ≠ 0 := ha.ne'
    have h1 : (a ^ 2)⁻¹ * a ^ 2 = 1 := by field_simp
    simp [h1]

end QPFoliation
