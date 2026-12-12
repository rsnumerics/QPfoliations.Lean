import QPFoliationAnalytic.Thm8Strip
import QPFoliationAnalytic.Thm8Reflect
import QPFoliationAnalytic.Thm6Torus

/-!
# Theorem 9 (invariant torus) for real analytic data on the torus

`theorem8_strip` assumes that `K₀` is holomorphic on a strip `Γ_δ` and that `F` is holomorphic
and bounded on a neighbourhood of the approximate torus of uniform width. Here these are derived
by compactness of the torus, as `theorem6_torus` does for Theorem 7: `K₀` and `F` are
`2πℤ^d`-periodic and holomorphic on *some* open neighbourhood of the real torus (the paper's
definition of real analytic on the torus), and `1 ∈ 𝓡(A₀; ω)` at the real phases in the sense of
Definition 1.

`theorem8_torus` gives the conclusion of Theorem 9 on a strip, and in addition that the invariant
torus `K` is periodic (by uniqueness). `theorem8_torus_real` adds the paper's realness statement:
if `K₀` and `F` are real at the real points, then `K(θ̄) = J(K(θ))`, so `K` is real at the real
phases. The symmetry of the holomorphic extensions comes from Schwarz reflection
(`Thm8Reflect.lean`).
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Metric

variable {dt : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [ProperSpace X]

/-- **Hypotheses of Theorem 9 on the torus.** -/
structure Thm8TorusHyp (ω : Fin dt → ℂ) (F : X → (Fin dt → ℂ) → X) (K₀ : (Fin dt → ℂ) → X)
    (P N : realPts (piConj (d := dt)) → X →L[ℝ] X) : Prop where
  /-- the rotation vector is real -/
  omega : piConj ω = ω
  /-- the approximate torus is periodic and holomorphic near the real phases -/
  K₀_per : TorusPeriodic K₀
  K₀_an : ∃ O, IsOpen O ∧ (∀ θ, piConj θ = θ → θ ∈ O) ∧ DifferentiableOn ℂ K₀ O
  /-- `F` is periodic and holomorphic near the real torus `{(K₀(θ), θ)}` -/
  F_per : ∀ x, TorusPeriodic (F x)
  F_an : ∃ UF : Set (X × (Fin dt → ℂ)), IsOpen UF ∧ (∀ θ, piConj θ = θ → (K₀ θ, θ) ∈ UF) ∧
    DifferentiableOn ℂ (fun p : X × (Fin dt → ℂ) => F p.1 p.2) UF
  /-- `1 ∈ 𝓡(A₀; ω)`: `A₀(θ) = D₁F(K₀(θ), θ)` has an exponential dichotomy at rate `1` over
  the real phases (Definition 1) -/
  res : DichAt (realShift isConj_pi omega)
    (fun θ : realPts (piConj (d := dt)) =>
      (fderiv ℂ (fun x => F x θ) (K₀ θ)).restrictScalars ℝ) 1 P N

variable {ω : Fin dt → ℂ} {F : X → (Fin dt → ℂ) → X} {K₀ : (Fin dt → ℂ) → X}
  {P N : realPts (piConj (d := dt)) → X →L[ℝ] X}

/-- **Compactness of the torus.** The hypotheses on the torus imply those of `theorem8_strip`. -/
theorem Thm8TorusHyp.toStrip (H : Thm8TorusHyp ω F K₀ P N) :
    ∃ δ rF MF : ℝ, Thm8Hyp piConj ω F K₀ δ rF MF P N := by
  obtain ⟨O, hO, hrO, hKd⟩ := H.K₀_an
  obtain ⟨δK, hδK, hKs, -⟩ := torus_holo_bounded H.K₀_per hO hrO hKd
  obtain ⟨UF, hUF, hG, hF⟩ := H.F_an
  obtain ⟨δ, rF, MF, hδ, hδK', hrF, hFt⟩ := torus_F_nbhd H.K₀_per H.F_per hδK hKs hUF hG hF
  exact ⟨δ, rF, MF,
    { isConj := isConj_pi
      omega := H.omega
      δ_pos := hδ
      rF_pos := hrF
      K₀_holo := hKs.mono fun _ h => lt_of_lt_of_le h hδK'
      F_holo := fun θ hθ x hx => (hFt θ hθ x hx).1
      F_bound := fun θ hθ x hx => (hFt θ hθ x hx).2
      res := H.res }⟩

/-- The invariant torus is periodic: its translate by a period is another solution in the same
ball around the periodic `K₀`, so it equals `K` by uniqueness. -/
theorem Thm8TorusHyp.periodic (H : Thm8TorusHyp ω F K₀ P N) {δ' r : ℝ}
    {K : strip (piConj (d := dt)) δ' → X} (hKb : ∃ r' < r, ∀ θ, ‖K θ - K₀ θ‖ ≤ r')
    (hKinv : ∀ θ, K (stripShift isConj_pi H.omega δ' θ) = F (K θ) θ)
    (huniq : ∀ K' : strip (piConj (d := dt)) δ' → X, (∃ r' < r, ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
      (∀ θ, K' (stripShift isConj_pi H.omega δ' θ) = F (K' θ) θ) → K' = K)
    (z : Fin dt → ℤ) (θ : strip (piConj (d := dt)) δ') :
    K ⟨θ + latt z, isConj_pi.add_mem_strip θ.2 (latt_real z)⟩ = K θ := by
  set K' : strip (piConj (d := dt)) δ' → X :=
    fun θ => K ⟨θ + latt z, isConj_pi.add_mem_strip θ.2 (latt_real z)⟩ with hK'
  have h := huniq K' ?_ ?_
  · exact congrFun h θ
  · obtain ⟨r', hr', hb⟩ := hKb
    refine ⟨r', hr', fun θ => ?_⟩
    have := hb ⟨θ + latt z, isConj_pi.add_mem_strip θ.2 (latt_real z)⟩
    rwa [show K₀ ((θ : Fin dt → ℂ) + latt z) = K₀ θ from H.K₀_per z θ] at this
  · intro θ
    have e := hKinv ⟨θ + latt z, isConj_pi.add_mem_strip θ.2 (latt_real z)⟩
    have hF : F (K' θ) ((θ : Fin dt → ℂ) + latt z) = F (K' θ) θ := H.F_per _ z θ
    simp only [hK']
    rw [← hF, ← e]
    congr 1
    exact Subtype.ext (show (θ : Fin dt → ℂ) + ω + latt z = θ + latt z + ω by abel)

/-- **Theorem 9 for real analytic data on the torus.** There are `δ' > 0` and `ε, r > 0` such that
if the error `E(θ) = F(K₀(θ), θ) - K₀(θ + ω)` satisfies `sup_{Γ_δ'} |E| < ε`, then the invariance
equation `K(θ + ω) = F(K(θ), θ)` has a solution `K` on `Γ_δ'` with `sup |K - K₀| < r`, unique
among all such functions; `K` is holomorphic and `2πℤ^d`-periodic. -/
theorem theorem8_torus (H : Thm8TorusHyp ω F K₀ P N) :
    ∃ δ', 0 < δ' ∧ ∃ ε > 0, ∃ r > 0, ∀ ε' < ε,
      (∀ θ ∈ strip piConj δ', ‖F (K₀ θ) θ - K₀ (θ + ω)‖ ≤ ε') →
      ∃ K : strip (piConj (d := dt)) δ' → X,
        ((∃ r' < r, ∀ θ, ‖K θ - K₀ θ‖ ≤ r') ∧
          ∀ θ, K (stripShift isConj_pi H.omega δ' θ) = F (K θ) θ) ∧
        HolOn (strip piConj δ') K ∧
        (∀ K' : strip (piConj (d := dt)) δ' → X, (∃ r' < r, ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
          (∀ θ, K' (stripShift isConj_pi H.omega δ' θ) = F (K' θ) θ) → K' = K) ∧
        ∀ (z : Fin dt → ℤ) (θ : strip (piConj (d := dt)) δ'),
          K ⟨θ + latt z, isConj_pi.add_mem_strip θ.2 (latt_real z)⟩ = K θ := by
  obtain ⟨δ, rF, MF, H8⟩ := H.toStrip
  obtain ⟨δ', hδ', -, ε, hε, r, hr, hmain⟩ := theorem8_strip H8
  refine ⟨δ', hδ', ε, hε, r, hr, fun ε' hε' hE => ?_⟩
  obtain ⟨K, ⟨hKb, hKinv⟩, hhol, huniq⟩ := hmain ε' hε' hE
  exact ⟨K, ⟨hKb, hKinv⟩, hhol, huniq, H.periodic hKb hKinv huniq⟩

/-- **Theorem 9 on the torus, with realness.** If moreover `K₀` and `F` are real at the real
points, for a conjugation `J` of the state space (complex conjugation of `X_ℂ` in the paper),
then the invariant torus satisfies `K(θ̄) = J(K(θ))`; in particular it is real at the real phases.
The holomorphic extensions of `K₀` and `F` inherit the symmetry by Schwarz reflection
(`Thm8Hyp.K₀_reflect`, `Thm8Hyp.F_reflect`), and then `θ ↦ J(K(θ̄))` is another solution in the
same ball, so it equals `K` by uniqueness, as in the paper. -/
theorem theorem8_torus_real (H : Thm8TorusHyp ω F K₀ P N) {J : X → X} (hJ : IsConj J)
    (hK₀r : ∀ θ, piConj θ = θ → J (K₀ θ) = K₀ θ)
    (hFr : ∀ x θ, J x = x → piConj θ = θ → J (F x θ) = F x θ) :
    ∃ δ', 0 < δ' ∧ ∃ ε > 0, ∃ r > 0, ∀ ε' < ε,
      (∀ θ ∈ strip piConj δ', ‖F (K₀ θ) θ - K₀ (θ + ω)‖ ≤ ε') →
      ∃ K : strip (piConj (d := dt)) δ' → X,
        ((∃ r' < r, ∀ θ, ‖K θ - K₀ θ‖ ≤ r') ∧
          ∀ θ, K (stripShift isConj_pi H.omega δ' θ) = F (K θ) θ) ∧
        HolOn (strip piConj δ') K ∧
        (∀ K' : strip (piConj (d := dt)) δ' → X, (∃ r' < r, ∀ θ, ‖K' θ - K₀ θ‖ ≤ r') →
          (∀ θ, K' (stripShift isConj_pi H.omega δ' θ) = F (K' θ) θ) → K' = K) ∧
        (∀ (z : Fin dt → ℤ) (θ : strip (piConj (d := dt)) δ'),
          K ⟨θ + latt z, isConj_pi.add_mem_strip θ.2 (latt_real z)⟩ = K θ) ∧
        ∀ θ : strip (piConj (d := dt)) δ',
          K ⟨piConj θ, isConj_pi.conj_mem_strip θ.2⟩ = J (K θ) := by
  obtain ⟨δ, rF, MF, H8⟩ := H.toStrip
  obtain ⟨δ', hδ', hδ'δ, ε, hε, r, hr, hrF, hmain⟩ := theorem8_strip_rad H8
  refine ⟨δ', hδ', ε, hε, r, hr, fun ε' hε' hE => ?_⟩
  obtain ⟨K, ⟨hKb, hKinv⟩, hhol, huniq⟩ := hmain ε' hε' hE
  refine ⟨K, ⟨hKb, hKinv⟩, hhol, huniq, H.periodic hKb hKinv huniq, fun θ => ?_⟩
  have hsub : ∀ θ ∈ strip (piConj (d := dt)) δ', θ ∈ strip piConj δ :=
    fun _ h => lt_of_lt_of_le h hδ'δ
  set γ : strip (piConj (d := dt)) δ' → strip (piConj (d := dt)) δ' :=
    fun θ => ⟨piConj θ, isConj_pi.conj_mem_strip θ.2⟩ with hγ
  have hγγ : ∀ θ, γ (γ θ) = θ := fun θ => Subtype.ext (isConj_pi.invol _)
  have hK₀γ : ∀ θ : strip (piConj (d := dt)) δ', K₀ θ = J (K₀ (γ θ)) := fun θ => by
    have := H8.K₀_reflect hJ hK₀r (hsub _ (γ θ).2)
    rwa [show piConj ((γ θ : Fin dt → ℂ)) = θ from isConj_pi.invol _] at this
  obtain ⟨r', hr', hb⟩ := hKb
  have h := huniq (fun θ => J (K (γ θ))) ⟨r', hr', fun θ => ?_⟩ (fun θ => ?_)
  · have := congrFun h (γ θ)
    simp only [hγγ] at this
    rw [← this]
  · rw [hK₀γ θ, ← hJ.map_sub, hJ.norm_map]
    exact hb (γ θ)
  · have e : γ (stripShift isConj_pi H.omega δ' θ) = stripShift isConj_pi H.omega δ' (γ θ) :=
      Subtype.ext (show piConj ((θ : Fin dt → ℂ) + ω) = piConj θ + ω by
        rw [isConj_pi.map_add, H.omega])
    show J (K (γ (stripShift isConj_pi H.omega δ' θ))) = F (J (K (γ θ))) θ
    rw [e, hKinv]
    have hx : ‖K (γ θ) - K₀ (γ θ)‖ < rF := lt_of_le_of_lt (hb _) (lt_of_lt_of_le hr' hrF)
    have := H8.F_reflect hJ hK₀r hFr (hsub _ (γ θ).2) hx
    rw [show piConj ((γ θ : Fin dt → ℂ)) = θ from isConj_pi.invol _] at this
    rw [this]

/-- **Non-vacuity of `Thm8TorusHyp`**: `F ≡ 0`, `K₀ ≡ 0` on `𝕋^1` (a superattracting torus). -/
theorem thm8TorusHyp_consistent :
    Thm8TorusHyp (dt := 1) (fun _ => (1 : ℂ)) (fun _ _ => (0 : ℂ)) (fun _ => 0)
      (fun _ => ContinuousLinearMap.id ℝ ℂ) (fun _ => 0) where
  omega := by funext i; simp [piConj]
  K₀_per := fun _ _ => rfl
  K₀_an := ⟨univ, isOpen_univ, fun _ _ => trivial, differentiableOn_const _⟩
  F_per := fun _ _ _ => rfl
  F_an := ⟨univ, isOpen_univ, fun _ _ => trivial, differentiableOn_const _⟩
  res := ⟨1, 0, 2, le_rfl, one_pos, one_lt_two, by
    simpa using isDichotomyGen_zero (X := ℂ) (realShift isConj_pi (by funext i; simp [piConj]))
      (b := 2⁻¹) (by norm_num)⟩

/-- Theorem 9 on the torus applies to the example. -/
theorem theorem8_torus_example :
    ∃ δ', 0 < δ' ∧ ∃ ε > 0, ∃ r > 0, ∀ ε' < ε,
      (∀ θ ∈ strip (piConj (d := 1)) δ', ‖(0 : ℂ) - 0‖ ≤ ε') →
      ∃ K : strip (piConj (d := 1)) δ' → ℂ,
        ((∃ r' < r, ∀ θ, ‖K θ - 0‖ ≤ r') ∧
          ∀ θ, K (stripShift isConj_pi thm8TorusHyp_consistent.omega δ' θ) = 0) ∧
        HolOn (strip piConj δ') K ∧
        (∀ K' : strip (piConj (d := 1)) δ' → ℂ, (∃ r' < r, ∀ θ, ‖K' θ - 0‖ ≤ r') →
          (∀ θ, K' (stripShift isConj_pi thm8TorusHyp_consistent.omega δ' θ) = 0) → K' = K) ∧
        ∀ (z : Fin 1 → ℤ) (θ : strip (piConj (d := 1)) δ'),
          K ⟨θ + latt z, isConj_pi.add_mem_strip θ.2 (latt_real z)⟩ = K θ :=
  theorem8_torus thm8TorusHyp_consistent

/-- Complex conjugation on `ℂ` is a conjugation. -/
theorem isConj_starRingEnd : IsConj (starRingEnd ℂ) where
  map_add := map_add _
  map_smul c x := by simp
  invol := Complex.conj_conj
  norm_map := Complex.norm_conj

/-- The realness hypotheses of `theorem8_torus_real` hold in the example. -/
theorem theorem8_torus_real_example :
    (∀ θ : Fin 1 → ℂ, piConj θ = θ → starRingEnd ℂ ((fun _ => (0 : ℂ)) θ) = (fun _ => 0) θ) ∧
    (∀ (x : ℂ) (θ : Fin 1 → ℂ), starRingEnd ℂ x = x → piConj θ = θ →
      starRingEnd ℂ ((fun _ _ => (0 : ℂ)) x θ) = (fun _ _ => (0 : ℂ)) x θ) ∧
    ∃ δ', 0 < δ' ∧ ∃ ε > 0, ∃ r > 0, ∀ ε' < ε,
      (∀ θ ∈ strip (piConj (d := 1)) δ', ‖(0 : ℂ) - 0‖ ≤ ε') →
      ∃ K : strip (piConj (d := 1)) δ' → ℂ,
        ((∃ r' < r, ∀ θ, ‖K θ - 0‖ ≤ r') ∧
          ∀ θ, K (stripShift isConj_pi thm8TorusHyp_consistent.omega δ' θ) = 0) ∧
        HolOn (strip piConj δ') K ∧
        (∀ K' : strip (piConj (d := 1)) δ' → ℂ, (∃ r' < r, ∀ θ, ‖K' θ - 0‖ ≤ r') →
          (∀ θ, K' (stripShift isConj_pi thm8TorusHyp_consistent.omega δ' θ) = 0) → K' = K) ∧
        (∀ (z : Fin 1 → ℤ) (θ : strip (piConj (d := 1)) δ'),
          K ⟨θ + latt z, isConj_pi.add_mem_strip θ.2 (latt_real z)⟩ = K θ) ∧
        ∀ θ : strip (piConj (d := 1)) δ',
          K ⟨piConj θ, isConj_pi.conj_mem_strip θ.2⟩ = starRingEnd ℂ (K θ) := by
  have h1 : ∀ θ : Fin 1 → ℂ, piConj θ = θ →
      starRingEnd ℂ ((fun _ => (0 : ℂ)) θ) = (fun _ => 0) θ := fun _ _ => by simp
  have h2 : ∀ (x : ℂ) (θ : Fin 1 → ℂ), starRingEnd ℂ x = x → piConj θ = θ →
      starRingEnd ℂ ((fun _ _ => (0 : ℂ)) x θ) = (fun _ _ => (0 : ℂ)) x θ := fun _ _ _ _ => by simp
  exact ⟨h1, h2, theorem8_torus_real thm8TorusHyp_consistent isConj_starRingEnd h1 h2⟩

end QPFoliation

#print axioms QPFoliation.theorem8_torus_real_example
#print axioms QPFoliation.theorem8_torus
#print axioms QPFoliation.theorem8_torus_real
#print axioms QPFoliation.thm8TorusHyp_consistent
#print axioms QPFoliation.theorem8_torus_example
