import QPFoliationAnalytic.StripDichotomyExt

/-!
# Lemma C.1, part 5: the algebraic identities on the strip

The identities of `IsDichotomyGen` (idempotency, invariance, and the relations between `P`, `N`
and `A`) hold at the real points; both sides are holomorphic on the thin strip, hence the
identities hold there (`eq_zero_on_strip`). Also: the Schwarz estimate on strips and the
relation between products over a rotation-invariant subset and products over `E`.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open scoped ENNReal
open Set Metric Filter Topology

section Schwarz

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {conj : E → E}

/-- **Schwarz estimate on a strip**: a holomorphic function bounded by `B` on the strip of width
`δ` satisfies `|F(θ) - F(Re θ)| ≤ 2B/δ |Im θ|`. -/
theorem IsConj.schwarz_strip (hc : IsConj conj) {F : E → G} {δ B : ℝ} (hδ : 0 < δ)
    (hF : DifferentiableOn ℂ F (strip conj δ)) (hB : ∀ θ ∈ strip conj δ, ‖F θ‖ ≤ B) {θ : E}
    (hθ : θ ∈ strip conj δ) : ‖F θ - F (rePart conj θ)‖ ≤ 2 * B / δ * ‖dev conj θ‖ := by
  set c := rePart conj θ with hcdef
  have hcr : conj c = c := hc.conj_rePart θ
  have hsub : ball c δ ⊆ strip conj δ :=
    hc.ball_subset_strip (by rw [IsConj.dev_of_real hcr, norm_zero, zero_add])
  have hmaps : MapsTo F (ball c δ) (closedBall (F c) (2 * B)) := fun y hy => by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖F y - F c‖ ≤ ‖F y‖ + ‖F c‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB y (hsub hy)) (hB c (hsub (mem_ball_self hδ)))
      _ = 2 * B := by ring
  have e2 : θ - c = dev conj θ := by rw [hcdef, rePart]; abel
  have hz : θ ∈ ball c δ := by rw [mem_ball, dist_eq_norm, e2]; exact hθ
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hF.mono hsub) hmaps hz
  rwa [dist_eq_norm, dist_eq_norm, e2] at this

end Schwarz

section Products

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `cocC N ω θ k = N(θ) N(θ+ω) ⋯ N(θ+(k-1)ω)` for complex linear `N` on `E`. -/
def cocC (N : E → X →L[ℂ] X) (ω : E) : E → ℕ → X →L[ℂ] X
  | _, 0 => ContinuousLinearMap.id ℂ X
  | θ, k + 1 => (N θ).comp (cocC N ω (θ + ω) k)

variable {ω : E} {s : Set E} {h₁ : ∀ θ ∈ s, θ + ω ∈ s} {h₂ : ∀ θ ∈ s, θ - ω ∈ s}

theorem coe_shiftOn (θ : s) : ((shiftOn ω s h₁ h₂ θ : s) : E) = θ + ω := rfl

theorem coe_iterate_shiftOn (θ : s) (n : ℕ) :
    (((shiftOn ω s h₁ h₂)^[n] θ : s) : E) = θ + n • ω := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coe_shiftOn, add_smul, one_smul]; abel

theorem propagator_shiftOn (A : E → X →L[ℂ] X) (θ : s) (n : ℕ) :
    propagator (shiftOn ω s h₁ h₂) (fun θ : s => (A θ).restrictScalars ℝ) θ n
      = (propagator (fun θ : E => θ + ω) A (θ : E) n).restrictScalars ℝ := by
  induction n generalizing θ with
  | zero => rfl
  | succ n ih =>
    show (propagator (shiftOn ω s h₁ h₂) (fun θ : s => (A θ).restrictScalars ℝ)
      (shiftOn ω s h₁ h₂ θ) n).comp ((A θ).restrictScalars ℝ) = _
    rw [ih]; rfl

theorem cocycle_shiftOn {N' : s → X →L[ℝ] X} {NC : E → X →L[ℂ] X}
    (hN : ∀ (θ : s) (v : X), N' θ v = NC θ v) (θ : s) (n : ℕ) :
    cocycle (shiftOn ω s h₁ h₂) N' θ n = (cocC NC ω (θ : E) n).restrictScalars ℝ := by
  induction n generalizing θ with
  | zero => rfl
  | succ n ih =>
    rw [cocycle_succ', ih]
    ext v
    exact hN θ _

theorem propagator_add (A : E → X →L[ℂ] X) (θ : E) (n m : ℕ) :
    propagator (fun θ : E => θ + ω) A θ (n + m)
      = (propagator (fun θ : E => θ + ω) A (θ + n • ω) m).comp
          (propagator (fun θ : E => θ + ω) A θ n) := by
  induction n generalizing θ with
  | zero => simp [propagator]
  | succ n ih =>
    have e : n + 1 + m = (n + m) + 1 := by omega
    have e2 : θ + (n + 1) • ω = (θ + ω) + n • ω := by rw [add_smul, one_smul]; abel
    rw [e]
    show (propagator (fun θ : E => θ + ω) A (θ + ω) (n + m)).comp (A θ) = _
    rw [ih, e2]; rfl

theorem cocC_add (N : E → X →L[ℂ] X) (θ : E) (n m : ℕ) :
    cocC N ω θ (n + m) = (cocC N ω θ n).comp (cocC N ω (θ + n • ω) m) := by
  induction n generalizing θ with
  | zero => simp [cocC]
  | succ n ih =>
    have e : n + 1 + m = (n + m) + 1 := by omega
    have e2 : θ + (n + 1) • ω = (θ + ω) + n • ω := by rw [add_smul, one_smul]; abel
    rw [e]
    show (N θ).comp (cocC N ω (θ + ω) (n + m)) = _
    rw [ih, e2]; rfl

end Products

section Identities

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {conj : E → E} {ω : E} {A : E → X →L[ℂ] X} {δ₀ M : ℝ}

namespace StripHyp

variable (H : StripHyp conj ω A δ₀ M) {P N : realPts conj → X →L[ℝ] X} {C a b : ℝ}
  (hD : IsDichotomyGen (realShift H.isConj H.omega) (fun θ => (A θ).restrictScalars ℝ) P N C a b)
  (ha0 : 0 ≤ a) (ha : a < 1) (hb0 : 0 ≤ b) (hb : b < 1)
include H hD ha0 ha hb0 hb

local notation "δ₁" => thinWidth δ₀ M (lemma3Const C a b)

theorem differentiableAt_A_thin {θ : E} (hθ : θ ∈ strip conj δ₁) : DifferentiableAt ℂ A θ :=
  H.holo.differentiableAt ((H.isConj.isOpen_strip δ₀).mem_nhds
    (lt_of_lt_of_le hθ (H.thinWidth_le hD ha0 ha hb0 hb)))

theorem differentiableAt_Pext_shift {θ : E} (hθ : θ ∈ strip conj δ₁) :
    DifferentiableAt ℂ (fun θ => Pext A ω (θ + ω)) θ :=
  DifferentiableAt.comp θ (g := Pext A ω) (f := fun θ : E => θ + ω)
    (H.differentiableAt_Pext hD ha0 ha hb0 hb (H.isConj.add_mem_strip hθ H.omega)) (by fun_prop)

/-- The identities of a dichotomy for the extensions `Pext`, `Next` on the thin strip. -/
theorem ext_identities {θ : E} (hθ : θ ∈ strip conj δ₁) :
    (Pext A ω θ).comp (Pext A ω θ) = Pext A ω θ ∧
    (Pext A ω (θ + ω)).comp (A θ) = (A θ).comp (Pext A ω θ) ∧
    (A θ).comp (Next A ω θ) = ContinuousLinearMap.id ℂ X - Pext A ω (θ + ω) ∧
    (Next A ω θ).comp (A θ) = ContinuousLinearMap.id ℂ X - Pext A ω θ ∧
    (Next A ω θ).comp (Pext A ω (θ + ω)) = 0 ∧
    (Pext A ω θ).comp (Next A ω θ) = 0 := by
  have dP : ∀ θ ∈ strip conj δ₁, DifferentiableAt ℂ (Pext A ω) θ := fun θ hθ =>
    H.differentiableAt_Pext hD ha0 ha hb0 hb hθ
  have dPs : ∀ θ ∈ strip conj δ₁, DifferentiableAt ℂ (fun θ => Pext A ω (θ + ω)) θ :=
    fun θ hθ => H.differentiableAt_Pext_shift hD ha0 ha hb0 hb hθ
  have dN : ∀ θ ∈ strip conj δ₁, DifferentiableAt ℂ (Next A ω) θ := fun θ hθ =>
    H.differentiableAt_Next hD ha0 ha hb0 hb hθ
  have dA : ∀ θ ∈ strip conj δ₁, DifferentiableAt ℂ A θ := fun θ hθ =>
    H.differentiableAt_A_thin hD ha0 ha hb0 hb hθ
  -- values at real points
  have hreal : ∀ θ (hθ : conj θ = θ),
      (∀ v, Pext A ω θ v = P ⟨θ, hθ⟩ v) ∧
      (∀ v, Pext A ω (θ + ω) v = P (realShift H.isConj H.omega ⟨θ, hθ⟩) v) ∧
      (∀ v, Next A ω θ v = N ⟨θ, hθ⟩ v) := fun θ hθ =>
    ⟨fun v => H.Pext_real hD ha0 ha hb0 hb hθ v,
     fun v => H.Pext_real hD ha0 ha hb0 hb (realShift H.isConj H.omega ⟨θ, hθ⟩).2 v,
     fun v => H.Next_real hD ha0 ha hb0 hb hθ v⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine sub_eq_zero.mp (eq_zero_on_strip H.isConj
      (F := fun θ => (Pext A ω θ).comp (Pext A ω θ) - Pext A ω θ)
      (fun θ hθ => (((dP θ hθ).clm_comp (dP θ hθ)).sub (dP θ hθ)).differentiableWithinAt)
      (fun θ hθ => ?_) hθ)
    obtain ⟨h1, -, -⟩ := hreal θ hθ
    ext v
    show Pext A ω θ (Pext A ω θ v) - Pext A ω θ v = 0
    rw [h1, h1, hD.idem, sub_self]
  · refine sub_eq_zero.mp (eq_zero_on_strip H.isConj
      (F := fun θ => (Pext A ω (θ + ω)).comp (A θ) - (A θ).comp (Pext A ω θ))
      (fun θ hθ => (((dPs θ hθ).clm_comp (dA θ hθ)).sub
        ((dA θ hθ).clm_comp (dP θ hθ))).differentiableWithinAt)
      (fun θ hθ => ?_) hθ)
    obtain ⟨h1, h2, -⟩ := hreal θ hθ
    ext v
    show Pext A ω (θ + ω) (A θ v) - A θ (Pext A ω θ v) = 0
    rw [h1, h2]
    exact sub_eq_zero.mpr (hD.inv ⟨θ, hθ⟩ v)
  · refine sub_eq_zero.mp (eq_zero_on_strip H.isConj
      (F := fun θ => (A θ).comp (Next A ω θ) - (ContinuousLinearMap.id ℂ X - Pext A ω (θ + ω)))
      (fun θ hθ => (((dA θ hθ).clm_comp (dN θ hθ)).sub
        ((differentiableAt_const _).sub (dPs θ hθ))).differentiableWithinAt)
      (fun θ hθ => ?_) hθ)
    obtain ⟨-, h2, h3⟩ := hreal θ hθ
    ext v
    show A θ (Next A ω θ v) - (v - Pext A ω (θ + ω) v) = 0
    rw [h3, h2]
    exact sub_eq_zero.mpr (hD.right_inv ⟨θ, hθ⟩ v)
  · refine sub_eq_zero.mp (eq_zero_on_strip H.isConj
      (F := fun θ => (Next A ω θ).comp (A θ) - (ContinuousLinearMap.id ℂ X - Pext A ω θ))
      (fun θ hθ => (((dN θ hθ).clm_comp (dA θ hθ)).sub
        ((differentiableAt_const _).sub (dP θ hθ))).differentiableWithinAt)
      (fun θ hθ => ?_) hθ)
    obtain ⟨h1, -, h3⟩ := hreal θ hθ
    ext v
    show Next A ω θ (A θ v) - (v - Pext A ω θ v) = 0
    rw [h3, h1]
    exact sub_eq_zero.mpr (hD.left_inv ⟨θ, hθ⟩ v)
  · refine eq_zero_on_strip H.isConj
      (F := fun θ => (Next A ω θ).comp (Pext A ω (θ + ω)))
      (fun θ hθ => ((dN θ hθ).clm_comp (dPs θ hθ)).differentiableWithinAt)
      (fun θ hθ => ?_) hθ
    obtain ⟨-, h2, h3⟩ := hreal θ hθ
    ext v
    show Next A ω θ (Pext A ω (θ + ω) v) = 0
    rw [h3, h2]
    exact hD.N_P ⟨θ, hθ⟩ v
  · refine eq_zero_on_strip H.isConj
      (F := fun θ => (Pext A ω θ).comp (Next A ω θ))
      (fun θ hθ => ((dP θ hθ).clm_comp (dN θ hθ)).differentiableWithinAt)
      (fun θ hθ => ?_) hθ
    obtain ⟨h1, -, h3⟩ := hreal θ hθ
    ext v
    show Pext A ω θ (Next A ω θ v) = 0
    rw [h1, h3]
    exact hD.P_N ⟨θ, hθ⟩ v

end StripHyp

end Identities

end QPFoliation
