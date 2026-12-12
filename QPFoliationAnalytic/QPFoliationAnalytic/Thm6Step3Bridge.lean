import QPFoliationAnalytic.AnalyticStep3
import QPFoliationAnalytic.Thm6Step3Fibre

/-!
# Step 3: from the abstract fixed point theorem to maps on `X × E`

`step3_exists_unique_holOn` is formulated for a family of normed fibres over an abstract domain.
Here it is instantiated with the domain `D_ρ = {(x,θ) : θ ∈ S, |x|_θ < ρ}` and the fibres
`(Z, |·|_θ)`; hypotheses and conclusion are stated for ordinary maps `X → E → Z`, the
`θ`-dependent norms being given by a weight `wn θ x = |x|_θ` and equivalent norms `N θ` on `Z`.
The uniqueness clause of the abstract theorem is kept (for maps agreeing on `D_ρ`); it is used to
transfer symmetries of the data to the solution.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace QPFoliation

open Set Metric Filter Topology

section Bridge

variable {X E Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]

/-- The domain `D_ρ`. -/
def brW (S : Set E) (wn : E → X → ℝ) (ρ : ℝ) : Set (X × E) := {q | q.2 ∈ S ∧ wn q.2 q.1 < ρ}

/-- The fibre `(Z, |·|_θ)` over `(x,θ)`. -/
abbrev brFib (N : E → EqNorm Z) (W : Set (X × E)) (p : W) : Type _ := Fib (N p.1.2)

/-- `(x,θ) ↦ (F(x,θ), θ+ω)` on `D_ρ`. -/
def brΦ {W : Set (X × E)} (F : X → E → X) (ω : E)
    (hmap : ∀ q ∈ W, (F q.1 q.2, q.2 + ω) ∈ W) (p : W) : W :=
  ⟨(F p.1.1 p.1.2, p.1.2 + ω), hmap p p.2⟩

/-- The hypotheses of Step 3 for maps on `X × E`. -/
structure BridgeHyp (S : Set E) (ω : E) (wn : E → X → ℝ) (N : E → EqNorm Z) (F : X → E → X)
    (Uap : X → E → Z) (R Gi : Z → E → Z) (GiD : Z → E → Z →L[ℂ] Z) (s : ℕ)
    (ρ βh αt L0 L1 L2 Cr CU rZ : ℝ) : Prop where
  isOpenW : IsOpen (brW S wn ρ)
  shift : ∀ θ ∈ S, θ + ω ∈ S
  ρ_pos : 0 < ρ
  rZ_pos : 0 < rZ
  βh_pos : 0 < βh
  βh_le : βh ≤ 1
  αt_pos : 0 < αt
  L0_nonneg : 0 ≤ L0
  L1_nonneg : 0 ≤ L1
  L2_pos : 0 < L2
  Cr_nonneg : 0 ≤ Cr
  CU_nonneg : 0 ≤ CU
  w_nonneg : ∀ θ x, 0 ≤ wn θ x
  contract : ∀ θ ∈ S, ∀ x, wn θ x < ρ → wn (θ + ω) (F x θ) ≤ βh * wn θ x
  F_holo : DifferentiableOn ℂ (fun q : X × E => F q.1 q.2) (brW S wn ρ)
  U_holo : DifferentiableOn ℂ (fun q : X × E => Uap q.1 q.2) (brW S wn ρ)
  Gi_holo : ∀ θ ∈ S, ∀ u : Z, ‖u‖ < rZ →
    DifferentiableAt ℂ (fun q : Z × E => Gi q.1 q.2) (u, θ)
  GiD_holo : ∀ θ ∈ S, ∀ u : Z, ‖u‖ < rZ →
    DifferentiableAt ℂ (fun q : Z × E => GiD q.1 q.2) (u, θ)
  hasFDeriv : ∀ θ ∈ S, ∀ u : Z, ‖u‖ < rZ → HasFDerivAt (fun u => Gi u θ) (GiD u θ) u
  lip0 : ∀ θ ∈ S, ∀ u v : Z, ‖u‖ < rZ → ‖v‖ < rZ →
    (N θ).n (Gi u θ - Gi v θ) ≤ L0 * (N (θ + ω)).n (u - v)
  lip1 : ∀ θ ∈ S, ∀ u : Z, ‖u‖ < rZ → ∀ x : Z,
    (N θ).n (GiD u θ x - GiD 0 θ x) ≤ L1 * (N (θ + ω)).n u * (N (θ + ω)).n x
  lip2 : ∀ θ ∈ S, ∀ u v : Z, ‖u‖ < rZ → ‖v‖ < rZ → ∀ x : Z,
    (N θ).n (GiD u θ x - GiD v θ x) ≤ L2 * (N (θ + ω)).n (u - v) * (N (θ + ω)).n x
  adapted : ∀ θ ∈ S, ∀ x : Z, (N θ).n (GiD 0 θ x) ≤ αt⁻¹ * (N (θ + ω)).n x
  a_bound : ∀ θ ∈ S, ∀ x, wn θ x < ρ → (N (θ + ω)).n (Uap (F x θ) (θ + ω)) ≤ CU * ρ
  a_small : CU * ρ ≤ rZ / 2
  R_left : ∀ θ ∈ S, ∀ x, wn θ x < ρ → Gi (R (Uap x θ) θ) θ = Uap x θ
  R_small : ∀ θ ∈ S, ∀ x, wn θ x < ρ → (N (θ + ω)).n (R (Uap x θ) θ) < rZ
  R_right : ∀ θ ∈ S, ∀ u : Z, ‖u‖ < rZ → R (Gi u θ) θ = u
  residual : ∀ θ ∈ S, ∀ x, wn θ x < ρ →
    (N (θ + ω)).n (R (Uap x θ) θ - Uap (F x θ) (θ + ω)) ≤ Cr * wn θ x ^ (s + 1)

variable {S : Set E} {ω : E} {wn : E → X → ℝ} {N : E → EqNorm Z} {F : X → E → X}
  {Uap : X → E → Z} {R Gi : Z → E → Z} {GiD : Z → E → Z →L[ℂ] Z} {s : ℕ}
  {ρ βh αt L0 L1 L2 Cr CU rZ : ℝ}

theorem BridgeHyp.hmap (H : BridgeHyp S ω wn N F Uap R Gi GiD s ρ βh αt L0 L1 L2 Cr CU rZ) :
    ∀ q ∈ brW S wn ρ, (F q.1 q.2, q.2 + ω) ∈ brW S wn ρ := fun _ hq =>
  ⟨H.shift _ hq.1, lt_of_le_of_lt (H.contract _ hq.1 _ hq.2)
    (lt_of_le_of_lt (mul_le_of_le_one_left (H.w_nonneg _ _) H.βh_le) hq.2)⟩

/-- The bound `ρ₋` of the correction is admissible in the uniqueness clause of `step3_bridge`:
`ρ₋ < M` and `ρ₋ < ρ₊`. -/
theorem BridgeHyp.rhoMinus_lt (H : BridgeHyp S ω wn N F Uap R Gi GiD s ρ βh αt L0 L1 L2 Cr CU rZ)
    (hq : step3q s ρ βh αt L1 CU < 1)
    (hh : step3lam s ρ βh αt L0 L1 Cr CU * step3mu s ρ βh αt L1 CU * step3nu s ρ βh L2 < 1 / 2)
    (hM : 2 * step3lam s ρ βh αt L0 L1 Cr CU < step3M s ρ rZ) :
    rhoMinus (step3lam s ρ βh αt L0 L1 Cr CU) (step3mu s ρ βh αt L1 CU) (step3nu s ρ βh L2)
        < step3M s ρ rZ ∧
      rhoMinus (step3lam s ρ βh αt L0 L1 Cr CU) (step3mu s ρ βh αt L1 CU) (step3nu s ρ βh L2)
        < rhoPlus (step3lam s ρ βh αt L0 L1 Cr CU) (step3mu s ρ βh αt L1 CU)
          (step3nu s ρ βh L2) := by
  have hmu : 0 < step3mu s ρ βh αt L1 CU := inv_pos.mpr (by linarith)
  have hnu : 0 < step3nu s ρ βh L2 := by
    unfold step3nu
    have := H.L2_pos; have := H.βh_pos; have := H.ρ_pos
    positivity
  have hlam : 0 ≤ step3lam s ρ βh αt L0 L1 Cr CU :=
    mul_nonneg hmu.le (mul_nonneg (mul_nonneg H.L0_nonneg H.Cr_nonneg) H.ρ_pos.le)
  refine ⟨lt_of_le_of_lt (rhoMinus_le_two_mul hlam hmu hnu hh.le) hM, ?_⟩
  have h1 := mul_rhoMinus_lt_one hmu hnu hh
  have h2 := one_div_le_rhoPlus (lam := step3lam s ρ βh αt L0 L1 Cr CU) hmu hnu
  refine lt_of_lt_of_le ?_ h2
  rw [lt_div_iff₀ (mul_pos hmu hnu)]
  linarith

/-- **Step 3 for maps on `X × E`**: the correction `D = U^>` exists, is holomorphic on `D_ρ`,
is `O(|x|_θ^s)` and `U^≤ + U^>` satisfies the invariance equation on `D_ρ`, both in the form
`R(U^≤ + U^>) = (U^≤ + U^>) ∘ F` and in the fixed point form `U^≤ + U^> = R⁻¹((U^≤ + U^>) ∘ F)`.
Moreover `D` is unique on `D_ρ`: every `D'` with `|D'(x,θ)|_θ ≤ M' |x|_θ^s`, `M' < min(M, ρ₊)`,
satisfying the fixed point form on `D_ρ` agrees with `D` on `D_ρ` (by `BridgeHyp.rhoMinus_lt`
the bound `ρ₋` of `D` is admissible). -/
theorem step3_bridge (H : BridgeHyp S ω wn N F Uap R Gi GiD s ρ βh αt L0 L1 L2 Cr CU rZ)
    (hq : step3q s ρ βh αt L1 CU < 1)
    (hh : step3lam s ρ βh αt L0 L1 Cr CU * step3mu s ρ βh αt L1 CU * step3nu s ρ βh L2 < 1 / 2)
    (hM : 2 * step3lam s ρ βh αt L0 L1 Cr CU < step3M s ρ rZ) :
    ∃ D : X → E → Z,
      (∀ θ ∈ S, ∀ x, wn θ x < ρ → (N θ).n (D x θ)
        ≤ rhoMinus (step3lam s ρ βh αt L0 L1 Cr CU) (step3mu s ρ βh αt L1 CU)
          (step3nu s ρ βh L2) * wn θ x ^ s) ∧
      (∀ θ ∈ S, ∀ x, wn θ x < ρ →
        R (Uap x θ + D x θ) θ = Uap (F x θ) (θ + ω) + D (F x θ) (θ + ω)) ∧
      DifferentiableOn ℂ (fun q : X × E => D q.1 q.2) (brW S wn ρ) ∧
      (∀ θ ∈ S, ∀ x, wn θ x < ρ →
        Uap x θ + D x θ = Gi (Uap (F x θ) (θ + ω) + D (F x θ) (θ + ω)) θ) ∧
      ∀ (D' : X → E → Z) (M' : ℝ), M' < step3M s ρ rZ →
        M' < rhoPlus (step3lam s ρ βh αt L0 L1 Cr CU) (step3mu s ρ βh αt L1 CU)
          (step3nu s ρ βh L2) →
        (∀ θ ∈ S, ∀ x, wn θ x < ρ → (N θ).n (D' x θ) ≤ M' * wn θ x ^ s) →
        (∀ θ ∈ S, ∀ x, wn θ x < ρ →
          Uap x θ + D' x θ = Gi (Uap (F x θ) (θ + ω) + D' (F x θ) (θ + ω)) θ) →
        ∀ θ ∈ S, ∀ x, wn θ x < ρ → D' x θ = D x θ := by
  let W : Set (X × E) := brW S wn ρ
  let Φ : W → W := brΦ F ω H.hmap
  let w : W → ℝ := fun p => wn p.1.2 p.1.1
  let a : ∀ p : W, brFib N W p := fun p => Uap p.1.1 p.1.2
  let Rm : ∀ p : W, brFib N W p → brFib N W (Φ p) := fun p u => R u p.1.2
  let G : ∀ p : W, brFib N W (Φ p) → brFib N W p := fun p u => Gi u p.1.2
  let G' : ∀ p : W, brFib N W (Φ p) → brFib N W (Φ p) →L[ℝ] brFib N W p := fun p u =>
    ((Fib.toZ (N p.1.2)).symm : Z →L[ℝ] Fib (N p.1.2)).comp
      (((GiD u p.1.2).restrictScalars ℝ).comp
        (Fib.toZ (N (p.1.2 + ω)) : Fib (N (p.1.2 + ω)) →L[ℝ] Z))
  let ι : ∀ p : W, brFib N W p →L[ℝ] Z := fun p => (Fib.toZ (N p.1.2) : Fib (N p.1.2) →L[ℝ] Z)
  have hZ : ∀ (θ : E) (u : Z), (N θ).n u < rZ → ‖u‖ < rZ := fun θ u hu =>
    lt_of_le_of_lt ((N θ).le u) hu
  have hS3 : Step3Hyp (E := brFib N W) Φ w s a Rm G G' ρ βh αt L0 L1 L2 Cr CU rZ :=
    { ρ_pos := H.ρ_pos
      rZ_pos := H.rZ_pos
      βh_pos := H.βh_pos
      βh_le := H.βh_le
      αt_pos := H.αt_pos
      L0_nonneg := H.L0_nonneg
      L1_nonneg := H.L1_nonneg
      L2_pos := H.L2_pos
      Cr_nonneg := H.Cr_nonneg
      CU_nonneg := H.CU_nonneg
      w_nonneg := fun p => H.w_nonneg _ _
      w_le := fun p => p.2.2.le
      contract := fun p => H.contract _ p.2.1 _ p.2.2
      hasFDeriv := fun p u hu => by
        have hu' : @norm Z _ u < rZ := hZ (p.1.2 + ω) u hu
        have h1 := (H.hasFDeriv _ p.2.1 u hu').restrictScalars ℝ
        have h2 := (Fib.toZ (N (p.1.2 + ω))).hasFDerivAt (x := u)
        have h3 := (Fib.toZ (N p.1.2)).symm.hasFDerivAt (x := Gi u p.1.2)
        exact h3.comp u (HasFDerivAt.comp u h1 h2)
      lip0 := fun p u v hu hv =>
        H.lip0 _ p.2.1 u v (lt_of_le_of_lt ((N (p.1.2 + ω)).le u) hu)
          (lt_of_le_of_lt ((N (p.1.2 + ω)).le v) hv)
      lip1 := fun p u hu => by
        have hn : (0 : ℝ) ≤ (N (p.1.2 + ω)).n u := (N (p.1.2 + ω)).nonneg u
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg H.L1_nonneg hn) fun x => ?_
        exact H.lip1 _ p.2.1 u (lt_of_le_of_lt ((N (p.1.2 + ω)).le u) hu) x
      lip2 := fun p u v hu hv => by
        have hn : (0 : ℝ) ≤ (N (p.1.2 + ω)).n (u - v) := (N (p.1.2 + ω)).nonneg _
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg H.L2_pos.le hn) fun x => ?_
        exact H.lip2 _ p.2.1 u v (lt_of_le_of_lt ((N (p.1.2 + ω)).le u) hu)
          (lt_of_le_of_lt ((N (p.1.2 + ω)).le v) hv) x
      adapted := fun p =>
        ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr H.αt_pos.le) fun x =>
          H.adapted _ p.2.1 x
      a_bound := fun p => H.a_bound _ p.2.1 _ p.2.2
      a_small := H.a_small
      R_left := fun p => H.R_left _ p.2.1 _ p.2.2
      R_small := fun p => H.R_small _ p.2.1 _ p.2.2
      R_right := fun p u hu => H.R_right _ p.2.1 u (lt_of_le_of_lt ((N (p.1.2 + ω)).le u) hu)
      residual := fun p => H.residual _ p.2.1 _ p.2.2 }
  have hA : Step3Hol (W := W) (E := brFib N W) Φ a G G' ι
      (fun q : X × E => (F q.1 q.2, q.2 + ω)) (fun q : X × E => Uap q.1 q.2)
      (fun (u : Z) (q : X × E) => Gi u q.2) (fun (u : Z) (q : X × E) => GiD u q.2) rZ 1 :=
    { isOpen := H.isOpenW
      hΦ := fun p => rfl
      hΦc := H.F_holo.prodMk
        ((differentiable_snd.add (differentiable_const ω)).differentiableOn)
      hac := H.U_holo
      ι_a := fun p => rfl
      ι_bound := fun p => Fib.norm_toZ_le _
      ι_G := fun p u hu => rfl
      hGc := fun p u hu => by
        have hu' : @norm Z _ u < rZ := hZ (p.1.2 + ω) u hu
        exact DifferentiableAt.comp (g := fun q : Z × E => Gi q.1 q.2)
          (f := fun q : Z × (X × E) => (q.1, q.2.2)) _ (H.Gi_holo _ p.2.1 u hu') (by fun_prop)
      ι_G' := fun p u v hu => rfl
      hG'c := fun p u hu => by
        have hu' : @norm Z _ u < rZ := hZ (p.1.2 + ω) u hu
        exact DifferentiableAt.comp (g := fun q : Z × E => GiD q.1 q.2)
          (f := fun q : Z × (X × E) => (q.1, q.2.2)) _ (H.GiD_holo _ p.2.1 u hu') (by fun_prop) }
  obtain ⟨Δ, h1, h2, h3, h4, h5⟩ := step3_exists_unique_holOn hA hS3 hq hh hM
  refine ⟨fun x θ => ext0 W (fun p => ι p (Δ p)) (x, θ), fun θ hθ x hx => ?_,
    fun θ hθ x hx => ?_, h4, fun θ hθ x hx => ?_, fun D' M' hM1 hM2 hD'b hD'f θ hθ x hx => ?_⟩
  · have hp : (x, θ) ∈ W := ⟨hθ, hx⟩
    show (N θ).n (ext0 W (fun p => ι p (Δ p)) (x, θ)) ≤ _
    rw [ext0_of_mem _ _ hp]
    exact h1 ⟨(x, θ), hp⟩
  · have hp : (x, θ) ∈ W := ⟨hθ, hx⟩
    have hp' : (F x θ, θ + ω) ∈ W := H.hmap _ hp
    show R (Uap x θ + ext0 W (fun p => ι p (Δ p)) (x, θ)) θ
      = Uap (F x θ) (θ + ω) + ext0 W (fun p => ι p (Δ p)) (F x θ, θ + ω)
    rw [ext0_of_mem _ _ hp, ext0_of_mem _ _ hp']
    exact h3 ⟨(x, θ), hp⟩
  · have hp : (x, θ) ∈ W := ⟨hθ, hx⟩
    have hp' : (F x θ, θ + ω) ∈ W := H.hmap _ hp
    show Uap x θ + ext0 W (fun p => ι p (Δ p)) (x, θ)
      = Gi (Uap (F x θ) (θ + ω) + ext0 W (fun p => ι p (Δ p)) (F x θ, θ + ω)) θ
    rw [ext0_of_mem _ _ hp, ext0_of_mem _ _ hp']
    exact h2 ⟨(x, θ), hp⟩
  · have hp : (x, θ) ∈ W := ⟨hθ, hx⟩
    let Δ' : ∀ p : W, brFib N W p := fun p => D' p.1.1 p.1.2
    have hΔ' : Δ' = Δ := h5 Δ' ⟨M', hM1, hM2, fun p => hD'b _ p.2.1 _ p.2.2⟩
      fun p => hD'f _ p.2.1 _ p.2.2
    show D' x θ = ext0 W (fun p => ι p (Δ p)) (x, θ)
    rw [ext0_of_mem _ _ hp, ← hΔ']
    rfl

end Bridge

end QPFoliation
