import QPFoliationAnalytic.Thm6Torus
import QPFoliationAnalytic.Thm6TorusSym
import QPFoliationAnalytic.Thm6InfraTaylor
import QPFoliationAnalytic.Thm6TorusConsistent

/-!
# Part 3 of Theorem 7 on the torus: the bounds follow from compactness

`Thm6OrigUnique` (part 3 on a strip) assumes that the other solution `U'`, `R'` is
holomorphic and **bounded** on a tube around the torus, that `D₁U'(K(θ),θ) = M(θ) π_I W(θ)⁻¹`
for invertible `M(θ)`, and that `‖M(θ)⁻¹‖` is **bounded uniformly** in `θ`.

For data on the torus this is derived here (`thm6TorusUnique_of_strips`). `Thm6TorusUnique` is
part 3 as the paper states it: `U'` and `R'` are periodic and holomorphic on *some* open
neighbourhoods of the real torus, the identities `U'(K(θ),θ) = 0`, `R'(U',θ) = U'(F,θ+ω)` and the
kernel condition `ker D₁U'(K(θ),θ) = ker U¹(θ)` hold at the **real** phases, and no bound is
assumed.

* The identities extend to a strip by the identity theorem: in `θ` on the strip
  (`eq_zero_on_strip`), and for the invariance equation first in `x` on a ball of uniform radius
  (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`); the radius comes from
  Cauchy estimates (`norm_sub_le_of_ball`).
* The kernel condition gives `D₁U' = M U¹` with `M(θ) = D₁U'(K(θ),θ) W(θ) ι_I` invertible at
  the real phases (`exists_equiv_of_ker_eq`). The factorisation extends by the identity theorem,
  and invertibility to a strip because the invertible operators form an open set, by
  compactness and periodicity.
* `U'`, `R'` and `M(θ)⁻¹` are bounded on a strip by compactness (`torus_F_nbhd`).

`theorem6_torus_unique` combines this with `theorem6_torus`.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Metric Filter Topology Matrix

section LinAlg

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]

/-- **Kernel condition.** If `ker L = ker Π` and `Π` has a right inverse `S`, then
`L = M Π` with `M = L S` invertible. -/
theorem exists_equiv_of_ker_eq (L Pr : X →L[ℂ] Y) (S : Y →L[ℂ] X) (hPS : ∀ y, Pr (S y) = y)
    (hker : LinearMap.ker (L : X →ₗ[ℂ] Y) = LinearMap.ker (Pr : X →ₗ[ℂ] Y)) :
    ∃ M : Y ≃L[ℂ] Y, (M : Y →L[ℂ] Y) = L.comp S ∧ L = (M : Y →L[ℂ] Y).comp Pr := by
  have hinj : Function.Injective ((L.comp S : Y →L[ℂ] Y) : Y →ₗ[ℂ] Y) := by
    intro y y' h
    have h0 : S (y - y') ∈ LinearMap.ker (L : X →ₗ[ℂ] Y) := by
      rw [LinearMap.mem_ker]
      have : L (S y) = L (S y') := h
      simp [map_sub, this]
    rw [hker, LinearMap.mem_ker] at h0
    have : y - y' = 0 := by rw [← hPS (y - y')]; exact h0
    exact sub_eq_zero.mp this
  set e := LinearEquiv.ofInjectiveEndo _ hinj
  refine ⟨e.toContinuousLinearEquiv, ?_, ?_⟩
  · ext y; rfl
  · ext x
    show L x = L (S (Pr x))
    have h1 : x - S (Pr x) ∈ LinearMap.ker (Pr : X →ₗ[ℂ] Y) := by
      rw [LinearMap.mem_ker]; simp [map_sub, hPS]
    rw [← hker, LinearMap.mem_ker] at h1
    have : L x - L (S (Pr x)) = 0 := by simpa [map_sub] using h1
    exact sub_eq_zero.mp this

/-- `Ring.inverse` of an invertible operator is its inverse. -/
theorem ring_inverse_coe_equiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : Y ≃L[ℂ] Y) : Ring.inverse (e : Y →L[ℂ] Y) = (e.symm : Y →L[ℂ] Y) := by
  let u : (Y →L[ℂ] Y)ˣ := ⟨e, e.symm, by ext; simp, by ext; simp⟩
  exact Ring.inverse_unit u

/-- Cauchy estimate in Lipschitz form: a holomorphic map bounded by `B` on `ball c r` satisfies
`‖f x - f c‖ ≤ (4B/r) ‖x - c‖` on `ball c (r/2)`. -/
theorem norm_sub_le_of_ball {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : Z → Y} {c : Z} {r B : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball c r)) (hb : ∀ y ∈ ball c r, ‖f y‖ ≤ B) {x : Z}
    (hx : x ∈ ball c (r / 2)) : ‖f x - f c‖ ≤ 2 * B / (r / 2) * ‖x - c‖ := by
  have hbd : ∀ z ∈ ball c (r / 2), ‖fderiv ℂ f z‖ ≤ 2 * B / (r / 2) := fun z hz => by
    have hsub : ball z (r / 2) ⊆ ball c r := fun w hw => by
      rw [mem_ball] at hw hz ⊢; linarith [dist_triangle w z c]
    exact TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hd.mono hsub) (half_pos hr)
      fun y hy => hb y (hsub hy)
  exact (convex_ball c (r / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz)))
    hbd (mem_ball_self (half_pos hr)) hx

theorem mul_lt_of_lt_div_abs {C t a : ℝ} (ha0 : 0 ≤ a) (ha : a < t / (|C| + 1)) : C * a < t := by
  have h1 : 0 < |C| + 1 := by positivity
  rw [lt_div_iff₀ h1] at ha
  calc C * a ≤ |C| * a := mul_le_mul_of_nonneg_right (le_abs_self C) ha0
    _ ≤ a * (|C| + 1) := by nlinarith
    _ < t := ha

/-- The slice of a jointly differentiable map is differentiable. -/
theorem differentiableAt_slice_left {Z E' Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {g : Z → E' → Y} {x : Z} {θ : E'}
    (h : DifferentiableAt ℂ (fun p : Z × E' => g p.1 p.2) (x, θ)) :
    DifferentiableAt ℂ (fun x => g x θ) x := by
  have hc : DifferentiableAt ℂ (fun x : Z => (x, θ)) x :=
    differentiableAt_id.prodMk (differentiableAt_const θ)
  exact DifferentiableAt.comp (g := fun p : Z × E' => g p.1 p.2) x h hc

end LinAlg

section Torus

variable {dt : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ} {d : Fin m → ℕ}

local notation "Lf" I => LeafSp (fun i : Fin m => Fin (d i) → ℂ) I

/-- **Part 3 of Theorem 7 on the torus**, as stated in the paper. Let `U'`, `R'` be periodic and
holomorphic on open neighbourhoods of the real torus (`{(K(θ),θ)}`, resp. `{(0,θ)}`), with
`U'(K(θ),θ) = 0`, `R'(U'(x,θ),θ) = U'(F(x,θ),θ+ω)` near `K(θ)` and
`ker D₁U'(K(θ),θ) = ker U¹(θ)` at the **real** phases `θ`. No bound is assumed. Then on a strip
`D₁U'(K(θ),θ) = M(θ) U¹(θ)` with invertible `M(θ)`, and `U' = T(U, θ)` as in
`Thm6OrigUniqueConcl`. -/
def Thm6TorusUnique (ω : Fin dt → ℂ) (F : (n → ℂ) → (Fin dt → ℂ) → (n → ℂ))
    (K : (Fin dt → ℂ) → (n → ℂ)) (W : (Fin dt → ℂ) → (∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ))
    (I : Finset (Fin m)) (U : (n → ℂ) → (Fin dt → ℂ) → Lf I) : Prop :=
  ∀ (U' : (n → ℂ) → (Fin dt → ℂ) → Lf I) (R' : (Lf I) → (Fin dt → ℂ) → Lf I)
    (OU : Set ((n → ℂ) × (Fin dt → ℂ))) (OR : Set ((Lf I) × (Fin dt → ℂ))),
    (∀ x, TorusPeriodic (U' x)) → (∀ z, TorusPeriodic (R' z)) →
    IsOpen OU → (∀ θ, piConj θ = θ → (K θ, θ) ∈ OU) →
    DifferentiableOn ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => U' p.1 p.2) OU →
    IsOpen OR → (∀ θ, piConj θ = θ → ((0 : Lf I), θ) ∈ OR) →
    DifferentiableOn ℂ (fun p : (Lf I) × (Fin dt → ℂ) => R' p.1 p.2) OR →
    (∀ θ, piConj θ = θ → U' (K θ) θ = 0) →
    (∀ θ, piConj θ = θ → ∀ᶠ x in 𝓝 (K θ), R' (U' x θ) θ = U' (F x θ) (θ + ω)) →
    (∀ θ, piConj θ = θ →
      LinearMap.ker (fderiv ℂ (fun x => U' x θ) (K θ) : (n → ℂ) →ₗ[ℂ] Lf I) =
      LinearMap.ker (((leafProj (fun i : Fin m => Fin (d i) → ℂ) I).comp
        ((W θ).symm : (n → ℂ) →L[ℂ] (∀ i, Fin (d i) → ℂ))) : (n → ℂ) →ₗ[ℂ] Lf I)) →
    ∃ δ', 0 < δ' ∧ ∃ (M : (Fin dt → ℂ) → (Lf I) ≃L[ℂ] Lf I) (B' : ℝ),
      (∀ θ ∈ strip piConj δ', HasFDerivAt (fun x => U' x θ)
        ((M θ : (Lf I) →L[ℂ] Lf I).comp ((leafProj (fun i : Fin m => Fin (d i) → ℂ) I).comp
          ((W θ).symm : (n → ℂ) →L[ℂ] (∀ i, Fin (d i) → ℂ)))) (K θ)) ∧
      Thm6OrigUniqueConcl (strip piConj δ') K I U U' M B'

variable {ω : Fin dt → ℂ} {F : (n → ℂ) → (Fin dt → ℂ) → (n → ℂ)} {K : (Fin dt → ℂ) → (n → ℂ)}
  {W : (Fin dt → ℂ) → (∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ)} {I : Finset (Fin m)}
  {U : (n → ℂ) → (Fin dt → ℂ) → LeafSp (fun i : Fin m => Fin (d i) → ℂ) I} {δ rF BF : ℝ}

/-- **Part 3 on the torus from part 3 on strips.** If `K`, `F` and the frame `W` are periodic,
`K`, `W` are holomorphic and `F` is holomorphic and bounded near the torus on the strip of
width `δ`, the torus is invariant there, and part 3 holds on every thinner strip, then part 3
holds in the form of `Thm6TorusUnique`. The identities, assumed at the real phases, extend to a
strip by the identity theorem; the bounds come from compactness. -/
theorem thm6TorusUnique_of_strips (hω : piConj ω = ω) (hδ : 0 < δ) (hKp : TorusPeriodic K)
    (hK : DifferentiableOn ℂ K (strip piConj δ)) (hFp : ∀ x, TorusPeriodic (F x))
    (hrF : 0 < rF) (hFt : ∀ θ ∈ strip piConj δ, ∀ x, ‖x - K θ‖ < rF →
      DifferentiableAt ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => F p.1 p.2) (x, θ) ∧ ‖F x θ‖ ≤ BF)
    (hKinv : ∀ θ ∈ strip piConj δ, F (K θ) θ = K (θ + ω))
    (hWp : ∀ z, ∀ θ ∈ strip piConj δ, W (θ - latt z) = W θ)
    (hWd : ∀ y, DifferentiableOn ℂ (fun θ => W θ y) (strip piConj δ))
    (hU : ∀ δ', 0 < δ' → δ' ≤ δ → Thm6OrigUnique (strip piConj δ') ω F K W I U) :
    Thm6TorusUnique ω F K W I U := by
  intro U' R' OU OR hUp hRp hOU hKOU hU'd hOR h0OR hR'd h0 hinv hker
  obtain ⟨δ1, r1, B1, hδ1, hδ1δ, hr1, hT1⟩ := torus_F_nbhd hKp hUp hδ hK hOU hKOU hU'd
  obtain ⟨δ2, r2, B2, hδ2, -, hr2, hT2⟩ := torus_F_nbhd (K := fun _ => (0 : Lf I))
    (fun _ _ => rfl) hRp hδ (differentiableOn_const _) hOR h0OR hR'd
  set δc := min δ1 δ2 with hδc
  have hδc0 : 0 < δc := lt_min hδ1 hδ2
  have hδc1 : δc ≤ δ1 := min_le_left _ _
  have hδc2 : δc ≤ δ2 := min_le_right _ _
  have smono : ∀ {a b : ℝ}, a ≤ b → strip (piConj (d := dt)) a ⊆ strip piConj b :=
    fun hab _ h => lt_of_lt_of_le h hab
  have hcδ : strip (piConj (d := dt)) δc ⊆ strip piConj δ := smono (hδc1.trans hδ1δ)
  have hreal : ∀ {a : ℝ}, 0 < a → ∀ θ : Fin dt → ℂ, piConj θ = θ → θ ∈ strip piConj a :=
    fun ha θ hθ => IsConj.real_mem_strip ha hθ
  have hKat : ∀ θ ∈ strip piConj δ, DifferentiableAt ℂ K θ := fun θ hθ =>
    (hK θ hθ).differentiableAt ((isConj_pi.isOpen_strip δ).mem_nhds hθ)
  have hU'at : ∀ θ ∈ strip piConj δc, ∀ x, ‖x - K θ‖ < r1 →
      DifferentiableAt ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => U' p.1 p.2) (x, θ) :=
    fun θ hθ x hx => (hT1 θ (smono hδc1 hθ) x hx).1
  have hR'at : ∀ θ ∈ strip piConj δc, ∀ w : Lf I, ‖w‖ < r2 →
      DifferentiableAt ℂ (fun p : (Lf I) × (Fin dt → ℂ) => R' p.1 p.2) (w, θ) :=
    fun θ hθ w hw => (hT2 θ (smono hδc2 hθ) w (by rwa [sub_zero])).1
  -- (1) `U'(K(θ),θ) = 0` on the strip
  have hU0 : ∀ θ ∈ strip piConj δc, U' (K θ) θ = 0 := by
    intro θ hθ
    refine eq_zero_on_strip isConj_pi (F := fun θ => U' (K θ) θ) (δ := δc) ?_ h0 hθ
    intro θ' hθ'
    exact (DifferentiableAt.comp (g := fun p : (n → ℂ) × (Fin dt → ℂ) => U' p.1 p.2)
      (f := fun θ => (K θ, θ)) θ' (hU'at θ' hθ' (K θ') (by simpa using hr1))
      ((hKat θ' (hcδ hθ')).prodMk differentiableAt_id)).differentiableWithinAt
  -- the operators
  set Lθ : (Fin dt → ℂ) → (n → ℂ) →L[ℂ] Lf I := fun θ => fderiv ℂ (fun x => U' x θ) (K θ)
  set Sθ : (Fin dt → ℂ) → (Lf I) →L[ℂ] (n → ℂ) := fun θ =>
    (W θ : (∀ i, Fin (d i) → ℂ) →L[ℂ] (n → ℂ)).comp (leafIncl (fun i : Fin m => Fin (d i) → ℂ) I)
  set Pθ : (Fin dt → ℂ) → (n → ℂ) →L[ℂ] Lf I := fun θ =>
    (leafProj (fun i : Fin m => Fin (d i) → ℂ) I).comp
      ((W θ).symm : (n → ℂ) →L[ℂ] (∀ i, Fin (d i) → ℂ))
  set Mlin : (Fin dt → ℂ) → (Lf I) →L[ℂ] Lf I := fun θ => (Lθ θ).comp (Sθ θ)
  set Q0 : (∀ i, Fin (d i) → ℂ) →L[ℂ] (∀ i, Fin (d i) → ℂ) :=
    1 - (leafIncl (fun i : Fin m => Fin (d i) → ℂ) I).comp (leafProj _ I)
  have hPS : ∀ θ y, Pθ θ (Sθ θ y) = y := fun θ y => by simp [Pθ, Sθ]
  have hPQ0 : ∀ y, leafProj (fun i : Fin m => Fin (d i) → ℂ) I (Q0 y) = 0 := fun y => by
    simp [Q0]
  -- periodicity
  have hU'sub : ∀ z θ, (fun x => U' x (θ - latt z)) = fun x => U' x θ :=
    fun z θ => funext fun x => (hUp x).sub z θ
  have hLp : ∀ z θ, Lθ (θ - latt z) = Lθ θ := fun z θ => by
    simp only [Lθ, hU'sub z θ, hKp.sub z θ]
  have hSp : ∀ z, ∀ θ ∈ strip piConj δ, Sθ (θ - latt z) = Sθ θ := fun z θ hθ => by
    simp only [Sθ, hWp z θ hθ]
  have hMp : ∀ z, ∀ θ ∈ strip piConj δ, Mlin (θ - latt z) = Mlin θ := fun z θ hθ => by
    simp only [Mlin, hLp, hSp z θ hθ]
  -- `D₁U'` is holomorphic in `θ`
  set T1 : Set ((n → ℂ) × (Fin dt → ℂ)) :=
    (Prod.snd ⁻¹' strip piConj δc) ∩ (fun p => p.1 - K p.2) ⁻¹' ball 0 r1
  have hT1o : IsOpen T1 := ContinuousOn.isOpen_inter_preimage
    (continuousOn_fst.sub ((hK.continuousOn.mono hcδ).comp continuousOn_snd fun p hp => hp))
    ((isConj_pi.isOpen_strip δc).preimage continuous_snd) isOpen_ball
  have hU'T1 : DifferentiableOn ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => U' p.1 p.2) T1 :=
    fun p hp => by
      have h2 : ‖p.1 - K p.2‖ < r1 := by simpa [T1, mem_ball_zero_iff] using hp.2
      exact (hU'at p.2 hp.1 p.1 h2).differentiableWithinAt
  have hLd : DifferentiableOn ℂ Lθ (strip piConj δc) := by
    have hD := differentiableOn_fderiv_left hT1o hU'T1
    have hmaps : MapsTo (fun θ => (K θ, θ)) (strip piConj δc) T1 := fun θ hθ =>
      ⟨hθ, by simpa [mem_ball_zero_iff] using hr1⟩
    exact hD.comp ((hK.mono hcδ).prodMk differentiableOn_id) hmaps
  -- (2) the kernel condition at the real phases, and `D₁U' = M U¹` on the strip
  have hrealM : ∀ θ, piConj θ = θ → ∃ M : (Lf I) ≃L[ℂ] Lf I,
      (M : (Lf I) →L[ℂ] Lf I) = Mlin θ ∧ Lθ θ = (M : (Lf I) →L[ℂ] Lf I).comp (Pθ θ) :=
    fun θ hθ => exists_equiv_of_ker_eq (Lθ θ) (Pθ θ) (Sθ θ) (hPS θ) (hker θ hθ)
  have hN : ∀ θ ∈ strip piConj δc, ∀ y, Lθ θ (W θ (Q0 y)) = 0 := by
    intro θ hθ y
    refine eq_zero_on_strip isConj_pi (F := fun θ => Lθ θ (W θ (Q0 y))) (δ := δc)
      (hLd.clm_apply ((hWd (Q0 y)).mono hcδ)) (fun θ' hθ' => ?_) hθ
    obtain ⟨M, -, hM⟩ := hrealM θ' hθ'
    show Lθ θ' (W θ' (Q0 y)) = 0
    rw [hM]
    simp [Pθ, hPQ0]
  have hfact : ∀ θ ∈ strip piConj δc, Lθ θ = (Mlin θ).comp (Pθ θ) := by
    intro θ hθ
    ext1 x
    set v := (W θ).symm x
    have hv : x = W θ (leafIncl (fun i : Fin m => Fin (d i) → ℂ) I (leafProj _ I v)) +
        W θ (Q0 v) := by
      rw [← map_add]; simp [Q0, v]
    conv_lhs => rw [hv]
    rw [map_add, hN θ hθ, add_zero]
    rfl
  -- (3) `M = D₁U' W ι_I` is invertible on a strip: open condition, compactness, periodicity
  have hWc : ∀ y, ContinuousOn (fun θ => W θ y) (strip piConj δ) := fun y => (hWd y).continuousOn
  have hMc : ContinuousOn Mlin (strip piConj δc) := by
    refine continuousOn_clm_apply.mpr fun y => ?_
    show ContinuousOn (fun θ => Lθ θ (W θ (leafIncl _ I y))) _
    exact hLd.continuousOn.clm_apply ((hWc _).mono hcδ)
  set O' := strip piConj δc ∩ Mlin ⁻¹' {u | IsUnit u}
  have hO' : IsOpen O' := hMc.isOpen_inter_preimage (isConj_pi.isOpen_strip δc) Units.isOpen
  have hrO' : ∀ θ, piConj θ = θ → θ ∈ O' := fun θ hθ => by
    refine ⟨hreal hδc0 θ hθ, ?_⟩
    obtain ⟨M, hM, -⟩ := hrealM θ hθ
    show IsUnit (Mlin θ)
    rw [← hM]
    exact ⟨⟨M, M.symm, by ext; simp, by ext; simp⟩, rfl⟩
  obtain ⟨δ4, hδ4, hcube4⟩ := cubePiece_subset_of_open hO' hrO'
  set δm := min δc δ4 with hδm
  have hδm0 : 0 < δm := lt_min hδc0 hδ4
  have hmc : strip (piConj (d := dt)) δm ⊆ strip piConj δc := smono (min_le_left _ _)
  have hunit : ∀ θ ∈ strip piConj δm, IsUnit (Mlin θ) := by
    intro θ hθ
    obtain ⟨z, hz, -⟩ := strip_shift_mem hδm0 hθ
    have h : IsUnit (Mlin (θ - latt z)) := (hcube4 (cubePiece_mono (min_le_right _ _) hz)).2
    rwa [hMp z θ (hcδ (hmc hθ))] at h
  classical
  set M : (Fin dt → ℂ) → (Lf I) ≃L[ℂ] Lf I := fun θ =>
    if h : IsUnit (Mlin θ) then ContinuousLinearEquiv.unitsEquiv ℂ _ h.unit
    else ContinuousLinearEquiv.refl ℂ _
  have hMcoe : ∀ θ ∈ strip piConj δm, (M θ : (Lf I) →L[ℂ] Lf I) = Mlin θ := fun θ hθ => by
    have h := hunit θ hθ
    ext1 x
    simp only [M, dif_pos h, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.unitsEquiv_apply, IsUnit.unit_spec]
  have hMinv : ∀ θ ∈ strip piConj δm,
      ((M θ).symm : (Lf I) →L[ℂ] Lf I) = Ring.inverse (Mlin θ) := fun θ hθ => by
    rw [← hMcoe θ hθ, ring_inverse_coe_equiv]
  have hMic : ContinuousOn (fun θ => ((M θ).symm : (Lf I) →L[ℂ] Lf I)) (strip piConj δm) := by
    refine ContinuousOn.congr (f := fun θ => Ring.inverse (Mlin θ)) ?_ hMinv
    intro θ hθ
    have hc : ContinuousAt Ring.inverse (Mlin θ) := by
      have := NormedRing.inverse_continuousAt (hunit θ hθ).unit
      rwa [IsUnit.unit_spec] at this
    exact ContinuousAt.comp_continuousWithinAt (f := Mlin) (g := Ring.inverse) hc
      ((hMc.mono hmc) θ hθ)
  set δ' := δm / 2 with hδ'
  have hδ'0 : 0 < δ' := half_pos hδm0
  have hcubeδ' : cubePiece (d := dt) δ' ⊆ strip piConj δm := fun θ hθ =>
    (mem_strip_pi hδm0 θ).mpr fun i => (hθ.2 i).trans_lt (half_lt_self hδm0)
  obtain ⟨Bm, hBm⟩ := (isCompact_cubePiece (d := dt) δ').exists_bound_of_continuousOn
    (hMic.mono hcubeδ')
  have hδ'm : δ' ≤ δm := half_le_self hδm0.le
  have hsubm : strip (piConj (d := dt)) δ' ⊆ strip piConj δm := smono hδ'm
  have hsubc : strip (piConj (d := dt)) δ' ⊆ strip piConj δc := hsubm.trans hmc
  have hMbound : ∀ θ ∈ strip piConj δ', ‖((M θ).symm : (Lf I) →L[ℂ] Lf I)‖ ≤ Bm := by
    intro θ hθ
    obtain ⟨z, hz, hzs⟩ := strip_shift_mem hδ'0 hθ
    rw [hMinv θ (hsubm hθ), ← hMp z θ (hcδ (hsubc hθ)), ← hMinv _ (hsubm hzs)]
    exact hBm _ hz
  -- (4) the invariance equation on the strip: identity theorem in `x`, then in `θ`
  set cU := 2 * B1 / (r1 / 2)
  set cF := 2 * BF / (rF / 2)
  set ρ := min (min (r1 / 2) (rF / 2)) (min (r2 / (|cU| + 1)) (r1 / (|cF| + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (half_pos hr1) (half_pos hrF))
    (lt_min (div_pos hr2 (by positivity)) (div_pos hr1 (by positivity)))
  have hρ1 : ρ ≤ r1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρF : ρ ≤ rF / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρU : ρ ≤ r2 / (|cU| + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ r1 / (|cF| + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmallU : ∀ θ ∈ strip piConj δc, ∀ x, ‖x - K θ‖ < ρ → ‖U' x θ‖ < r2 := by
    intro θ hθ x hx
    have hb := norm_sub_le_of_ball (f := fun x => U' x θ) (c := K θ) (B := B1) hr1
      (fun y hy => (differentiableAt_slice_left (hU'at θ hθ y (by rwa [mem_ball, dist_eq_norm] at hy)))
        |>.differentiableWithinAt)
      (fun y hy => (hT1 θ (smono hδc1 hθ) y (by rwa [mem_ball, dist_eq_norm] at hy)).2)
      (x := x) (by rw [mem_ball, dist_eq_norm]; linarith)
    rw [hU0 θ hθ, sub_zero] at hb
    exact lt_of_le_of_lt hb (mul_lt_of_lt_div_abs (norm_nonneg _) (lt_of_lt_of_le hx hρU))
  have hsmallF : ∀ θ ∈ strip piConj δc, ∀ x, ‖x - K θ‖ < ρ → ‖F x θ - K (θ + ω)‖ < r1 := by
    intro θ hθ x hx
    have hb := norm_sub_le_of_ball (f := fun x => F x θ) (c := K θ) (B := BF) hrF
      (fun y hy => (differentiableAt_slice_left (hFt θ (hcδ hθ) y (by rwa [mem_ball, dist_eq_norm] at hy)).1)
        |>.differentiableWithinAt)
      (fun y hy => (hFt θ (hcδ hθ) y (by rwa [mem_ball, dist_eq_norm] at hy)).2)
      (x := x) (by rw [mem_ball, dist_eq_norm]; linarith)
    rw [hKinv θ (hcδ hθ)] at hb
    exact lt_of_le_of_lt hb (mul_lt_of_lt_div_abs (norm_nonneg _) (lt_of_lt_of_le hx hρK))
  set G : (n → ℂ) → (Fin dt → ℂ) → Lf I := fun x θ => R' (U' x θ) θ - U' (F x θ) (θ + ω)
  have hGd : ∀ θ ∈ strip piConj δc, ∀ x, ‖x - K θ‖ < ρ →
      DifferentiableAt ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => G p.1 p.2) (x, θ) := by
    intro θ hθ x hx
    have hθω : θ + ω ∈ strip piConj δc := isConj_pi.add_mem_strip hθ hω
    have h1 : DifferentiableAt ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => R' (U' p.1 p.2) p.2) (x, θ) :=
      DifferentiableAt.comp (g := fun q : (Lf I) × (Fin dt → ℂ) => R' q.1 q.2) (x, θ)
        (hR'at θ hθ _ (hsmallU θ hθ x hx))
        ((hU'at θ hθ x (by linarith)).prodMk differentiableAt_snd)
    have h2 : DifferentiableAt ℂ
        (fun p : (n → ℂ) × (Fin dt → ℂ) => U' (F p.1 p.2) (p.2 + ω)) (x, θ) :=
      DifferentiableAt.comp (g := fun q : (n → ℂ) × (Fin dt → ℂ) => U' q.1 q.2) (x, θ)
        (hU'at _ hθω _ (hsmallF θ hθ x hx))
        ((hFt θ (hcδ hθ) x (by linarith)).1.prodMk (differentiableAt_snd.add_const ω))
    exact h1.sub h2
  have hGreal : ∀ θ, piConj θ = θ → ∀ x, ‖x - K θ‖ < ρ → G x θ = 0 := by
    intro θ hθ x hx
    have hθc := hreal hδc0 θ hθ
    have han : AnalyticOnNhd ℂ (fun x => G x θ) (ball (K θ) ρ) :=
      DifferentiableOn.analyticOnNhd_of_completeSpace
        (fun y hy => (differentiableAt_slice_left (hGd θ hθc y (by rwa [mem_ball, dist_eq_norm] at hy)))
          |>.differentiableWithinAt) isOpen_ball
    have hev : (fun x => G x θ) =ᶠ[𝓝 (K θ)] 0 :=
      (hinv θ hθ).mono fun x hx => by simp [G, hx]
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (mem_ball_self hρ0) hev (by rw [mem_ball, dist_eq_norm]; exact hx)
  have hGstrip : ∀ θ ∈ strip piConj δc, ∀ x, ‖x - K θ‖ < ρ → G x θ = 0 := by
    intro θ hθ x hx
    set y := x - K θ
    have hy : ‖y‖ < ρ := hx
    have := eq_zero_on_strip isConj_pi (F := fun θ => G (K θ + y) θ) (δ := δc)
      (fun θ' hθ' => (DifferentiableAt.comp (g := fun p : (n → ℂ) × (Fin dt → ℂ) => G p.1 p.2)
        (f := fun θ => (K θ + y, θ)) θ'
        (hGd θ' hθ' (K θ' + y) (by simpa using hy))
        (((hKat θ' (hcδ hθ')).add_const y).prodMk differentiableAt_id)).differentiableWithinAt)
      (fun θ' hθ' => hGreal θ' hθ' _ (by simpa using hy)) hθ
    simpa [y] using this
  have hinvS : ∀ θ ∈ strip piConj δc, ∀ᶠ x in 𝓝 (K θ), R' (U' x θ) θ = U' (F x θ) (θ + ω) := by
    intro θ hθ
    filter_upwards [ball_mem_nhds (K θ) hρ0] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    exact sub_eq_zero.mp (hGstrip θ hθ x hx)
  -- part 3 on the strip of width `δ'`
  set r' := min r1 r2
  set B' := max B1 (max B2 Bm)
  have hderiv : ∀ θ ∈ strip piConj δ', HasFDerivAt (fun x => U' x θ)
      ((M θ : (Lf I) →L[ℂ] Lf I).comp (Pθ θ)) (K θ) := fun θ hθ => by
    rw [hMcoe θ (hsubm hθ), ← hfact θ (hsubc hθ)]
    exact (differentiableAt_slice_left (hU'at θ (hsubc hθ) (K θ) (by simpa using hr1))).hasFDerivAt
  refine ⟨δ', hδ'0, M, B', hderiv, hU δ' hδ'0 (hδ'm.trans ((min_le_left _ _).trans
    (hδc1.trans hδ1δ))) U' R' M r' B' (lt_min hr1 hr2) ?_ ?_ ?_ ?_ ?_ ?_ hderiv ?_⟩
  · intro θ hθ x hx
    exact hU'at θ (hsubc hθ) x (hx.trans_le (min_le_left _ _))
  · intro θ hθ x hx
    exact ((hT1 θ (smono hδc1 (hsubc hθ)) x (hx.trans_le (min_le_left _ _))).2).trans
      (le_max_left _ _)
  · rintro ⟨w, θ⟩ ⟨hw, hθ⟩
    exact (hR'at θ (hsubc hθ) w
      ((mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _))).differentiableWithinAt
  · intro θ hθ w hw
    have hw' : ‖w - 0‖ < r2 := by rw [sub_zero]; exact hw.trans_le (min_le_right _ _)
    exact (hT2 θ (smono hδc2 (hsubc hθ)) w hw').2.trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun θ hθ => hU0 θ (hsubc hθ)
  · exact fun θ hθ => hinvS θ (hsubc hθ)
  · intro θ hθ
    exact (hMbound θ hθ).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Theorem 7 on the torus, with part 3 as in the paper.** This is `Thm6FullStatement`
(`theorem6_torus`) with the additional conclusion `Thm6TorusUnique` for the same `U`: part 3
for other solutions that are periodic and holomorphic near the real torus, without bounds,
and with the paper's kernel condition. -/
def Thm6TorusStatement (ω : Fin dt → ℂ) (F : (n → ℂ) → (Fin dt → ℂ) → (n → ℂ))
    (K : (Fin dt → ℂ) → (n → ℂ)) (P : Fin m → (Fin dt → ℂ) → Matrix n n ℂ)
    (V : ∀ i, (Fin dt → ℂ) → Matrix n (Fin (d i)) ℂ) (α β : Fin m → ℝ) (I : Finset (Fin m))
    (σ : ℕ) (δ₀ : ℝ) : Prop :=
  ∃ (δ : ℝ) (W : ∀ i, (Fin dt → ℂ) → Matrix n (Fin (d i)) ℂ)
    (Wq : (Fin dt → ℂ) → (∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ)),
    0 < δ ∧ δ ≤ δ₀ ∧ Prop4Concl piConj ω δ (torusA F K) P V W ∧
    (∀ θ ∈ strip piConj δ, ∀ y, Wq θ y = ∑ i, W i θ *ᵥ y i) ∧
    (∃ (δ' ρ ρ' MU : ℝ) (U : (n → ℂ) → (Fin dt → ℂ) → Lf I)
      (c : ∀ j : ℕ, (Fin dt → ℂ) → ContinuousMultilinearMap ℂ (fun _ : Fin j => Lf I) (Lf I)),
      0 < δ' ∧ δ' ≤ δ ∧
      Thm6OrigSol (Xb := fun i => Fin (d i) → ℂ) (strip piConj δ') ω F K Wq
        (fun i θ => matCLM (prop4Lam ω (torusA F K) P W i θ)) I σ ρ ρ' MU U c ∧
      RSimplest α β I σ (strip piConj δ') c ∧
      (∀ z : Fin dt → ℤ, Thm6OrigSymConcl (Xb := fun i => Fin (d i) → ℂ) (strip piConj δ') K I ρ'
        (· + latt z) (LinearIsometryEquiv.refl ℝ _) (fun i => LinearIsometryEquiv.refl ℝ _) U c) ∧
      (TorusReal F K → Thm6OrigSymConcl (Xb := fun i => Fin (d i) → ℂ) (strip piConj δ') K I ρ'
        piConj (conjVec n) (fun i => conjVec (Fin (d i))) U c) ∧
      (∀ δ'', 0 < δ'' → δ'' ≤ δ' → Thm6OrigUnique (strip piConj δ'') ω F K Wq I U) ∧
      Thm6TorusUnique ω F K Wq I U)

/-- **Theorem 7 for real analytic data on the torus, including part 3 without bounds.** -/
theorem theorem6_torus_unique {Q Nd : Fin (m + 1) → (Fin dt → ℂ) → Matrix n n ℂ}
    {V : ∀ i : Fin m, (Fin dt → ℂ) → Matrix n (Fin (d i)) ℂ} {α β : Fin m → ℝ} {amin bm : ℝ}
    (H : Thm6TorusHyp ω F K Q Nd V α β I amin bm) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ P : Fin m → (Fin dt → ℂ) → Matrix n n ℂ,
      (∀ i θ, piConj θ = θ → P i θ = Q i.succ θ - Q i.castSucc θ) ∧
      Thm6TorusStatement ω F K P V α β I ⌊beth amin bm⌋₊ δ₀ := by
  obtain ⟨r, MF, δ₀, HS⟩ := H.toSpec
  obtain ⟨P, hP, δ, W, Wq, hδ, hδδ₀, hP4, hWq, hO, hre, hpe⟩ := theorem6_spectral HS
  have hper : ∀ z, Thm6OrigSym (Xb := fun i => Fin (d i) → ℂ) piConj ω δ F K Wq
      (fun i θ => matCLM (prop4Lam ω (torusA F K) P W i θ)) r (· + latt z) (RingHom.id ℂ)
      (LinearIsometryEquiv.refl ℝ _) (fun i => LinearIsometryEquiv.refl ℝ _) := fun z =>
    hpe (latt z) (latt_real z) (H.projPeriodic hP z)
  have hreal : TorusReal F K → Thm6OrigSym (Xb := fun i => Fin (d i) → ℂ) piConj ω δ F K Wq
      (fun i θ => matCLM (prop4Lam ω (torusA F K) P W i θ)) r piConj (starRingEnd ℂ) (conjVec n)
      (fun i => conjVec (Fin (d i))) := fun hR =>
    hre (H.projReal hR HS.δ₀_pos HS.r_pos HS.K_holo HS.F_holo hP)
  obtain ⟨δ', ρ, ρ', MU, U, c, hδ', hδ'δ, hSol, hR, hsym, hU⟩ := hO
  have smono : ∀ {a b : ℝ}, a ≤ b → strip (piConj (d := dt)) a ⊆ strip piConj b :=
    fun hab _ h => lt_of_lt_of_le h hab
  have hs0 : strip (piConj (d := dt)) δ' ⊆ strip piConj δ₀ := smono (hδ'δ.trans hδδ₀)
  have hsδ : strip (piConj (d := dt)) δ' ⊆ strip piConj δ := smono hδ'δ
  have hKat : ∀ θ ∈ strip piConj δ₀, DifferentiableAt ℂ K θ := fun θ hθ =>
    (HS.K_holo θ hθ).differentiableAt ((isConj_pi.isOpen_strip δ₀).mem_nhds hθ)
  -- the torus is invariant on the strip (identity theorem)
  have hKinv : ∀ θ ∈ strip piConj δ₀, F (K θ) θ = K (θ + ω) := by
    intro θ hθ
    have := eq_zero_on_strip isConj_pi (F := fun θ => F (K θ) θ - K (θ + ω)) (δ := δ₀)
      (fun θ' hθ' => (((DifferentiableAt.comp (g := fun p : (n → ℂ) × (Fin dt → ℂ) => F p.1 p.2)
        (f := fun θ => (K θ, θ)) θ' (HS.F_holo θ' hθ' (K θ') (by simpa using HS.r_pos))
        ((hKat θ' hθ').prodMk differentiableAt_id)).sub
        ((hKat _ (isConj_pi.add_mem_strip hθ' H.omega)).comp θ'
          (differentiableAt_id.add_const ω))).differentiableWithinAt))
      (fun θ' hθ' => by simp [H.K_inv θ' hθ']) hθ
    exact sub_eq_zero.mp this
  have hWp : ∀ z, ∀ θ ∈ strip piConj δ', Wq (θ - latt z) = Wq θ := fun z θ hθ => by
    have hθ' : θ - latt z ∈ strip piConj δ := isConj_pi.sub_mem_strip (hsδ hθ) (latt_real z)
    refine ContinuousLinearEquiv.ext (funext fun y => ?_)
    rw [hWq _ hθ', hWq _ (hsδ hθ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP4.W_pointwise i _ hθ' _ (hsδ hθ) ((H.V_per i).sub z θ)]
  have hWd : ∀ y, DifferentiableOn ℂ (fun θ => Wq θ y) (strip piConj δ') := fun y => by
    refine DifferentiableOn.congr (f := fun θ => ∑ i, W i θ *ᵥ y i) ?_
      fun θ hθ => hWq θ (hsδ hθ) y
    refine DifferentiableOn.fun_sum fun i _ => ?_
    refine differentiableOn_pi.mpr fun a => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableOn.fun_sum fun b _ =>
      (((hP4.W_hol i).1 a b).mono hsδ).mul_const _
  have hTU : Thm6TorusUnique ω F K Wq I U :=
    thm6TorusUnique_of_strips H.omega hδ' H.K_per (HS.K_holo.mono hs0) H.F_per HS.r_pos
      (fun θ hθ x hx => ⟨HS.F_holo θ (hs0 hθ) x hx, HS.F_bound θ (hs0 hθ) x hx⟩)
      (fun θ hθ => hKinv θ (hs0 hθ)) hWp hWd fun δ'' h0 hle => hU δ'' h0 hle
  exact ⟨δ₀, HS.δ₀_pos, P, hP, δ, W, Wq, hδ, hδδ₀, hP4, hWq,
    ⟨δ', ρ, ρ', MU, U, c, hδ', hδ'δ, hSol, hR, fun z => hsym _ _ _ _ (hper z),
      fun hR' => hsym _ _ _ _ (hreal hR'), hU, hTU⟩⟩

end Torus

end QPFoliation

/-- Theorem 7 applied to the torus example of `Thm6TorusConsistent.lean`. -/
theorem theorem6_torus_example :
    ∃ δ₀ r : ℝ, 0 < δ₀ ∧ 0 < r ∧ ∃ P : Fin 2 → (Fin 1 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i θ, QPFoliation.piConj θ = θ →
        P i θ = QPFoliation.TorusExample.Q i.succ θ - QPFoliation.TorusExample.Q i.castSucc θ) ∧
      QPFoliation.Thm6FullStatement (d := fun _ : Fin 2 => 1) QPFoliation.piConj
        (fun _ : Fin 1 => (1 : ℂ)) QPFoliation.TorusExample.F QPFoliation.TorusExample.K
        (QPFoliation.torusA QPFoliation.TorusExample.F QPFoliation.TorusExample.K) P
        QPFoliation.TorusExample.V QPFoliation.Thm6SpecExample.lam
        QPFoliation.Thm6SpecExample.lam ({0} : Finset (Fin 2))
        ⌊QPFoliation.beth (1 / 5) (1 / 2)⌋₊ δ₀ r ∧
      (∀ z, QPFoliation.ProjPeriodic QPFoliation.piConj δ₀ QPFoliation.TorusExample.F
        QPFoliation.TorusExample.K
        (QPFoliation.torusA QPFoliation.TorusExample.F QPFoliation.TorusExample.K) P
        QPFoliation.TorusExample.V (QPFoliation.latt z)) ∧
      (QPFoliation.TorusReal QPFoliation.TorusExample.F QPFoliation.TorusExample.K →
        QPFoliation.ProjReal QPFoliation.piConj δ₀ r QPFoliation.TorusExample.F
          QPFoliation.TorusExample.K
          (QPFoliation.torusA QPFoliation.TorusExample.F QPFoliation.TorusExample.K) P) :=
  QPFoliation.theorem6_torus QPFoliation.thm6TorusHyp_consistent

/-- The torus example is real (`F(x,θ) = (x₀/5 + x₁², x₁/2)`, `K = 0`), so the realness clauses
of `theorem6_torus` and `theorem6_torus_unique` apply to it. -/
theorem torusExample_real :
    QPFoliation.TorusReal QPFoliation.TorusExample.F QPFoliation.TorusExample.K := by
  refine ⟨fun x θ hx _ => ?_, fun θ _ => by
    funext a; simp [QPFoliation.TorusExample.K, QPFoliation.conjVec_apply]⟩
  have h0 : starRingEnd ℂ (x 0) = x 0 := by
    have := congrFun hx 0; rwa [QPFoliation.conjVec_apply] at this
  have h1 : starRingEnd ℂ (x 1) = x 1 := by
    have := congrFun hx 1; rwa [QPFoliation.conjVec_apply] at this
  funext a
  fin_cases a <;>
    simp [QPFoliation.conjVec_apply, QPFoliation.TorusExample.F, QPFoliation.Thm6SpecExample.F,
      h0, h1, map_ofNat]

/-- `theorem6_torus_unique` applied to the example of `Thm6TorusConsistent.lean`. -/
theorem theorem6_torus_unique_example :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ P : Fin 2 → (Fin 1 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i θ, QPFoliation.piConj θ = θ →
        P i θ = QPFoliation.TorusExample.Q i.succ θ - QPFoliation.TorusExample.Q i.castSucc θ) ∧
      QPFoliation.Thm6TorusStatement (d := fun _ : Fin 2 => 1) (fun _ : Fin 1 => (1 : ℂ))
        QPFoliation.TorusExample.F QPFoliation.TorusExample.K P QPFoliation.TorusExample.V
        QPFoliation.Thm6SpecExample.lam QPFoliation.Thm6SpecExample.lam ({0} : Finset (Fin 2))
        ⌊QPFoliation.beth (1 / 5) (1 / 2)⌋₊ δ₀ :=
  QPFoliation.theorem6_torus_unique QPFoliation.thm6TorusHyp_consistent

#print axioms QPFoliation.thm6TorusUnique_of_strips
#print axioms QPFoliation.theorem6_torus_unique
#print axioms theorem6_torus_unique_example
#print axioms theorem6_torus_example
#print axioms torusExample_real
