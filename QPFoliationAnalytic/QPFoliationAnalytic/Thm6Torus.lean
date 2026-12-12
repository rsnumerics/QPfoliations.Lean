import QPFoliationAnalytic.TorusCompact
import QPFoliationAnalytic.Thm6SpecMain
import QPFoliationAnalytic.Thm6Resolvent

/-!
# Theorem 7 on the torus: compactness

`Thm6TorusHyp` states the hypotheses of Theorem 7 as in the paper, for real analytic data on the
torus `𝕋^d`: the phases are `θ ∈ ℂ^d` with the componentwise conjugation; `F`, `K` and the
frames `V_i` are periodic under `2πℤ^d` and holomorphic on *some* open neighbourhood of the real
phases (of the real torus `{(K θ, θ)}` for `F`); the frames are linearly independent at every
real phase; the linearisation is `A(θ) = D₁F(K(θ),θ)` (`torusA`), not an input.

`Thm6TorusHyp.toSpec` derives `Thm6SpecHyp` by compactness of the torus: the strip width `δ₀`,
the radius `r` of the neighbourhood of the torus, the bounds `MF`, the holomorphy and the bounds
of `A` on a strip, and the uniform linear independence of the frames (`V_indep`) are all
constructed. The spectral hypothesis is the paper's: every rate in a gap of `⋃ [α_i, β_i]` has
an exponential dichotomy (Definition 1), with its own projection and constants; that the
projection is the same for all rates of a gap is derived (`dich_of_resolvent`).
`theorem6_torus` is Theorem 7 under these hypotheses.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Metric Filter Topology Matrix

variable {dt : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- The linearisation along the torus, `A(θ) = D₁F(K(θ),θ)`, as a matrix. -/
noncomputable def torusA (F : (n → ℂ) → (Fin dt → ℂ) → (n → ℂ)) (K : (Fin dt → ℂ) → (n → ℂ))
    (θ : Fin dt → ℂ) : Matrix n n ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (fun x => F x θ) (K θ) : (n → ℂ) →ₗ[ℂ] (n → ℂ))

theorem matCLM_toMatrix' (L : (n → ℂ) →L[ℂ] (n → ℂ)) :
    matCLM (LinearMap.toMatrix' (L : (n → ℂ) →ₗ[ℂ] (n → ℂ))) = L := by
  ext1 v
  rw [proj_matCLM_apply, LinearMap.toMatrix'_mulVec]
  rfl

/-- A periodic matrix function holomorphic near the real points is `Prop4Hol` on a strip. -/
theorem torus_prop4Hol {a b : Type*} [Fintype a] [Fintype b] {M : (Fin dt → ℂ) → Matrix a b ℂ}
    (hp : TorusPeriodic M) {O : Set (Fin dt → ℂ)} (hO : IsOpen O)
    (hr : ∀ θ, piConj θ = θ → θ ∈ O)
    (hM : ∀ i j, DifferentiableOn ℂ (fun θ => M θ i j) O) :
    ∃ δ, 0 < δ ∧ Prop4Hol (strip piConj δ) M := by
  set f : (Fin dt → ℂ) → a → b → ℂ := fun θ i j => M θ i j with hf
  have hfp : TorusPeriodic f := fun z θ => by
    show (fun i j => M (θ + latt z) i j) = fun i j => M θ i j
    rw [hp z θ]
  have hfd : DifferentiableOn ℂ f O :=
    differentiableOn_pi.mpr fun i => differentiableOn_pi.mpr fun j => hM i j
  obtain ⟨δ, hδ, hd, B, hB⟩ := torus_holo_bounded hfp hO hr hfd
  refine ⟨δ, hδ, fun i j => ?_, B, fun θ hθ i j => ?_⟩
  · exact differentiableOn_pi.mp (differentiableOn_pi.mp hd i) j
  · exact (norm_le_pi_norm (f θ i) j).trans ((norm_le_pi_norm (f θ) i).trans (hB θ hθ))

theorem strip_pi_real_mem {δ : ℝ} (hδ : 0 < δ) {θ : Fin dt → ℂ} (h : piConj θ = θ) :
    θ ∈ strip piConj δ :=
  IsConj.real_mem_strip hδ h

/-- **The neighbourhood of the torus.** If `F` is holomorphic on an open set containing the real
torus `{(K θ, θ) : θ real}` and `F`, `K` are periodic, then for some `δ, r > 0` the function `F`
is holomorphic and bounded on `{(x, θ) : θ ∈ strip δ, ‖x - K θ‖ < r}`. -/
theorem torus_F_nbhd {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ProperSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {F : Z → (Fin dt → ℂ) → Y}
    {K : (Fin dt → ℂ) → Z}
    (hKp : TorusPeriodic K) (hFp : ∀ x, TorusPeriodic (F x)) {δK : ℝ} (hδK : 0 < δK)
    (hK : DifferentiableOn ℂ K (strip piConj δK)) {UF : Set (Z × (Fin dt → ℂ))}
    (hUF : IsOpen UF) (hG : ∀ θ, piConj θ = θ → (K θ, θ) ∈ UF)
    (hF : DifferentiableOn ℂ (fun p : Z × (Fin dt → ℂ) => F p.1 p.2) UF) :
    ∃ δ r MF : ℝ, 0 < δ ∧ δ ≤ δK ∧ 0 < r ∧ ∀ θ ∈ strip piConj δ, ∀ x, ‖x - K θ‖ < r →
      DifferentiableAt ℂ (fun p : Z × (Fin dt → ℂ) => F p.1 p.2) (x, θ) ∧
      ‖F x θ‖ ≤ MF := by
  set δ1 := δK / 2 with hδ1
  have hδ1 : 0 < δ1 := half_pos hδK
  have hcs : cubePiece (d := dt) δ1 ⊆ strip piConj δK := fun θ hθ =>
    (mem_strip_pi hδK θ).mpr fun i => (hθ.2 i).trans_lt (half_lt_self hδK)
  have Kc : ContinuousOn K (cubePiece (d := dt) δ1) := hK.continuousOn.mono hcs
  set G0 := (fun θ => (K θ, θ)) '' cubePiece (d := dt) 0 with hG0
  have hG0c : IsCompact G0 := (isCompact_cubePiece 0).image_of_continuousOn
    ((Kc.mono (cubePiece_mono hδ1.le)).prodMk continuousOn_id)
  have hG0U : G0 ⊆ UF := by
    rintro _ ⟨θ, hθ, rfl⟩; exact hG θ (cube_zero_real hθ)
  obtain ⟨ε, hε, hsub⟩ := hG0c.exists_thickening_subset_open hUF hG0U
  set C := cthickening (ε / 2) G0 with hC
  have hCU : C ⊆ UF := (cthickening_subset_thickening' hε (half_lt_self hε) G0).trans hsub
  obtain ⟨B, hB⟩ := hG0c.cthickening.exists_bound_of_continuousOn
    (hF.continuousOn.mono hCU)
  obtain ⟨η, hη, hηK⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_cubePiece δ1).uniformContinuousOn_of_continuous Kc) (ε / 4) (by positivity)
  set δ := min δ1 (min η (ε / 2)) with hδ
  have hδ0 : 0 < δ := lt_min hδ1 (lt_min hη (half_pos hε))
  refine ⟨δ, ε / 4, B, hδ0, (min_le_left _ _).trans (half_le_self hδK.le), by positivity,
    fun θ hθ x hx => ?_⟩
  obtain ⟨z, hz, hzs⟩ := strip_shift_mem hδ0 hθ
  set θ' := θ - latt z with hθ'
  have hθ'1 : θ' ∈ cubePiece δ1 := cubePiece_mono (min_le_left _ _) hz
  have hr' : rePi θ' ∈ cubePiece δ1 := cubePiece_mono hδ1.le (rePi_mem_cube hz)
  have hdist : ‖θ' - rePi θ'‖ < δ := by
    refine (pi_norm_lt_iff hδ0).mpr fun i => ?_
    have e : (θ' - rePi θ') i = ((θ' i).im : ℂ) * Complex.I := by
      simp only [Pi.sub_apply, rePi]
      apply Complex.ext <;> simp
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (mem_strip_pi hδ0 θ').mp hzs i
  have hKd : ‖K θ' - K (rePi θ')‖ < ε / 4 := by
    have := hηK θ' hθ'1 (rePi θ') hr' (by
      rw [dist_eq_norm]; exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [dist_eq_norm] at this
  have hKθ : K θ' = K θ := hKp.sub z θ
  have hmem : (x, θ') ∈ C := by
    refine mem_cthickening_of_dist_le (x, θ') (K (rePi θ'), rePi θ') _ G0
      ⟨rePi θ', rePi_mem_cube hz, rfl⟩ ?_
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    refine max_le ?_ (hdist.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc ‖x - K (rePi θ')‖ = ‖(x - K θ') + (K θ' - K (rePi θ'))‖ := by abel_nf
      _ ≤ ‖x - K θ'‖ + ‖K θ' - K (rePi θ')‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := by
        have hx' : ‖x - K θ'‖ < ε / 4 := by rw [hKθ]; exact hx
        linarith
      _ = ε / 2 := by ring
  have hd' : DifferentiableAt ℂ (fun p : Z × (Fin dt → ℂ) => F p.1 p.2) (x, θ') :=
    (hF _ (hCU hmem)).differentiableAt (hUF.mem_nhds (hCU hmem))
  refine ⟨?_, ?_⟩
  · have hin : DifferentiableAt ℂ
        (fun p : Z × (Fin dt → ℂ) => (p.1, p.2 - latt z)) (x, θ) :=
      differentiableAt_fst.prodMk (differentiableAt_snd.sub_const _)
    have hcomp := DifferentiableAt.comp (x, θ) (g := fun p : Z × (Fin dt → ℂ) => F p.1 p.2)
      hd' hin
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    exact ((hFp p.1).sub z p.2).symm
  · have hb : ‖F x θ'‖ ≤ B := hB (x, θ') hmem
    rw [hθ', (hFp x).sub z θ] at hb
    exact hb

/-- **Theorem 7 on the torus (hypotheses).** -/
structure Thm6TorusHyp {m : ℕ} {d : Fin m → ℕ} (ω : Fin dt → ℂ)
    (F : (n → ℂ) → (Fin dt → ℂ) → (n → ℂ)) (K : (Fin dt → ℂ) → (n → ℂ))
    (Q Nd : Fin (m + 1) → (Fin dt → ℂ) → Matrix n n ℂ)
    (V : ∀ i : Fin m, (Fin dt → ℂ) → Matrix n (Fin (d i)) ℂ)
    (α β : Fin m → ℝ) (I : Finset (Fin m)) (amin bm : ℝ) : Prop where
  /-- the rotation vector is real -/
  omega : piConj ω = ω
  /-- real analyticity on the torus: periodic, holomorphic near the real phases -/
  K_per : TorusPeriodic K
  K_an : ∃ O, IsOpen O ∧ (∀ θ, piConj θ = θ → θ ∈ O) ∧ DifferentiableOn ℂ K O
  F_per : ∀ x, TorusPeriodic (F x)
  F_an : ∃ UF : Set ((n → ℂ) × (Fin dt → ℂ)), IsOpen UF ∧
    (∀ θ, piConj θ = θ → (K θ, θ) ∈ UF) ∧ DifferentiableOn ℂ (fun p => F p.1 p.2) UF
  V_per : ∀ i, TorusPeriodic (V i)
  V_an : ∀ i, ∃ O, IsOpen O ∧ (∀ θ, piConj θ = θ → θ ∈ O) ∧
    ∀ a b, DifferentiableOn ℂ (fun θ => V i θ a b) O
  /-- the torus is invariant (real phases) -/
  K_inv : ∀ θ, piConj θ = θ → F (K θ) θ = K (θ + ω)
  α_nonneg : ∀ i, 0 ≤ α i
  α_le_β : ∀ i, α i ≤ β i
  β_le : ∀ i, β i ≤ bm
  bm_lt_one : bm < 1
  amin_pos : 0 < amin
  amin_le : ∀ i ∈ I, amin ≤ α i
  amin_attained : ∃ i ∈ I, α i = amin
  I_proper : ∃ i, i ∉ I
  gap : ∀ i j : Fin m, i.succ = j.castSucc → β i < α j
  Q_zero : ∀ θ, piConj θ = θ → Q 0 θ = 0
  Q_last : ∀ θ, piConj θ = θ → Q (Fin.last m) θ = 1
  /-- the spectrum of the linearisation `A = D₁F(K(θ),θ)` lies in `⋃ [α_i, β_i]`: every rate
  `r > 0` in a gap is in the resolvent set, i.e. has an exponential dichotomy in the sense of
  the paper's Definition 1 (`DichAt`: some projection, constant and rates `r₋ < r < r₊`) -/
  res : ∀ g : Fin (m + 1), ∀ r ∈ gapSet α β g, ∃ P N, DichAt (realShift (isConj_pi (d := dt)) omega)
    (fun θ : realPts (piConj (d := dt)) => specR (torusA F K θ)) r P N
  /-- `Q g` (the paper's `P_g^{ED}`) and `Nd g` are the projection and the inverse along its
  kernel of a dichotomy at some rate of the gap `g` -/
  Q_dich : ∀ g : Fin (m + 1), (∀ i : Fin m, g = i.castSucc → 0 < α i) →
    ∃ r ∈ gapSet α β g, DichAt (realShift (isConj_pi (d := dt)) omega)
      (fun θ : realPts (piConj (d := dt)) => specR (torusA F K θ)) r
      (fun θ : realPts (piConj (d := dt)) => specR (Q g θ))
      (fun θ : realPts (piConj (d := dt)) => specR (Nd g θ))
  /-- (H2): frames real at the real phases, … -/
  V_real : ∀ i θ, piConj θ = θ → ∀ a b, star (V i θ a b) = V i θ a b
  /-- … with columns in `rng P_i`, … -/
  PV : ∀ i θ, piConj θ = θ → (Q i.succ θ - Q i.castSucc θ) * V i θ = V i θ
  /-- … spanning `rng P_i`, … -/
  V_range : ∀ i θ, piConj θ = θ →
    ∃ L : Matrix (Fin (d i)) n ℂ, Q i.succ θ - Q i.castSucc θ = V i θ * L
  /-- … and linearly independent at every real phase (no uniform constant). -/
  V_inj : ∀ i θ, piConj θ = θ → ∀ c : Fin (d i) → ℂ, V i θ *ᵥ c = 0 → c = 0
  nonres : ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ beth amin bm → ∀ i0 ∈ I, ∀ i : Fin j → Fin m,
    (∃ s, i s ∉ I) → NonResonant α β i0 i

namespace Thm6TorusHyp

variable {m : ℕ} {d : Fin m → ℕ} {ω : Fin dt → ℂ} {F : (n → ℂ) → (Fin dt → ℂ) → (n → ℂ)}
  {K : (Fin dt → ℂ) → (n → ℂ)} {Q Nd : Fin (m + 1) → (Fin dt → ℂ) → Matrix n n ℂ}
  {V : ∀ i : Fin m, (Fin dt → ℂ) → Matrix n (Fin (d i)) ℂ} {α β : Fin m → ℝ}
  {I : Finset (Fin m)} {amin bm : ℝ}

/-- **Compactness of the torus.** The hypotheses on the torus imply the hypotheses of Theorem 7
on a strip, with all widths, radii, bounds and the uniform independence of the frames
constructed. -/
theorem toSpec (H : Thm6TorusHyp ω F K Q Nd V α β I amin bm) :
    ∃ r MF δ₀ : ℝ, Thm6SpecHyp piConj ω F K (torusA F K) Q Nd V α β I amin bm r MF δ₀ := by
  have hc := isConj_pi (d := dt)
  -- the torus `K`
  obtain ⟨OK, hOK, hrK, hK⟩ := H.K_an
  obtain ⟨δK, hδK, hKd, BK, hBK⟩ := torus_holo_bounded H.K_per hOK hrK hK
  -- the map `F` near the torus
  obtain ⟨UF, hUF, hG, hF⟩ := H.F_an
  obtain ⟨δF, r, BF, hδF, hδFK, hr, hFnb⟩ := torus_F_nbhd H.K_per H.F_per hδK hKd hUF hG hF
  have hsubF : strip (piConj (d := dt)) δF ⊆ strip piConj δK := fun _ h => lt_of_lt_of_le h hδFK
  -- the linearisation `A = D₁F(K,θ)`
  set W : Set ((n → ℂ) × (Fin dt → ℂ)) :=
    (univ ×ˢ strip piConj δF) ∩ (fun p => ‖p.1 - K p.2‖) ⁻¹' Iio r with hW
  have hWo : IsOpen W := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_univ.prod (hc.isOpen_strip δF)) isOpen_Iio
    refine continuous_norm.comp_continuousOn (continuous_fst.continuousOn.sub ?_)
    exact (hKd.continuousOn.mono hsubF).comp continuous_snd.continuousOn fun p hp => hp.2
  have hFW : DifferentiableOn ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => F p.1 p.2) W :=
    fun p hp => (hFnb p.2 hp.1.2 p.1 hp.2).1.differentiableWithinAt
  have hAd : ∀ a b, DifferentiableOn ℂ (fun θ => torusA F K θ a b) (strip piConj δF) := by
    have h1 := differentiableOn_fderiv_left hWo hFW
    have hmaps : MapsTo (fun θ => (K θ, θ)) (strip piConj δF) W := fun θ hθ =>
      ⟨⟨mem_univ _, hθ⟩, by simp [hr]⟩
    have h2 : DifferentiableOn ℂ (fun θ => fderiv ℂ (fun x => F x θ) (K θ)) (strip piConj δF) :=
      h1.comp ((hKd.mono hsubF).prodMk differentiableOn_id) hmaps
    intro a b
    simp only [torusA, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    exact differentiableOn_pi.mp (h2.clm_apply (differentiableOn_const _)) a
  have hAp : TorusPeriodic (torusA F K) := fun z θ => by
    simp only [torusA, H.K_per z θ, H.F_per _ z θ]
  obtain ⟨δA, hδA, hAhol⟩ := torus_prop4Hol hAp (hc.isOpen_strip δF)
    (fun θ h => strip_pi_real_mem hδF h) hAd
  -- the frames
  have hVex : ∀ i, ∃ δ, 0 < δ ∧ Prop4Hol (strip piConj δ) (V i) := fun i => by
    obtain ⟨O, hO, hrO, hV⟩ := H.V_an i
    exact torus_prop4Hol (H.V_per i) hO hrO hV
  choose δV hδV hVhol using hVex
  -- a common strip
  obtain ⟨δ₀, hδ₀, -, hδ₀V⟩ := real_common_width (ι := Fin m) (lt_min hδF hδA)
    (Q := fun i δ => δ ≤ δV i)
    (fun i => ⟨min (min δF δA) (δV i), lt_min (lt_min hδF hδA) (hδV i), min_le_left _ _,
      min_le_right _ _⟩)
    (fun i δ δ' h _ h' => h'.trans h)
  set δ₁ := min δ₀ (min δF δA) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ₀ (lt_min hδF hδA)
  have hs : ∀ δ', δ₁ ≤ δ' → strip (piConj (d := dt)) δ₁ ⊆ strip piConj δ' := fun _ h _ hθ =>
    lt_of_lt_of_le hθ h
  have h1F : δ₁ ≤ δF := (min_le_right _ _).trans (min_le_left _ _)
  have h1A : δ₁ ≤ δA := (min_le_right _ _).trans (min_le_right _ _)
  have h1V : ∀ i, δ₁ ≤ δV i := fun i => (min_le_left _ _).trans (hδ₀V i)
  have h1K : δ₁ ≤ δK := h1F.trans hδFK
  refine ⟨r, max BK BF, δ₁, ?_⟩
  exact
    { isConj := hc
      omega := H.omega
      δ₀_pos := hδ₁0
      A_hol := hAhol.mono (hs _ h1A)
      r_pos := hr
      K_holo := hKd.mono (hs _ h1K)
      K_bound := fun θ hθ => (hBK θ (hs _ h1K hθ)).trans (le_max_left _ _)
      F_holo := fun θ hθ x hx => (hFnb θ (hs _ h1F hθ) x hx).1
      F_bound := fun θ hθ x hx => (hFnb θ (hs _ h1F hθ) x hx).2.trans (le_max_right _ _)
      K_inv := H.K_inv
      F_deriv := fun θ hθ => by
        have hd := (hFnb θ (strip_pi_real_mem hδF hθ) (K θ) (by simp [hr])).1
        have hx : DifferentiableAt ℂ (fun x => F x θ) (K θ) :=
          hd.comp (K θ) (f := fun x : n → ℂ => (x, θ)) (by fun_prop)
        rw [torusA, matCLM_toMatrix']
        exact hx.hasFDerivAt
      α_nonneg := H.α_nonneg
      α_le_β := H.α_le_β
      β_le := H.β_le
      bm_lt_one := H.bm_lt_one
      amin_pos := H.amin_pos
      amin_le := H.amin_le
      amin_attained := H.amin_attained
      I_proper := H.I_proper
      gap := H.gap
      Q_zero := H.Q_zero
      Q_last := H.Q_last
      dich := dich_of_resolvent _ _ α β H.gap _ _ H.res H.Q_dich
      V_hol := fun i => (hVhol i).mono (hs _ (h1V i))
      V_real := H.V_real
      PV := H.PV
      V_range := H.V_range
      V_indep := fun i => by
        obtain ⟨O, hO, hrO, hV⟩ := H.V_an i
        exact torus_uniform_indep (H.V_per i)
          (continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
            (hV a b).continuousOn.mono fun θ h => hrO θ (cube_zero_real h)) (H.V_inj i)
      nonres := H.nonres }

end Thm6TorusHyp

variable {m : ℕ} {d : Fin m → ℕ} {ω : Fin dt → ℂ} {F : (n → ℂ) → (Fin dt → ℂ) → (n → ℂ)}
  {K : (Fin dt → ℂ) → (n → ℂ)} {Q Nd : Fin (m + 1) → (Fin dt → ℂ) → Matrix n n ℂ}
  {V : ∀ i : Fin m, (Fin dt → ℂ) → Matrix n (Fin (d i)) ℂ} {α β : Fin m → ℝ}
  {I : Finset (Fin m)} {amin bm : ℝ}

end QPFoliation

