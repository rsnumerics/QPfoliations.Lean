import QPFoliationAnalytic.StripDichotomyMain

/-!
# Compactness of the torus

The phases are `θ ∈ ℂ^d` with the componentwise conjugation `piConj`, and functions on the torus
`𝕋^d = ℝ^d / 2πℤ^d` are functions periodic under the lattice `2πℤ^d` (`TorusPeriodic`). Real
analytic data on the torus are, as in the paper, periodic functions that are holomorphic on some
open neighbourhood of the real points.

Everything uses compactness of the fundamental domain `[0,2π]^d` and of the closed pieces
`cubePiece δ = {θ | Re θ ∈ [0,2π]^d, |Im θ| ≤ δ}`:

* `torus_shift`: every phase is a lattice translate of a phase with `Re θ ∈ [0,2π)^d`;
* `cubePiece_subset_of_open`: an open set containing the real points contains a closed piece;
* `torus_holo_bounded`: a periodic function holomorphic near the real points is holomorphic and
  bounded on a strip;
* `torus_uniform_indep`: frames that are pointwise linearly independent at the real phases are
  uniformly linearly independent.
-/

namespace QPFoliation

open Set Metric Filter Topology Real Matrix

variable {d : ℕ}

/-- The lattice vector `2π z`. -/
noncomputable def latt (z : Fin d → ℤ) : Fin d → ℂ := fun i => ((2 * π * z i : ℝ) : ℂ)

/-- Periodicity under the lattice `2πℤ^d`. -/
def TorusPeriodic {Y : Type*} (f : (Fin d → ℂ) → Y) : Prop :=
  ∀ (z : Fin d → ℤ) θ, f (θ + latt z) = f θ

/-- `{θ | Re θ ∈ [0,2π]^d, |Im θ_i| ≤ δ}`; for `δ = 0`, the fundamental domain of the torus. -/
def cubePiece (δ : ℝ) : Set (Fin d → ℂ) :=
  {θ | (∀ i, (θ i).re ∈ Icc 0 (2 * π)) ∧ ∀ i, |(θ i).im| ≤ δ}

theorem TorusPeriodic.sub {Y : Type*} {f : (Fin d → ℂ) → Y} (h : TorusPeriodic f)
    (z : Fin d → ℤ) (θ : Fin d → ℂ) : f (θ - latt z) = f θ := by
  rw [← h z (θ - latt z), sub_add_cancel]

theorem latt_real (z : Fin d → ℤ) : piConj (latt z) = latt z := by
  funext i; simp only [piConj, latt, Complex.conj_ofReal]

theorem im_sub_latt (θ : Fin d → ℂ) (z : Fin d → ℤ) (i : Fin d) :
    ((θ - latt z) i).im = (θ i).im := by
  simp [latt]

/-- Every phase is a lattice translate of a phase with real part in `[0,2π)^d`. -/
theorem torus_shift (θ : Fin d → ℂ) :
    ∃ z : Fin d → ℤ, ∀ i, ((θ - latt z) i).re ∈ Icc 0 (2 * π) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  refine ⟨fun i => ⌊(θ i).re / (2 * π)⌋, fun i => ?_⟩
  have hre : ((θ - latt (fun i => ⌊(θ i).re / (2 * π)⌋)) i).re
      = (θ i).re - 2 * π * ⌊(θ i).re / (2 * π)⌋ := by
    simp [latt]
  rw [hre]
  have h1 := Int.floor_le ((θ i).re / (2 * π))
  have h2 := Int.lt_floor_add_one ((θ i).re / (2 * π))
  have e : (θ i).re = 2 * π * ((θ i).re / (2 * π)) := by field_simp
  constructor
  · nlinarith
  · nlinarith

theorem isCompact_cubePiece (δ : ℝ) : IsCompact (cubePiece (d := d) δ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed (⋂ i, {θ : Fin d → ℂ | (θ i).re ∈ Icc 0 (2 * π)}) :=
      isClosed_iInter fun i => isClosed_Icc.preimage
        (f := fun θ : Fin d → ℂ => (θ i).re) (Complex.continuous_re.comp (continuous_apply i))
    have h2 : IsClosed (⋂ i, {θ : Fin d → ℂ | |(θ i).im| ≤ δ}) :=
      isClosed_iInter fun i => isClosed_le
        (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply i))) continuous_const
    convert h1.inter h2 using 1
    ext θ; simp [cubePiece]
  · refine (isBounded_iff_forall_norm_le).mpr ⟨2 * π + |δ|, fun θ hθ => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · obtain ⟨h0, h1⟩ := hθ.1 i
      rw [abs_of_nonneg h0]; exact h1
    · exact (hθ.2 i).trans (le_abs_self δ)

/-- The real part `θ ↦ (Re θ_i)_i`, a real point. -/
noncomputable def rePi (θ : Fin d → ℂ) : Fin d → ℂ := fun i => ((θ i).re : ℂ)

theorem rePi_real (θ : Fin d → ℂ) : piConj (rePi θ) = rePi θ := by
  funext i; simp [piConj, rePi, Complex.conj_ofReal]

theorem norm_sub_rePi_le {θ : Fin d → ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, |(θ i).im| ≤ δ) :
    ‖θ - rePi θ‖ ≤ δ := by
  refine (pi_norm_le_iff_of_nonneg hδ).mpr fun i => ?_
  have e : (θ - rePi θ) i = ((θ i).im : ℂ) * Complex.I := by
    simp only [Pi.sub_apply, rePi]
    apply Complex.ext <;> simp
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact h i

theorem rePi_mem_cube {θ : Fin d → ℂ} {δ : ℝ} (h : θ ∈ cubePiece δ) : rePi θ ∈ cubePiece 0 :=
  ⟨fun i => by simpa [rePi] using h.1 i, fun i => by simp [rePi]⟩

theorem cube_zero_real {θ : Fin d → ℂ} (h : θ ∈ cubePiece 0) : piConj θ = θ := by
  exact (mem_realPts_pi θ).mpr fun i => abs_nonpos_iff.mp (h.2 i)

theorem cubePiece_mono {δ δ' : ℝ} (h : δ ≤ δ') : cubePiece (d := d) δ ⊆ cubePiece δ' :=
  fun _ hθ => ⟨hθ.1, fun i => (hθ.2 i).trans h⟩

/-- An open set containing the real points contains a closed piece of positive width. -/
theorem cubePiece_subset_of_open {O : Set (Fin d → ℂ)} (hO : IsOpen O)
    (hr : ∀ θ, piConj θ = θ → θ ∈ O) : ∃ δ, 0 < δ ∧ cubePiece δ ⊆ O := by
  obtain ⟨ε, hε, hsub⟩ := (isCompact_cubePiece (d := d) 0).exists_thickening_subset_open hO
    fun θ hθ => hr θ (cube_zero_real hθ)
  refine ⟨ε / 2, half_pos hε, fun θ hθ => hsub ?_⟩
  refine mem_thickening_iff.mpr ⟨rePi θ, rePi_mem_cube hθ, ?_⟩
  rw [dist_eq_norm]
  exact (norm_sub_rePi_le (half_pos hε).le hθ.2).trans_lt (half_lt_self hε)

/-- A point of the strip of width `δ`, translated into the closed piece of width `δ`. -/
theorem strip_shift_mem {δ : ℝ} (hδ : 0 < δ) {θ : Fin d → ℂ} (hθ : θ ∈ strip piConj δ) :
    ∃ z : Fin d → ℤ, θ - latt z ∈ cubePiece δ ∧ θ - latt z ∈ strip piConj δ := by
  obtain ⟨z, hz⟩ := torus_shift θ
  have him : ∀ i, |((θ - latt z) i).im| < δ := fun i => by
    rw [im_sub_latt]; exact (mem_strip_pi hδ θ).mp hθ i
  exact ⟨z, ⟨hz, fun i => (him i).le⟩, (mem_strip_pi hδ _).mpr him⟩

/-- A periodic function that is holomorphic at a translate is holomorphic. -/
theorem TorusPeriodic.differentiableAt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : (Fin d → ℂ) → Y} (h : TorusPeriodic f) (z : Fin d → ℤ) {θ : Fin d → ℂ}
    (hd : DifferentiableAt ℂ f (θ - latt z)) : DifferentiableAt ℂ f θ := by
  have e : f = fun θ => f (θ - latt z) := funext fun θ => (h.sub z θ).symm
  rw [e]
  exact hd.comp θ (differentiableAt_id.sub_const _)

/-- **Real analytic periodic functions extend to a strip.** A periodic function holomorphic on
an open neighbourhood of the real points is holomorphic and bounded on a strip. -/
theorem torus_holo_bounded {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : (Fin d → ℂ) → Y} (hp : TorusPeriodic f) {O : Set (Fin d → ℂ)} (hO : IsOpen O)
    (hr : ∀ θ, piConj θ = θ → θ ∈ O) (hf : DifferentiableOn ℂ f O) :
    ∃ δ, 0 < δ ∧ DifferentiableOn ℂ f (strip piConj δ) ∧
      ∃ B, ∀ θ ∈ strip piConj δ, ‖f θ‖ ≤ B := by
  obtain ⟨δ, hδ, hsub⟩ := cubePiece_subset_of_open hO hr
  obtain ⟨B, hB⟩ := (isCompact_cubePiece δ).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  refine ⟨δ, hδ, fun θ hθ => ?_, B, fun θ hθ => ?_⟩
  · obtain ⟨z, hz, -⟩ := strip_shift_mem hδ hθ
    exact (hp.differentiableAt z ((hf _ (hsub hz)).differentiableAt
      (hO.mem_nhds (hsub hz)))).differentiableWithinAt
  · obtain ⟨z, hz, -⟩ := strip_shift_mem hδ hθ
    rw [← hp.sub z θ]
    exact hB _ hz

/-- **Uniform linear independence from compactness.** A periodic matrix function that is
continuous near the real points and has linearly independent columns at every real phase has
uniformly linearly independent columns. -/
theorem torus_uniform_indep {n : Type*} [Fintype n] {k : ℕ}
    {V : (Fin d → ℂ) → Matrix n (Fin k) ℂ} (hp : TorusPeriodic V)
    (hc : ContinuousOn (fun θ => (V θ : n → Fin k → ℂ)) (cubePiece 0))
    (hi : ∀ θ, piConj θ = θ → ∀ c : Fin k → ℂ, V θ *ᵥ c = 0 → c = 0) :
    ∃ M : ℝ, ∀ θ, piConj θ = θ → ∀ c : Fin k → ℂ, ‖c‖ ≤ M * ‖V θ *ᵥ c‖ := by
  set S : Set ((Fin d → ℂ) × (Fin k → ℂ)) := cubePiece 0 ×ˢ sphere 0 1 with hS
  have hSc : IsCompact S := (isCompact_cubePiece 0).prod (isCompact_sphere 0 1)
  set g : (Fin d → ℂ) × (Fin k → ℂ) → ℝ := fun p => ‖V p.1 *ᵥ p.2‖ with hg
  have hgc : ContinuousOn g S := by
    have hmv : ContinuousOn (fun p : (Fin d → ℂ) × (Fin k → ℂ) => V p.1 *ᵥ p.2) S := by
      refine continuousOn_pi.mpr fun a => ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finsetSum _ fun b _ => ContinuousOn.mul ?_
        ((continuous_apply b).comp continuous_snd).continuousOn
      have h1 := (continuousOn_pi.mp ((continuousOn_pi.mp hc) a)) b
      exact h1.comp continuous_fst.continuousOn fun p hp => hp.1
    exact continuous_norm.comp_continuousOn hmv
  -- the value on a real phase, via a translate into the fundamental domain
  have hshift : ∀ θ, piConj θ = θ → ∃ θ' ∈ cubePiece 0, V θ' = V θ := by
    intro θ hθ
    obtain ⟨z, hz⟩ := torus_shift θ
    refine ⟨θ - latt z, ⟨hz, fun i => ?_⟩, hp.sub z θ⟩
    rw [im_sub_latt, (mem_realPts_pi θ).mp hθ i, abs_zero]
  rcases S.eq_empty_or_nonempty with he | hne
  · -- no unit vectors: `Fin k → ℂ` is trivial
    refine ⟨0, fun θ hθ c => ?_⟩
    obtain ⟨θ', hθ', -⟩ := hshift θ hθ
    by_contra hc0
    have hc0' : c ≠ 0 := fun h => hc0 (by simp [h])
    have hmem : (θ', ‖c‖⁻¹ • c) ∈ S :=
      ⟨hθ', by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0')]⟩
    rw [he] at hmem; exact hmem
  obtain ⟨p, hpS, hmin⟩ := hSc.exists_isMinOn hne hgc
  have hpos : 0 < g p := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have := hi p.1 (cube_zero_real hpS.1) p.2 h0
    have h1 : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hpS.2
    rw [this, norm_zero] at h1; exact zero_ne_one h1
  refine ⟨(g p)⁻¹, fun θ hθ c => ?_⟩
  obtain ⟨θ', hθ', hV⟩ := hshift θ hθ
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hmem : (θ', ‖c‖⁻¹ • c) ∈ S :=
    ⟨hθ', by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  have h : g p ≤ ‖c‖⁻¹ * ‖V θ *ᵥ c‖ := by
    have h0 : g p ≤ g (θ', ‖c‖⁻¹ • c) := hmin hmem
    simpa only [hg, Matrix.mulVec_smul, norm_smul, norm_inv, norm_norm, hV] using h0
  -- `g p ≤ ‖c‖⁻¹ ‖V θ c‖`
  rw [le_inv_mul_iff₀ hn] at h
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  linarith [mul_comm (g p) ‖c‖]

end QPFoliation
