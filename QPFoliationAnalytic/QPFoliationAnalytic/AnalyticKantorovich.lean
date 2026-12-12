import Mathlib
import QPFoliation.NewtonSequence

/-!
# The Newton–Kantorovich solution lies in every invariant closed subspace

In the setting of the Newton–Kantorovich theorem (Theorem 8, `newton_kantorovich`), let `H_E ⊆ E`
be a *closed* subspace and `H_F ⊆ F` a subspace such that `x₀ ∈ H_E`, `T` and `DT(x)` map `H_E`
into `H_F` (for `x ∈ Ω ∩ H_E`) and `DT(x₀)⁻¹` maps `H_F` into `H_E`. Then the zero of `T` given by
the theorem belongs to `H_E`.

This is how regularity is obtained in the paper: with `E` a space of bounded functions and `H_E`
the closed subspace of bounded **holomorphic** functions, the solution found in the space of
bounded functions is holomorphic. The proof applies `newton_kantorovich` to the restriction
`T|_{H_E} : H_E → H_F` and uses the uniqueness statement in the big space.
-/

namespace QPFoliation

open Set Metric Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]

/-- **Invariant closed subspaces contain the Newton–Kantorovich zero.** Hypotheses as in
`newton_kantorovich` (with `Ω` open in addition), plus the invariance of the subspaces. Every zero
of `T` in the closed ball of radius `ρ₋`, or in `Ω ∩ B_{ρ₊}(x₀)`, belongs to `H_E`. -/
theorem kantorovich_zero_mem_subspace {T : E → F} {T' : E → E →L[ℝ] F} {Ω : Set E}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hT : ∀ x ∈ Ω, HasFDerivAt T (T' x) x) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) (L : E ≃L[ℝ] F) (hL : (L : E →L[ℝ] F) = T' x₀) {lam mu nu : ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (h1 : ‖L.symm (T x₀)‖ ≤ lam)
    (h2 : ‖(L.symm : F →L[ℝ] E)‖ ≤ mu)
    (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖T' x - T' y‖ ≤ nu * ‖x - y‖)
    (hh : lam * mu * nu ≤ 1 / 2) (hball : closedBall x₀ (rhoMinus lam mu nu) ⊆ Ω)
    (HE : Submodule ℝ E) (HF : Submodule ℝ F) (hHE : IsClosed (HE : Set E))
    (hx₀H : x₀ ∈ HE) (hTH : ∀ x ∈ Ω, x ∈ HE → T x ∈ HF)
    (hT'H : ∀ x ∈ Ω, x ∈ HE → ∀ v ∈ HE, T' x v ∈ HF)
    (hLH : ∀ y ∈ HF, L.symm y ∈ HE) {y : E}
    (hy : y ∈ closedBall x₀ (rhoMinus lam mu nu) ∨ y ∈ Ω ∩ ball x₀ (rhoPlus lam mu nu))
    (hTy : T y = 0) : y ∈ HE := by
  classical
  have : CompleteSpace HE := hHE.completeSpace_coe
  -- the restricted problem
  let TH : HE → HF := fun x => if h : (x : E) ∈ Ω then ⟨T x, hTH x h x.2⟩ else 0
  let TH' : HE → HE →L[ℝ] HF := fun x =>
    if h : (x : E) ∈ Ω then
      ((T' x).comp HE.subtypeL).codRestrict HF (fun v => hT'H x h x.2 v v.2)
    else 0
  let ΩH : Set HE := {x | (x : E) ∈ Ω}
  have hTHc : ∀ x : HE, (x : E) ∈ Ω → ((TH x : HF) : F) = T x := fun x h => by
    simp only [TH, h, ↓reduceDIte]
  have hTH'c : ∀ x : HE, (x : E) ∈ Ω → ∀ v : HE, ((TH' x v : HF) : F) = T' x v := fun x h v => by
    simp only [TH', h, ↓reduceDIte]
    rfl
  have hΩH : Convex ℝ ΩH := hΩ.linear_preimage HE.subtype
  have hderiv : ∀ x ∈ ΩH, HasFDerivAt TH (TH' x) x := by
    intro x hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have h0 := hT x hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at h0
    have hcont : Tendsto (fun h : HE => (h : E)) (𝓝 0) (𝓝 0) :=
      (continuous_subtype_val.tendsto' (0 : HE) 0 rfl)
    have hΩev : ∀ᶠ h : HE in 𝓝 0, (x : E) + (h : E) ∈ Ω := by
      have : Tendsto (fun h : HE => (x : E) + (h : E)) (𝓝 0) (𝓝 (x : E)) := by
        simpa using (tendsto_const_nhds (x := (x : E))).add hcont
      exact this.eventually (hΩo.mem_nhds hx)
    filter_upwards [hcont.eventually (h0 hc), hΩev] with h hh hΩh
    have e : ((TH (x + h) - TH x - TH' x h : HF) : F)
        = T ((x : E) + (h : E)) - T x - T' x h := by
      rw [Submodule.coe_sub, Submodule.coe_sub, hTHc (x + h) (by simpa using hΩh), hTHc x hx,
        hTH'c x hx]
      rfl
    change ‖((TH (x + h) - TH x - TH' x h : HF) : F)‖ ≤ c * ‖(h : E)‖
    rw [e]
    exact hh
  -- the restricted linearisation
  have hLE : ∀ v : HE, L (v : E) ∈ HF := fun v => by
    have : L (v : E) = T' x₀ v := by rw [← hL]; rfl
    rw [this]
    exact hT'H x₀ hx₀ hx₀H v v.2
  let f1 : HE →L[ℝ] HF := ((L : E →L[ℝ] F).comp HE.subtypeL).codRestrict HF hLE
  let f2 : HF →L[ℝ] HE :=
    ((L.symm : F →L[ℝ] E).comp HF.subtypeL).codRestrict HE (fun v => hLH v v.2)
  have hf12 : Function.LeftInverse f2 f1 := fun v => by
    apply Subtype.ext
    show L.symm (L (v : E)) = v
    simp
  have hf21 : Function.RightInverse f2 f1 := fun v => by
    apply Subtype.ext
    show L (L.symm (v : F)) = v
    simp
  let LH : HE ≃L[ℝ] HF := ContinuousLinearEquiv.equivOfInverse f1 f2 hf12 hf21
  let x₀H : HE := ⟨x₀, hx₀H⟩
  have hx₀ΩH : x₀H ∈ ΩH := hx₀
  have hLH' : (LH : HE →L[ℝ] HF) = TH' x₀H := by
    ext v
    rw [hTH'c x₀H hx₀ v]
    show L (v : E) = T' x₀ v
    rw [← hL]
    rfl
  have h1' : ‖LH.symm (TH x₀H)‖ ≤ lam := by
    have : ((LH.symm (TH x₀H) : HE) : E) = L.symm (T x₀) := by
      show L.symm ((TH x₀H : HF) : F) = _
      rw [hTHc x₀H hx₀]
    change ‖((LH.symm (TH x₀H) : HE) : E)‖ ≤ lam
    rw [this]
    exact h1
  have h2' : ‖(LH.symm : HF →L[ℝ] HE)‖ ≤ mu := by
    refine ContinuousLinearMap.opNorm_le_bound _ hmu.le fun v => ?_
    have : ((LH.symm v : HE) : E) = L.symm (v : F) := rfl
    change ‖((LH.symm v : HE) : E)‖ ≤ mu * ‖(v : F)‖
    rw [this]
    exact ((L.symm : F →L[ℝ] E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hLip' : ∀ x ∈ ΩH, ∀ z ∈ ΩH, ‖TH' x - TH' z‖ ≤ nu * ‖x - z‖ := by
    intro x hx z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hnu.le (norm_nonneg _)) fun v => ?_
    have e : (((TH' x - TH' z) v : HF) : F) = (T' x - T' z) v := by
      show ((TH' x v - TH' z v : HF) : F) = _
      rw [Submodule.coe_sub, hTH'c x hx, hTH'c z hz]
      rfl
    change ‖(((TH' x - TH' z) v : HF) : F)‖ ≤ nu * ‖(x : E) - (z : E)‖ * ‖(v : E)‖
    rw [e]
    exact ((T' x - T' z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hLip x hx z hz) (norm_nonneg _))
  have hball' : closedBall x₀H (rhoMinus lam mu nu) ⊆ ΩH := fun z hz =>
    hball (by simpa [x₀H, Subtype.dist_eq] using hz)
  obtain ⟨-, -, xH, hxH, -, hTxH, -, -, -⟩ :=
    newton_kantorovich hΩH hderiv hx₀ΩH LH hLH' hmu hnu h1' h2' hLip' hh hball'
  have hxHball : (xH : E) ∈ closedBall x₀ (rhoMinus lam mu nu) := by
    simpa [x₀H, Subtype.dist_eq] using hxH
  have hTx : T (xH : E) = 0 := by
    rw [← hTHc xH (hball hxHball), hTxH]
    rfl
  obtain ⟨-, -, x, -, -, -, -, hu1, hu2⟩ :=
    newton_kantorovich hΩ hT hx₀ L hL hmu hnu h1 h2 hLip hh hball
  have hxx : (xH : E) = x := hu1 _ hxHball hTx
  have hyx : y = x := hy.elim (fun hy => hu1 y hy hTy) (fun hy => hu2 y hy hTy)
  rw [hyx, ← hxx]
  exact xH.2

end QPFoliation
