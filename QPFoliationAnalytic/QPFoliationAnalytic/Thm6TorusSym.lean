import QPFoliationAnalytic.Thm6Torus
import QPFoliationAnalytic.Thm6ProjSym
import QPFoliationAnalytic.Thm8Reflect

/-!
# Periodicity and realness of the data of Theorem 7 on the torus

The projections `Q g` of `Thm6TorusHyp` are inputs, characterised as the projections of
exponential dichotomies of `A(θ) = D₁F(K(θ),θ)`. Their symmetries are not assumed: they follow
from the uniqueness of dichotomy projections (`DichAt.eq`).

* `Thm6TorusHyp.Q_periodic`: `Q g (θ + 2πz) = Q g θ`, because the shifted projection is the
  projection of a dichotomy of the shifted cocycle, which is the same cocycle;
* `Thm6TorusHyp.projPeriodic`: hence the data are periodic in the sense of `ProjPeriodic`, so
  that `U` and `R` are periodic;
* `Thm6TorusHyp.projReal`: if `F` and `K` are real at the real points (`TorusReal`, the paper's
  real analytic `F` and real torus), then `F` commutes with conjugation on the neighbourhood of
  the torus where it is holomorphic (Schwarz reflection, `reflect_tube`), `A = D₁F(K,θ)` is real
  at the real phases, and so are the projections `Q g`, because the conjugate of a dichotomy of a
  real cocycle is a dichotomy of the same cocycle (`IsDichotomyGen.conjBy`, `DichAt.eq`). Hence
  the data are real in the sense of `ProjReal`, so that `U` and `R` are real.

`theorem6_torus` is Theorem 7 under `Thm6TorusHyp`, with these consequences.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Metric Matrix

variable {dt : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

theorem specR_injective {M M' : Matrix n n ℂ} (h : specR M = specR M') : M = M' := by
  ext i j
  have := congrArg (fun L : (n → ℂ) →L[ℝ] (n → ℂ) => L (Pi.single j 1) i) h
  simpa [specR, matCLM_apply, Matrix.mulVec_single_one] using this

/-- The lattice shift on the real phases. -/
noncomputable def realLattShift (z : Fin dt → ℤ) : realPts (piConj (d := dt)) → realPts (piConj (d := dt)) :=
  fun θ => ⟨θ + latt z, by
    show piConj ((θ : Fin dt → ℂ) + latt z) = θ + latt z
    rw [isConj_pi.map_add, θ.2, latt_real]⟩

section ConjBy

variable {Θ Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Conjugation of an operator by an isometric involution `J`: `J ∘ L ∘ J`. -/
noncomputable def cJ (J : Y ≃ₗᵢ[ℝ] Y) (L : Y →L[ℝ] Y) : Y →L[ℝ] Y :=
  (J.toLinearIsometry.toContinuousLinearMap).comp (L.comp J.toLinearIsometry.toContinuousLinearMap)

@[simp] theorem cJ_apply (J : Y ≃ₗᵢ[ℝ] Y) (L : Y →L[ℝ] Y) (x : Y) : cJ J L x = J (L (J x)) := rfl

theorem norm_cJ_le (J : Y ≃ₗᵢ[ℝ] Y) (L : Y →L[ℝ] Y) : ‖cJ J L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [cJ_apply, LinearIsometryEquiv.norm_map]
    exact (L.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

variable {J : Y ≃ₗᵢ[ℝ] Y} (hJ : ∀ x, J (J x) = x)
include hJ

theorem cJ_comp (L M : Y →L[ℝ] Y) : (cJ J L).comp (cJ J M) = cJ J (L.comp M) := by
  ext x; simp [hJ]

theorem one_sub_cJ (L : Y →L[ℝ] Y) : 1 - cJ J L = cJ J (1 - L) := by
  ext x; simp [hJ, map_sub]

theorem propagator_cJ (τ : Θ → Θ) (A : Θ → Y →L[ℝ] Y) (θ : Θ) (k : ℕ) :
    propagator τ (fun θ => cJ J (A θ)) θ k = cJ J (propagator τ A θ k) := by
  induction k generalizing θ with
  | zero => ext x; simp [propagator, hJ]
  | succ k ih =>
    show (propagator τ (fun θ => cJ J (A θ)) (τ θ) k).comp (cJ J (A θ)) =
      cJ J ((propagator τ A (τ θ) k).comp (A θ))
    rw [ih, cJ_comp hJ]

theorem cocycle_cJ (τ : Θ → Θ) (N : Θ → Y →L[ℝ] Y) (θ : Θ) (k : ℕ) :
    cocycle τ (fun θ => cJ J (N θ)) θ k = cJ J (cocycle τ N θ k) := by
  induction k with
  | zero => ext x; simp [cocycle, hJ]
  | succ k ih =>
    show (cocycle τ (fun θ => cJ J (N θ)) θ k).comp (cJ J (N (τ^[k] θ))) =
      cJ J ((cocycle τ N θ k).comp (N (τ^[k] θ)))
    rw [ih, cJ_comp hJ]

/-- **Conjugation of a dichotomy** by an isometric involution. -/
theorem IsDichotomyGen.conjBy {τ : Θ ≃ Θ} {A P N : Θ → Y →L[ℝ] Y} {C a b : ℝ}
    (h : IsDichotomyGen τ A P N C a b) :
    IsDichotomyGen τ (fun θ => cJ J (A θ)) (fun θ => cJ J (P θ)) (fun θ => cJ J (N θ)) C a b where
  idem θ x := by simp [hJ, h.idem]
  inv θ x := by simp [hJ, h.inv]
  right_inv θ y := by simp [hJ, h.right_inv, map_sub]
  left_inv θ x := by simp [hJ, h.left_inv, map_sub]
  N_P θ y := by simp [hJ, h.N_P]
  stable θ k := by
    rw [propagator_cJ hJ, cJ_comp hJ]
    exact (norm_cJ_le J _).trans (h.stable θ k)
  unstable θ k := by
    rw [cocycle_cJ hJ, one_sub_cJ hJ, cJ_comp hJ]
    exact (norm_cJ_le J _).trans (h.unstable θ k)

end ConjBy

theorem conjVec_invol {a : Type*} [Fintype a] (x : a → ℂ) : conjVec a (conjVec a x) = x := by
  funext i; simp [conjVec_apply]

theorem isConj_conjVec {a : Type*} [Fintype a] : IsConj (conjVec a : (a → ℂ) → (a → ℂ)) where
  map_add := map_add _
  map_smul c x := by funext i; simp [conjVec_apply]
  invol := conjVec_invol
  norm_map := LinearIsometryEquiv.norm_map _

theorem cJ_specR (M : Matrix n n ℂ) : cJ (conjVec n) (specR M) = specR (M.map (starRingEnd ℂ)) := by
  ext1 x
  rw [cJ_apply]
  show conjVec n (M *ᵥ conjVec n x) = M.map (starRingEnd ℂ) *ᵥ x
  have := conj_mulVec M (conjVec n x)
  funext i
  have h2 := congrFun this i
  simp only [conjVec_apply, Complex.conj_conj] at h2 ⊢
  rw [← h2]

/-- Realness of the data at the real points: the paper's real analytic `F` and real torus `K`. -/
def TorusReal (F : (n → ℂ) → (Fin dt → ℂ) → (n → ℂ)) (K : (Fin dt → ℂ) → (n → ℂ)) : Prop :=
  (∀ x θ, conjVec n x = x → piConj θ = θ → conjVec n (F x θ) = F x θ) ∧
  ∀ θ, piConj θ = θ → conjVec n (K θ) = K θ

variable {m : ℕ} {d : Fin m → ℕ} {ω : Fin dt → ℂ} {F : (n → ℂ) → (Fin dt → ℂ) → (n → ℂ)}
  {K : (Fin dt → ℂ) → (n → ℂ)} {Q Nd : Fin (m + 1) → (Fin dt → ℂ) → Matrix n n ℂ}
  {V : ∀ i : Fin m, (Fin dt → ℂ) → Matrix n (Fin (d i)) ℂ} {α β : Fin m → ℝ}
  {I : Finset (Fin m)} {amin bm : ℝ}

theorem torusA_periodic (hF : ∀ x, TorusPeriodic (F x)) (hK : TorusPeriodic K) :
    TorusPeriodic (torusA F K) := fun z θ => by
  unfold torusA
  rw [hK z θ]
  congr 3
  funext x
  exact hF x z θ

namespace Thm6TorusHyp

variable (H : Thm6TorusHyp ω F K Q Nd V α β I amin bm)
include H

/-- Every `Q g` with `g ≠ 0` is the projection of a dichotomy (`α_i > 0` for `i ≠ 0`). -/
theorem Q_cond {g : Fin (m + 1)} (hg : g ≠ 0) : ∀ i : Fin m, g = i.castSucc → 0 < α i := by
  rintro i rfl
  have hi : (i : ℕ) ≠ 0 := fun h => hg (Fin.ext (by simp [h]))
  have hi1 : (i : ℕ) - 1 < m := by omega
  have := H.gap ⟨(i : ℕ) - 1, hi1⟩ i (Fin.ext (by simp; omega))
  linarith [H.α_nonneg ⟨(i : ℕ) - 1, hi1⟩, H.α_le_β ⟨(i : ℕ) - 1, hi1⟩]

/-- **The projections are periodic** (uniqueness of dichotomy projections). -/
theorem Q_periodic (g : Fin (m + 1)) (z : Fin dt → ℤ) {θ : Fin dt → ℂ} (hθ : piConj θ = θ) :
    Q g (θ + latt z) = Q g θ := by
  by_cases hg : g = 0
  · subst hg
    rw [H.Q_zero θ hθ, H.Q_zero _ (by rw [isConj_pi.map_add, hθ, latt_real])]
  obtain ⟨r, -, C, am, ap, ham, h1, h2, hD⟩ := H.Q_dich g (H.Q_cond hg)
  set τ := realShift (isConj_pi (d := dt)) H.omega
  have hφ : ∀ θ, realLattShift z (τ θ) = τ (realLattShift z θ) := fun θ =>
    Subtype.ext (show (θ : Fin dt → ℂ) + ω + latt z = θ + latt z + ω by abel)
  have hD' := (hD.comap τ (realLattShift z) hφ).of_eq
    (A' := fun θ : realPts (piConj (d := dt)) => specR (torusA F K θ))
    (funext fun θ => by
      show specR (torusA F K ((θ : Fin dt → ℂ) + latt z)) = _
      rw [torusA_periodic H.F_per H.K_per]) rfl rfl rfl rfl
  have heq := (DichAt.eq ⟨C, am, ap, ham, h1, h2, hD'⟩ ⟨C, am, ap, ham, h1, h2, hD⟩).1
  exact specR_injective (congrFun heq ⟨θ, hθ⟩)

/-- **The data are periodic** in the sense of `ProjPeriodic`, for every lattice period. -/
theorem projPeriodic {δ₀ : ℝ} {P : Fin m → (Fin dt → ℂ) → Matrix n n ℂ}
    (hP : ∀ i θ, piConj θ = θ → P i θ = Q i.succ θ - Q i.castSucc θ) (z : Fin dt → ℤ) :
    ProjPeriodic piConj δ₀ F K (torusA F K) P V (latt z) := by
  have hr : ∀ θ : Fin dt → ℂ, piConj θ = θ → piConj (θ + latt z) = θ + latt z := fun θ hθ => by
    rw [isConj_pi.map_add, hθ, latt_real]
  refine ⟨fun θ _ x => H.F_per x z θ, fun θ _ => H.K_per z θ,
    fun θ _ => torusA_periodic H.F_per H.K_per z θ, fun i θ hθ => ?_, fun i θ _ => H.V_per i z θ⟩
  rw [hP i _ (hr θ hθ), hP i θ hθ, H.Q_periodic _ z hθ, H.Q_periodic _ z hθ]

variable {r δ₀ : ℝ}

/-- **`F` commutes with conjugation near the torus** (Schwarz reflection). -/
theorem F_reflect (hR : TorusReal F K) (hδ : 0 < δ₀) (hr : 0 < r)
    (hK : DifferentiableOn ℂ K (strip piConj δ₀))
    (hFd : ∀ θ ∈ strip piConj δ₀, ∀ x, ‖x - K θ‖ < r →
      DifferentiableAt ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => F p.1 p.2) (x, θ))
    {θ : Fin dt → ℂ} (hθ : θ ∈ strip piConj δ₀) {x : n → ℂ} (hx : ‖x - K θ‖ < r) :
    F (conjVec n x) (piConj θ) = conjVec n (F x θ) :=
  reflect_tube isConj_pi isConj_conjVec hδ hr hK hFd hR.2 hR.1 hθ hx

/-- **The linearisation is real** at the real phases. -/
theorem A_real (hR : TorusReal F K) (hδ : 0 < δ₀) (hr : 0 < r)
    (hK : DifferentiableOn ℂ K (strip piConj δ₀))
    (hFd : ∀ θ ∈ strip piConj δ₀, ∀ x, ‖x - K θ‖ < r →
      DifferentiableAt ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => F p.1 p.2) (x, θ))
    {θ : Fin dt → ℂ} (hθ : piConj θ = θ) : (torusA F K θ).map (starRingEnd ℂ) = torusA F K θ := by
  have hθs : θ ∈ strip piConj δ₀ := IsConj.real_mem_strip hδ hθ
  have hKr : conjVec n (K θ) = K θ := hR.2 θ hθ
  have hd : DifferentiableAt ℂ (fun x => F x θ) (K θ) := by
    have hc : DifferentiableAt ℂ (fun x : n → ℂ => (x, θ)) (K θ) :=
      differentiableAt_id.prodMk (differentiableAt_const θ)
    exact DifferentiableAt.comp (g := fun p : (n → ℂ) × (Fin dt → ℂ) => F p.1 p.2) (K θ)
      (hFd θ hθs (K θ) (by simpa using hr)) hc
  set L := fderiv ℂ (fun x => F x θ) (K θ) with hL
  have h1 : HasFDerivAt (fun x => F x θ) L (conjVec n (K θ)) := by rw [hKr]; exact hd.hasFDerivAt
  have h2 := hasFDerivAt_conj_conj' isConj_conjVec isConj_conjVec h1
  -- `x ↦ conj (F (conj x) θ)` is `F · θ` near `K θ`
  have hev : (fun x => conjVec n (F (conjVec n x) θ)) =ᶠ[nhds (K θ)] fun x => F x θ := by
    filter_upwards [Metric.ball_mem_nhds (K θ) hr] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have := H.F_reflect hR hδ hr hK hFd hθs hx
    rw [hθ] at this
    rw [this, conjVec_invol]
  have hLL : conjCLM' isConj_conjVec isConj_conjVec L = L :=
    (h2.congr_of_eventuallyEq hev.symm).unique hd.hasFDerivAt
  ext a b
  have := congrArg (fun M : (n → ℂ) →L[ℂ] (n → ℂ) => M (Pi.single b 1) a) hLL
  simp only [conjCLM', LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at this
  have hs : conjVec n (Pi.single b (1 : ℂ)) = Pi.single b 1 := by
    funext j; by_cases h : j = b <;> simp [conjVec_apply, h]
  rw [hs, conjVec_apply] at this
  simp only [Matrix.map_apply, torusA, LinearMap.toMatrix'_apply]
  exact this

/-- **The projections are real** at the real phases. -/
theorem Q_real (hR : TorusReal F K) (hδ : 0 < δ₀) (hr : 0 < r)
    (hK : DifferentiableOn ℂ K (strip piConj δ₀))
    (hFd : ∀ θ ∈ strip piConj δ₀, ∀ x, ‖x - K θ‖ < r →
      DifferentiableAt ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => F p.1 p.2) (x, θ))
    (g : Fin (m + 1)) {θ : Fin dt → ℂ} (hθ : piConj θ = θ) :
    (Q g θ).map (starRingEnd ℂ) = Q g θ := by
  by_cases hg : g = 0
  · subst hg; rw [H.Q_zero θ hθ]; ext; simp
  obtain ⟨r', -, C, am, ap, ham, h1, h2, hD⟩ := H.Q_dich g (H.Q_cond hg)
  have hD' := (hD.conjBy (J := conjVec n) conjVec_invol).of_eq
    (A' := fun θ : realPts (piConj (d := dt)) => specR (torusA F K θ))
    (funext fun θ => by rw [cJ_specR, H.A_real hR hδ hr hK hFd θ.2]) rfl rfl rfl rfl
  have heq := (DichAt.eq ⟨C, am, ap, ham, h1, h2, hD'⟩ ⟨C, am, ap, ham, h1, h2, hD⟩).1
  have := congrFun heq ⟨θ, hθ⟩
  simp only [cJ_specR] at this
  exact specR_injective this

/-- **The data are real** in the sense of `ProjReal`. -/
theorem projReal (hR : TorusReal F K) (hδ : 0 < δ₀) (hr : 0 < r)
    (hK : DifferentiableOn ℂ K (strip piConj δ₀))
    (hFd : ∀ θ ∈ strip piConj δ₀, ∀ x, ‖x - K θ‖ < r →
      DifferentiableAt ℂ (fun p : (n → ℂ) × (Fin dt → ℂ) => F p.1 p.2) (x, θ))
    {P : Fin m → (Fin dt → ℂ) → Matrix n n ℂ}
    (hP : ∀ i θ, piConj θ = θ → P i θ = Q i.succ θ - Q i.castSucc θ) :
    ProjReal piConj δ₀ r F K (torusA F K) P := by
  refine ⟨fun θ hθ x hx => H.F_reflect hR hδ hr hK hFd hθ hx, fun θ hθ a => ?_,
    fun θ hθ a b => ?_, fun i θ hθ a b => ?_⟩
  · exact congrFun (hR.2 θ hθ) a
  · exact congrFun (congrFun (H.A_real hR hδ hr hK hFd hθ) a) b
  · have h1 := congrFun (congrFun (H.Q_real hR hδ hr hK hFd i.succ hθ) a) b
    have h2 := congrFun (congrFun (H.Q_real hR hδ hr hK hFd i.castSucc hθ) a) b
    simp only [Matrix.map_apply] at h1 h2
    rw [hP i θ hθ, Matrix.sub_apply, map_sub, h1, h2]

end Thm6TorusHyp

/-- **Theorem 7 for real analytic data on the torus.** No strip width, radius, bound or
uniformity constant is assumed; they follow from compactness of the torus. The data are
periodic (`ProjPeriodic`, for every lattice period), so `U` and `R` are periodic; if `F` and `K`
are real at the real points (`TorusReal`), the data are real (`ProjReal`), so `U` and `R` are
real. -/
theorem theorem6_torus (H : Thm6TorusHyp ω F K Q Nd V α β I amin bm) :
    ∃ δ₀ r : ℝ, 0 < δ₀ ∧ 0 < r ∧ ∃ P : Fin m → (Fin dt → ℂ) → Matrix n n ℂ,
      (∀ i θ, piConj θ = θ → P i θ = Q i.succ θ - Q i.castSucc θ) ∧
      Thm6FullStatement piConj ω F K (torusA F K) P V α β I ⌊beth amin bm⌋₊ δ₀ r ∧
      (∀ z, ProjPeriodic piConj δ₀ F K (torusA F K) P V (latt z)) ∧
      (TorusReal F K → ProjReal piConj δ₀ r F K (torusA F K) P) := by
  obtain ⟨r, MF, δ₀, HS⟩ := H.toSpec
  obtain ⟨P, hP, hS⟩ := theorem6_spectral HS
  exact ⟨δ₀, r, HS.δ₀_pos, HS.r_pos, P, hP, hS, H.projPeriodic hP,
    fun hR => H.projReal hR HS.δ₀_pos HS.r_pos HS.K_holo HS.F_holo hP⟩

end QPFoliation

#print axioms QPFoliation.theorem6_torus
