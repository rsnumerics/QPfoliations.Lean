import Mathlib
import QPFoliationAnalytic.Thm6Step4Asymp

/-!
# Theorem 7, Step 4: the order-by-order induction (formal conjugacy to all orders)

Setting: `U`, `R = polyR σ c` is a solution of the invariance equation and `V`, `Q` is a second
solution, both normalised so that `D₁U(0,θ) = D₁V(0,θ) = U¹` (`Step4Data`). We construct, for
every `n ≥ 1`, a polynomial `T_n(z,θ) = polyR n t z θ` with coefficients bounded on `S` such that

* `FormalA`: `V(x,θ) - T_n(U(x,θ),θ) = o(|x|^n)`,
* `FormalB`: `Q(T_n(z,θ),θ) - T_n(R(z,θ),θ+ω) = o(|z|^n)`

for every `θ ∈ S` (`Thm6Hyp.step4_all`). This is the induction of Step 4 of the paper; the
order-`j` identity (FOIL-unique-order-j) is `step_identity`, and the non-resonance of all
external tuples of every order `j ≥ 2` (hypothesis of the theorem for `j ≤ ℶ`, Step 2 for
`j > ℶ`) is `Thm6Hyp.nonres_all`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace QPFoliation

open Filter Topology Set Metric Asymptotics

section Generic

variable {St Lf : Type*} [NormedAddCommGroup St] [NormedSpace ℂ St]
  [NormedAddCommGroup Lf] [NormedSpace ℂ Lf]

theorem isBigO_norm_pow_comp {g : St → Lf} (hg : g =O[𝓝 0] fun x : St => ‖x‖ ^ 1) (k : ℕ) :
    (fun x => ‖g x‖ ^ k) =O[𝓝 0] fun x : St => ‖x‖ ^ k :=
  (hg.norm_left.pow k).congr_right fun x => by rw [pow_one]

/-- Linearising a conjugacy `g ∘ w = w' ∘ f` at `0`, where `w`, `w'` have derivative `proj`
(which is onto, with right inverse `incl`). -/
theorem hasFDerivAt_of_conj {g : Lf → Lf} {w w' : St → Lf} {f : St → St} {proj : St →L[ℂ] Lf}
    {incl : Lf →L[ℂ] St} {Lam : St →L[ℂ] St} {R1 : Lf →L[ℂ] Lf}
    (hg : DifferentiableAt ℂ g 0) (hw : HasFDerivAt w proj 0) (hw0 : w 0 = 0)
    (hw' : HasFDerivAt w' proj 0) (hf : HasFDerivAt f Lam 0) (hf0 : f 0 = 0)
    (hconj : ∀ᶠ x in 𝓝 0, g (w x) = w' (f x))
    (hpi : ∀ z, proj (incl z) = z) (hR : ∀ z, proj (Lam (incl z)) = R1 z) :
    HasFDerivAt g R1 0 := by
  have hg' : HasFDerivAt g (fderiv ℂ g 0) (w 0) := by rw [hw0]; exact hg.hasFDerivAt
  have h1 : HasFDerivAt (fun x => g (w x)) ((fderiv ℂ g 0).comp proj) 0 := hg'.comp 0 hw
  have hw'' : HasFDerivAt w' proj (f 0) := by rw [hf0]; exact hw'
  have h2 : HasFDerivAt (fun x => w' (f x)) (proj.comp Lam) 0 := hw''.comp 0 hf
  have h3 : HasFDerivAt (fun x => g (w x)) (proj.comp Lam) 0 := h2.congr_of_eventuallyEq hconj
  have h4 := h1.unique h3
  have h5 : fderiv ℂ g 0 = R1 := by
    refine ContinuousLinearMap.ext fun z => ?_
    have := congrArg (fun L : St →L[ℂ] Lf => L (incl z)) h4
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [hpi, hR] at this
    exact this
  rw [← h5]
  exact hg.hasFDerivAt

variable {u u' v v' : St → Lf} {f : St → St} {Rp q Tm Tm' : Lf → Lf} {proj : St →L[ℂ] Lf}
  {Lam : St →L[ℂ] St} {R1 : Lf →L[ℂ] Lf} {m : ℕ}

/-- **The order-`j` identity (FOIL-unique-order-j)**, `j = m + 2`. -/
theorem step_identity
    {d d' : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1 + 1) => St) Lf}
    {ε : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1 + 1) => Lf) Lf}
    (hu : HasFDerivAt u proj 0) (hu0 : u 0 = 0) (hf : HasFDerivAt f Lam 0) (hf0 : f 0 = 0)
    (hq : HasStrictFDerivAt q R1 0) (hTm : DifferentiableAt ℂ Tm 0) (hTm0 : Tm 0 = 0)
    (invu : ∀ᶠ x in 𝓝 0, Rp (u x) = u' (f x)) (invv : ∀ᶠ x in 𝓝 0, q (v x) = v' (f x))
    (hd : (fun x => v x - Tm (u x) - d fun _ => x) =o[𝓝 0] fun x : St => ‖x‖ ^ (m + 1 + 1))
    (hd' : (fun y => v' y - Tm' (u' y) - d' fun _ => y) =o[𝓝 0]
      fun y : St => ‖y‖ ^ (m + 1 + 1))
    (hε : (fun z => q (Tm z) - Tm' (Rp z) - ε fun _ => z) =o[𝓝 0]
      fun z : Lf => ‖z‖ ^ (m + 1 + 1)) :
    ∀ x, d' (fun _ => Lam x) - R1 (d fun _ => x) - ε (fun _ => proj x) = 0 := by
  set P : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1 + 1) => St) Lf :=
    d'.compContinuousLinearMap (fun _ => Lam) - R1.compContinuousMultilinearMap d
      - ε.compContinuousLinearMap (fun _ => proj) with hP
  have hPx : ∀ x, P (fun _ => x)
      = d' (fun _ => Lam x) - R1 (d fun _ => x) - ε (fun _ => proj x) := fun x => by
    simp [hP]
  suffices h : (fun x => P fun _ => x) =o[𝓝 0] fun x : St => ‖x‖ ^ (m + 1 + 1) by
    intro x
    rw [← hPx]
    exact multilinear_diag_eq_zero_of_isLittleO P h x
  have huO := isBigO_of_hasFDerivAt_zero hu hu0
  have hut := tendsto_zero_of_hasFDerivAt_zero hu hu0
  have hfO := isBigO_of_hasFDerivAt_zero hf hf0
  have hft := tendsto_zero_of_hasFDerivAt_zero hf hf0
  have hLamO : (fun x => Lam x) =O[𝓝 0] fun x : St => ‖x‖ ^ 1 :=
    isBigO_of_hasFDerivAt_zero Lam.hasFDerivAt (map_zero _)
  have hprojO : (fun x => proj x) =O[𝓝 0] fun x : St => ‖x‖ ^ 1 :=
    isBigO_of_hasFDerivAt_zero proj.hasFDerivAt (map_zero _)
  have e1 : (fun x => v' (f x) - Tm' (u' (f x)) - d' fun _ => f x) =o[𝓝 0]
      fun x : St => ‖x‖ ^ (m + 1 + 1) :=
    (hd'.comp_tendsto hft).trans_isBigO (isBigO_norm_pow_comp hfO _)
  have hfl : (fun x => f x - Lam x) =o[𝓝 0] fun x : St => ‖x‖ ^ 1 :=
    isLittleO_sub_of_hasFDerivAt hf Lam.hasFDerivAt (by rw [hf0, map_zero])
  have e2 : (fun x => (d' fun _ => f x) - d' fun _ => Lam x) =o[𝓝 0]
      fun x : St => ‖x‖ ^ (m + 1 + 1) := isLittleO_multilinear_diag_sub d' hfO hLamO hfl
  have hTmt : Tendsto Tm (𝓝 0) (𝓝 0) := by
    have := hTm.continuousAt.tendsto
    rwa [hTm0] at this
  have hat : Tendsto (fun x => Tm (u x)) (𝓝 0) (𝓝 0) := hTmt.comp hut
  have hhO : (fun x => v x - Tm (u x)) =O[𝓝 0] fun x : St => ‖x‖ ^ (m + 1 + 1) :=
    (hd.isBigO.add (isBigO_multilinear_diag d)).congr_left fun x => by simp
  have hpow0 : Tendsto (fun x : St => ‖x‖ ^ (m + 1 + 1)) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun x : St => ‖x‖ ^ (m + 1 + 1)) (𝓝 0) (𝓝 (‖(0 : St)‖ ^ (m + 1 + 1))) :=
      ((continuous_norm.pow _).tendsto 0)
    simpa using this
  have hht : Tendsto (fun x => v x - Tm (u x)) (𝓝 0) (𝓝 0) := hhO.trans_tendsto hpow0
  have e3 := isLittleO_strict_expand hq hat hht hhO
  have e4 : (fun x => R1 (v x - Tm (u x) - d fun _ => x)) =o[𝓝 0]
      fun x : St => ‖x‖ ^ (m + 1 + 1) := (R1.isBigO_comp _ _).trans_isLittleO hd
  have e5 : (fun x => q (Tm (u x)) - Tm' (Rp (u x)) - ε fun _ => u x) =o[𝓝 0]
      fun x : St => ‖x‖ ^ (m + 1 + 1) :=
    (hε.comp_tendsto hut).trans_isBigO (isBigO_norm_pow_comp huO _)
  have e6 : (fun x => (ε fun _ => u x) - ε fun _ => proj x) =o[𝓝 0]
      fun x : St => ‖x‖ ^ (m + 1 + 1) :=
    isLittleO_multilinear_diag_sub ε huO hprojO
      (isLittleO_sub_of_hasFDerivAt hu proj.hasFDerivAt (by rw [hu0, map_zero]))
  refine (((((e3.add e4).add e5).add e6).sub e1).sub e2).congr' ?_ EventuallyEq.rfl
  filter_upwards [invu, invv] with x hx1 hx2
  simp only [hPx, map_sub]
  rw [← hx1, ← hx2, add_sub_cancel]
  abel

/-- Closing the induction, first identity. -/
theorem step_closeA {d : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1 + 1) => St) Lf}
    {tj : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1 + 1) => Lf) Lf}
    (hu : HasFDerivAt u proj 0) (hu0 : u 0 = 0)
    (hd : (fun x => v x - Tm (u x) - d fun _ => x) =o[𝓝 0] fun x : St => ‖x‖ ^ (m + 1 + 1))
    (hdep : ∀ x, d (fun _ => x) = tj fun _ => proj x) :
    (fun x => v x - (Tm (u x) + tj fun _ => u x)) =o[𝓝 0] fun x : St => ‖x‖ ^ (m + 1 + 1) := by
  have huO := isBigO_of_hasFDerivAt_zero hu hu0
  have hprojO : (fun x => proj x) =O[𝓝 0] fun x : St => ‖x‖ ^ 1 :=
    isBigO_of_hasFDerivAt_zero proj.hasFDerivAt (map_zero _)
  have e : (fun x => (tj fun _ => proj x) - tj fun _ => u x) =o[𝓝 0]
      fun x : St => ‖x‖ ^ (m + 1 + 1) :=
    isLittleO_multilinear_diag_sub tj hprojO huO
      (isLittleO_sub_of_hasFDerivAt proj.hasFDerivAt hu (by rw [hu0, map_zero]))
  refine (hd.add e).congr_left fun x => ?_
  rw [hdep]
  abel

/-- Closing the induction, second identity. -/
theorem step_closeB {ε tj tj' : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1 + 1) => Lf) Lf}
    (hq : HasStrictFDerivAt q R1 0) (hRp : HasFDerivAt Rp R1 0) (hRp0 : Rp 0 = 0)
    (hTm : DifferentiableAt ℂ Tm 0) (hTm0 : Tm 0 = 0)
    (hε : (fun z => q (Tm z) - Tm' (Rp z) - ε fun _ => z) =o[𝓝 0]
      fun z : Lf => ‖z‖ ^ (m + 1 + 1))
    (hid : ∀ z, (ε fun _ => z) + R1 (tj fun _ => z) - tj' (fun _ => R1 z) = 0) :
    (fun z => q (Tm z + tj fun _ => z) - (Tm' (Rp z) + tj' fun _ => Rp z)) =o[𝓝 0]
      fun z : Lf => ‖z‖ ^ (m + 1 + 1) := by
  have hTmt : Tendsto Tm (𝓝 0) (𝓝 0) := by
    have := hTm.continuousAt.tendsto
    rwa [hTm0] at this
  have hhO : (fun z => tj fun _ => z) =O[𝓝 0] fun z : Lf => ‖z‖ ^ (m + 1 + 1) :=
    isBigO_multilinear_diag tj
  have hpow0 : Tendsto (fun x : Lf => ‖x‖ ^ (m + 1 + 1)) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun x : Lf => ‖x‖ ^ (m + 1 + 1)) (𝓝 0) (𝓝 (‖(0 : Lf)‖ ^ (m + 1 + 1))) :=
      ((continuous_norm.pow _).tendsto 0)
    simpa using this
  have hht : Tendsto (fun z => tj fun _ => z) (𝓝 0) (𝓝 0) := hhO.trans_tendsto hpow0
  have e1 := isLittleO_strict_expand hq hTmt hht hhO
  have hR1O : (fun z => R1 z) =O[𝓝 0] fun z : Lf => ‖z‖ ^ 1 :=
    isBigO_of_hasFDerivAt_zero R1.hasFDerivAt (map_zero _)
  have e3 : (fun z => (tj' fun _ => R1 z) - tj' fun _ => Rp z) =o[𝓝 0]
      fun z : Lf => ‖z‖ ^ (m + 1 + 1) :=
    isLittleO_multilinear_diag_sub tj' hR1O (isBigO_of_hasFDerivAt_zero hRp hRp0)
      (isLittleO_sub_of_hasFDerivAt R1.hasFDerivAt hRp (by rw [hRp0, map_zero]))
  refine ((e1.add hε).add e3).congr_left fun z => ?_
  have h0 := hid z
  rw [sub_eq_zero] at h0
  rw [← h0]
  abel

end Generic

section Induct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}
  {σ : ℕ}
  {c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
  {U V : (∀ i, Xb i) → E → LeafSp Xb I} {Q : LeafSp Xb I → E → LeafSp Xb I} {r₀ MU BV : ℝ}

theorem leafProj_blockDiag_leafIncl (L : ∀ i, Xb i →L[ℂ] Xb i) (z : LeafSp Xb I) :
    leafProj Xb I (blockDiag L (leafIncl Xb I z)) = leafDiag I L z := by
  funext i
  rw [leafProj_apply, blockDiag_apply, leafDiag_apply, leafIncl_apply_mem z i.2]

theorem leafIncl_leafDiag (L : ∀ i, Xb i →L[ℂ] Xb i) (z : LeafSp Xb I) :
    leafIncl Xb I (leafDiag I L z) = blockDiag L (leafIncl Xb I z) := by
  funext k
  rw [blockDiag_apply]
  by_cases h : k ∈ I
  · rw [leafIncl_apply_mem _ h, leafIncl_apply_mem _ h, leafDiag_apply]
  · rw [leafIncl_apply_not_mem _ h, leafIncl_apply_not_mem _ h, map_zero]

/-- Two normalised solutions of the invariance equation: `(U, polyR σ c)` and `(V, Q)`. -/
structure Step4Data (S : Set E) (ω : E) (F : (∀ i, Xb i) → E → (∀ i, Xb i)) (I : Finset ι)
    (σ : ℕ)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I))
    (U V : (∀ i, Xb i) → E → LeafSp Xb I) (Q : LeafSp Xb I → E → LeafSp Xb I)
    (r₀ MU BV : ℝ) : Prop where
  r₀_pos : 0 < r₀
  U_holo : ∀ θ ∈ S, DifferentiableOn ℂ (fun x => U x θ) (ball 0 r₀)
  U_bound : ∀ θ ∈ S, ∀ x, ‖x‖ < r₀ → ‖U x θ‖ ≤ MU
  U_zero : ∀ θ ∈ S, U 0 θ = 0
  U_deriv : ∀ θ ∈ S, HasFDerivAt (fun x => U x θ) (leafProj Xb I) 0
  V_holo : ∀ θ ∈ S, DifferentiableOn ℂ (fun x => V x θ) (ball 0 r₀)
  V_bound : ∀ θ ∈ S, ∀ x, ‖x‖ < r₀ → ‖V x θ‖ ≤ BV
  V_zero : ∀ θ ∈ S, V 0 θ = 0
  V_deriv : ∀ θ ∈ S, HasFDerivAt (fun x => V x θ) (leafProj Xb I) 0
  Q_holo : ∀ θ ∈ S, ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (fun z => Q z θ) z
  Q_zero : ∀ θ ∈ S, Q 0 θ = 0
  invU : ∀ θ ∈ S, ∀ᶠ x in 𝓝 0, polyR σ c (U x θ) θ = U (F x θ) (θ + ω)
  invV : ∀ θ ∈ S, ∀ᶠ x in 𝓝 0, Q (V x θ) θ = V (F x θ) (θ + ω)

/-- `V - T_n ∘ U = o(|x|^n)`. -/
def FormalA (U V : (∀ i, Xb i) → E → LeafSp Xb I)
    (t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I))
    (n : ℕ) (θ : E) : Prop :=
  (fun x => V x θ - polyR n t (U x θ) θ) =o[𝓝 0] fun x : (∀ i, Xb i) => ‖x‖ ^ n

/-- `Q ∘ T_n - T_n ∘ R = o(|z|^n)`. -/
def FormalB (ω : E) (σ : ℕ)
    (c : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I))
    (Q : LeafSp Xb I → E → LeafSp Xb I)
    (t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I))
    (n : ℕ) (θ : E) : Prop :=
  (fun z => Q (polyR n t z θ) θ - polyR n t (polyR σ c z θ) (θ + ω)) =o[𝓝 0]
    fun z : LeafSp Xb I => ‖z‖ ^ n

variable (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF)
  (Dt : Step4Data S ω F I σ c U V Q r₀ MU BV)

include H in
/-- **Step 2 combined with the hypothesis of the theorem:** every external tuple of every order
`j ≥ 2` is non-resonant. -/
theorem Thm6Hyp.nonres_all {j : ℕ} (hj : 2 ≤ j) : ∀ i0 ∈ I, ∀ i : Fin j → ι,
    (∃ s, i s ∉ I) → NonResonant α β i0 i := by
  intro i0 hi0 i hext
  by_cases h : (j : ℝ) ≤ beth amin bm
  · exact H.nonres j hj h i0 hi0 i hext
  · obtain ⟨i1, hi1, he⟩ := H.amin_attained
    have hbm0 : 0 < bm := by
      have h1 := H.α_le_β i1
      have h2 := H.β_le i1
      have h3 := H.amin_pos
      linarith
    exact nonResonant_of_beth_lt H.amin_pos hbm0 H.bm_lt_one
      (fun i => (H.α_nonneg i).trans (H.α_le_β i)) H.β_le (H.amin_le i0 hi0) i (not_le.mp h)

include H Dt in
theorem Step4Data.R_deriv {θ : E} (hθ : θ ∈ S) :
    HasFDerivAt (fun z => polyR σ c z θ) (leafDiag I fun i => Λ i θ) 0 :=
  hasFDerivAt_of_conj (w := fun x => U x θ) (w' := fun x => U x (θ + ω)) (f := fun x => F x θ)
    (incl := leafIncl Xb I) ((polyR_differentiable σ c θ) 0) (Dt.U_deriv θ hθ) (Dt.U_zero θ hθ)
    (Dt.U_deriv _ ((H.shift θ).mp hθ)) (H.F_deriv θ hθ) (H.F_zero θ hθ) (Dt.invU θ hθ)
    leafProj_leafIncl (leafProj_blockDiag_leafIncl _)

include H Dt in
theorem Step4Data.Q_deriv {θ : E} (hθ : θ ∈ S) :
    HasFDerivAt (fun z => Q z θ) (leafDiag I fun i => Λ i θ) 0 :=
  hasFDerivAt_of_conj (w := fun x => V x θ) (w' := fun x => V x (θ + ω)) (f := fun x => F x θ)
    (incl := leafIncl Xb I) (Dt.Q_holo θ hθ).self_of_nhds (Dt.V_deriv θ hθ) (Dt.V_zero θ hθ)
    (Dt.V_deriv _ ((H.shift θ).mp hθ)) (H.F_deriv θ hθ) (H.F_zero θ hθ) (Dt.invV θ hθ)
    leafProj_leafIncl (leafProj_blockDiag_leafIncl _)

variable [∀ i, CompleteSpace (Xb i)]

include H Dt in
theorem Step4Data.Q_strict {θ : E} (hθ : θ ∈ S) :
    HasStrictFDerivAt (fun z => Q z θ) (leafDiag I fun i => Λ i θ) 0 := by
  obtain ⟨r1, hr1, hb⟩ := Metric.eventually_nhds_iff_ball.mp (Dt.Q_holo θ hθ)
  have hdo : DifferentiableOn ℂ (fun z => Q z θ) (ball 0 r1) :=
    fun z hz => (hb z hz).differentiableWithinAt
  have han : AnalyticAt ℂ (fun z => Q z θ) 0 :=
    hdo.analyticAt_of_completeSpace (ball_mem_nhds 0 hr1)
  have h := han.hasStrictFDerivAt
  rwa [(Dt.Q_deriv H hθ).fderiv] at h

/-- The identity `z^{⊗1} ↦ z` as a `1`-linear map. -/
noncomputable def idCMM (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] :
    ContinuousMultilinearMap ℂ (fun _ : Fin (0 + 1) => Z) Z :=
  (ContinuousMultilinearMap.ofSubsingleton ℂ Z Z (0 : Fin 1) (ContinuousLinearMap.id ℂ Z) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 1 => Z) Z)

theorem idCMM_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (z : Z) :
    idCMM Z (fun _ => z) = z := by
  show (ContinuousMultilinearMap.ofSubsingleton ℂ Z Z (0 : Fin 1) (ContinuousLinearMap.id ℂ Z))
    (fun _ : Fin 1 => z) = z
  simp

include H Dt in
/-- Base case `n = 1`: `T_1 = id`. -/
theorem Thm6Hyp.step4_base :
    ∃ t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I),
      (∀ k, ∃ B, ∀ θ ∈ S, ‖t k θ‖ ≤ B) ∧
      ∀ θ ∈ S, FormalA U V t (0 + 1) θ ∧ FormalB ω σ c Q t (0 + 1) θ := by
  set t0 : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I)
    (LeafSp Xb I) := fun _ _ => 0 with ht0
  set t := Function.update t0 (0 + 1) (fun _ : E => idCMM (LeafSp Xb I)) with ht
  have hpoly : ∀ z θ, polyR (0 + 1) t z θ = z := fun z θ => by
    rw [ht, polyR_update_s4, idCMM_apply]
    simp [polyR]
  refine ⟨t, bounded_update (fun k => ⟨0, fun θ _ => by simp [ht0]⟩)
    ⟨‖idCMM (LeafSp Xb I)‖, fun _ _ => le_rfl⟩, fun θ hθ => ⟨?_, ?_⟩⟩
  · unfold FormalA
    simp only [hpoly]
    exact isLittleO_sub_of_hasFDerivAt (Dt.V_deriv θ hθ) (Dt.U_deriv θ hθ)
      (by rw [Dt.V_zero θ hθ, Dt.U_zero θ hθ])
  · unfold FormalB
    simp only [hpoly]
    exact isLittleO_sub_of_hasFDerivAt (Dt.Q_deriv H hθ) (Dt.R_deriv H hθ)
      (by rw [Dt.Q_zero θ hθ, polyR_zero_s4])

include H Dt in
/-- Induction step `n = m + 1 → m + 2`. -/
theorem Thm6Hyp.step4_step (m : ℕ)
    {t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (htb : ∀ k, ∃ B, ∀ θ ∈ S, ‖t k θ‖ ≤ B)
    (hA : ∀ θ ∈ S, FormalA U V t (m + 1) θ) (hB : ∀ θ ∈ S, FormalB ω σ c Q t (m + 1) θ) :
    ∃ tj : E → ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1 + 1) => LeafSp Xb I)
        (LeafSp Xb I),
      (∃ B, ∀ θ ∈ S, ‖tj θ‖ ≤ B) ∧
      ∀ θ ∈ S, FormalA U V (Function.update t (m + 1 + 1) tj) (m + 1 + 1) θ ∧
        FormalB ω σ c Q (Function.update t (m + 1 + 1) tj) (m + 1 + 1) θ := by
  classical
  set D : (∀ i, Xb i) → E → LeafSp Xb I :=
    fun x θ => V x θ - polyR (m + 1) t (U x θ) θ with hD
  set Ee : LeafSp Xb I → E → LeafSp Xb I :=
    fun z θ => Q (polyR (m + 1) t z θ) θ - polyR (m + 1) t (polyR σ c z θ) (θ + ω) with hEe
  set d := taylorCoeff D (m + 1 + 1) with hd
  set ε := taylorCoeff Ee (m + 1 + 1) with hε
  have hDdiff : ∀ θ ∈ S, DifferentiableOn ℂ (fun x => D x θ) (ball 0 r₀) := fun θ hθ =>
    (Dt.V_holo θ hθ).sub
      ((polyR_differentiable (m + 1) t θ).comp_differentiableOn (Dt.U_holo θ hθ))
  have hDo : ∀ θ ∈ S, (fun x => D x θ - d θ fun _ => x) =o[𝓝 0]
      fun x : (∀ i, Xb i) => ‖x‖ ^ (m + 1 + 1) := fun θ hθ => by
    have hO : (fun x => D x θ) =O[𝓝 0] fun x : (∀ i, Xb i) => ‖x‖ ^ (m + 1 + 1) :=
      isBigO_succ_of_isLittleO (eventually_differentiableAt_of_ball Dt.r₀_pos (hDdiff θ hθ))
        (hA θ hθ)
    exact (taylorCoeff_isBigO Dt.r₀_pos (hDdiff θ hθ) hO).trans_isLittleO
      (isLittleO_norm_pow_succ _)
  have hEdiff : ∀ θ ∈ S, ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (fun z => Ee z θ) z := fun θ hθ => by
    have h1 := eventually_differentiableAt_comp (Dt.Q_holo θ hθ)
      (Eventually.of_forall fun z => (polyR_differentiable (m + 1) t θ) z) (polyR_zero_s4 _ _ _)
    have h2 : ∀ z, DifferentiableAt ℂ
        (fun z => polyR (m + 1) t (polyR σ c z θ) (θ + ω)) z := fun z =>
      ((polyR_differentiable (m + 1) t (θ + ω)).comp (polyR_differentiable σ c θ)) z
    filter_upwards [h1] with z hz
    exact hz.sub (h2 z)
  have hEo : ∀ θ ∈ S, (fun z => Ee z θ - ε θ fun _ => z) =o[𝓝 0]
      fun z : LeafSp Xb I => ‖z‖ ^ (m + 1 + 1) := fun θ hθ => by
    obtain ⟨r1, hr1, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hEdiff θ hθ)
    have hdo : DifferentiableOn ℂ (fun z => Ee z θ) (ball 0 r1) :=
      fun z hz => (hb z hz).differentiableWithinAt
    have hO : (fun z => Ee z θ) =O[𝓝 0] fun z : LeafSp Xb I => ‖z‖ ^ (m + 1 + 1) :=
      isBigO_succ_of_isLittleO (hEdiff θ hθ) (hB θ hθ)
    exact (taylorCoeff_isBigO hr1 hdo hO).trans_isLittleO (isLittleO_norm_pow_succ _)
  -- the coefficient `d` is bounded on `S`
  obtain ⟨Cp, hCp⟩ := polyR_bound (S := S) (m + 1) htb MU
  obtain ⟨K, hK0, hK⟩ := exists_cauchy_const (X := ∀ i, Xb i) (Y := LeafSp Xb I) (m + 1 + 1)
  have hdb : ∀ θ ∈ S, ‖d θ‖
      ≤ ‖(((m + 1 + 1).factorial : ℂ)⁻¹)‖ * (K * (BV + Cp) / r₀ ^ (m + 1 + 1)) := fun θ hθ => by
    rw [hd]
    unfold taylorCoeff
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left
      (hK _ 0 r₀ (BV + Cp) Dt.r₀_pos (hDdiff θ hθ) fun y hy => ?_) (norm_nonneg _)
    have hy' : ‖y‖ < r₀ := by simpa using hy
    calc ‖D y θ‖ ≤ ‖V y θ‖ + ‖polyR (m + 1) t (U y θ) θ‖ := norm_sub_le _ _
      _ ≤ BV + Cp := add_le_add (Dt.V_bound θ hθ y hy') (hCp θ hθ _ (Dt.U_bound θ hθ y hy'))
  -- the order-`j` identity
  have hid : ∀ θ ∈ S, ∀ x, d (θ + ω) (fun _ => blockDiag (fun i => Λ i θ) x)
      - leafDiag I (fun i => Λ i θ) (d θ fun _ => x) - ε θ (fun _ => leafProj Xb I x) = 0 :=
    fun θ hθ =>
      step_identity (u := fun x => U x θ) (u' := fun x => U x (θ + ω)) (v := fun x => V x θ)
        (v' := fun x => V x (θ + ω)) (f := fun x => F x θ) (Rp := fun z => polyR σ c z θ)
        (q := fun z => Q z θ) (Tm := fun z => polyR (m + 1) t z θ)
        (Tm' := fun z => polyR (m + 1) t z (θ + ω))
        (Dt.U_deriv θ hθ) (Dt.U_zero θ hθ) (H.F_deriv θ hθ) (H.F_zero θ hθ)
        (Dt.Q_strict H hθ) ((polyR_differentiable _ _ _) 0) (polyR_zero_s4 _ _ _)
        (Dt.invU θ hθ) (Dt.invV θ hθ) (hDo θ hθ) (hDo (θ + ω) ((H.shift θ).mp hθ)) (hEo θ hθ)
  have hdep := H.order_unique (H.nonres_all (j := m + 1 + 1) (by omega)) hdb
    (g := ε) fun θ hθ x => sub_eq_zero.mp (hid θ hθ x)
  -- the new coefficient
  set tj : E → ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1 + 1) => LeafSp Xb I)
      (LeafSp Xb I) := fun θ => (d θ).compContinuousLinearMap fun _ => leafIncl Xb I with htj
  have htj_apply : ∀ θ z, tj θ (fun _ => z) = d θ fun _ => leafIncl Xb I z := fun θ z => rfl
  refine ⟨tj, ⟨‖(((m + 1 + 1).factorial : ℂ)⁻¹)‖ * (K * (BV + Cp) / r₀ ^ (m + 1 + 1))
    * ∏ _i : Fin (m + 1 + 1), ‖leafIncl Xb I‖, fun θ hθ => ?_⟩, fun θ hθ => ⟨?_, ?_⟩⟩
  · exact ((d θ).norm_compContinuousLinearMap_le _).trans
      (mul_le_mul_of_nonneg_right (hdb θ hθ) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  · unfold FormalA
    refine (step_closeA (u := fun x => U x θ) (v := fun x => V x θ)
      (Tm := fun z => polyR (m + 1) t z θ) (tj := tj θ) (Dt.U_deriv θ hθ) (Dt.U_zero θ hθ)
      (hDo θ hθ) fun x => ?_).congr_left fun x => ?_
    · rw [htj_apply]; exact hdep θ hθ x
    · rw [polyR_update_s4]
  · unfold FormalB
    have hidB : ∀ z, (ε θ fun _ => z) + leafDiag I (fun i => Λ i θ) (tj θ fun _ => z)
        - tj (θ + ω) (fun _ => leafDiag I (fun i => Λ i θ) z) = 0 := fun z => by
      have h1 := hid θ hθ (leafIncl Xb I z)
      rw [leafProj_leafIncl, ← leafIncl_leafDiag] at h1
      rw [htj_apply, htj_apply]
      rw [sub_sub, sub_eq_zero] at h1
      rw [h1]
      abel
    refine (step_closeB (q := fun z => Q z θ) (Rp := fun z => polyR σ c z θ)
      (Tm := fun z => polyR (m + 1) t z θ) (Tm' := fun z => polyR (m + 1) t z (θ + ω))
      (Dt.Q_strict H hθ) (Dt.R_deriv H hθ) (polyR_zero_s4 _ _ _)
      ((polyR_differentiable _ _ _) 0) (polyR_zero_s4 _ _ _) (hEo θ hθ) hidB).congr_left
      fun z => ?_
    rw [polyR_update_s4, polyR_update_s4]

include H Dt in
/-- **Formal conjugacy to all orders.** -/
theorem Thm6Hyp.step4_all (n : ℕ) :
    ∃ t : ∀ j : ℕ, E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I),
      (∀ k, ∃ B, ∀ θ ∈ S, ‖t k θ‖ ≤ B) ∧
      ∀ θ ∈ S, FormalA U V t (n + 1) θ ∧ FormalB ω σ c Q t (n + 1) θ := by
  induction n with
  | zero => exact H.step4_base Dt
  | succ n ih =>
    obtain ⟨t, htb, hAB⟩ := ih
    obtain ⟨tj, htjb, h⟩ := H.step4_step Dt n htb (fun θ hθ => (hAB θ hθ).1)
      fun θ hθ => (hAB θ hθ).2
    exact ⟨Function.update t (n + 1 + 1) tj, bounded_update htb htjb, h⟩

include H Dt in
/-- The hypothesis `hformal` of `step4_convergence`: for every order `j` there is a map `T_j`
with `V(x,θ) - T_j(U(x,θ)) = O(|x|^{j+1})`. -/
theorem Thm6Hyp.step4_formal {θ : E} (hθ : θ ∈ S) (j : ℕ) :
    ∃ Tj : LeafSp Xb I → LeafSp Xb I,
      (fun x => V x θ - Tj (U x θ)) =O[𝓝 0] fun x : (∀ i, Xb i) => ‖x‖ ^ (j + 1) := by
  cases j with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simpa using isBigO_of_hasFDerivAt_zero (Dt.V_deriv θ hθ) (Dt.V_zero θ hθ)
  | succ n =>
    obtain ⟨t, -, hAB⟩ := H.step4_all Dt n
    refine ⟨fun z => polyR (n + 1) t z θ, ?_⟩
    have hdiff : DifferentiableOn ℂ (fun x => V x θ - polyR (n + 1) t (U x θ) θ) (ball 0 r₀) :=
      (Dt.V_holo θ hθ).sub
        ((polyR_differentiable (n + 1) t θ).comp_differentiableOn (Dt.U_holo θ hθ))
    exact isBigO_succ_of_isLittleO (eventually_differentiableAt_of_ball Dt.r₀_pos hdiff)
      (hAB θ hθ).1

end Induct

end QPFoliation
