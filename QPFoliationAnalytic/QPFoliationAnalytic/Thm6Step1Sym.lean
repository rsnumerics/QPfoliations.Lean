import Mathlib
import QPFoliationAnalytic.Thm6Step1Asymp
import QPFoliationAnalytic.Thm6Sym

/-!
# Theorem 7, Step 1: symmetries of the order-by-order construction

Tools to show that the polynomial approximation of Step 1 inherits every symmetry
`Thm6Sym S ω F Λ γ φ J` of the data (realness, periodicity):

* `taylorCoeff_equivariant`: Taylor coefficients of an equivariant map are equivariant;
* `conjCMM`: the conjugate `m ↦ B (f (A m₁, …, A m_j))` of a `ℂ`-multilinear map by
  `φ`-semilinear and `φ⁻¹`-semilinear isometries is again `ℂ`-multilinear;
* `Thm6Hyp.order_unique_full`: uniqueness of the normalised solution `(u, r)` of the order-`j`
  equation (`u` has no internal resonant terms, `r` has only internal resonant terms);
* `Thm6Hyp.order_equivariant`: hence, for an equivariant right-hand side `e`, the normalised
  solution is equivariant.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace QPFoliation

open Filter Topology Set Metric

/-! ## Taylor coefficients of equivariant maps -/

section TaylorSym

variable {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Taylor coefficients of an equivariant map.** If `G(A x, θ') = B G(x, θ)` near `x = 0`, where
`A`, `B` are real-linear and `B` is `φ`-semilinear, and both slices are holomorphic near `0`,
then the Taylor coefficients satisfy `e(θ')(A m₁, …, A m_j) = B e(θ)(m₁, …, m_j)`. -/
theorem taylorCoeff_equivariant {G : X → E → Y} {θ θ' : E} {j : ℕ} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ (fun x => G x θ) (ball 0 r))
    (hG' : DifferentiableOn ℂ (fun x => G x θ') (ball 0 r))
    (A : X ≃L[ℝ] X) (B : Y ≃L[ℝ] Y) (φ : ℂ →+* ℂ) (hB : ∀ (c : ℂ) y, B (c • y) = φ c • B y)
    (hsym : ∀ᶠ x in 𝓝 0, G (A x) θ' = B (G x θ)) (m : Fin j → X) :
    taylorCoeff G j θ' (fun s => A (m s)) = B (taylorCoeff G j θ m) := by
  set f : X → Y := fun x => G x θ with hf
  set g : X → Y := fun x => G x θ' with hg
  have hfc : ContDiffAt ℂ j f 0 :=
    ((hG.analyticOnNhd_of_completeSpace isOpen_ball) 0 (mem_ball_self hr)).contDiffAt
  have hgc : ContDiffAt ℂ j g 0 :=
    ((hG'.analyticOnNhd_of_completeSpace isOpen_ball) 0 (mem_ball_self hr)).contDiffAt
  have hfR := hfc.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  have hgR := hgc.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  have hev : (g ∘ A) =ᶠ[𝓝 0] (B ∘ f) := hsym
  have hR := (hev.iteratedFDeriv ℝ j).eq_of_nhds
  have hL : iteratedFDeriv ℝ j (g ∘ A) 0
      = (iteratedFDeriv ℝ j g (A 0)).compContinuousLinearMap fun _ => (A : X →L[ℝ] X) := by
    have := A.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (mem_univ (A 0)) j
    simpa [iteratedFDerivWithin_univ] using this
  have hRR : iteratedFDeriv ℝ j (B ∘ f) 0
      = (B : Y →L[ℝ] Y).compContinuousMultilinearMap (iteratedFDeriv ℝ j f 0) :=
    B.iteratedFDeriv_comp_left
  rw [hL, hRR, map_zero] at hR
  have key : iteratedFDeriv ℂ j g 0 (fun s => A (m s)) = B (iteratedFDeriv ℂ j f 0 m) := by
    have h1 := congrArg (fun w : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) Y => w m) hR
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe] at h1
    rw [← hfR, ← hgR] at h1
    simpa using h1
  unfold taylorCoeff
  rw [ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.smul_apply, key, hB,
    map_inv₀, map_natCast]

end TaylorSym

/-! ## Conjugated multilinear maps -/

section Conj

variable {κ : Type*} [Fintype κ] {M : κ → Type*} [∀ s, NormedAddCommGroup (M s)]
  [∀ s, NormedSpace ℂ (M s)] {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]

/-- The conjugate `m ↦ B (f (A₁ m₁, …, A_j m_j))` of a `ℂ`-multilinear map `f` by norm-preserving
additive maps `A_s` (`φ`-semilinear) and `B` (`φ⁻¹`-semilinear); it is again `ℂ`-multilinear. -/
noncomputable def conjCMM (φ : ℂ →+* ℂ) (f : ContinuousMultilinearMap ℂ M N)
    (A : ∀ s, M s → M s) (B : N → N)
    (hAadd : ∀ s x y, A s (x + y) = A s x + A s y)
    (hAsmul : ∀ s (c : ℂ) x, A s (c • x) = φ c • A s x) (hAnorm : ∀ s x, ‖A s x‖ = ‖x‖)
    (hBadd : ∀ y z, B (y + z) = B y + B z) (hBsmul : ∀ (c : ℂ) y, B (φ c • y) = c • B y)
    (hBnorm : ∀ y, ‖B y‖ = ‖y‖) : ContinuousMultilinearMap ℂ M N :=
  MultilinearMap.mkContinuous
    { toFun := fun m => B (f fun s => A s (m s))
      map_update_add' := fun m i x y => by
        have h : ∀ z, (fun s => A s (Function.update m i z s))
            = Function.update (fun s => A s (m s)) i (A i z) := fun z => by
          funext s; exact Function.apply_update (fun s => A s) m i z s
        simp only [h, hAadd, f.map_update_add, hBadd]
      map_update_smul' := fun m i c x => by
        have h : ∀ z, (fun s => A s (Function.update m i z s))
            = Function.update (fun s => A s (m s)) i (A i z) := fun z => by
          funext s; exact Function.apply_update (fun s => A s) m i z s
        simp only [h, hAsmul, f.map_update_smul, hBsmul, RingHom.id_apply] }
    ‖f‖ fun m => by
      simp only [MultilinearMap.coe_mk, hBnorm]
      refine (f.le_opNorm _).trans (le_of_eq ?_)
      simp only [hAnorm]

theorem conjCMM_apply (φ : ℂ →+* ℂ) (f : ContinuousMultilinearMap ℂ M N)
    (A : ∀ s, M s → M s) (B : N → N) (hAadd) (hAsmul) (hAnorm) (hBadd) (hBsmul) (hBnorm)
    (m : ∀ s, M s) :
    conjCMM φ f A B hAadd hAsmul hAnorm hBadd hBsmul hBnorm m = B (f fun s => A s (m s)) := rfl

theorem norm_conjCMM_le (φ : ℂ →+* ℂ) (f : ContinuousMultilinearMap ℂ M N)
    (A : ∀ s, M s → M s) (B : N → N) (hAadd) (hAsmul) (hAnorm) (hBadd) (hBsmul) (hBnorm) :
    ‖conjCMM φ f A B hAadd hAsmul hAnorm hBadd hBsmul hBnorm‖ ≤ ‖f‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

end Conj

/-! ## Uniqueness and equivariance of the normalised order-`j` solution -/

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

/-- `U¹` maps a block of `I` to the same block of the leaf space. -/
theorem leafProj_single_mem (k : I) (y : Xb k) :
    leafProj Xb I (Pi.single (k : ι) y) = (Pi.single k y : LeafSp Xb I) := by
  funext i
  rw [leafProj_apply]
  by_cases h : i = k
  · subst h; simp
  · have h' : (i : ι) ≠ k := fun h'' => h (Subtype.ext h'')
    simp [h, h']

/-- **Taylor coefficients of an equivariant residual.** If `G(J x, θ') = J G(x, θ)` on the ball of
radius `r` and both slices are holomorphic there, then the Taylor coefficients satisfy
`e(θ')(J m₁, …, J m_j) = J e(θ)(m₁, …, m_j)`. -/
theorem taylorCoeff_symJ [∀ i, CompleteSpace (Xb i)] {φ : ℂ →+* ℂ} {J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i}
    (hJ : ∀ i (c : ℂ) (y : Xb i), J i (c • y) = φ c • J i y)
    {G : (∀ i, Xb i) → E → LeafSp Xb I} {θ θ' : E} {j : ℕ} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ (fun x => G x θ) (ball 0 r))
    (hG' : DifferentiableOn ℂ (fun x => G x θ') (ball 0 r))
    (hsym : ∀ x, ‖x‖ < r → G (symJ J x) θ' = symJI I J (G x θ)) (m : Fin j → ∀ i, Xb i) :
    taylorCoeff G j θ' (fun s => symJ J (m s)) = symJI I J (taylorCoeff G j θ m) := by
  set A : (∀ i, Xb i) ≃L[ℝ] (∀ i, Xb i) :=
    ContinuousLinearEquiv.piCongrRight fun i => (J i).toContinuousLinearEquiv with hA
  set B : LeafSp Xb I ≃L[ℝ] LeafSp Xb I :=
    ContinuousLinearEquiv.piCongrRight fun i : I => (J i).toContinuousLinearEquiv with hB
  have hAx : ∀ x, A x = symJ J x := fun _ => rfl
  have hBz : ∀ z, B z = symJI I J z := fun _ => rfl
  have h := taylorCoeff_equivariant (G := G) (θ := θ) (θ' := θ') (j := j) hr hG hG' A B φ
    (fun c z => by rw [hBz, hBz]; funext i; simp [hJ])
    (by
      filter_upwards [ball_mem_nhds (0 : ∀ i, Xb i) hr] with x hx
      rw [hAx, hBz]
      exact hsym x (by simpa using hx)) m
  simpa only [hAx, hBz] using h

namespace Thm6Hyp

variable (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) [∀ i, CompleteSpace (Xb i)]
include H

/-- **Uniqueness of the normalised order-`j` solution** (homogeneous form). Let `d` be bounded
on `S`, without internal resonant components, and `g` without internal non-resonant components,
such that `d(θ+ω)(Λ(θ)m₁,…) - R¹(θ) d(θ)(m) - g(θ)(U¹m₁,…) = 0` on `S`. If all external tuples
of order `j` are non-resonant, then `d = 0` and `g = 0` on `S`. -/
theorem order_unique_full {j : ℕ}
    (hnr : ∀ i0 ∈ I, ∀ i : Fin j → ι, (∃ s, i s ∉ I) → NonResonant α β i0 i)
    {d : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I)}
    {g : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    {M : ℝ} (hd : ∀ θ ∈ S, ‖d θ‖ ≤ M)
    (hdn : ∀ θ ∈ S, ∀ (i0 : I) (i : Fin j → I), ¬ NonResonant α β (i0 : ι) (fun s => (i s : ι)) →
      ∀ m : ∀ s, Xb (i s), d θ (fun s => Pi.single (i s : ι) (m s)) i0 = 0)
    (hgn : ∀ θ ∈ S, ∀ (i0 : I) (i : Fin j → I), NonResonant α β (i0 : ι) (fun s => (i s : ι)) →
      ∀ m : ∀ s, Xb (i s), g θ (fun s => Pi.single (i s) (m s)) i0 = 0)
    (h : ∀ θ ∈ S, ∀ m : Fin j → ∀ i, Xb i, d (θ + ω) (fun s => blockDiag (fun i => Λ i θ) (m s))
      - leafDiag I (fun i => Λ i θ) (d θ m) - g θ (fun s => leafProj Xb I (m s)) = 0) :
    ∀ θ ∈ S, d θ = 0 ∧ g θ = 0 := by
  classical
  -- the component equation
  have hcomp : ∀ θ ∈ S, ∀ (i0 : I) (i : Fin j → ι) (mm : ∀ s, Xb (i s)),
      d (θ + ω) (fun s => Pi.single (i s) (Λ (i s) θ (mm s))) i0
        - Λ i0 θ (d θ (fun s => Pi.single (i s) (mm s)) i0)
        - g θ (fun s => leafProj Xb I (Pi.single (i s) (mm s))) i0 = 0 := by
    intro θ hθ i0 i mm
    have hk := congrFun (h θ hθ fun s => Pi.single (i s) (mm s)) i0
    simpa only [blockDiag_single, Pi.sub_apply, leafDiag_apply, Pi.zero_apply] using hk
  -- components solved by the homological equation vanish
  have hsolv : ∀ (i0 : I) (i : Fin j → ι),
      (∀ θ ∈ S, ∀ mm : ∀ s, Xb (i s), g θ (fun s => leafProj Xb I (Pi.single (i s) (mm s))) i0 = 0)
      → NonResonant α β i0 i →
      ∀ θ ∈ S, ∀ mm : ∀ s, Xb (i s), d θ (fun s => Pi.single (i s) (mm s)) i0 = 0 := by
    intro i0 i hg0 hnr' θ hθ mm
    set T : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) :=
      (ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun s => Xb (i s)) (LeafSp Xb I)
        (Xb i0) (ContinuousLinearMap.proj i0)).comp (blkCompL Xb (LeafSp Xb I) i) with hT
    have hTa : ∀ (c : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I))
        (m : ∀ s, Xb (i s)), T c m = c (fun s => Pi.single (i s) (m s)) i0 := fun _ _ => rfl
    have hv := H.homological_unique (i0 : ι) i (H.amin_pos.trans_le (H.amin_le i0 i0.2))
      hnr' (v := fun θ => T (d θ)) (M := ‖T‖ * max M 0)
      (fun θ hθ => (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hd θ hθ).trans (le_max_left _ _)) (norm_nonneg _)))
      (fun θ hθ => by
        ext mm
        simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hTa]
        have hk := hcomp θ hθ i0 i mm
        rw [hg0 θ hθ mm, sub_zero] at hk
        exact sub_eq_zero.mp hk)
    have := congrArg (fun w : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) => w mm)
      (hv θ hθ)
    exact this
  -- external components of `d`
  have hext : ∀ (i0 : I) (i : Fin j → ι), (∃ s, i s ∉ I) →
      ∀ θ ∈ S, ∀ mm : ∀ s, Xb (i s), d θ (fun s => Pi.single (i s) (mm s)) i0 = 0 := by
    intro i0 i hex
    refine hsolv i0 i (fun θ hθ mm => ?_) (hnr i0 i0.2 i hex)
    obtain ⟨s0, hs0⟩ := hex
    have : g θ (fun s => leafProj Xb I (Pi.single (i s) (mm s))) = 0 :=
      (g θ).map_coord_zero s0 (leafProj_single_not_mem hs0 _)
    rw [this]; rfl
  -- internal components
  have hint : ∀ (i0 : I) (i : Fin j → I), ∀ θ ∈ S,
      (∀ mm : ∀ s, Xb (i s), d θ (fun s => Pi.single (i s : ι) (mm s)) i0 = 0) ∧
      ∀ mm : ∀ s, Xb (i s), g θ (fun s => Pi.single (i s) (mm s)) i0 = 0 := by
    intro i0 i θ hθ
    by_cases hres : NonResonant α β (i0 : ι) (fun s => (i s : ι))
    · refine ⟨hsolv i0 (fun s => (i s : ι)) (fun θ hθ mm => ?_) hres θ hθ,
        hgn θ hθ i0 i hres⟩
      simp only [leafProj_single_mem]
      exact hgn θ hθ i0 i hres mm
    · refine ⟨hdn θ hθ i0 i hres, fun mm => ?_⟩
      have hk := hcomp θ hθ i0 (fun s => (i s : ι)) mm
      rw [hdn (θ + ω) ((H.shift θ).mp hθ) i0 i hres, hdn θ hθ i0 i hres, map_zero,
        sub_zero, zero_sub, neg_eq_zero] at hk
      simpa only [leafProj_single_mem] using hk
  intro θ hθ
  constructor
  · ext m i0
    rw [sum_blkComp, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [blkComp_apply]
    by_cases hex : ∃ s, i s ∉ I
    · exact hext i0 i hex θ hθ _
    · have hin : ∀ s, i s ∈ I := fun s => by by_contra hs; exact hex ⟨s, hs⟩
      exact (hint i0 (fun s => ⟨i s, hin s⟩) θ hθ).1 _
  · ext z i0
    rw [sum_blkComp (Xb := fun i : I => Xb i), Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [blkComp_apply]
    exact (hint i0 i θ hθ).2 _

/-- **Equivariance of the normalised order-`j` solution.** For a symmetry `(γ, φ, J)` of the
data and an equivariant right-hand side `e`, the (unique) normalised bounded solution `(u, r)` of
`u(θ+ω)(Λ(θ)m₁,…) - R¹(θ) u(θ)(m) - r(θ)(U¹m₁,…) = e(θ)(m)` is equivariant on `S`. -/
theorem order_equivariant {γ : E → E} {φ : ℂ →+* ℂ} {J : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i}
    {rS : ℝ} (HS : Thm6Sym S ω F Λ rS γ φ J) {j : ℕ}
    (hnr : ∀ i0 ∈ I, ∀ i : Fin j → ι, (∃ s, i s ∉ I) → NonResonant α β i0 i)
    {e u : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I)}
    {rr : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    (he : ∀ θ ∈ S, ∀ m : Fin j → ∀ i, Xb i,
      e (γ θ) (fun s => symJ J (m s)) = symJI I J (e θ m))
    {M : ℝ} (hu : ∀ θ ∈ S, ‖u θ‖ ≤ M)
    (hun : ∀ θ ∈ S, ∀ (i0 : I) (i : Fin j → I), ¬ NonResonant α β (i0 : ι) (fun s => (i s : ι)) →
      ∀ m : ∀ s, Xb (i s), u θ (fun s => Pi.single (i s : ι) (m s)) i0 = 0)
    (hrn : ∀ θ ∈ S, ∀ (i0 : I) (i : Fin j → I), NonResonant α β (i0 : ι) (fun s => (i s : ι)) →
      ∀ m : ∀ s, Xb (i s), rr θ (fun s => Pi.single (i s) (m s)) i0 = 0)
    (hsol : ∀ θ ∈ S, ∀ m : Fin j → ∀ i, Xb i,
      u (θ + ω) (fun s => blockDiag (fun i => Λ i θ) (m s))
        - leafDiag I (fun i => Λ i θ) (u θ m) - rr θ (fun s => leafProj Xb I (m s)) = e θ m) :
    (∀ θ ∈ S, ∀ m : Fin j → ∀ i, Xb i, u (γ θ) (fun s => symJ J (m s)) = symJI I J (u θ m)) ∧
    ∀ θ ∈ S, ∀ m : Fin j → LeafSp Xb I,
      rr (γ θ) (fun s => symJI I J (m s)) = symJI I J (rr θ m) := by
  classical
  set Ji : ∀ i, Xb i ≃ₗᵢ[ℝ] Xb i := fun i => (J i).symm with hJi
  have hJi_smul : ∀ (c : ℂ) (z : LeafSp Xb I), symJI I Ji (φ c • z) = c • symJI I Ji z := by
    intro c z
    apply symJI_injective (J := J)
    rw [HS.symJI_smul, symJI_symm', symJI_symm']
  have hJx_add : ∀ (x y : ∀ i, Xb i), symJ J (x + y) = symJ J x + symJ J y := symJ_add
  -- the conjugated solution
  set us : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) :=
    fun θ => conjCMM φ (u (γ θ)) (fun _ => symJ J) (symJI I Ji) (fun _ => symJ_add)
      (fun _ => HS.symJ_smul) (fun _ => norm_symJ) symJI_add hJi_smul norm_symJI with hus
  set rs : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I) :=
    fun θ => conjCMM φ (rr (γ θ)) (fun _ => symJI I J) (symJI I Ji) (fun _ => symJI_add)
      (fun _ => HS.symJI_smul) (fun _ => norm_symJI) symJI_add hJi_smul norm_symJI with hrs
  have hus_apply : ∀ θ m, us θ m = symJI I Ji (u (γ θ) fun s => symJ J (m s)) := fun _ _ => rfl
  have hrs_apply : ∀ θ m, rs θ m = symJI I Ji (rr (γ θ) fun s => symJI I J (m s)) :=
    fun _ _ => rfl
  have hLD : ∀ θ ∈ S, ∀ w : LeafSp Xb I, leafDiag I (fun i => Λ i θ) (symJI I Ji w)
      = symJI I Ji (leafDiag I (fun i => Λ i (γ θ)) w) := by
    intro θ hθ w
    have := HS.leafDiag_sym hθ (symJI I Ji w)
    rw [symJI_symm'] at this
    rw [this, symJI_symm]
  have hU := H.order_unique_full hnr (d := fun θ => us θ - u θ) (g := fun θ => rs θ - rr θ)
    (M := M + M)
    (fun θ hθ => (norm_sub_le _ _).trans (add_le_add
      ((norm_conjCMM_le _ _ _ _ _ _ _ _ _ _).trans (hu _ (HS.γ_mem θ hθ))) (hu θ hθ)))
    (fun θ hθ i0 i hres m => by
      simp only [ContinuousMultilinearMap.sub_apply, Pi.sub_apply, hus_apply, symJI_apply,
        symJ_single, hun θ hθ i0 i hres, hun _ (HS.γ_mem θ hθ) i0 i hres, map_zero, sub_zero])
    (fun θ hθ i0 i hres m => by
      simp only [ContinuousMultilinearMap.sub_apply, Pi.sub_apply, hrs_apply, symJI_apply,
        symJI_single, hrn θ hθ i0 i hres, hrn _ (HS.γ_mem θ hθ) i0 i hres, map_zero, sub_zero])
    (fun θ hθ m => by
      have hγ := HS.γ_mem θ hθ
      have h1 := hsol θ hθ m
      have h2 := hsol (γ θ) hγ fun s => symJ J (m s)
      simp only [ContinuousMultilinearMap.sub_apply, hus_apply, hrs_apply, HS.γ_add,
        ← HS.blockDiag_sym hθ, ← leafProj_symJ, map_sub, hLD θ hθ]
      rw [he θ hθ] at h2
      have h3 : symJI I Ji (u (γ θ + ω) (fun s => blockDiag (fun i => Λ i (γ θ)) (symJ J (m s))))
          - symJI I Ji (leafDiag I (fun i => Λ i (γ θ)) (u (γ θ) fun s => symJ J (m s)))
          - symJI I Ji (rr (γ θ) fun s => leafProj Xb I (symJ J (m s))) = e θ m := by
        rw [← symJI_sub, ← symJI_sub, h2, symJI_symm]
      rw [← h1] at h3
      rw [← sub_eq_zero] at h3
      rw [← h3]
      abel)
  refine ⟨fun θ hθ m => ?_, fun θ hθ m => ?_⟩
  · have h0 := congrArg (fun w => w m) (sub_eq_zero.mp (hU θ hθ).1)
    simp only [hus_apply] at h0
    rw [← h0, symJI_symm']
  · have h0 := congrArg (fun w => w m) (sub_eq_zero.mp (hU θ hθ).2)
    simp only [hrs_apply] at h0
    rw [← h0, symJI_symm']

end Thm6Hyp

end Unique

end QPFoliation
