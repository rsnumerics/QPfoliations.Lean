import Mathlib
import QPFoliationAnalytic.Thm6InfraHom

/-!
# Theorem 7 infrastructure (c), (e): block decomposition and the order-`j` solver

* `polarization_zero`: a multilinear map with zero diagonal has zero symmetrisation;
* `blkComp`, `sum_blkComp`: components of a multilinear map on the product state space;
* `Thm6Hyp.order_solver`: the order-`j` equation of Step 1 in multilinear form (only internal
  resonant terms go into `R`, and `u` has no internal resonant terms);
* `Thm6Hyp.order_unique`: the order-`j` uniqueness statement of Step 4.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace QPFoliation

open Filter Topology

/-! ## Polarisation -/

section Polarization

open Finset

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M N : Type*}
  [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup N] [NormedSpace ℂ N]

theorem forall_mem_compl_iff (r : κ → κ) (s : Finset κ) :
    (∀ a, r a ∈ sᶜ) ↔ s ∈ ((univ.image r)ᶜ).powerset := by
  rw [mem_powerset]
  constructor
  · intro h k hk
    rw [mem_compl, mem_image]
    rintro ⟨a, _, rfl⟩
    exact (mem_compl.mp (h a)) hk
  · intro h a
    rw [mem_compl]
    intro ha
    exact (mem_compl.mp (h ha)) (mem_image_of_mem r (mem_univ a))

/-- **Polarisation.** If a multilinear map vanishes on the diagonal, then its symmetrisation
vanishes. -/
theorem polarization_zero (f : ContinuousMultilinearMap ℂ (fun _ : κ => M) N)
    (h : ∀ x, f (fun _ => x) = 0) (m : κ → M) :
    ∑ σ : Equiv.Perm κ, f (fun a => m (σ a)) = 0 := by
  have key : ∑ s ∈ (univ : Finset κ).powerset,
      ((-1 : ℤ) ^ s.card) • f (fun _ => ∑ k ∈ sᶜ, m k)
      = ∑ r : κ → κ, (if (univ.image r)ᶜ = ∅ then (1 : ℤ) else 0) • f (fun a => m (r a)) := by
    have h1 : ∀ s : Finset κ, ((-1 : ℤ) ^ s.card) • f (fun _ => ∑ k ∈ sᶜ, m k)
        = ∑ r : κ → κ, if s ∈ ((univ.image r)ᶜ).powerset then
            ((-1 : ℤ) ^ s.card) • f (fun a => m (r a)) else 0 := fun s => by
      rw [f.map_sum_finset (fun _ k => m k) (fun _ => sᶜ), smul_sum, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext r
      rw [Fintype.mem_piFinset, mem_filter, forall_mem_compl_iff]
      simp
    rw [sum_congr rfl fun s _ => h1 s, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter, ← sum_smul, ← sum_powerset_neg_one_pow_card]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
  have h0 : ∑ s ∈ (univ : Finset κ).powerset,
      ((-1 : ℤ) ^ s.card) • f (fun _ => ∑ k ∈ sᶜ, m k) = 0 :=
    sum_eq_zero fun s _ => by rw [h, smul_zero]
  rw [key] at h0
  rw [← h0]
  have h2 : ∀ r : κ → κ, (univ.image r)ᶜ = ∅ ↔ Function.Bijective r := fun r => by
    rw [compl_eq_empty_iff, ← Finite.surjective_iff_bijective]
    constructor
    · intro h b
      have : b ∈ univ.image r := by rw [h]; exact mem_univ b
      obtain ⟨a, _, rfl⟩ := mem_image.mp this
      exact ⟨a, rfl⟩
    · exact fun h => image_univ_of_surjective h
  have h3 : ∑ r : κ → κ, (if (univ.image r)ᶜ = ∅ then (1 : ℤ) else 0) • f (fun a => m (r a))
      = ∑ r ∈ univ.filter (fun r : κ → κ => Function.Bijective r), f (fun a => m (r a)) := by
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : Function.Bijective r
    · rw [if_pos ((h2 r).mpr hr), if_pos hr, one_smul]
    · rw [if_neg (mt (h2 r).mp hr), if_neg hr, zero_smul]
  rw [h3]
  refine sum_bij (fun σ _ => (σ : κ → κ)) (fun σ _ => by simp [σ.bijective])
    (fun σ _ σ' _ h => Equiv.ext (congrFun h))
    (fun r hr => ⟨Equiv.ofBijective r (mem_filter.mp hr).2, mem_univ _, rfl⟩) fun _ _ => rfl

end Polarization

/-! ## Components of multilinear maps on the product space -/

section Blocks

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {j : ℕ}

/-- The component of `e` for the index tuple `i = (i₁,…,i_j)`, as a continuous linear function
of `e`. -/
noncomputable def blkCompL (Xb : ι → Type*) [∀ i, NormedAddCommGroup (Xb i)]
    [∀ i, NormedSpace ℂ (Xb i)] (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (i : Fin j → ι) :
    ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) Y →L[ℂ]
      ContinuousMultilinearMap ℂ (fun s => Xb (i s)) Y :=
  ContinuousMultilinearMap.compContinuousLinearMapL fun s =>
    ContinuousLinearMap.single ℂ Xb (i s)

/-- The component of `e` for the index tuple `i`. -/
noncomputable abbrev blkComp (e : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) Y)
    (i : Fin j → ι) : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) Y := blkCompL Xb Y i e

theorem blkComp_apply (e : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) Y)
    (i : Fin j → ι) (m : ∀ s, Xb (i s)) :
    blkComp e i m = e fun s => Pi.single (i s) (m s) := rfl

/-- A multilinear map is the sum of its components. -/
theorem sum_blkComp (e : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) Y)
    (m : Fin j → ∀ i, Xb i) :
    e m = ∑ i : Fin j → ι, blkComp e i fun s => m s (i s) := by
  have h : m = fun s => ∑ k : ι, Pi.single k (m s k) := by
    funext s
    exact (Finset.univ_sum_single (m s)).symm
  conv_lhs => rw [h]
  rw [e.map_sum]
  rfl

end Blocks

/-! ## Coordinate formulas -/

section Coord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {I : Finset ι}

@[simp] theorem leafProj_apply (x : ∀ i, Xb i) (i : I) : leafProj Xb I x i = x i := rfl

@[simp] theorem blockDiag_apply (L : ∀ i, Xb i →L[ℂ] Xb i) (x : ∀ i, Xb i) (i : ι) :
    blockDiag L x i = L i (x i) := rfl

@[simp] theorem leafDiag_apply (L : ∀ i, Xb i →L[ℂ] Xb i) (z : LeafSp Xb I) (i : I) :
    leafDiag I L z i = L i (z i) := rfl

theorem leafIncl_apply_mem (z : LeafSp Xb I) {k : ι} (h : k ∈ I) :
    leafIncl Xb I z k = z ⟨k, h⟩ := by
  simp [leafIncl, h]

theorem leafIncl_apply_not_mem (z : LeafSp Xb I) {k : ι} (h : k ∉ I) :
    leafIncl Xb I z k = 0 := by
  simp [leafIncl, h]

/-- `U¹ W^I = id`. -/
@[simp] theorem leafProj_leafIncl (z : LeafSp Xb I) : leafProj Xb I (leafIncl Xb I z) = z := by
  funext i
  rw [leafProj_apply, leafIncl_apply_mem z i.2]

theorem leafIncl_leafProj_mem (x : ∀ i, Xb i) {k : ι} (h : k ∈ I) :
    leafIncl Xb I (leafProj Xb I x) k = x k := by
  rw [leafIncl_apply_mem _ h]; rfl

/-- `U¹` kills the blocks outside `I`. -/
theorem leafProj_single_not_mem {k : ι} (h : k ∉ I) (y : Xb k) :
    leafProj Xb I (Pi.single k y) = 0 := by
  funext i
  rw [leafProj_apply]
  have : (i : ι) ≠ k := fun hik => h (hik ▸ i.2)
  simp [Pi.single_apply, this]

theorem blockDiag_single (L : ∀ i, Xb i →L[ℂ] Xb i) (k : ι) (y : Xb k) :
    blockDiag L (Pi.single k y) = Pi.single k (L k y) := by
  funext i
  rw [blockDiag_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

end Coord

/-! ## The order-`j` solver (Step 1) -/

section Solver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Xb : ι → Type*} [∀ i, NormedAddCommGroup (Xb i)] [∀ i, NormedSpace ℂ (Xb i)]
variable {S : Set E} {ω : E} {F : (∀ i, Xb i) → E → (∀ i, Xb i)}
  {Λ Λinv : ∀ i, E → Xb i →L[ℂ] Xb i} {α β : ι → ℝ} {I : Finset ι} {amin bm r MF : ℝ}

/-- A multilinear map applied to a tuple with a zero entry in a block outside `I`. -/
theorem blkComp_incl_external {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {j : ℕ}
    (e : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) Y) (i : Fin j → ι)
    (hext : ∃ s, i s ∉ I) (z : LeafSp Xb I) :
    blkComp e i (fun s => leafIncl Xb I z (i s)) = 0 := by
  obtain ⟨s, hs⟩ := hext
  exact (blkComp e i).map_coord_zero s (leafIncl_apply_not_mem z hs)

namespace Thm6Hyp

variable (H : Thm6Hyp S ω F Λ Λinv α β I amin bm r MF) [∀ i, CompleteSpace (Xb i)]
include H

/-- **Order-`j` solver of Step 1.** If all external tuples of order `j` are non-resonant, then
for every bounded holomorphic coefficient `e` there are bounded holomorphic `u` and `r` with
`u(θ+ω)(Λ(θ)x)^{⊗j} - R¹(θ) u(θ) x^{⊗j} - r(θ)(U¹x)^{⊗j} = e(θ) x^{⊗j}`.
Every tuple that satisfies the non-resonance condition, internal or external, is solved by `u`;
only the internal *resonant* terms go into `r` (the simplest form of `R`, part 2 of Theorem 7):
the component `(i₀; i₁,…,i_j)` of `r` vanishes whenever that tuple is non-resonant, and the
internal resonant components of `u` vanish (this normalisation makes `(u, r)` unique,
`Thm6Hyp.order_unique_full`). The equation holds in multilinear (polarised) form,
`u(θ+ω)(Λ(θ)m₁,…,Λ(θ)m_j) - R¹(θ) u(θ)(m) - r(θ)(U¹m₁,…,U¹m_j) = e(θ)(m)`. -/
theorem order_solver (hΛ : ∀ i, DifferentiableOn ℂ (Λ i) S) {j : ℕ}
    (hnr : ∀ i0 ∈ I, ∀ i : Fin j → ι, (∃ s, i s ∉ I) → NonResonant α β i0 i)
    {e : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I)}
    (he : DifferentiableOn ℂ e S) {Me : ℝ} (heb : ∀ θ ∈ S, ‖e θ‖ ≤ Me) :
    ∃ (u : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I))
      (r : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)),
      DifferentiableOn ℂ u S ∧ (∃ M, ∀ θ ∈ S, ‖u θ‖ ≤ M) ∧
      DifferentiableOn ℂ r S ∧ (∃ M, ∀ θ ∈ S, ‖r θ‖ ≤ M) ∧
      (∀ θ (i0 : I) (i : Fin j → I), NonResonant α β (i0 : ι) (fun s => (i s : ι)) →
        ∀ m : ∀ s, Xb (i s), r θ (fun s => Pi.single (i s) (m s)) i0 = 0) ∧
      (∀ θ (i0 : I) (i : Fin j → I), ¬ NonResonant α β (i0 : ι) (fun s => (i s : ι)) →
        ∀ m : ∀ s, Xb (i s), u θ (fun s => Pi.single (i s : ι) (m s)) i0 = 0) ∧
      ∀ θ ∈ S, ∀ m : Fin j → ∀ i, Xb i, u (θ + ω) (fun s => blockDiag (fun i => Λ i θ) (m s))
        - leafDiag I (fun i => Λ i θ) (u θ m) - r θ (fun s => leafProj Xb I (m s)) = e θ m := by
  classical
  -- the component problems
  have hex : ∀ (i0 : I) (i : Fin j → ι),
      ∃ uc rc : E → ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0),
        DifferentiableOn ℂ uc S ∧ (∃ M, ∀ θ ∈ S, ‖uc θ‖ ≤ M) ∧
        DifferentiableOn ℂ rc S ∧ (∃ M, ∀ θ ∈ S, ‖rc θ‖ ≤ M) ∧
        (∀ θ ∈ S, ∀ m : ∀ s, Xb (i s),
          uc (θ + ω) (fun s => Λ (i s) θ (m s)) - Λ i0 θ (uc θ m) - rc θ m
            = blkComp (e θ) i m i0) ∧
        ((∃ s, i s ∉ I) → ∀ θ, rc θ = 0) ∧
        (NonResonant α β i0 i → ∀ θ, rc θ = 0) ∧
        (¬ NonResonant α β i0 i → (∀ s, i s ∈ I) → ∀ θ, uc θ = 0) := by
    intro i0 i
    set T : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) :=
      (ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun s => Xb (i s)) (LeafSp Xb I)
        (Xb i0) (ContinuousLinearMap.proj i0)).comp (blkCompL Xb (LeafSp Xb I) i) with hT
    have hTa : ∀ (c : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I))
        (m : ∀ s, Xb (i s)), T c m = blkComp c i m i0 := fun _ _ => rfl
    have hΓ : DifferentiableOn ℂ (fun θ => T (e θ)) S :=
      T.differentiable.comp_differentiableOn he
    have hΓb : ∀ θ ∈ S, ‖T (e θ)‖ ≤ ‖T‖ * max Me 0 := fun θ hθ =>
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((heb θ hθ).trans (le_max_left _ _))
        (norm_nonneg _))
    by_cases hres : NonResonant α β i0 i ∨ ∃ s, i s ∉ I
    · -- solvable: `u` takes the term, nothing goes into `r`
      have hnr' : NonResonant α β i0 i := hres.elim id (hnr i0 i0.2 i)
      obtain ⟨uc, hd, hb, heq⟩ := H.homological_holo hΛ (i0 : ι) i
        (H.amin_pos.trans_le (H.amin_le i0 i0.2)) hnr' hΓ hΓb
      refine ⟨uc, fun _ => 0, hd, hb, differentiableOn_const _, ⟨0, fun _ _ => by simp⟩,
        fun θ hθ m => ?_, fun _ _ => rfl, fun _ _ => rfl, fun hr hin => ?_⟩
      swap
      · obtain hn | ⟨s, hs⟩ := hres
        · exact absurd hn hr
        · exact absurd (hin s) hs
      have := congrArg (fun w : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) => w m)
        (heq θ hθ)
      simpa [hTa] using this
    · -- internal resonance: the term goes into `r`
      obtain ⟨hres1, hres2⟩ := not_or.mp hres
      refine ⟨fun _ => 0, fun θ => -T (e θ), differentiableOn_const _,
        ⟨0, fun _ _ => by simp⟩, hΓ.neg, ⟨‖T‖ * max Me 0, fun θ hθ => by
          rw [norm_neg]; exact hΓb θ hθ⟩, fun θ hθ m => ?_, fun h => absurd h hres2,
        fun h => absurd h hres1, fun _ _ _ => rfl⟩
      simp [hTa]
  choose uc rc huc_d huc_b hrc_d hrc_b hc_eq hrc_ext hrc_nr huc_res using hex
  choose Mb hMb using huc_b
  choose Mr hMr using hrc_b
  -- assembly operators
  set T2 : ∀ (i0 : I) (i : Fin j → ι),
      ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (Xb i0) :=
    fun i0 i => ContinuousMultilinearMap.compContinuousLinearMapL fun s =>
      (ContinuousLinearMap.proj (i s) : (∀ i, Xb i) →L[ℂ] Xb (i s)) with hT2
  set T1 : ∀ i0 : I, ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (Xb i0) →L[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) :=
    fun i0 => ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin j => ∀ i, Xb i)
      (Xb i0) (LeafSp Xb I) (ContinuousLinearMap.single ℂ (fun i : I => Xb i) i0) with hT1
  set T3 : ∀ (i0 : I) (i : Fin j → ι),
      ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (Xb i0) :=
    fun i0 i => ContinuousMultilinearMap.compContinuousLinearMapL fun s =>
      (ContinuousLinearMap.proj (i s) : (∀ i, Xb i) →L[ℂ] Xb (i s)).comp (leafIncl Xb I) with hT3
  set T4 : ∀ i0 : I, ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (Xb i0) →L[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I) :=
    fun i0 => ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin j => LeafSp Xb I)
      (Xb i0) (LeafSp Xb I) (ContinuousLinearMap.single ℂ (fun i : I => Xb i) i0) with hT4
  set u : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) :=
    fun θ => ∑ i0 : I, T1 i0 (∑ i : Fin j → ι, T2 i0 i (uc i0 i θ)) with hu
  set rr : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I) :=
    fun θ => ∑ i0 : I, T4 i0 (∑ i : Fin j → ι, T3 i0 i (rc i0 i θ)) with hrr
  have hu_apply : ∀ θ (m : Fin j → ∀ i, Xb i) (i0 : I),
      u θ m i0 = ∑ i : Fin j → ι, uc i0 i θ fun s => m s (i s) := by
    intro θ m i0
    have h1 : u θ m = ∑ i0' : I, Pi.single i0' (∑ i : Fin j → ι, uc i0' i θ fun s => m s (i s)) := by
      have hA : ∀ (i0' : I) (c : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (Xb i0')),
          (T1 i0' c) m = Pi.single i0' (c m) := fun _ _ => rfl
      have hB : ∀ (i0' : I) (i : Fin j → ι)
          (c : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0')),
          (T2 i0' i c) m = c fun s => m s (i s) := fun _ _ _ => rfl
      simp only [hu, ContinuousMultilinearMap.sum_apply, hA, hB]
    rw [h1, Finset.univ_sum_single]
  have hr_apply : ∀ θ (z : Fin j → LeafSp Xb I) (i0 : I),
      rr θ z i0 = ∑ i : Fin j → ι, rc i0 i θ fun s => leafIncl Xb I (z s) (i s) := by
    intro θ z i0
    have h1 : rr θ z = ∑ i0' : I,
        Pi.single i0' (∑ i : Fin j → ι, rc i0' i θ fun s => leafIncl Xb I (z s) (i s)) := by
      have hA : ∀ (i0' : I)
          (c : ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (Xb i0')),
          (T4 i0' c) z = Pi.single i0' (c z) := fun _ _ => rfl
      have hB : ∀ (i0' : I) (i : Fin j → ι)
          (c : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0')),
          (T3 i0' i c) z = c fun s => leafIncl Xb I (z s) (i s) := fun _ _ _ => rfl
      simp only [hrr, ContinuousMultilinearMap.sum_apply, hA, hB]
    rw [h1, Finset.univ_sum_single]
  refine ⟨u, rr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact DifferentiableOn.fun_sum fun i0 _ => (T1 i0).differentiable.comp_differentiableOn
      (DifferentiableOn.fun_sum fun i _ =>
        (T2 i0 i).differentiable.comp_differentiableOn (huc_d i0 i))
  · refine ⟨∑ i0 : I, ‖T1 i0‖ * ∑ i : Fin j → ι, ‖T2 i0 i‖ * Mb i0 i, fun θ hθ => ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i0 _ => ?_)
    refine ((T1 i0).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact ((T2 i0 i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hMb i0 i θ hθ) (norm_nonneg _))
  · exact DifferentiableOn.fun_sum fun i0 _ => (T4 i0).differentiable.comp_differentiableOn
      (DifferentiableOn.fun_sum fun i _ =>
        (T3 i0 i).differentiable.comp_differentiableOn (hrc_d i0 i))
  · refine ⟨∑ i0 : I, ‖T4 i0‖ * ∑ i : Fin j → ι, ‖T3 i0 i‖ * Mr i0 i, fun θ hθ => ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i0 _ => ?_)
    refine ((T4 i0).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact ((T3 i0 i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hMr i0 i θ hθ) (norm_nonneg _))
  · -- the simplest form of `r`
    intro θ i0 i hnr' m
    rw [hr_apply]
    refine Finset.sum_eq_zero fun i' _ => ?_
    by_cases hii : i' = fun s => (i s : ι)
    · subst hii
      simp [hrc_nr i0 _ hnr' θ]
    · obtain ⟨s, hs⟩ : ∃ s, i' s ≠ (i s : ι) := by
        by_contra h
        exact hii (funext fun s => not_not.mp fun hne => h ⟨s, hne⟩)
      refine (rc i0 i' θ).map_coord_zero s ?_
      by_cases hm : i' s ∈ I
      · rw [leafIncl_apply_mem _ hm]
        have hne : (⟨i' s, hm⟩ : I) ≠ i s := fun h => hs (by rw [← h])
        exact Pi.single_eq_of_ne hne _
      · exact leafIncl_apply_not_mem _ hm
  · -- `u` has no internal resonant terms
    intro θ i0 i hres m
    rw [hu_apply]
    refine Finset.sum_eq_zero fun i' _ => ?_
    by_cases hii : i' = fun s => (i s : ι)
    · subst hii
      simp [huc_res i0 _ hres (fun s => (i s).2) θ]
    · obtain ⟨s, hs⟩ : ∃ s, i' s ≠ (i s : ι) := by
        by_contra h
        exact hii (funext fun s => not_not.mp fun hne => h ⟨s, hne⟩)
      exact (uc i0 i' θ).map_coord_zero s (Pi.single_eq_of_ne hs _)
  · intro θ hθ m
    funext i0
    have hE : e θ m i0 = ∑ i : Fin j → ι, blkComp (e θ) i (fun s => m s (i s)) i0 := by
      rw [sum_blkComp, Finset.sum_apply]
    simp only [Pi.sub_apply, leafDiag_apply, hu_apply, hr_apply, hE, map_sum, blockDiag_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinc : (rc i0 i θ fun s => leafIncl Xb I (leafProj Xb I (m s)) (i s))
        = rc i0 i θ fun s => m s (i s) := by
      by_cases hext : ∃ s, i s ∉ I
      · simp [hrc_ext i0 i hext θ]
      · have : (fun s => leafIncl Xb I (leafProj Xb I (m s)) (i s)) = fun s => m s (i s) := by
          funext s
          exact leafIncl_leafProj_mem (m s) (by
            by_contra h; exact hext ⟨s, h⟩)
        rw [this]
    rw [hinc, ← hc_eq i0 i θ hθ]

/-- **Order-`j` uniqueness of Step 4.** Let `d` be bounded on `S` and assume that
`d(θ+ω)(Λ(θ)x)^{⊗j} - R¹(θ) d(θ) x^{⊗j}` depends on `x` only through `U¹x` (it equals
`g(θ)(U¹x)^{⊗j}`). If all external tuples of order `j` are non-resonant, then `d(θ) x^{⊗j}`
depends only on `U¹ x`: `d(θ) x^{⊗j} = d(θ) (W^I U¹ x)^{⊗j}`. -/
theorem order_unique {j : ℕ}
    (hnr : ∀ i0 ∈ I, ∀ i : Fin j → ι, (∃ s, i s ∉ I) → NonResonant α β i0 i)
    {d : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I)}
    {g : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => LeafSp Xb I) (LeafSp Xb I)}
    {M : ℝ} (hd : ∀ θ ∈ S, ‖d θ‖ ≤ M)
    (h : ∀ θ ∈ S, ∀ x, d (θ + ω) (fun _ => blockDiag (fun i => Λ i θ) x)
      - leafDiag I (fun i => Λ i θ) (d θ fun _ => x) = g θ (fun _ => leafProj Xb I x)) :
    ∀ θ ∈ S, ∀ x, d θ (fun _ => x) = d θ fun _ => leafIncl Xb I (leafProj Xb I x) := by
  classical
  -- symmetrisation
  set Dm : E → ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) :=
    fun θ => ∑ σ : Equiv.Perm (Fin j), (d θ).domDomCongr σ with hDm
  have hDm_apply : ∀ θ (m : Fin j → ∀ i, Xb i),
      Dm θ m = ∑ σ : Equiv.Perm (Fin j), d θ fun s => m (σ s) := fun θ m => by
    simp only [hDm, ContinuousMultilinearMap.sum_apply]; rfl
  have hDm_norm : ∀ θ ∈ S, ‖Dm θ‖ ≤ ∑ _σ : Equiv.Perm (Fin j), max M 0 := fun θ hθ => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    refine (ContinuousMultilinearMap.opNorm_le_bound (le_max_right _ _) fun m => ?_)
    have h1 : ‖(d θ) fun s => m (σ s)‖ ≤ ‖d θ‖ * ∏ s, ‖m (σ s)‖ := (d θ).le_opNorm _
    have h2 : ∏ s, ‖m (σ s)‖ = ∏ s, ‖m s‖ := Equiv.prod_comp σ fun s => ‖m s‖
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((hd θ hθ).trans (le_max_left _ _))
      (Finset.prod_nonneg fun s _ => norm_nonneg _))
  -- the polarised equation
  have hK : ∀ θ ∈ S, ∀ m : Fin j → ∀ i, Xb i,
      Dm (θ + ω) (fun s => blockDiag (fun i => Λ i θ) (m s))
        - leafDiag I (fun i => Λ i θ) (Dm θ m)
        = ∑ σ : Equiv.Perm (Fin j), g θ fun s => leafProj Xb I (m (σ s)) := by
    intro θ hθ m
    have hz := polarization_zero
      ((d (θ + ω)).compContinuousLinearMap (fun _ => blockDiag fun i => Λ i θ)
        - (leafDiag I fun i => Λ i θ).compContinuousMultilinearMap (d θ)
        - (g θ).compContinuousLinearMap (fun _ => leafProj Xb I))
      (fun x => by
        have := h θ hθ x
        simp only [ContinuousMultilinearMap.sub_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
        rw [this, sub_self]) m
    simp only [ContinuousMultilinearMap.sub_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      Finset.sum_sub_distrib] at hz
    rw [hDm_apply, hDm_apply, map_sum]
    exact sub_eq_zero.mp hz
  -- external components of the symmetrisation vanish
  have hext0 : ∀ (i : Fin j → ι), (∃ s, i s ∉ I) → ∀ θ ∈ S, blkComp (Dm θ) i = 0 := by
    intro i hext θ hθ
    ext m i0
    set T : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) :=
      (ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun s => Xb (i s)) (LeafSp Xb I)
        (Xb i0) (ContinuousLinearMap.proj i0)).comp (blkCompL Xb (LeafSp Xb I) i) with hT
    have hTa : ∀ (c : ContinuousMultilinearMap ℂ (fun _ : Fin j => ∀ i, Xb i) (LeafSp Xb I))
        (m : ∀ s, Xb (i s)), T c m = c (fun s => Pi.single (i s) (m s)) i0 := fun _ _ => rfl
    have hv := H.homological_unique (i0 : ι) i (H.amin_pos.trans_le (H.amin_le i0 i0.2))
      (hnr i0 i0.2 i hext) (v := fun θ => T (Dm θ))
      (M := ‖T‖ * ∑ _σ : Equiv.Perm (Fin j), max M 0)
      (fun θ hθ => (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hDm_norm θ hθ) (norm_nonneg _)))
      (fun θ hθ => by
        ext mm
        simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hTa]
        have hk := congrFun (hK θ hθ fun s => Pi.single (i s) (mm s)) i0
        simp only [blockDiag_single] at hk
        have hg : ∑ σ : Equiv.Perm (Fin j),
            (g θ fun s => leafProj Xb I (Pi.single (i (σ s)) (mm (σ s)))) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          obtain ⟨s0, hs0⟩ := hext
          refine (g θ).map_coord_zero (σ.symm s0) ?_
          have e : σ (σ.symm s0) = s0 := σ.apply_symm_apply s0
          exact leafProj_single_not_mem (by rw [e]; exact hs0) _
        rw [hg] at hk
        exact sub_eq_zero.mp hk)
    have := congrArg (fun w : ContinuousMultilinearMap ℂ (fun s => Xb (i s)) (Xb i0) => w m)
      (hv θ hθ)
    exact this
  intro θ hθ x
  have hD : Dm θ (fun _ => x) = Dm θ fun _ => leafIncl Xb I (leafProj Xb I x) := by
    rw [sum_blkComp, sum_blkComp (Dm θ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hext : ∃ s, i s ∉ I
    · rw [hext0 i hext θ hθ]; rfl
    · have : (fun s => leafIncl Xb I (leafProj Xb I x) (i s)) = fun s => x (i s) := by
        funext s
        exact leafIncl_leafProj_mem x (by
          by_contra h; exact hext ⟨s, h⟩)
      rw [this]
  have hc : ∀ y : ∀ i, Xb i, Dm θ (fun _ => y)
      = ((Fintype.card (Equiv.Perm (Fin j)) : ℕ) : ℂ) • d θ fun _ => y := fun y => by
    rw [hDm_apply, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [hc, hc] at hD
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hD

end Thm6Hyp

end Solver

end QPFoliation
