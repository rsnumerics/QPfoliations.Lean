import QPFoliationAnalytic.Thm6ProjAlg
import QPFoliationAnalytic.StripReflect

/-!
# Realness and periodicity of the data in the frames of Proposition 4

* `proj_sym_real`: if the data are real (`ProjReal`), complex conjugation is a symmetry
  (`Thm6OrigSym`) of the data in the frame `Wq θ y = Σ_i W_i(θ) y_i` of Proposition 4. The frames,
  the blocks `Λ_i`, the torus `K` are real at the real phases and holomorphic, hence satisfy
  `M(conj θ) = conj M(θ)` on the strip by Schwarz reflection (`strip_reflect`).
* `proj_sym_periodic`: if the data are periodic with a real period `p` (`ProjPeriodic`), the shift
  by `p` is a symmetry; the frames are periodic because Gram–Schmidt is pointwise
  (`Prop4Concl.W_pointwise`).
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {conj : E → E}
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

/-- Schwarz reflection for a holomorphic matrix function that is real at the real phases. -/
theorem mat_reflect (hc : IsConj conj) {δ : ℝ} {a b : Type*} {M : E → Matrix a b ℂ}
    (hM : Prop4Hol (strip conj δ) M) (hr : ∀ θ, conj θ = θ → (M θ).map (starRingEnd ℂ) = M θ)
    {θ : E} (hθ : θ ∈ strip conj δ) : M (conj θ) = (M θ).map (starRingEnd ℂ) := by
  ext i j
  exact strip_reflect hc (hM.1 i j) (fun θ h _ => congrFun (congrFun (hr θ h) i) j) hθ

theorem map_conj_eq_of {a b : Type*} {M : Matrix a b ℂ} (h : ∀ i j, starRingEnd ℂ (M i j) = M i j) :
    M.map (starRingEnd ℂ) = M := by
  ext i j; exact h i j

theorem conj_mulVec {a b : Type*} [Fintype b] (M : Matrix a b ℂ) (v : b → ℂ) :
    M.map (starRingEnd ℂ) *ᵥ (fun j => starRingEnd ℂ (v j)) =
      fun i => starRingEnd ℂ ((M *ᵥ v) i) := by
  funext i
  exact (RingHom.map_mulVec (starRingEnd ℂ) M v i).symm

theorem ProjReal.mono {δ δ₀ : ℝ} {F : (n → ℂ) → E → (n → ℂ)} {K : E → (n → ℂ)}
    {r : ℝ} {A : E → Matrix n n ℂ} {P : ι → E → Matrix n n ℂ} (h : ProjReal conj δ₀ r F K A P)
    (hδ : δ ≤ δ₀) : ProjReal conj δ r F K A P :=
  ⟨fun θ hθ => h.1 θ (lt_of_lt_of_le hθ hδ), h.2⟩

theorem ProjPeriodic.mono {δ δ₀ : ℝ} {F : (n → ℂ) → E → (n → ℂ)} {K : E → (n → ℂ)}
    {A : E → Matrix n n ℂ} {P : ι → E → Matrix n n ℂ} {V : ∀ i, E → Matrix n (Fin (d i)) ℂ}
    {p : E} (h : ProjPeriodic conj δ₀ F K A P V p) (hδ : δ ≤ δ₀) :
    ProjPeriodic conj δ F K A P V p :=
  ⟨fun θ hθ => h.1 θ (lt_of_lt_of_le hθ hδ), h.2⟩

variable {ω : E} {δ δ₀ : ℝ} {F : (n → ℂ) → E → (n → ℂ)} {K : E → (n → ℂ)}
  {A : E → Matrix n n ℂ} {P : ι → E → Matrix n n ℂ} {V W : ∀ i, E → Matrix n (Fin (d i)) ℂ}
  {Wq : E → (∀ i, Fin (d i) → ℂ) ≃L[ℂ] (n → ℂ)}

/-- **Realness.** Complex conjugation is a symmetry of the data in the frames of
Proposition 4. -/
theorem proj_sym_real (hc : IsConj conj) (hω : conj ω = ω) (hδ : δ ≤ δ₀)
    (C : Prop4Concl conj ω δ A P V W) (hWq : ∀ θ ∈ strip conj δ, ∀ y, Wq θ y = ∑ i, W i θ *ᵥ y i)
    (hK : DifferentiableOn ℂ K (strip conj δ₀)) (hA : Prop4Hol (strip conj δ₀) A)
    (hP : ∀ i, Prop4Hol (strip conj δ₀) (P i)) {r : ℝ} (hR : ProjReal conj δ₀ r F K A P) :
    Thm6OrigSym (Xb := fun i => Fin (d i) → ℂ) conj ω δ F K Wq
      (fun i θ => matCLM (prop4Lam ω A P W i θ)) r conj (starRingEnd ℂ) (conjVec n)
      (fun i => conjVec (Fin (d i))) := by
  obtain ⟨hF, hKr, hAr, hPr⟩ := hR
  have hsub : strip conj δ ⊆ strip conj δ₀ := fun _ h => lt_of_lt_of_le h hδ
  have hWr : ∀ i θ, conj θ = θ → (W i θ).map (starRingEnd ℂ) = W i θ := fun i θ h =>
    map_conj_eq_of (C.W_real i θ h)
  have hW : ∀ i, ∀ θ ∈ strip conj δ, W i (conj θ) = (W i θ).map (starRingEnd ℂ) :=
    fun i θ hθ => mat_reflect hc (C.W_hol i) (hWr i) hθ
  have hLam : ∀ i, ∀ θ ∈ strip conj δ,
      prop4Lam ω A P W i (conj θ) = (prop4Lam ω A P W i θ).map (starRingEnd ℂ) := by
    intro i θ hθ
    refine mat_reflect hc (C.Lam_hol i) (fun θ h => ?_) hθ
    have h' : conj (θ + ω) = θ + ω := by rw [hc.map_add, h, hω]
    simp only [prop4Lam, prop4U, Matrix.map_mul, Matrix.transpose_map, hWr i _ h, hWr i _ h',
      map_conj_eq_of (hAr θ h), map_conj_eq_of (hPr i _ h')]
  exact
    { φ_invol := fun c => Complex.conj_conj c
      J_smul := fun i c y => by
        funext a
        simp only [conjVec_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      γ_strip := fun δ θ hθ => hc.conj_mem_strip hθ
      γ_add := fun θ => by rw [hc.map_add, hω]
      F_sym := fun θ hθ x hx => hF θ (hsub hθ) x hx
      K_sym := fun θ hθ => by
        funext a
        exact strip_reflect hc (differentiableOn_pi.mp hK a)
          (fun θ h _ => hKr θ h a) (hsub hθ)
      W_sym := fun θ hθ y => by
        rw [hWq _ (hc.conj_mem_strip hθ), hWq θ hθ]
        funext a
        simp only [conjVec_apply, symJ_apply, Finset.sum_apply, map_sum, hW _ θ hθ]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact congrFun (conj_mulVec (W i θ) (y i)) a
      Λ_sym := fun i θ hθ y => by
        funext a
        simp only [proj_matCLM_apply, conjVec_apply, hLam i θ hθ]
        exact congrFun (conj_mulVec (prop4Lam ω A P W i θ) y) a }

/-- **Periodicity.** The shift by a real period of the data is a symmetry of the data in the
frames of Proposition 4. -/
theorem proj_sym_periodic (hc : IsConj conj) {p : E} (hp : conj p = p) (hω : conj ω = ω)
    (hδ : δ ≤ δ₀) (C : Prop4Concl conj ω δ A P V W)
    (hWq : ∀ θ ∈ strip conj δ, ∀ y, Wq θ y = ∑ i, W i θ *ᵥ y i)
    (hKh : DifferentiableOn ℂ K (strip conj δ₀)) (hAh : Prop4Hol (strip conj δ₀) A)
    (hPh : ∀ i, Prop4Hol (strip conj δ₀) (P i)) (hVh : ∀ i, Prop4Hol (strip conj δ₀) (V i))
    (hR : ProjPeriodic conj δ₀ F K A P V p) {rS : ℝ} :
    Thm6OrigSym (Xb := fun i => Fin (d i) → ℂ) conj ω δ F K Wq
      (fun i θ => matCLM (prop4Lam ω A P W i θ)) rS (· + p) (RingHom.id ℂ)
      (LinearIsometryEquiv.refl ℝ _) (fun i => LinearIsometryEquiv.refl ℝ _) := by
  obtain ⟨hF, hKr, hAr, hPr, hVr⟩ := hR
  have hsub : strip conj δ ⊆ strip conj δ₀ := fun _ h => lt_of_lt_of_le h hδ
  -- periodicity on the strip, by the identity principle
  have hA : ∀ θ ∈ strip conj δ, A (θ + p) = A θ := fun θ hθ =>
    Prop4Hol.eq_on_strip hc (hAh.shift hc hp) hAh hAr (hsub hθ)
  have hP : ∀ i, ∀ θ ∈ strip conj δ, P i (θ + p) = P i θ := fun i θ hθ =>
    Prop4Hol.eq_on_strip hc ((hPh i).shift hc hp) (hPh i) (hPr i) (hsub hθ)
  have hV : ∀ i, ∀ θ ∈ strip conj δ, V i (θ + p) = V i θ := fun i θ hθ =>
    Prop4Hol.eq_on_strip hc ((hVh i).shift hc hp) (hVh i) (hVr i) (hsub hθ)
  have hK : ∀ θ ∈ strip conj δ, K (θ + p) = K θ := by
    intro θ hθ
    have hmaps : MapsTo (fun θ : E => θ + p) (strip conj δ₀) (strip conj δ₀) :=
      fun θ hθ => hc.add_mem_strip hθ hp
    have hd : DifferentiableOn ℂ (fun θ => K (θ + p) - K θ) (strip conj δ₀) :=
      (hKh.comp (differentiable_id.add_const p).differentiableOn hmaps).sub hKh
    exact sub_eq_zero.mp (eq_zero_on_strip hc hd (fun θ h => by simp [hKr θ h]) (hsub hθ))
  have hW : ∀ i, ∀ θ ∈ strip conj δ, W i (θ + p) = W i θ := fun i θ hθ =>
    C.W_pointwise i _ (hc.add_mem_strip hθ hp) θ hθ (hV i θ hθ)
  exact
    { φ_invol := fun c => rfl
      J_smul := fun i c y => rfl
      γ_strip := fun δ θ hθ => hc.add_mem_strip hθ hp
      γ_add := fun θ => add_right_comm θ ω p
      F_sym := fun θ hθ x _ => hF θ (hsub hθ) x
      K_sym := fun θ hθ => hK θ hθ
      W_sym := fun θ hθ y => by
        rw [hWq _ (hc.add_mem_strip hθ hp), hWq θ hθ]
        simp only [hW _ θ hθ]
        rfl
      Λ_sym := fun i θ hθ y => by
        show matCLM (prop4Lam ω A P W i (θ + p)) y = matCLM (prop4Lam ω A P W i θ) y
        have hθω : θ + ω ∈ strip conj δ := hc.add_mem_strip hθ hω
        simp only [prop4Lam, prop4U, add_right_comm θ p ω, hW i _ hθω, hW i θ hθ, hP i _ hθω,
          hA θ hθ] }

end QPFoliation
