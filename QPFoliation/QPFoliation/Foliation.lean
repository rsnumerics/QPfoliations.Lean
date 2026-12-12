import Mathlib

/-!
# Algebra of the invariance equation (Section 2, Theorem 7 Steps 0 and 4, Proposition C.3,
Sections 3.3 and 3.4)

Everything here is purely algebraic: `X`, `Z`, `Θ` are arbitrary types and `τ : Θ → Θ` plays the
role of the rotation `θ ↦ θ + ω`.
-/

namespace QPFoliation

variable {X Z Θ : Type*}

/-- The invariance equation (FOIL-invariance): `R(U(x,θ),θ) = U(F(x,θ),θ+ω)`. -/
def Invariant (τ : Θ → Θ) (F : X → Θ → X) (U : X → Θ → Z) (R : Z → Θ → Z) : Prop :=
  ∀ x θ, R (U x θ) θ = U (F x θ) (τ θ)

/-- The leaf `L_{z,θ}` (its `X`-component). -/
def leaf (U : X → Θ → Z) (z : Z) (θ : Θ) : Set X := {x | U x θ = z}

/-- "Equation (FOIL-invariance) is the same as the inclusion
`F(L_{z,θ},θ) ⊂ L_{R(z,θ),θ+ω}`". -/
theorem invariant_iff_leaf_maps (τ : Θ → Θ) (F : X → Θ → X) (U : X → Θ → Z) (R : Z → Θ → Z) :
    Invariant τ F U R ↔ ∀ z θ, (fun x => F x θ) '' leaf U z θ ⊆ leaf U (R z θ) (τ θ) := by
  constructor
  · rintro h z θ _ ⟨x, hx, rfl⟩
    simp only [leaf, Set.mem_ofPred_eq] at hx ⊢
    rw [← h x θ, hx]
  · intro h x θ
    have := h (U x θ) θ ⟨x, rfl, rfl⟩
    simpa [leaf] using this.symm

section Normalisation

variable [AddCommGroup X] [Zero Z]

/-- Step 0: the map `F̃(x,θ) = F(K(θ)+x,θ) - K(θ+ω)`. -/
def shiftF (τ : Θ → Θ) (K : Θ → X) (F : X → Θ → X) : X → Θ → X :=
  fun x θ => F (K θ + x) θ - K (τ θ)

/-- Step 0: `Ũ(x,θ) = U(K(θ)+x,θ)`. -/
def shiftU (K : Θ → X) (U : X → Θ → Z) : X → Θ → Z := fun x θ => U (K θ + x) θ

/-- Step 0: the torus becomes the zero section, `F̃(0,θ) = 0`. -/
theorem shiftF_zero {τ : Θ → Θ} {K : Θ → X} {F : X → Θ → X}
    (hK : ∀ θ, K (τ θ) = F (K θ) θ) (θ : Θ) : shiftF τ K F 0 θ = 0 := by
  simp [shiftF, hK]

omit [Zero Z] in
/-- Step 0: the normalisation `K = 0` does not change the invariance equation. -/
theorem invariant_shift_iff (τ : Θ → Θ) (K : Θ → X) (F : X → Θ → X) (U : X → Θ → Z)
    (R : Z → Θ → Z) : Invariant τ (shiftF τ K F) (shiftU K U) R ↔ Invariant τ F U R := by
  constructor
  · intro h x θ
    have := h (x - K θ) θ
    simpa [shiftF, shiftU] using this
  · intro h x θ
    simpa [shiftF, shiftU] using h (K θ + x) θ

/-- Step 0: `U(0,θ) = 0` and `F(0,θ) = 0` imply `R(0,θ) = 0`. -/
theorem R_zero {τ : Θ → Θ} {F : X → Θ → X} {U : X → Θ → Z} {R : Z → Θ → Z}
    (h : Invariant τ F U R) (hF : ∀ θ, F 0 θ = 0) (hU : ∀ θ, U 0 θ = 0) (θ : Θ) :
    R 0 θ = 0 := by
  have := h 0 θ
  rwa [hU, hF, hU] at this

end Normalisation

section Uniqueness

/-- Step 4: replacing `U'` by `M(θ)⁻¹ U'` and `R'` by `M(θ+ω)⁻¹ R'(M(θ)·,θ)` preserves the
invariance equation. (`M θ` is any bijection of `Z`.) -/
theorem invariant_gauge {τ : Θ → Θ} {F : X → Θ → X} {U' : X → Θ → Z} {R' : Z → Θ → Z}
    (M : Θ → Z ≃ Z) (h : Invariant τ F U' R') :
    Invariant τ F (fun x θ => (M θ).symm (U' x θ))
      (fun z θ => (M (τ θ)).symm (R' (M θ z) θ)) := by
  intro x θ
  simp [h x θ]

/-- Step 4, last parenthesis: from `U' = T ∘ U`, the two invariance equations and surjectivity of
`U(·,θ)` (`U` is a submersion) one gets the conjugacy `R' ∘ T = T ∘ R`, with the arguments in the
order of (FOIL-invariance): `R'(T(z,θ),θ) = T(R(z,θ),θ+ω)`. -/
theorem conj_of_factor {τ : Θ → Θ} {F : X → Θ → X} {U U' : X → Θ → Z} {R R' : Z → Θ → Z}
    {T : Z → Θ → Z} (h : Invariant τ F U R) (h' : Invariant τ F U' R')
    (hT : ∀ x θ, U' x θ = T (U x θ) θ) (hsurj : ∀ θ, Function.Surjective fun x => U x θ) :
    ∀ z θ, R' (T z θ) θ = T (R z θ) (τ θ) := by
  intro z θ
  obtain ⟨x, rfl⟩ := hsurj θ z
  rw [← hT, h', hT, ← h]

/-- Step 4: if `U' = T ∘ U` with `T(·,θ)` injective, the two foliations have the same leaves. -/
theorem leaf_eq_of_factor {U U' : X → Θ → Z} {T : Z → Θ → Z}
    (hT : ∀ x θ, U' x θ = T (U x θ) θ) (hinj : ∀ θ, Function.Injective fun z => T z θ)
    (z : Z) (θ : Θ) : leaf U' (T z θ) θ = leaf U z θ := by
  ext x
  simp only [leaf, Set.mem_ofPred_eq, hT]
  exact (hinj θ).eq_iff

/-- Step 4, the remark "`U` is not unique for a given `R`": if `T` commutes with `R` then
`T ∘ U` is another solution with the same `R`. -/
theorem invariant_of_commuting {τ : Θ → Θ} {F : X → Θ → X} {U : X → Θ → Z} {R : Z → Θ → Z}
    {T : Z → Θ → Z} (h : Invariant τ F U R) (hc : ∀ z θ, R (T z θ) θ = T (R z θ) (τ θ)) :
    Invariant τ F (fun x θ => T (U x θ) θ) R := by
  intro x θ
  simp only
  rw [hc, h]

end Uniqueness

section Flows

/-- **Proposition C.3 (algebraic part).** Let `G = φ_s` be a map commuting with the time-`Δt`
map: `Φ_s ∘ Φ_{Δt} = Φ_{Δt} ∘ Φ_s`, where `S θ = θ + s ω_f`. Then
`U_s(x,θ) = U(Φ_s(x,θ))`, `R_s(z,θ) = R(z,θ+sω_f)` is again a solution of (FOIL-invariance). -/
theorem invariant_flow {τ S : Θ → Θ} {F G : X → Θ → X} {U : X → Θ → Z} {R : Z → Θ → Z}
    (h : Invariant τ F U R) (hS : ∀ θ, S (τ θ) = τ (S θ))
    (hcomm : ∀ x θ, G (F x θ) (τ θ) = F (G x θ) (S θ)) :
    Invariant τ F (fun x θ => U (G x θ) (S θ)) (fun z θ => R z (S θ)) := by
  intro x θ
  simp only
  rw [hcomm, hS, h]

/-- **Proposition C.3 (conclusion).** If `U_s = T_s ∘ U` then `Φ_s` maps the leaf `L_{z,θ}` into
the leaf `L_{T_s(z,θ),θ+sω_f}`. -/
theorem flow_maps_leaf {S : Θ → Θ} {G : X → Θ → X} {U : X → Θ → Z} {T : Z → Θ → Z}
    (hT : ∀ x θ, U (G x θ) (S θ) = T (U x θ) θ) (z : Z) (θ : Θ) :
    (fun x => G x θ) '' leaf U z θ ⊆ leaf U (T z θ) (S θ) := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [leaf, Set.mem_ofPred_eq] at hx ⊢
  rw [hT, hx]

end Flows

section Manifold

/-- Section 3.3: if `W` solves `U(W(z,θ),θ) = z`, `V(W(z,θ),θ) = 0` (FOIL-manifold), the two
foliations are invariant, `S(0,θ) = 0`, and the pair `(U,V)(·,θ)` is injective (the foliations are
complementary), then `W` satisfies the manifold invariance equation (MANIF-MAP-invar). -/
theorem manifold_invariance {Y : Type*} [Zero Y] {τ : Θ → Θ} {F : X → Θ → X}
    {U : X → Θ → Z} {R : Z → Θ → Z} {V : X → Θ → Y} {S : Y → Θ → Y} {W : Z → Θ → X}
    (hU : Invariant τ F U R) (hV : Invariant τ F V S) (hS : ∀ θ, S 0 θ = 0)
    (hWU : ∀ z θ, U (W z θ) θ = z) (hWV : ∀ z θ, V (W z θ) θ = 0)
    (hinj : ∀ θ, Function.Injective fun x => (U x θ, V x θ)) :
    ∀ z θ, W (R z θ) (τ θ) = F (W z θ) θ := by
  intro z θ
  apply hinj (τ θ)
  simp only [Prod.mk.injEq]
  constructor
  · rw [hWU, ← hU, hWU]
  · rw [hWV, ← hV, hWV, hS]

end Manifold

section Polar

/-- Section 3.4: the change of parametrisation `W̃(r,γ,θ) = Ŵ(ϱ(r), γ + φ(ϱ(r)), θ)` with
`ϱ = κ⁻¹` turns the invariance equation with `(a, τ)` into the one with
`ã = κ ∘ a ∘ ϱ` and `τ̃ = τ∘ϱ + φ∘ϱ - φ∘a∘ϱ`. -/
theorem polar_invariance {τs : Θ → Θ} {F : X → Θ → X} {What : ℝ → ℝ → Θ → X}
    {a tau kappa rho phi : ℝ → ℝ}
    (h : ∀ r γ θ, What (a r) (γ + tau r) (τs θ) = F (What r γ θ) θ)
    (hk : ∀ r, rho (kappa r) = r) :
    ∀ r γ θ,
      What (rho (kappa (a (rho r))))
          (γ + (tau (rho r) + phi (rho r) - phi (a (rho r))) + phi (rho (kappa (a (rho r)))))
          (τs θ)
        = F (What (rho r) (γ + phi (rho r)) θ) θ := by
  intro r γ θ
  rw [hk, ← h]
  congr 1
  ring

end Polar

end QPFoliation
