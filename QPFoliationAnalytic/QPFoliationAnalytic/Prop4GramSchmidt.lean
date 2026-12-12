import QPFoliationAnalytic.Thm6RealStrip

/-!
# Proposition 4: holomorphic Gram–Schmidt on a strip

`prop4_gramSchmidt`: let `v_1, …, v_d` be vector-valued functions that are holomorphic and
bounded on a strip, real at the real phases and uniformly linearly independent at the real
phases. Then on a thinner strip there are holomorphic bounded `u_1, …, u_d`, real at the real
phases, that are orthonormal for the **bilinear** form `x ⬝ᵥ y = Σ x_a y_a` and have the same
span as `v_1, …, v_d` (pointwise on the strip).

The construction is the usual one, column by column; the normalising factor
`(w ⬝ᵥ w)^{-1/2}` is holomorphic because `w ⬝ᵥ w` is real and bounded below at the real phases
and hence, by the Schwarz estimate on the strip, has positive real part on a thinner strip.
-/

set_option linter.unusedSectionVars false

namespace QPFoliation

open Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {conj : E → E}
variable {n : Type*} [Fintype n]

theorem prop4_dot_holo {S : Set E} {f g : E → n → ℂ} (hf : DifferentiableOn ℂ f S)
    (hg : DifferentiableOn ℂ g S) : DifferentiableOn ℂ (fun θ => f θ ⬝ᵥ g θ) S := by
  unfold dotProduct
  exact DifferentiableOn.fun_sum fun a _ =>
    (differentiableOn_pi.mp hf a).mul (differentiableOn_pi.mp hg a)

theorem prop4_norm_dot_le (x y : n → ℂ) :
    ‖x ⬝ᵥ y‖ ≤ (Fintype.card n : ℝ) * (‖x‖ * ‖y‖) := by
  unfold dotProduct
  calc ‖∑ a, x a * y a‖ ≤ ∑ a : n, ‖x a * y a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : n, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun a _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm x a) (norm_le_pi_norm y a) (norm_nonneg _)
          (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * (‖x‖ * ‖y‖) := by simp

/-- The output of the Gram–Schmidt process for the family `v` on the strip of width `δ`. -/
structure Prop4GS (conj : E → E) (δ : ℝ) {d : ℕ} (v u : Fin d → E → n → ℂ) : Prop where
  holo : ∀ k, DifferentiableOn ℂ (u k) (strip conj δ)
  bound : ∃ B, ∀ k, ∀ θ ∈ strip conj δ, ‖u k θ‖ ≤ B
  real : ∀ k θ, conj θ = θ → ∀ a, star (u k θ a) = u k θ a
  orth : ∀ θ ∈ strip conj δ, ∀ j k, u j θ ⬝ᵥ u k θ = if j = k then 1 else 0
  span_u : ∀ θ ∈ strip conj δ, ∀ k, u k θ ∈ Submodule.span ℂ (range fun j => v j θ)
  span_v : ∀ θ ∈ strip conj δ, ∀ k, v k θ ∈ Submodule.span ℂ (range fun j => u j θ)
  /-- the process is pointwise: `u(θ)` depends only on `v(θ)` (used for periodicity) -/
  pointwise : ∀ θ ∈ strip conj δ, ∀ θ' ∈ strip conj δ, (∀ k, v k θ = v k θ') →
    ∀ k, u k θ = u k θ'

theorem prop4_gramSchmidt (hc : IsConj conj) : ∀ (d : ℕ) (v : Fin d → E → n → ℂ) (δ₀ M : ℝ),
    0 < δ₀ → (∀ k, DifferentiableOn ℂ (v k) (strip conj δ₀)) →
    (∃ B, ∀ k, ∀ θ ∈ strip conj δ₀, ‖v k θ‖ ≤ B) →
    (∀ k θ, conj θ = θ → ∀ a, star (v k θ a) = v k θ a) →
    (∀ θ, conj θ = θ → ∀ c : Fin d → ℂ, ‖c‖ ≤ M * ‖∑ j, c j • v j θ‖) →
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ u : Fin d → E → n → ℂ, Prop4GS conj δ v u := by
  intro d
  induction d with
  | zero =>
    intro v δ₀ M hδ₀ _ _ _ _
    exact ⟨δ₀, hδ₀, le_rfl, v, ⟨fun k => k.elim0, ⟨0, fun k => k.elim0⟩, fun k => k.elim0,
      fun _ _ j => j.elim0, fun _ _ k => k.elim0, fun _ _ k => k.elim0,
      fun _ _ _ _ _ k => k.elim0⟩⟩
  | succ d ih =>
    intro v δ₀ M hδ₀ hvh hvb hvr hvi
    obtain ⟨B, hB⟩ := hvb
    -- the first `d` columns
    have hvi' : ∀ θ, conj θ = θ → ∀ c : Fin d → ℂ,
        ‖c‖ ≤ M * ‖∑ j, c j • v (Fin.castSucc j) θ‖ := by
      intro θ hθ c
      have h := hvi θ hθ (Fin.snoc (α := fun _ => ℂ) c 0)
      rw [Fin.sum_univ_castSucc] at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero] at h
      refine le_trans ?_ h
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
      have := norm_le_pi_norm (Fin.snoc (α := fun _ => ℂ) c 0) (Fin.castSucc j)
      simpa using this
    obtain ⟨δ₁, hδ₁, hδ₁₀, u', G⟩ := ih (fun j => v (Fin.castSucc j)) δ₀ M hδ₀
      (fun j => hvh _) ⟨B, fun j => hB _⟩ (fun j => hvr _) hvi'
    obtain ⟨B', hB'⟩ := G.bound
    have hsub₁ : strip conj δ₁ ⊆ strip conj δ₀ := real_strip_mono hδ₁₀
    set vl : E → n → ℂ := v (Fin.last d) with hvl
    set g : Fin d → E → ℂ := fun j θ => u' j θ ⬝ᵥ vl θ with hg
    set w : E → n → ℂ := fun θ => vl θ - ∑ j, g j θ • u' j θ with hw
    set q : E → ℂ := fun θ => w θ ⬝ᵥ w θ with hq
    have hvlh : DifferentiableOn ℂ vl (strip conj δ₁) := (hvh _).mono hsub₁
    have hgh : ∀ j, DifferentiableOn ℂ (g j) (strip conj δ₁) := fun j =>
      prop4_dot_holo (G.holo j) hvlh
    have hwh : DifferentiableOn ℂ w (strip conj δ₁) :=
      hvlh.sub (DifferentiableOn.fun_sum fun j _ => (hgh j).smul (G.holo j))
    have hqh : DifferentiableOn ℂ q (strip conj δ₁) := prop4_dot_holo hwh hwh
    -- bounds
    set N : ℝ := (Fintype.card n : ℝ) with hN
    set Bw : ℝ := B + ∑ _j : Fin d, N * (B' * B) * B' with hBw
    have hwb : ∀ θ ∈ strip conj δ₁, ‖w θ‖ ≤ Bw := by
      intro θ hθ
      have h1 : ‖vl θ‖ ≤ B := hB _ θ (hsub₁ hθ)
      have hB0 : 0 ≤ B := (norm_nonneg _).trans h1
      have h2 : ‖∑ j, g j θ • u' j θ‖ ≤ ∑ _j : Fin d, N * (B' * B) * B' := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have h3 : ‖u' j θ‖ ≤ B' := hB' j θ hθ
        have hB'0 : 0 ≤ B' := (norm_nonneg _).trans h3
        rw [norm_smul]
        have h4 : ‖g j θ‖ ≤ N * (B' * B) :=
          (prop4_norm_dot_le _ _).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul h3 h1 (norm_nonneg _) hB'0) (Nat.cast_nonneg _))
        exact mul_le_mul h4 h3 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB'0 hB0))
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hBw0 : 0 ≤ Bw := (norm_nonneg _).trans
      (hwb 0 (IsConj.real_mem_strip hδ₁ hc.map_zero))
    set Bq : ℝ := N * (Bw * Bw) with hBq
    have hqb : ∀ θ ∈ strip conj δ₁, ‖q θ‖ ≤ Bq := fun θ hθ =>
      (prop4_norm_dot_le _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (hwb θ hθ) (hwb θ hθ) (norm_nonneg _) hBw0) (Nat.cast_nonneg _))
    have hBq0 : 0 ≤ Bq := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hBw0 hBw0)
    -- real phases: `w` is real and bounded below
    have hwr : ∀ θ, conj θ = θ → ∀ a, star (w θ a) = w θ a := by
      intro θ hθ a
      simp only [hw, hg, dotProduct, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        star_sub, star_sum, star_mul', G.real _ θ hθ, hvr _ θ hθ, hvl]
    have hwlow : ∀ θ, conj θ = θ → 1 ≤ M * ‖w θ‖ := by
      intro θ hθ
      have hθs : θ ∈ strip conj δ₁ := IsConj.real_mem_strip hδ₁ hθ
      have hmem : w θ - vl θ ∈ Submodule.span ℂ (range fun j => v (Fin.castSucc j) θ) := by
        have : w θ - vl θ = -∑ j, g j θ • u' j θ := by simp [hw]
        rw [this]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (G.span_u θ hθs j))
      obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
      have h := hvi θ hθ (Fin.snoc (α := fun _ => ℂ) c' 1)
      rw [Fin.sum_univ_castSucc] at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul] at h
      rw [hc', ← hvl, sub_add_cancel] at h
      refine le_trans ?_ h
      have := norm_le_pi_norm (Fin.snoc (α := fun _ => ℂ) c' 1) (Fin.last d)
      simpa using this
    have hM : 0 < M := by
      have h := hwlow 0 hc.map_zero
      by_contra hM
      have : M * ‖w 0‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hM) (norm_nonneg _)
      linarith
    set m : ℝ := (1 / M) ^ 2 with hm
    have hm0 : 0 < m := by positivity
    have hqlow : ∀ θ, conj θ = θ → ∃ x : ℝ, m ≤ x ∧ q θ = (x : ℂ) := by
      intro θ hθ
      refine ⟨∑ a, (w θ a).re ^ 2, ?_, ?_⟩
      · have hS0 : 0 ≤ ∑ a, (w θ a).re ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
        have h1 : ‖w θ‖ ≤ Real.sqrt (∑ a, (w θ a).re ^ 2) := by
          refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a => ?_
          have hre : w θ a = ((w θ a).re : ℂ) :=
            (Complex.conj_eq_iff_re.mp (hwr θ hθ a)).symm
          rw [hre, Complex.norm_real, Real.norm_eq_abs]
          refine Real.abs_le_sqrt ?_
          exact Finset.single_le_sum (f := fun a => (w θ a).re ^ 2)
            (fun a _ => sq_nonneg _) (Finset.mem_univ a)
        have h2 : 1 / M ≤ ‖w θ‖ := by
          rw [div_le_iff₀ hM]; linarith [hwlow θ hθ, mul_comm M ‖w θ‖]
        have h3 : 1 / M ≤ Real.sqrt (∑ a, (w θ a).re ^ 2) := h2.trans h1
        have h4 : (1 / M) ^ 2 ≤ Real.sqrt (∑ a, (w θ a).re ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
        rwa [Real.sq_sqrt hS0] at h4
      · simp only [hq, dotProduct]
        push_cast
        refine Finset.sum_congr rfl fun a _ => ?_
        have hre : w θ a = ((w θ a).re : ℂ) :=
          (Complex.conj_eq_iff_re.mp (hwr θ hθ a)).symm
        rw [← hre]; ring
    -- thinner strip
    set δ₂ : ℝ := min δ₁ (m * δ₁ / (4 * (Bq + 1))) with hδ₂
    have hδ₂0 : 0 < δ₂ := lt_min hδ₁ (by positivity)
    have hδ₂₁ : δ₂ ≤ δ₁ := min_le_left _ _
    have hsub₂ : strip conj δ₂ ⊆ strip conj δ₁ := real_strip_mono hδ₂₁
    have hqre : ∀ θ ∈ strip conj δ₂, m / 2 ≤ (q θ).re := by
      intro θ hθ
      obtain ⟨x, hx, hqx⟩ := hqlow _ (hc.conj_rePart θ)
      have h1 := hc.schwarz_strip hδ₁ hqh hqb (hsub₂ hθ)
      have hdev : ‖dev conj θ‖ ≤ m * δ₁ / (4 * (Bq + 1)) :=
        (le_of_lt hθ).trans (min_le_right _ _)
      have h2 : 2 * Bq / δ₁ * ‖dev conj θ‖ ≤ m / 2 := by
        calc 2 * Bq / δ₁ * ‖dev conj θ‖ ≤ 2 * Bq / δ₁ * (m * δ₁ / (4 * (Bq + 1))) :=
              mul_le_mul_of_nonneg_left hdev (by positivity)
          _ = m / 2 * (Bq / (Bq + 1)) := by field_simp; ring
          _ ≤ m / 2 * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_one (by positivity)]; linarith
          _ = m / 2 := mul_one _
      have h3 : |(q θ - q (rePart conj θ)).re| ≤ m / 2 :=
        (Complex.abs_re_le_norm _).trans (h1.trans h2)
      rw [hqx, Complex.sub_re, Complex.ofReal_re] at h3
      have := (abs_le.mp h3).1
      linarith
    have hq0 : ∀ θ ∈ strip conj δ₂, q θ ≠ 0 := by
      intro θ hθ h0
      have := hqre θ hθ
      rw [h0, Complex.zero_re] at this
      linarith
    set s : E → ℂ := fun θ => Complex.exp (-Complex.log (q θ) / 2) with hs
    have hss : ∀ θ ∈ strip conj δ₂, s θ * s θ * q θ = 1 := by
      intro θ hθ
      have h1 : s θ * s θ = (q θ)⁻¹ := by
        simp only [hs]
        rw [← Complex.exp_add, show -Complex.log (q θ) / 2 + -Complex.log (q θ) / 2
          = -Complex.log (q θ) by ring, Complex.exp_neg, Complex.exp_log (hq0 θ hθ)]
      rw [h1, inv_mul_cancel₀ (hq0 θ hθ)]
    have hsh : DifferentiableOn ℂ s (strip conj δ₂) := by
      intro θ hθ
      have hslit : q θ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hqre θ hθ]))
      have h := ((((hqh.mono hsub₂) θ hθ).clog hslit).neg.const_mul ((2 : ℂ)⁻¹))
      have h' : DifferentiableWithinAt ℂ (fun θ => -Complex.log (q θ) / 2) (strip conj δ₂) θ :=
        h.congr (fun y _ => by simp [div_eq_inv_mul]) (by simp [div_eq_inv_mul])
      exact h'.cexp
    have hsb : ∀ θ ∈ strip conj δ₂, ‖s θ‖ ≤ 1 + 2 / m := by
      intro θ hθ
      have h1 : ‖s θ‖ * ‖s θ‖ * ‖q θ‖ = 1 := by
        rw [← norm_mul, ← norm_mul, hss θ hθ, norm_one]
      have h2 : m / 2 ≤ ‖q θ‖ := (hqre θ hθ).trans (Complex.re_le_norm _)
      have h3 : ‖s θ‖ * ‖s θ‖ * (m / 2) ≤ 1 := by
        rw [← h1]; exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h4 : ‖s θ‖ * ‖s θ‖ ≤ 2 / m := by
        rw [le_div_iff₀ hm0]; linarith
      nlinarith [norm_nonneg (s θ), sq_nonneg (‖s θ‖ - 1)]
    have hsr : ∀ θ, conj θ = θ → star (s θ) = s θ := by
      intro θ hθ
      obtain ⟨x, hx, hqx⟩ := hqlow θ hθ
      have hx0 : 0 ≤ x := hm0.le.trans hx
      have : s θ = ((Real.exp (-Real.log x / 2) : ℝ) : ℂ) := by
        simp only [hs, hqx]
        rw [← Complex.ofReal_log hx0]
        push_cast; rfl
      rw [this]
      exact Complex.conj_ofReal _
    set ul : E → n → ℂ := fun θ => s θ • w θ with hul
    have horth_w : ∀ θ ∈ strip conj δ₁, ∀ j, u' j θ ⬝ᵥ w θ = 0 := by
      intro θ hθ j
      simp only [hw, dotProduct_sub, dotProduct_sum, dotProduct_smul, G.orth θ hθ, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hg, sub_self]
    have hmono_v : ∀ θ, Submodule.span ℂ (range fun j => v (Fin.castSucc j) θ)
        ≤ Submodule.span ℂ (range fun j => v j θ) := fun θ =>
      Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Fin.castSucc j, rfl⟩)
    have hmono_u : ∀ θ, Submodule.span ℂ (range fun j => u' j θ)
        ≤ Submodule.span ℂ (range fun j =>
          (Fin.snoc (α := fun _ => E → n → ℂ) u' ul : Fin (d + 1) → E → n → ℂ) j θ) := fun θ =>
      Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Fin.castSucc j, by simp⟩)
    refine ⟨δ₂, hδ₂0, hδ₂₁.trans hδ₁₀, Fin.snoc (α := fun _ => E → n → ℂ) u' ul, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      induction k using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact hsh.smul (hwh.mono hsub₂)
      | cast j => simp only [Fin.snoc_castSucc]; exact (G.holo j).mono hsub₂
    · refine ⟨max B' 0 + (1 + 2 / m) * Bw, fun k θ hθ => ?_⟩
      have hsθ := hsb θ hθ
      have hwθ := hwb θ (hsub₂ hθ)
      have hpos : 0 ≤ (1 + 2 / m) * Bw := mul_nonneg (by positivity) hBw0
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, hul, norm_smul]
        have := mul_le_mul hsθ hwθ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 1 + 2 / m)
        linarith [le_max_right B' 0]
      | cast j =>
        simp only [Fin.snoc_castSucc]
        linarith [hB' j θ (hsub₂ hθ), le_max_left B' 0]
    · intro k θ hθ a
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, hul, Pi.smul_apply, smul_eq_mul, star_mul', hsr θ hθ,
          hwr θ hθ a]
      | cast j => simp only [Fin.snoc_castSucc]; exact G.real j θ hθ a
    · intro θ hθ j k
      have hθ₁ := hsub₂ hθ
      induction j using Fin.lastCases with
      | last =>
        induction k using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, hul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ite_true]
          have := hss θ hθ
          simp only [hq] at this
          rw [← mul_assoc]; exact this
        | cast k =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hul, smul_dotProduct, smul_eq_mul]
          rw [dotProduct_comm, horth_w θ hθ₁ k, mul_zero, if_neg (Fin.castSucc_lt_last k).ne']
      | cast j =>
        induction k using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hul, dotProduct_smul, smul_eq_mul]
          rw [horth_w θ hθ₁ j, mul_zero, if_neg (Fin.castSucc_lt_last j).ne]
        | cast k =>
          simp only [Fin.snoc_castSucc, G.orth θ hθ₁, Fin.castSucc_inj]
    · intro θ hθ k
      have hθ₁ := hsub₂ hθ
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, hul]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
        · exact Submodule.subset_span ⟨Fin.last d, rfl⟩
        · exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (hmono_v θ (G.span_u θ hθ₁ j))
      | cast j => simp only [Fin.snoc_castSucc]; exact hmono_v θ (G.span_u θ hθ₁ j)
    · intro θ hθ k
      have hθ₁ := hsub₂ hθ
      have hu'mem : ∀ j, u' j θ ∈ Submodule.span ℂ (range fun j =>
          (Fin.snoc (α := fun _ => E → n → ℂ) u' ul : Fin (d + 1) → E → n → ℂ) j θ) := fun j =>
        Submodule.subset_span ⟨Fin.castSucc j, by simp⟩
      induction k using Fin.lastCases with
      | last =>
        have hwul : w θ = (q θ * s θ) • ul θ := by
          simp only [hul, smul_smul]
          rw [show q θ * s θ * s θ = s θ * s θ * q θ by ring, hss θ hθ, one_smul]
        have hv : v (Fin.last d) θ = (q θ * s θ) • ul θ + ∑ j, g j θ • u' j θ := by
          rw [← hwul]; simp [hw, hvl]
        rw [hv]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
        · exact Submodule.subset_span ⟨Fin.last d, by simp⟩
        · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu'mem j)
      | cast j => exact hmono_u θ (G.span_v θ hθ₁ j)
    · intro θ hθ θ' hθ' hvv k
      have hu' : ∀ j, u' j θ = u' j θ' :=
        G.pointwise θ (hsub₂ hθ) θ' (hsub₂ hθ') fun j => hvv _
      have hvl' : vl θ = vl θ' := hvv _
      have hw' : w θ = w θ' := by simp only [hw, hg, hu', hvl']
      induction k using Fin.lastCases with
      | last => simp only [Fin.snoc_last, hul, hs, hq, hw']
      | cast j => simp only [Fin.snoc_castSucc]; exact hu' j

end QPFoliation
