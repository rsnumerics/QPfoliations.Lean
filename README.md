# Lean formalisation of "Non-resonant invariant foliations of quasi-periodically forced systems"

This folder contains a Lean 4 formalisation of Theorem 7 of the paper (existence and
uniqueness of the invariant foliation) and of the results it relies on. The main result is
`QPFoliation.theorem6_spectral`, for data on a complex strip. `QPFoliation.theorem6_torus`
derives it from hypotheses stated as in the paper, for real analytic data on the torus, and
`QPFoliation.theorem6_torus_unique` adds part 3 in the paper's form. All three depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
there is no `sorry` and no added axiom.

Numbering follows the revised paper: Lemma 3, Proposition 4, Theorem 7, Theorem 8
(Kantorovich), Theorem 9 (torus), Lemma C.1, Lemma C.2, Proposition C.3.
The Lean names keep the numbering of the earlier version of the paper: `theorem6_*`,
`Thm6*` refer to Theorem 7, and `theorem8_*`, `Thm8*` to Theorem 9.

## Layout

| Folder | Content | Depends on |
|---|---|---|
| `QPFoliation/` | Lemma 3, Theorem 8, Lemma C.2, abstract Theorem 9, uniqueness of dichotomies, algebra of sections 3 and 4, Step 4 convergence (about 5,700 lines) | Mathlib |
| `QPFoliationAnalytic/` | Lemma C.1, Proposition 4, holomorphic versions of the above, Steps 1 to 4, Theorem 7, Theorem 9 on a strip and on the torus (about 17,200 lines) | `QPFoliation`, PaperLib, TauCeti, Mathlib |
| `deps/formal-papers/` | checkout of PaperLib (`google-deepmind/formal-papers`), not part of this work | |

PaperLib and TauCeti are used for results on holomorphic functions and for the
Sacker–Sell decomposition along one orbit. None of PaperLib's axiom-backed "megatheorems" is
used.

## Theorem 7

The statement is split over three files in `QPFoliationAnalytic/QPFoliationAnalytic/`:

- `Thm6SpecSetting.lean`: the hypotheses, `Thm6SpecHyp`.
- `Thm6FullSetting.lean` (with `Thm6OrigSetting.lean` and `Prop4Main.lean`): the conclusion,
  `Thm6FullStatement`.
- `Thm6SpecMain.lean`: the theorem.

```lean
theorem theorem6_spectral (H : Thm6SpecHyp conj ω F K A Q Nd V α β I amin bm r MF δ₀) :
    ∃ P : Fin m → E → Matrix n n ℂ,
      (∀ i θ, conj θ = θ → P i θ = Q i.succ θ - Q i.castSucc θ) ∧
      Thm6FullStatement conj ω F K A P V α β I ⌊beth amin bm⌋₊ δ₀
```

### Setting

- The phases live in a complex normed space `E` with a conjugation `conj`; the real phases
  are its fixed points and `strip conj δ` is the complex strip of width `δ` around them. For
  `E = ℂ^d` with componentwise conjugation this is `|Im θ_i| < δ` (`mem_strip_pi`).
  Periodicity in `θ` is not built into the general setting (the existence proof only needs
  uniform bounds); the torus version `theorem6_torus` below assumes it. On a strip,
  periodicity and realness of `U` and `R` follow from the hypotheses `ProjPeriodic` and
  `ProjReal`; see the conclusion. On the torus both are derived (`Thm6TorusSym.lean`).
- The state space is `ℂ^n` (`n → ℂ`). There are `m` spectral intervals `[α i, β i]`,
  `i : Fin m`, in increasing order, and `I` is the index set of the theorem.
- `beth amin bm` is the spectral quotient `ℶ = log(amin) / log(bm)`.

### Hypotheses (`Thm6SpecHyp`)

- **Torus and map.** `K`, `F` and the matrix `A` are holomorphic and bounded on a strip of
  width `δ₀` (`F` near the torus). At the real phases `F(K(θ),θ) = K(θ+ω)` and
  `D₁F(K(θ),θ) = A(θ)`.
- **Dichotomies.** For every resolvent interval there is a projection `Q g` (the paper's
  `P_g^ED`) such that, for every rate in the interval, the linearised system has an
  exponential dichotomy with this projection at the real phases, with a constant that is
  uniform in `θ`. `Q 0 = 0` and `Q m = I`. The lowest interval is only required when
  `α 0 > 0`. `A` need not be invertible; `Nd g` is the inverse of `A` along `ker Q g`.
- **(H2).** For each bundle a frame `V i` that is holomorphic and bounded on the strip and,
  at the real phases, real, spanning `rng (Q (i+1) - Q i)` and uniformly linearly
  independent.
- **Rates and non-resonance.** `0 ≤ α i ≤ β i ≤ bm < 1`, `β i < α (i+1)`, `amin > 0` is the
  smallest `α i` with `i ∈ I`, `I` is proper, and the non-resonance conditions hold for
  `2 ≤ j ≤ ℶ`.

### Real analytic data on the torus (`Thm6TorusHyp`, `theorem6_torus`)

`Thm6Torus.lean` states the hypotheses as the paper does, for phases `θ ∈ ℂ^d` with the
componentwise conjugation and data on the torus `𝕋^d = ℝ^d / 2πℤ^d`:

- `K`, `F` and the frames `V i` are `2πℤ^d`-periodic (`TorusPeriodic`) and holomorphic on
  *some* open neighbourhood of the real phases (for `F`: of the real torus
  `{(K(θ), θ)}`). This is the paper's definition of real analytic on the torus.
- The linearisation is `A(θ) = D₁F(K(θ),θ)` (`torusA`); it is not an input.
- The frames are linearly independent at every real phase, with no uniform constant.
- The spectral hypothesis is the paper's Definition 1: every rate `r > 0` in a gap of
  `⋃ [α i, β i]` has an exponential dichotomy (`DichAt`: its own projection, constant and
  rates `r₋ < r < r₊`), and `Q g` is the projection of a dichotomy at some rate of gap `g`.
  That one projection serves every rate of a gap is derived (`dich_of_resolvent`,
  `Thm6Resolvent.lean`). It uses uniqueness of the dichotomy projection for overlapping rates
  (`IsDichotomyGen.unique`, in `QPFoliation/DichotomyUnique.lean`) and connectedness of the
  gaps (`exists_dich_of_resolvent`).
- The rest of (H2), the rates and the non-resonance conditions are as in `Thm6SpecHyp`.
- Realness of `F` and `K` is a separate hypothesis, `TorusReal`: `F(x,θ)` is real for real
  `x` and real `θ`, and `K(θ)` is real for real `θ`. Everything else may be complex.

The symmetries of the data are derived, not assumed (`Thm6TorusSym.lean`):
- **Periodicity** (`Thm6TorusHyp.projPeriodic`). The projections `Q g` are periodic because
  the shifted projection belongs to a dichotomy of the shifted cocycle, which is the same
  cocycle, and dichotomy projections are unique (`IsDichotomyGen.comap`, `DichAt.eq`).
- **Realness** (`Thm6TorusHyp.projReal`, under `TorusReal`). `F` commutes with conjugation on
  the neighbourhood of the torus where it is holomorphic, by Schwarz reflection
  (`reflect_tube`, `Thm8Reflect.lean`). So `A = D₁F(K,θ)` is real at the real phases, and so
  are the `Q g`: the conjugate of a dichotomy of a real cocycle is a dichotomy of the same
  cocycle (`IsDichotomyGen.conjBy`).

`theorem6_torus` concludes `ProjPeriodic` for every lattice period, and `ProjReal` under
`TorusReal`. `theorem6_torus_unique` states the consequences directly: `U` and `R` are
`2πℤ^d`-periodic, and under `TorusReal`, `U(x̄, θ̄) = conj U(x,θ)` with real coefficients of `R`.

`Thm6TorusHyp.toSpec` derives `Thm6SpecHyp` by compactness of `[0,2π]^d`
(`TorusCompact.lean`):
- the strip width `δ₀`, the radius `r` of the neighbourhood of the torus and the bounds `MF`;
- the holomorphy and boundedness of `K`, `F`, `A` and `V i` on the strip;
- the uniform linear independence of the frames (`torus_uniform_indep`).

`theorem6_torus` then gives `Thm6FullStatement` for some `δ₀ > 0`.

### Conclusion (`Thm6FullStatement`)

On a strip of some width `0 < δ ≤ δ₀`:

- frames `W i` with the conclusions of Proposition 4 (`Prop4Concl`): orthonormal with
  respect to the transpose, spanning the same spaces as `V i`, with `U i = (W i)ᵀ P i`,
  `Λ i(θ) = U i(θ+ω) A(θ) W i(θ)` holomorphic and `A` block diagonal in these frames;
- parts 1 and 2 of Theorem 7 (`Thm6OrigSol`): `U` holomorphic and bounded near the torus,
  `U(K(θ),θ) = 0`, `D₁U(K(θ),θ) = π_I W(θ)⁻¹`, and a polynomial `R` of degree at most
  `⌊ℶ⌋` with linear part `diag Λ i`, `i ∈ I`, satisfying `R(U(x,θ),θ) = U(F(x,θ),θ+ω)`;
- the rest of part 2, the simplest form of `R` (`RSimplest`, in `Thm6Setting.lean`): for
  `2 ≤ j ≤ ⌊ℶ⌋` the component `(i₀; i₁,…,i_j)`, all indices in `I`, of the order-`j`
  coefficient of `R` is zero whenever this tuple satisfies the non-resonance condition for the
  rates `α`, `β`. So `R` has nonlinear terms only for the internal resonances. Components are
  taken in the frames `W i`;
- symmetries (`Thm6OrigSym`, `Thm6OrigSymConcl`, in `Thm6OrigSetting.lean`): for every
  symmetry of the data — a phase map `γ` preserving the strips and commuting with `θ ↦ θ+ω`,
  and semilinear isometries `JX` of the state space and `J i` of the blocks such that `F`, `K`,
  the frame and the `Λ i` are equivariant — `U(JX x, γ θ) = J(U(x,θ))` near the torus and the
  coefficients of `R` are equivariant. Two instances are proved in the frames of
  Proposition 4 (`proj_sym_real`, `proj_sym_periodic` in `Thm6ProjSym.lean`):
  - **realness**: if `F` commutes with complex conjugation of state and phase on the
    `r`-neighbourhood of the torus where it is holomorphic, and `K`, `A`, `P i` are real at
    the real phases (`ProjReal`), then conjugation is a symmetry, so
    `U(x̄, θ̄) = conj U(x,θ)` and `R` has real coefficients at the real phases;
  - **periodicity**: if `F` is periodic in `θ` with a real period `p` on the strip and `K`,
    `A`, `P i`, `V i` are `p`-periodic at the real phases (`ProjPeriodic`), then the shift by
    `p` is a symmetry, so `U` and `R` are `p`-periodic.

  The symmetry of `F` is needed only near the torus: `Thm6Sym` and `Thm6OrigSym` carry a
  radius, and the proofs use the symmetry of `F` only within the radius on which `F` is
  holomorphic.

  The frames inherit these properties: realness by Schwarz reflection on the strip
  (`strip_reflect`, `StripReflect.lean`), periodicity because Gram–Schmidt is pointwise
  (`Prop4Concl.W_pointwise`);
- part 3 (`Thm6OrigUnique`): any other bounded holomorphic solution `U'`, `R'` with
  `D₁U'(K(θ),θ) = M(θ) π_I W(θ)⁻¹` (and `‖M(θ)⁻¹‖` bounded) satisfies `U'(x,θ) = T(U(x,θ),θ)`
  on a tube `‖x - K(θ)‖ < ρU` whose radius does not depend on `θ`. Here `T(z,θ)` is jointly
  holomorphic and bounded in `(z,θ)`, `T(0,θ) = 0`, `D₁T(0,θ) = M(θ)`, and `T(·,θ)` has a
  jointly holomorphic inverse on a ball of radius independent of `θ`. So `U = T⁻¹(U',θ)`, and
  `U`, `U'` have the same level sets on the tube. As in the paper, `T(z,θ) = U'(S(z,θ),θ)`, where
  `S` is a right inverse of `U` from the uniform parametric inverse function theorem
  (`Thm6Sol.unique_of_uniqueAt`, `Thm6Step4Uniform.lean`). Part 3 holds on every thinner strip
  as well, so that it applies to other solutions defined on a smaller neighbourhood.

  On the torus, `theorem6_torus_unique` (`Thm6TorusUnique.lean`) states part 3 as the paper
  does (`Thm6TorusUnique`). `U'` and `R'` are periodic and holomorphic on some open
  neighbourhood of the real torus, with no bound assumed. The identities and the paper's
  kernel condition `ker D₁U'(K(θ),θ) = ker U¹(θ)` are assumed at the real phases only.
  - **Identity theorem.** The identities extend to a strip: in `θ` on the strip, and for the
    invariance equation first in `x` on a ball whose radius comes from Cauchy estimates.
  - **Kernel condition.** It gives an invertible `M(θ) = D₁U'(K(θ),θ) W(θ) ι_I` with
    `D₁U' = M U¹` at the real phases. The factorisation extends by the identity theorem.
    Invertibility extends to a strip because the invertible operators form an open set.
  - **Compactness and periodicity.** They give a strip and a tube on which `U'`, `R'` and
    `M(θ)⁻¹` are bounded.

  Part 3 on the strip then applies.

### Structure of the proof

| Step | Main declarations | File |
|---|---|---|
| Commutation `P_g^ED P_h^ED = P_min^ED`, spectral projections, bounds on the bundles | `Thm6SpecHyp.Qn_mul`, `Thm6SpecHyp.toProj` | `Thm6SpecReal.lean`, `Thm6SpecHolo.lean` |
| Definition 1 to one projection per gap: uniqueness of the dichotomy projection, connectedness of the gaps | `IsDichotomyGen.unique`, `exists_dich_of_resolvent`, `dich_of_resolvent` | `QPFoliation/DichotomyUnique.lean`, `Thm6Resolvent.lean` |
| Lemma C.1: extension of dichotomies to a strip | `StripHyp.strip_dichotomy` | `StripDichotomy*.lean` |
| Proposition 4: analytic Gram–Schmidt, block diagonal form | `proposition4` | `Prop4*.lean` |
| Proposition 4 to Theorem 7 | `theorem6_proj` | `Thm6Proj*.lean` |
| Reduction to normalised coordinates | `Thm6OrigHyp.toReal`, `sol_of_norm`, `unique_of_norm`, `theorem6_original` | `Thm6Orig*.lean`, `Thm6Original.lean` |
| Bounds from the real phases to a strip, perturbed rates | `theorem6_real` | `Thm6Real*.lean` |
| Step 1: order-by-order solution; only internal resonant terms go into `R` | `Thm6Hyp.step1_full`, `Thm6Hyp.order_solver` | `Thm6Step1*.lean`, `Thm6Infra*.lean` |
| Step 3: Newton–Kantorovich in adapted norms | `thm6_step3` | `Thm6Step3*.lean` |
| Step 4: uniqueness (per phase, then uniform in the phase with jointly holomorphic `T`) | `Thm6Hyp.step4_pointwise`, `Thm6Sol.unique_of_uniqueAt`, `Thm6Hyp.step4` | `Thm6Step4*.lean` |
| Symmetries of `U`, `R` (realness, periodicity): uniqueness of the homological solutions (Step 1) and of the Newton–Kantorovich fixed point (Step 3) | `Thm6Hyp.order_equivariant`, `taylorCoeff_symJ`, `lgInv_polyR_sym`, `Thm6OrigSym.toSym`, `proj_sym_real`, `proj_sym_periodic` | `Thm6Sym.lean`, `Thm6Step1Sym.lean`, `Thm6Step3Sym.lean`, `Thm6OrigSym.lean`, `Thm6ProjSym.lean` |
| Theorem 7 in normalised coordinates | `theorem6` | `Thm6Main.lean` |
| Compactness of the torus: strips, radii, bounds, uniform independence, `A = D₁F(K,θ)` | `torus_holo_bounded`, `torus_F_nbhd`, `torus_uniform_indep`, `Thm6TorusHyp.toSpec`, `theorem6_torus` | `TorusCompact.lean`, `Thm6Torus.lean` |
| Part 3 on the torus: identities from the real phases (identity theorem), kernel condition, bounds on `U'`, `R'`, `M⁻¹` by compactness | `exists_equiv_of_ker_eq`, `norm_sub_le_of_ball`, `thm6TorusUnique_of_strips`, `theorem6_torus_unique` | `Thm6TorusUnique.lean` |
| Periodicity and realness of the data on the torus: projections periodic and real by uniqueness of dichotomies, Schwarz reflection of `F` | `IsDichotomyGen.conjBy`, `Thm6TorusHyp.Q_periodic`, `Thm6TorusHyp.Q_real`, `Thm6TorusHyp.A_real`, `projPeriodic`, `projReal`, `theorem6_torus` | `Thm6TorusSym.lean` |

Other results, in `QPFoliation/QPFoliation/` unless noted:

| Paper | Declaration | File |
|---|---|---|
| Lemma 3 | `lemma3_general`, holomorphic version `lemma3Sol_holOn` | `Lemma3.lean`, `QPFoliationAnalytic/…/AnalyticLemma3.lean` |
| Theorem 8 | `kantorovich_zero` | `Kantorovich.lean` |
| Theorem 9 (abstract), with explicit `ε = r/(4μ)`, `r = min (r_F/2) (1/(μν))` | `torus_theorem`, `torus_theorem_holOn`, `torus_theorem_holOn_explicit` | `Torus.lean`, `QPFoliationAnalytic/…/AnalyticTorus.lean` |
| Theorem 9 for holomorphic data on a strip: Lemma C.1 for `A₀`, Cauchy estimates, realness | `Thm8Hyp.strip_dich`, `theorem8_strip`, `theorem8_strip_real` | `QPFoliationAnalytic/…/Thm8Strip.lean` |
| Theorem 9, dependence of `ε` and `r` on `K₀` only through `c`, `r_F` and `sup ‖D₁²F‖` | `thm8Rad`, `thm8Eps`, `theorem8_strip_const` | `QPFoliationAnalytic/…/Thm8Strip.lean` |
| Schwarz reflection of `K₀` and `F` near the approximate torus | `eq_zero_of_convex`, `Thm8Hyp.K₀_reflect`, `Thm8Hyp.F_reflect` | `QPFoliationAnalytic/…/Thm8Reflect.lean` |
| Theorem 9 for real analytic data on the torus: periodicity and realness of `K` | `Thm8TorusHyp.toStrip`, `theorem8_torus`, `theorem8_torus_real` | `QPFoliationAnalytic/…/Thm8Torus.lean` |
| Lemma C.2 | `adaptedNorm_contraction` and neighbours | `AdaptedNorms.lean` |
| Dichotomy spectrum of one orbit | `sackerSell_orbit` | `QPFoliationAnalytic/…/SackerSellOrbit.lean` |

## What is not formalised

- **Sacker–Sell theory.** The paper cites the structure of the dichotomy spectrum: the
  resolvent set is a finite union of at most `n` open intervals, and the projections are
  continuous in `θ`. This is not proved. Theorem 7 takes the intervals `[α i, β i]` as given,
  so the structure result is not needed. The formal spectral hypothesis has three parts:
  - every rate in a gap has an exponential dichotomy;
  - `Q 0 = 0`: nothing in the spectrum lies below the lowest interval;
  - `Q m = I`, the paper's (ED-inclusions).

  `Q 0 = 0` does not follow from the first: `A = 0` has a dichotomy with projection `I` at
  every rate. It is the paper's convention for singular `A` (item A28 of the response): the
  bundle of superexponentially decaying vectors counts as a spectral interval with
  `α = β = 0`. `Q m = I` does follow from the first (a rate above `sup ‖A‖` has the
  dichotomy with projection `I`, and the projection of a rate is unique), but it is kept as
  a hypothesis. The constants of a dichotomy are uniform in `θ`, as in the paper's Definition 1.
  Deriving uniform dichotomies from dichotomies along each orbit is not formalised;
  `sackerSell_orbit` covers one orbit of an invertible cocycle. In `theorem6_spectral`, `A`
  and one projection per gap are given; `theorem6_torus` derives `A` from `F` and the single
  projection per gap from Definition 1.
- **(H2).** The frames are a hypothesis, as in the paper. The paper's Remark 5 (after
  Proposition 4) is not formalised: that topologically trivial bundles have analytic frames (approximate a
  continuous frame by trigonometric polynomials and apply `P_i`), that for `d = 1` the
  bundles are trivial exactly when orientable and become trivial on the double cover, and
  that for `d ≥ 2` (H2) is a genuine restriction. This is classical bundle theory, outside
  the proof of Theorem 7.
- **Transfer operator.** The characterisation of the dichotomy spectrum by the spectrum of
  the transfer operator (section 3, for invertible `A`) is not formalised. The paper uses it
  only to motivate the numerical method.
- **Proposition C.3** (flows) is not formalised.

Hypothesis (H1), minimality of the rotation, is assumed by the paper but not used by the
formalisation: the dichotomies are uniform over the torus by hypothesis (Definition 1), and
no proof needs minimality.

Several corrections made to the paper in the revision (items A27–A31 of the response) affect
how the Lean statements relate to the paper.

- **Lemma C.1.** The strip dichotomy holds with exponents arbitrarily close to the original
  ones, not with the same exponents. For this reason `theorem6_real` works with slightly
  widened spectral intervals and shows that `⌊ℶ⌋` and the non-resonance conditions are
  preserved. The widening also keeps every internal tuple of order at most `⌊ℶ⌋` that is
  non-resonant for the original rates non-resonant, so the simplest form of `R` is stated
  for the original `α`, `β`.

  The proof of Lemma C.1 in the paper (item A29 of the response) is now the argument of
  the formalisation: the sequence operator `x ↦ (x_{k+1} - A(θ+kω) x_k)` on bounded sequences
  is invertible at the real phases (Lemma 3), stays invertible on a strip (Neumann series),
  and its inverse gives the holomorphic extension; the identities follow from the identity
  theorem, the bounds from Cauchy estimates. Neither uses (H1) or invertibility of `A`. The
  lemma is now stated, as `StripHyp.strip_dichotomy` is, for the projection of any
  exponential dichotomy, without (H1).
- **Singular `A`** (item A28). The paper now states the convention `P₀^ED = 0`, which is the
  hypothesis `Q_zero`.
- **Part 3 of Theorem 7** (item A27 of the response to the reviewers). The statement now says
  that the other solution `U'` takes values in the same space `Z = ℝ^{dim E_I}` as `U`. The
  proof needs this, because otherwise `M = D₁U' W^I` need not be square. The proof now shows
  that `M` is invertible, with `M` and `M⁻¹` bounded by compactness, and that `U' = T∘U` holds
  on a neighbourhood of the torus of uniform width. With this, `theorem6_torus_unique`
  formalises part 3 as stated in the paper. The proof (item A31) now also says that, for
  the original `U'` before normalising by `M⁻¹`, the transformation is `M T`, whose
  derivative at `0` is `M`; this is the form of `T` in the Lean statement
  (`D₁T(0,θ) = M(θ)`). The paper notes that `T` is periodic; the Lean statement does not
  state this, although it follows in the same way from the periodicity of `U`, `U'`.
- **Step 3** (item A31). The paper now shows that `ℋ` is continuously Fréchet
  differentiable, as Theorem 8 requires. In Lean this is the hypothesis `hT` of
  `kantorovich_zero` (a Fréchet derivative at every point of `Ω`), which the formal Step 3
  proves.
- **Theorem 9** (item A31). The constant `c` on which `ε` and `r` depend is now the constant
  of Lemma 3 for `A₀` on the strip, as in `theorem8_strip_const`. The neighbourhood of
  `{(K₀(θ),θ)}` over the open strip is obtained from the compact real torus by uniform
  continuity; `Thm8TorusHyp.toStrip` derives such a strip and tube by compactness and
  periodicity. Realness of the solution now assumes that `F` is real as well as `K₀`, as
  `theorem8_torus_real` does (hypotheses `hK₀r`, `hFr`).

## Checks

- **Axioms.** `#print axioms` on `theorem6_spectral` and on the other main theorems gives
  `[propext, Classical.choice, Quot.sound]`. The `*Audit.lean` and `*Consistent.lean` files
  contain the `#print axioms` commands.
- **Non-vacuity.** Each hypothesis structure has an instance, and the theorem is applied to
  it: `thm6SpecHyp_consistent` and `theorem6_spectral_example` (in
  `Thm6SpecConsistent.lean`) for `F(x,θ) = (x₀/5 + x₁², x₁/2)`, and similarly
  `thm6Hyp_consistent`, `thm6OrigHyp_consistent`, `prop4Hyp_consistent`,
  `stripHyp_consistent`, and `thm6TorusHyp_consistent` (in `Thm6TorusConsistent.lean`, the same
  example on the torus `𝕋^1`) with `theorem6_torus_example`, `theorem6_torus_unique_example`
  and `torusExample_real` (in `Thm6TorusUnique.lean`), and `thm8Hyp_consistent`
  with `theorem8_strip_example` (in `Thm8Strip.lean`), and `thm8TorusHyp_consistent` with
  `theorem8_torus_example` and `theorem8_torus_real_example` (in `Thm8Torus.lean`). These examples do not depend on `θ`
  and have the torus `K = 0`, so they show that the hypotheses are consistent and nothing
  more.
- **Review.** The definitions and statements were written or read by hand. Most proofs were
  produced by AI agents (Claude) and are checked by the Lean kernel, not line by
  line by a person.

## Building

Lean `v4.36.0` with Mathlib `v4.36.0` (see `lean-toolchain`), installed with `elan`.

From the root of this repository:

```sh
# Mathlib-only package
(cd QPFoliation && lake exe cache get && lake build)

# Package that depends on PaperLib (not part of this repository)
git clone https://github.com/google-deepmind/formal-papers deps/formal-papers
git -C deps/formal-papers checkout 7308d778fb017668cbed66cd6ebb2cd693f6d181
(cd deps/formal-papers && lake exe cache get)
(cd QPFoliationAnalytic && lake build)
```

`QPFoliationAnalytic/lakefile.toml` reuses the packages downloaded by the PaperLib checkout
(`packagesDir`). The Mathlib cache does not cover PaperLib itself, so the PaperLib modules
that are needed are compiled from source on the first build. These commands have not been
tested from a clean checkout; the packages were built in the environment in which they were
developed, where `lake build` completes for both.
