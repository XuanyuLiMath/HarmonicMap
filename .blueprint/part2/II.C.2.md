# Plan II.C.2 — `lengthVariance_le` (main.tex 3573–3726)

Target file: `D:/27621/lean/HarmonicMap/HarmonicMap/SixSphere/LengthMoments.lean`.
Definitions: `HarmonicMap/Defs/SixSphereMoments.lean` (`firstLength`, `lengthVariance`), `HarmonicMap/Defs/SixSphere.lean` (`spread`).

## 1. Target and verdict

```lean
theorem lengthVariance_le {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2.6) (hd : spread x ≤ 1.35) :
    (∀ r, 0.85 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.018 * spread x) ∧
    (∀ r, 0.85 ≤ r → r ≤ 1 → spread x ≤ 0.20 → lengthVariance x r ≤ 0.017 * spread x) ∧
    (∀ r, 0.90 ≤ r → r ≤ 1 → spread x ≤ 0.1176 → lengthVariance x r ≤ 0.0136 * spread x) ∧
    (spread x ≤ 0.1176 → lengthVariance x 1 ≤ 0.0126 * spread x)
```

**TRUE exactly as stated**, no hypothesis is missing. All four conjuncts are proved below. The certificate is exact (rational arithmetic).
The route leaves the paper completely: no Gamma function, no Laplace transform, no limit, no infinite series, no division by `φ` (so no junk values `0/0`).
Everything is: one integration by parts on the sphere, five functions of mean zero, and eight polynomial inequalities in ONE variable `φ`, given with
explicit nonnegative Bernstein coefficients (Appendix, ready to paste).

## 2. The argument

Notation (sphere `S⁶ ⊂ ℝ⁷`, `∫` = normalized measure `sphereMeasure (EuclideanSpace ℝ (Fin 7))`):

* `p_i = x_i - 1`, so `∑ p_i = 0`, `p_i ≥ -1`; `d = spread x`, `∑ p_i² = 7 d`; `A_k = ∑ p_i^k` (`A_0 = 7, A_1 = 0, A_2 = 7d`).
* `q_k(ξ) = ∑ p_i^k ξ_i²` (Lean: `powerForm p k ξ`), so `q_0 = 1` on the sphere; `s = q_1`.
* `φ = firstLength x ξ`, `φ² = ∑ x_i ξ_i² = 1 + s =: t`.
* `(φ - r)² = φ² - 2 r φ + r²`. The paper's variance is `Var(φ² - 2rφ)`.

**Step 1 (integration by parts).** For a vector `a`, `s = ∑ a_i ξ_i²`, and a function `F` smooth near the values of `s` on the sphere, apply the existing
`sphere_integral_fderiv_homExt_apply` (`Sphere/FirstMoment.lean`: `∫ D(homExt g)(ξ) v = d ∫ ⟨ξ,v⟩ g`, here `d = 6`) to `g(y) = y_i F(∑ a_j y_j²)`, `v = e_i`.
For `|ξ| = 1`, `D(homExt g)(ξ) v = Dg(ξ)(v - ⟨ξ,v⟩ ξ)`; with `w = e_i - ξ_i ξ`: `w_i = 1 - ξ_i²`, `∑ a_j ξ_j w_j = ξ_i (a_i - s)`, hence
`D(homExt g)(ξ) e_i = (1 - ξ_i²) F(s) + 2 ξ_i² (a_i - s) F'(s)`. So for each `i`
`∫ [ (1 - 7 ξ_i²) F(s) + 2 ξ_i² (a_i - s) F'(s) ] = 0`. Multiply by `a_i^k` and add:

  **(IBP)** `∫ B(k;F) = 0`, `B(k;F) := A_k F(s) - 7 q_k F(s) + 2 (q_{k+1} - s q_k) F'(s)`, `A_k = ∑ a_i^k`.

**Step 2 (five functions of mean zero,** with `a = p`**).** Write `B(k,n) = B(k; tⁿ)` for the power function.

* `T1 = s = -(1/7) B(1,0)`
* `T2 = s² - 2A_2/63 = -(1/9) B(1,1) - (2/63) B(2,0)`
* `T3 = s³ - 8A_3/693 = -(1/11) B(1,2) - (4/99) B(2,1) - (8/693) B(3,0) + (4/99) A_2 T1`
* `T4 = s⁴ - (12A_2² + 48A_4)/9009 = -(1/13) B(1,3) - (6/143) B(2,2) - (8/429) B(3,1) - (16/3003) B(4,0) + (6/143) A_2 T2 + (8/429) A_3 T1`
* for `ε > 0`, `u = 1 + s + ε > 0`:
  `T5 = -(5/2) s/u - (2s+1)(d-s)/u² - (4/7)(1+s)(d-s)²/u³ + (4/7) S/u³`, `S = ∑ (1+p_i)(p_i-d)² ξ_i² ≥ 0`,
  `T5 = (3/14) B(1;1/u) + ((2d+ε)/7) B(1;1/u²) - (1/7) B(2;1/u²)`   (derivatives in `s`: `(1/u)' = -1/u²`, `(1/u²)' = -2/u³`).

These are POINTWISE identities (they use only `A_0=7, A_1=0, A_2=7d, q_0=1`), checked with exact fractions. `T5` is the only new idea: it is the
exact identity whose equality case is `x_i ∈ {0, 1+d}`, i.e. the comparison law of the paper; the remainder has `∫ S = (6/7) M_0` with the paper's `M_0 = ∑ x_i (x_i-1-d)²/6`.

**Step 3 (certificate).** With `t = φ²`, `u = t + ε` put `N = -(5/2)(t-1)u² - (2t-1)(1+d-t)u - (4/7)t(1+d-t)²`, so `u³ T5 = N + (4/7) S ≥ N`. If for all `φ ∈ [0,a]`

  **(C)** `0 ≤ (e0 + e1(t-1) + q0(t-1)² + q1(t-1)³ + q2(t-1)⁴ - (φ² - 2rφ - c)²) u³ + λ N`  (`λ ≥ 0`)

and `x_i ≤ a²` (so `φ ≤ a`), then `(φ²-2rφ-c)² ≤ e0 + e1 s + q0 s² + q1 s³ + q2 s⁴ + λ T5` on the sphere, and integrating

  `∫ (φ²-2rφ-c)² ≤ e0 + q0·2A_2/63 + q1·8A_3/693 + q2·(12A_2²+48A_4)/9009`.

**Step 4 (the constants).** `c = c0 + c1 d`, `e0 = e01·d`, `e1 = e10 + e11 d`, `q0 = q00 + q01 d`, the others constant:

| | r | d-range | a | b | c0 | c1 | ε | λ | e01 | e10 | e11 | q00 | q01 | q1 | q2 | result |
|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|
| one_small | 1 | [0,1/5] | 3/2 | 11/10 | -1 | 0 | 1/8 | 567/50000 | 11/1000 | 203/12500 | -1/200 | -13/1000 | -1/100 | -1/250 | 19/250 | ≤ .0126 d |
| one_large | 1 | [1/5,27/20] | 13/8 | 8/5 | -1 | 3/50 | 1/9 | 1/125 | 33/2000 | 123/10000 | -11/1000 | -87/10000 | -81/5000 | -153/10000 | 551/10000 | ≤ .018 d |
| low_small | 17/20 | [0,1/5] | 3/2 | 11/10 | -7/10 | 0 | 1/20 | 441/500000 | 1/500 | 13/10000 | 1/125 | 19/500 | -3/200 | 1/200 | 33/500 | ≤ .0141 d |
| low_large | 17/20 | [1/5,27/20] | 13/8 | 8/5 | -7/10 | 51/2000 | 1/16 | 7/5000 | 43/10000 | 53/10000 | -17/2000 | 7/200 | -91/10000 | 219/10000 | 77/2500 | ≤ .018 d |

(`e10 = λ(5/(2(1+ε)) - 1/(1+ε)²)` in the two small rows, forced by the double zero at `φ = 1, d = 0`.)

**Step 5 (from two variables to one).** For fixed `φ`, the right side of (C) is `A + B d - C d²` with `C = c1²u³ + (4/7)λφ² ≥ 0`: concave in `d`.
So (C) for all `d ∈ [d0,d1]` follows from (C) at `d0` and `d1`: 4 rows × 2 endpoints = 8 polynomials in `φ` (degree 14). At `d = 0` the polynomial is `(φ-1)²` times degree 12.
Each is written on 2 or 3 subintervals `[α,β]` as `∑ C_k (φ-α)^k (β-φ)^(n-k) / M` with POSITIVE INTEGERS `C_k` (Appendix).

**Step 6 (cubic and quartic sums).** If `-1 ≤ p_i ≤ b`: `-A_2 ≤ A_3 ≤ b A_2`, `A_4 ≤ (b-1) A_3 + b A_2` (from `p²(p+1) ≥ 0`, `p²(b-p) ≥ 0`, `p²(p+1)(b-p) ≥ 0`).
For `d ≤ 1/5` one may take `b = 11/10`, because `p_i² ≤ 6 d ≤ 6/5 < 121/100`; otherwise `b = 8/5` from `hX`. With the table this gives the column "result".

**Step 7 (all r).** `Var(Y) ≤ ∫(Y - c')²` for any constant. For `r = (1-θ)·17/20 + θ·1` and `c' = r² + (1-θ)c_low + θ c_one`,
`(φ-r)² - c' = (1-θ)(φ² - 2·(17/20)φ - c_low) + θ(φ² - 2φ - c_one)`, and by convexity of the square
`lengthVariance x r ≤ (1-θ) ∫(φ²-2(17/20)φ-c_low)² + θ ∫(φ²-2φ-c_one)²`. Hence, with `θ = (r - 17/20)/(3/20)`:
* `d ≤ 1/5`: `≤ (.0141 - .0015 θ) d`. Conjunct 2: `≤ .0141 d ≤ .017 d`. Conjunct 3: `r ≥ .9` means `θ ≥ 1/3`, `.0141 - .0005 = .0136` (equality is enough). Conjunct 4: `θ = 1`, `.0126 d`.
* Conjunct 1: `≤ .0141 d` for `d ≤ 1/5`, `≤ .018 d` for `d ≥ 1/5`.

## 3. Lemmas

New files (add them to `HarmonicMap.lean`; header style `module` / `public import` / `@[expose] public section` / `namespace HarmonicMap` as in the other files):
`HarmonicMap/Defs/LengthCertificate.lean` (two definitions), `HarmonicMap/Sphere/PowerForm.lean` (B1–B10), `HarmonicMap/SixSphere/LengthCertificates.lean` (C1–C13),
`HarmonicMap/SixSphere/LengthVariance.lean` (D1–D6); the target keeps its place in `SixSphere/LengthMoments.lean`, which imports the last file. None of these names exists yet (grep).
`𝔼 6` is the usual `local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))`; `μ` below abbreviates `sphereMeasure (𝔼 6)`.
`EuclideanSpace ℝ (Fin 7)` and `𝔼 6 = EuclideanSpace ℝ (Fin (6 + 1))` are defeq (used that way already in `SixSphere/ConformalMass.lean`).

Dependencies: B1,B2,B3,B4,B5 are independent; B6 ← B1,B2; B7 ← B6,B4; B8 ← B7; B9 ← B8,B4; B10 ← B7,B4,B3. C1 and the eight endpoint lemmas are independent of everything
(only the definition); C10–C13 ← C1 + endpoints. D1,D2,D4 independent; D3 ← B3,B5,B9,B10; D5,D6 ← D1,D2,D3,C10–C13; target ← D4,D5,D6. **Three provers can work in parallel: B, C, D.**

### Definitions (`Defs/LengthCertificate.lean`, imports `Mathlib.Analysis.InnerProductSpace.PiL2`)

```lean
/-- `∑ a_i ^ k ξ_i²`. -/
noncomputable def powerForm (a : Fin 7 → ℝ) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  ∑ i, a i ^ k * ξ i ^ 2

/-- The polynomial (C) of the variance certificate. -/
noncomputable def lengthCertificate (r c ε lam e0 e1 q0 q1 q2 d φ : ℝ) : ℝ :=
  (e0 + e1 * (φ ^ 2 - 1) + q0 * (φ ^ 2 - 1) ^ 2 + q1 * (φ ^ 2 - 1) ^ 3 + q2 * (φ ^ 2 - 1) ^ 4
      - (φ ^ 2 - 2 * r * φ - c) ^ 2) * (φ ^ 2 + ε) ^ 3
    + lam * (-(5 / 2) * (φ ^ 2 - 1) * (φ ^ 2 + ε) ^ 2
      - (2 * φ ^ 2 - 1) * (1 + d - φ ^ 2) * (φ ^ 2 + ε) - 4 / 7 * φ ^ 2 * (1 + d - φ ^ 2) ^ 2)
```

### B. Sphere part (`Sphere/PowerForm.lean`; imports `Sphere/FirstMoment`, `Sphere/Measure`, `Calculus/LinearHomExt`, `Calculus/ConformalField`, the new Defs file)

**B1** (~20 lines). Chain rule for the degree-0 extension.
```lean
theorem fderiv_homExt_of_differentiableAt {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {g : (𝔼 d) → F} {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1)
    (hg : DifferentiableAt ℝ g ξ) (v : 𝔼 d) :
    fderiv ℝ (homExt g) ξ v = fderiv ℝ g ξ (v - ⟪ξ, v⟫ • ξ)
```
Sketch: let `N := homExt (fun ζ : 𝔼 d => ζ)`; `homExt g = g ∘ N` by `rfl`. `N ξ = ξ` (`simp [homExt, ‖ξ‖ = 1]`).
`N` is differentiable at `ξ`: `contDiffOn_homExt_clm (ContinuousLinearMap.id ℝ (𝔼 d))` (`Calculus/LinearHomExt.lean`), `.differentiableOn (by simp)`, `.differentiableAt (isOpen_compl_singleton.mem_nhds _)`.
`HasFDerivAt.comp ξ (hg.hasFDerivAt at N ξ, rewrite N ξ = ξ) hN`, take `.fderiv`, and `conformalField_clm (ContinuousLinearMap.id ℝ _) v hξ : conformalField _ v ξ = v - ⟪ξ, v⟫ • ξ`
(`conformalField u a x` unfolds to `fderiv ℝ (homExt u) x a`).

**B2** (~15 lines).
```lean
theorem hasFDerivAt_powerForm (a : Fin 7 → ℝ) (k : ℕ) (y : 𝔼 6) :
    HasFDerivAt (powerForm a k)
      (∑ i, (2 * a i ^ k * y i) • (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ)) y
```
`HasFDerivAt.fun_sum fun i _ => ((((EuclideanSpace.proj i).hasFDerivAt).pow 2).const_mul (a i ^ k)).congr_fderiv (by ext; simp; ring)`. Also `ContDiff ℝ ∞ (powerForm a k)` (`contDiff` of a finite sum; `fun_prop` or `ContDiff.sum`), needed in B6, and its continuity.

**B3** (~10 lines). `theorem sum_sq_sphere (ξ : sphere (0 : 𝔼 6) 1) : ∑ i, (ξ : 𝔼 6) i ^ 2 = 1` — as in `ConformalMass.lean` line 86 (`EuclideanSpace.norm_sq_eq`, `simpa`); corollary `powerForm a 0 ξ = 1`.

**B4** (~15 lines). Closure of "integrable with integral zero" (written out, no new definition):
```lean
theorem zeroMean_add_smul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f ν ∧ ∫ x, f x ∂ν = 0) (hg : Integrable g ν ∧ ∫ x, g x ∂ν = 0) (a b : ℝ) :
    Integrable (fun x => a * f x + b * g x) ν ∧ ∫ x, (a * f x + b * g x) ∂ν = 0
```
`integral_add`, `integral_const_mul`. Use it repeatedly; to change the integrand: `have h : (fun ξ => …) = fun ξ => … := funext fun ξ => by …; rw [h]; exact …`.

**B5** (~12 lines).
```lean
theorem integral_le_of_zeroMean {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν ∧ ∫ x, g x ∂ν = 0) (B : ℝ)
    (h : ∀ x, f x ≤ B + g x) : ∫ x, f x ∂ν ≤ B
```
`integral_mono hf ((integrable_const B).add hg.1) h`, `integral_add`, `integral_const`, `probReal_univ`.

**B6** (~70 lines, the only analytic lemma). One coordinate.
```lean
theorem zeroMean_coord_ibp (a : Fin 7 → ℝ) (i : Fin 7) {F F' : ℝ → ℝ}
    (hF : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ F (powerForm a 1 ξ))
    (hF' : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, HasDerivAt F (F' (powerForm a 1 ξ)) (powerForm a 1 ξ)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (1 - 7 * (ξ : 𝔼 6) i ^ 2) * F (powerForm a 1 ξ)
        + 2 * (ξ : 𝔼 6) i ^ 2 * (a i - powerForm a 1 ξ) * F' (powerForm a 1 ξ)) μ ∧
      ∫ ξ, (… same integrand …) ∂μ = 0
```
Sketch. `g := fun y : 𝔼 6 => y i * F (powerForm a 1 y)`, `e := EuclideanSpace.single i (1 : ℝ)`.
1. `hgd : ∀ ξ ∈ sphere, ContDiffAt ℝ ∞ g ξ` : product of the coordinate and `(hF ξ hξ).comp ξ (contDiff_powerForm.contDiffAt)`.
2. `hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ` : for `y ≠ 0`, `homExt g = g ∘ (fun y => ‖y‖⁻¹ • y)`; the normalization is `ContDiffAt` at `y` (copy the four lines of `contDiffOn_homExt_of_contDiffOn` in `Calculus/HomExt.lean`,
   or use `contDiffOn_homExt_clm (.id ℝ _)`), and its value lies on the sphere (`norm_smul_inv_norm`), so 1. applies there. (The hypothesis on `F` is only on the sphere values ON PURPOSE: `1/(1+s+ε)` is not smooth on all of `{0}ᶜ`.)
3. `key` : for `ξ` on the sphere, `fderiv ℝ (homExt g) ξ e = (1 - ξ i^2) * F s + 2 * ξ i^2 * (a i - s) * F' s`. By B1 and
   `HasFDerivAt g (ξ i • (F' s • Dq) + F s • proj i) ξ` (`HasFDerivAt.mul`, `HasDerivAt.comp_hasFDerivAt ξ (hF' ξ hξ) (hasFDerivAt_powerForm a 1 ξ)`), evaluated at `w = e - ⟪ξ, e⟫ • ξ`;
   `⟪ξ, e⟫ = ξ i` (`EuclideanSpace.inner_single_right`), `w j = (if j = i then 1 else 0) - ξ i * ξ j`, so
   `∑ j, 2 * a j * ξ j * w j = 2 * a i * ξ i - 2 * ξ i * powerForm a 1 ξ` (`Finset.sum_sub_distrib`, `Finset.sum_ite_eq'`, `Finset.mul_sum`). Then `ring`.
4. `sphere_integral_fderiv_homExt_apply (d := 6) hg e` gives `∫ fderiv … = 6 * ∫ ξ i * g ξ`. Integrand of the lemma `= fderiv ℝ (homExt g) ξ e - 6 * (ξ i * g ξ)` pointwise by `key` and `ring`.
   Integrability: `integrable_sphere_of_continuousOn 6 _ (contDiffOn_conformalField hg e).continuousOn` for the first, `integrable_sphere_of_continuous 6 _ (coordinate.mul (continuous_sphere_restrict hg.continuousOn))` for the second. `integral_sub`, `integral_const_mul`.

**B7** (~35 lines). (IBP).
```lean
theorem zeroMean_powerForm_ibp (a : Fin 7 → ℝ) (k : ℕ) {F F' : ℝ → ℝ} (hF …) (hF' …) :  -- hypotheses of B6
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (∑ i, a i ^ k) * F (powerForm a 1 ξ)
        - 7 * powerForm a k ξ * F (powerForm a 1 ξ)
        + 2 * (powerForm a (k + 1) ξ - powerForm a 1 ξ * powerForm a k ξ) * F' (powerForm a 1 ξ)) μ ∧
      ∫ ξ, (… same …) ∂μ = 0
```
The integrand is `∑ i, a i ^ k * (integrand of B6 for i)`. Proof of the pointwise identity: generalize `F (powerForm a 1 ξ) = f`, `F' … = f'`, `powerForm a 1 ξ = s` FIRST, then unfold the remaining `powerForm a k ξ`, `powerForm a (k+1) ξ`,
push the constants into the sums (`Finset.sum_mul`, `Finset.mul_sum`, `← Finset.sum_add_distrib`, `← Finset.sum_sub_distrib`), `Finset.sum_congr rfl fun i _ => by ring` (`pow_succ`).
Integral: `integrable_finsetSum`, `integral_finsetSum`, `integral_const_mul`, B6, `Finset.sum_const_zero`.

**B8** (~12 lines). `F = (· ^ n)`, `F' = fun t => n * t ^ (n - 1)` in B7 (`contDiff_id.pow n`, `hasDerivAt_pow n _`):
```lean
theorem zeroMean_powerForm_pow (a : Fin 7 → ℝ) (k n : ℕ) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (∑ i, a i ^ k) * powerForm a 1 ξ ^ n
        - 7 * powerForm a k ξ * powerForm a 1 ξ ^ n + 2 * (powerForm a (k + 1) ξ
          - powerForm a 1 ξ * powerForm a k ξ) * (n * powerForm a 1 ξ ^ (n - 1))) μ ∧ ∫ ξ, (…) ∂μ = 0
```

**B9** (~60 lines; four statements, may be split). For `p` with `h0 : ∑ i, p i = 0`, the functions `T1, T2, T3, T4` of Step 2 are integrable with integral zero:
```lean
theorem zeroMean_powerForm_one   : Z (fun ξ => powerForm p 1 ξ)
theorem zeroMean_powerForm_two   : Z (fun ξ => powerForm p 1 ξ ^ 2 - 2 * (∑ i, p i ^ 2) / 63)
theorem zeroMean_powerForm_three : Z (fun ξ => powerForm p 1 ξ ^ 3 - 8 * (∑ i, p i ^ 3) / 693)
theorem zeroMean_powerForm_four  : Z (fun ξ => powerForm p 1 ξ ^ 4
    - (12 * (∑ i, p i ^ 2) ^ 2 + 48 * ∑ i, p i ^ 4) / 9009)        -- Z f := Integrable f μ ∧ ∫ f = 0, written out
```
Combine `zeroMean_powerForm_pow p k n` with B4 exactly with the coefficients of Step 2, e.g. `T2` uses `(k,n) = (1,1)` with `-(1/9)` and `(2,0)` with `-(2/63)`. Pointwise: rewrite `∑ p i ^ 1 = 0` (`simp [h0]`),
generalize `powerForm p 1 ξ = s`, `powerForm p 2 ξ = q2`, `powerForm p 3 ξ = q3`, `powerForm p 4 ξ = q4` and the sums, `push_cast`, `ring`. (For `n = 0` the third summand is `0 * …`.)

**B10** (~65 lines).
```lean
theorem zeroMean_lengthTest {p : Fin 7 → ℝ} (hp : ∀ i, -1 ≤ p i) (h0 : ∑ i, p i = 0) {d ε : ℝ}
    (hd : ∑ i, p i ^ 2 = 7 * d) (hε : 0 < ε) :
    Z (fun ξ : sphere (0 : 𝔼 6) 1 => -(5 / 2) * powerForm p 1 ξ / (1 + powerForm p 1 ξ + ε)
      - (2 * powerForm p 1 ξ + 1) * (d - powerForm p 1 ξ) / (1 + powerForm p 1 ξ + ε) ^ 2
      - 4 / 7 * (1 + powerForm p 1 ξ) * (d - powerForm p 1 ξ) ^ 2 / (1 + powerForm p 1 ξ + ε) ^ 3
      + 4 / 7 * (∑ i, (1 + p i) * (p i - d) ^ 2 * (ξ : 𝔼 6) i ^ 2) / (1 + powerForm p 1 ξ + ε) ^ 3)
```
`hu : 0 < 1 + powerForm p 1 ξ + ε` on the sphere: `1 + s = ∑ (1 + p i) ξ i² ≥ 0` (B3). Apply B7 with `F = fun t => (1 + t + ε)⁻¹, F' = fun t => -((1 + t + ε) ^ 2)⁻¹` for `k = 1`,
and `F = fun t => ((1 + t + ε) ^ 2)⁻¹, F' = fun t => -2 * ((1 + t + ε) ^ 3)⁻¹` for `k = 1` and `k = 2` (`ContDiffAt.inv`, `HasDerivAt.inv`, `HasDerivAt.pow`; then `convert … using 1; field_simp`).
Combine with coefficients `3/14`, `(2d+ε)/7`, `-1/7`. Pointwise: first `∑ (1+p i)(p i-d)²ξ i² = powerForm p 3 ξ + (1-2d) powerForm p 2 ξ + (d²-2d) powerForm p 1 ξ + d²`
(expand under the sum, `d² = ∑ d² ξ i²` by B3), then generalize `s, q2, q3`, rewrite `∑ p i^1 = 0`, `∑ p i^2 = 7 d`, `field_simp`, `ring`.

### C. Polynomials (`SixSphere/LengthCertificates.lean`; imports only the new Defs file and Mathlib tactics; purely algebraic)

**C1** (~20 lines).
```lean
theorem lengthCertificate_nonneg_of_endpoints {r c0 c1 ε lam e01 e10 e11 q00 q01 q1 q2 d0 d1 d φ : ℝ}
    (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (h01 : d0 < d1) (hd0 : d0 ≤ d) (hd1 : d ≤ d1)
    (h0 : 0 ≤ lengthCertificate r (c0 + c1 * d0) ε lam (e01 * d0) (e10 + e11 * d0) (q00 + q01 * d0) q1 q2 d0 φ)
    (h1 : 0 ≤ lengthCertificate r (c0 + c1 * d1) ε lam (e01 * d1) (e10 + e11 * d1) (q00 + q01 * d1) q1 q2 d1 φ) :
    0 ≤ lengthCertificate r (c0 + c1 * d) ε lam (e01 * d) (e10 + e11 * d) (q00 + q01 * d) q1 q2 d φ
```
With `C(d)` the certificate: `have key : (d1 - d0) * C(d) = (d1 - d) * C(d0) + (d - d0) * C(d1) + (d - d0) * (d1 - d) * (d1 - d0) * (c1 ^ 2 * (φ ^ 2 + ε) ^ 3 + 4 / 7 * lam * φ ^ 2) := by unfold lengthCertificate; ring`
(checked exactly for random rationals). All summands on the right are `≥ 0` (`mul_nonneg`, `sub_nonneg.2`, `positivity`); finish with `nonneg_of_mul_nonneg_right`/`(mul_nonneg_iff_of_pos_left (sub_pos.2 h01)).1`.

**C2–C9** (415 generated lines in total, 30 to 75 each, mutually independent): the eight private endpoint lemmas `lengthCertificate_{one,low}_{small,large}_{left,right}` of the **Appendix**. Paste them.
The parameters are written `c0 + c1 * d0` etc. unsimplified, so that they match `h0`, `h1` of C1 syntactically.

**C10–C13** (4 × ~8 lines). For each row, e.g.
```lean
theorem lengthCertificate_one_small {d φ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 5) (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate 1 (-1 + 0 * d) (1 / 8) (567 / 50000) (11 / 1000 * d)
      (203 / 12500 + (-1 / 200) * d) (-13 / 1000 + (-1 / 100) * d) (-1 / 250) (19 / 250) d φ :=
  lengthCertificate_nonneg_of_endpoints (d0 := 0) (d1 := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    hd0 hd1 (lengthCertificate_one_small_left h0 h1) (lengthCertificate_one_small_right h0 h1)
theorem lengthCertificate_one_large (hd0 : 1 / 5 ≤ d) (hd1 : d ≤ 27 / 20) (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate 1 (-1 + (3 / 50) * d) (1 / 9) (1 / 125) (33 / 2000 * d)
      (123 / 10000 + (-11 / 1000) * d) (-87 / 10000 + (-81 / 5000) * d) (-153 / 10000) (551 / 10000) d φ
theorem lengthCertificate_low_small (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 5) (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate (17 / 20) (-7 / 10 + 0 * d) (1 / 20) (441 / 500000) (1 / 500 * d)
      (13 / 10000 + (1 / 125) * d) (19 / 500 + (-3 / 200) * d) (1 / 200) (33 / 500) d φ
theorem lengthCertificate_low_large (hd0 : 1 / 5 ≤ d) (hd1 : d ≤ 27 / 20) (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate (17 / 20) (-7 / 10 + (51 / 2000) * d) (1 / 16) (7 / 5000) (43 / 10000 * d)
      (53 / 10000 + (-17 / 2000) * d) (7 / 200 + (-91 / 10000) * d) (219 / 10000) (77 / 2500) d φ
```

### D. Assembly (`SixSphere/LengthVariance.lean`)

**D1** (~15 lines). `theorem sub_one_sq_le_six_mul_spread {x : Fin 7 → ℝ} (hsum : ∑ i, x i = 7) (i : Fin 7) : (x i - 1) ^ 2 ≤ 6 * spread x`.
With `p j = x j - 1`, `c = p i / 6`: `(p i + c)² ≤ ∑ j, (p j + c)²` (`Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)`), and `∑ j, (p j + c)² = ∑ p j² + 2c ∑ p j + 7c² = 7 spread x + 7c²`.
So `49 p_i²/36 ≤ 7d + 7p_i²/36`, i.e. `p_i² ≤ 6 d`.

**D2** (~20 lines).
```lean
theorem power_sums_bounds {p : Fin 7 → ℝ} {b : ℝ} (h1 : ∀ i, -1 ≤ p i) (hb : ∀ i, p i ≤ b) :
    -(∑ i, p i ^ 2) ≤ ∑ i, p i ^ 3 ∧ ∑ i, p i ^ 3 ≤ b * ∑ i, p i ^ 2 ∧
      ∑ i, p i ^ 4 ≤ (b - 1) * ∑ i, p i ^ 3 + b * ∑ i, p i ^ 2
```
Push constants into the sums (`Finset.mul_sum`, `← Finset.sum_neg_distrib`, `← Finset.sum_add_distrib`), `Finset.sum_le_sum`, termwise
`nlinarith [mul_nonneg (sq_nonneg (p i)) (p i + 1 ≥ 0)]`, `… (b - p i ≥ 0)`, `mul_nonneg (sq_nonneg (p i)) (mul_nonneg (p i + 1 ≥ 0) (b - p i ≥ 0))`.

**D3** (~80 lines). Steps 2–3.
```lean
theorem integral_sq_le_of_lengthCertificate {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    {a : ℝ} (ha : 0 ≤ a) (hxa : ∀ i, x i ≤ a ^ 2) {r c ε lam e0 e1 q0 q1 q2 : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (h : ∀ φ, 0 ≤ φ → φ ≤ a → 0 ≤ lengthCertificate r c ε lam e0 e1 q0 q1 q2 (spread x) φ) :
    ∫ ξ, (firstLength x ξ ^ 2 - 2 * r * firstLength x ξ - c) ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
      ≤ e0 + q0 * (2 * (∑ i, (x i - 1) ^ 2) / 63) + q1 * (8 * (∑ i, (x i - 1) ^ 3) / 693)
        + q2 * ((12 * (∑ i, (x i - 1) ^ 2) ^ 2 + 48 * ∑ i, (x i - 1) ^ 4) / 9009)
```
`p := fun i => x i - 1`; `∑ p = 0`; `∑ p² = 7 * spread x` (`unfold spread; ring`). `B` = the right side; `g ξ = e1*T1 + q0*T2 + q1*T3 + q2*T4 + lam*T5` (zero mean by B9, B10 with `d = spread x`, and B4). Use B5.
Integrability of the left side: continuity of `fun ξ : sphere => firstLength x ξ` (`Real.continuous_sqrt.comp` of a finite sum of continuous functions, `fun_prop`), `integrable_sphere_of_continuous 6`.
Pointwise, for `ξ` on the sphere: `φ := firstLength x ξ ≥ 0` (`Real.sqrt_nonneg`); `ht : φ ^ 2 = 1 + s`, `s = powerForm p 1 ξ` (`Real.sq_sqrt`, and `∑ x i ξ i² = ∑ ξ i² + ∑ p i ^ 1 ξ i²`, B3);
`φ ≤ a` from `φ² = ∑ x i ξ i² ≤ a² ∑ ξ i² = a²` (`Real.sqrt_le_iff` / `abs_le_of_sq_le_sq'`). `u := 1 + s + ε > 0`. `S := ∑ (1+p i)(p i-d)² ξ i² ≥ 0`.
`hT5 : T5 * u ^ 3 = -(5/2)*s*u^2 - (2*s+1)*(d-s)*u - 4/7*(1+s)*(d-s)^2 + 4/7*S` (`field_simp`). Take `h φ`, `unfold lengthCertificate`, rewrite `φ ^ 2 = 1 + s` (keep the linear `φ`), get
`(φ²-2rφ-c)² * u^3 ≤ (e0 + e1 s + q0 s² + q1 s³ + q2 s⁴ + lam*T5) * u^3` (difference `= certificate + lam*4/7*S ≥ 0`), divide with `le_of_mul_le_mul_right _ (pow_pos hu 3)`, `linarith`.
To keep `ring` small, generalize `s`, `S`, `φ` before the algebra.

**D4** (~45 lines). Step 7; no hypothesis on `x`.
```lean
theorem lengthVariance_le_interpolate (x : Fin 7 → ℝ) {r r0 r1 c0 c1 θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hr : r = (1 - θ) * r0 + θ * r1) :
    lengthVariance x r
      ≤ (1 - θ) * ∫ ξ, (firstLength x ξ ^ 2 - 2 * r0 * firstLength x ξ - c0) ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
        + θ * ∫ ξ, (firstLength x ξ ^ 2 - 2 * r1 * firstLength x ξ - c1) ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
```
`Y = (φ-r)²`, `A, B` the two brackets, `c' = r² + (1-θ)c0 + θc1`. Pointwise `Y - c' = (1-θ)A + θB` and `((1-θ)A+θB)² = (1-θ)A² + θB² - θ(1-θ)(A-B)²`, so `Y² ≤ (1-θ)A² + θB² + (2c'Y - c'²)`.
Integrate (`integral_mono`, `integral_add`, `integral_sub`, `integral_const_mul`, `integral_const`, all integrands continuous): `∫Y² ≤ (1-θ)∫A² + θ∫B² + 2c'∫Y - c'²`.
Then `lengthVariance = ∫Y² - (∫Y)²` (unfold) and `nlinarith [sq_nonneg (∫Y - c')]`.

**D5** (~40 lines) small spread, **D6** (~40 lines) large spread.
```lean
theorem length_integrals_small {x} (hx) (hsum) (hd : spread x ≤ 1 / 5) :
    ∫ ξ, (firstLength x ξ ^ 2 - 2 * 1 * firstLength x ξ - (-1 + 0 * spread x)) ^ 2 ∂μ ≤ 0.0126 * spread x ∧
    ∫ ξ, (firstLength x ξ ^ 2 - 2 * (17 / 20) * firstLength x ξ - (-7 / 10 + 0 * spread x)) ^ 2 ∂μ ≤ 0.0141 * spread x
theorem length_integrals_large {x} (hx) (hsum) (hX : ∀ i, x i ≤ 2.6) (hd0 : 1 / 5 ≤ spread x) (hd1 : spread x ≤ 27 / 20) :
    ∫ ξ, (firstLength x ξ ^ 2 - 2 * 1 * firstLength x ξ - (-1 + 3 / 50 * spread x)) ^ 2 ∂μ ≤ 0.018 * spread x ∧
    ∫ ξ, (firstLength x ξ ^ 2 - 2 * (17 / 20) * firstLength x ξ - (-7 / 10 + 51 / 2000 * spread x)) ^ 2 ∂μ ≤ 0.018 * spread x
```
D3 with `a = 3/2` (small: `x i ≤ 21/10 ≤ 9/4` by D1, `(11/10)² = 1.21 ≥ 6/5`) or `a = 13/8` (large: `2.6 ≤ 169/64`), `h` from C10–C13. Then D2 with `b = 11/10` resp. `8/5` and `∑ (x i-1)² = 7 d`. Remaining scalar inequality, with `A3, A4` atoms:
`e01*d + (q00+q01*d)*(2*(7*d)/63) + q1*(8*A3/693) + q2*((12*(7*d)^2+48*A4)/9009) ≤ K*d`. It is LINEAR in `d, d², A3, A4`; use `A4 ≤ (b-1)A3 + 7bd` always, and

| row | bound for `A3` | bound for `d²` | exact value of `K - (coefficient of d)` left over |
|-|-|-|-|
| one_small | `-7d ≤ A3` | `d² ≤ d/5` | 2521/3217500 |
| one_large | `-7d ≤ A3` | `0 ≤ d²` | > 1.4e-4 |
| low_small | `A3 ≤ (11/10)·7d` | `d² ≤ d/5` | 17/450000 |
| low_large | `A3 ≤ (8/5)·7d` | `0 ≤ d²` | > 1.5e-4 |

`nlinarith [mul_nonneg hd0 (sub_nonneg.2 hd), sq_nonneg (spread x)]`, or `linarith` after `have : spread x ^ 2 ≤ 1/5 * spread x`. (`spread x ≥ 0`: `unfold spread; positivity`.)

**Target** (~40 lines). `norm_num at` the decimals (or `have : (0.85 : ℝ) = 17/20 := by norm_num`). `rcases le_total (spread x) (1/5)`. For `r`: `θ := (r - 17/20)/(3/20)`, `0 ≤ θ ≤ 1`, `r = (1-θ)*(17/20) + θ*1` (`field_simp; ring`).
Apply D4 with `(r0,r1) = (17/20, 1)` and the constants `c0, c1` of D5 resp. D6. Let `I_low, I_one` be the integrals.
Conjuncts 1–3: `(1-θ) I_low + θ I_one ≤ (1-θ) K_low d + θ K_one d` (`mul_le_mul_of_nonneg_left`), then `nlinarith` with `θ ≥ 0`, `d ≥ 0`: `(0.0141 - 0.0015 θ) d`. Conjunct 3 needs `θ ≥ 1/3` and is then an equality of constants (`0.0141 - 0.0005 = 0.0136`): give `mul_nonneg (θ - 1/3 ≥ 0) (d ≥ 0)` to `linarith`.
Conjunct 4: D4 with `θ = 1`. For `spread x ≤ 0.1176` or `≤ 0.20` always use D5.

## 4. Numerical checks (scripts in `p2/py/II.C.2/`, run with `sh run.sh <file>`)

* `check.py` (exact fractions, random rational data; integrals by the closed formula): (IBP) for `F = tⁿ`, `k,n ≤ 3`: residual 0. Moments `T1..T4`: residual 0. The five pointwise combinations of Step 2 and `u³T5 = N + (4/7)S`: residual 0.
* `check2.py` (floats, true laws of two-valued `x` through the Beta density): `|∫T5| < 2e-7`; `∫(φ²-2rφ-c)²/bound ≤ .60, .62, .73, .68`; `bound/(K d) ≤ .895, .969, .944, .943` for one_small, one_large, low_small, low_large.
  Full statement on 4000 random `x` (Laplace formulas): largest variance/allowed `= .60, .54, .31, .19` for the four conjuncts.
* `final.py` (exact): Bernstein coefficients of all 22 pieces are strictly positive; scalar inequalities of D5/D6 hold with the margins `K - bound/d ≥ 7.8e-4, 1.4e-4, 3.7e-5, 1.5e-4` (worst case over `d` and `A3`).
* `check3.py`: concavity identity of C1 exact for 200 random rational tuples; D2 on random boxes; on a 201×401 grid in `(d,φ)` the slack `(C)/u³` is at least `4.4e-4·((t-1)²+d)` in every row.
* `gen.py` produces the Appendix; every emitted right-hand side was re-evaluated as a string and compared exactly with `lengthCertificate` at 16 or more rational points (386 comparisons; more points than the degree, so the identities hold).
* `paper.py`: the constants of the paper's own proof (μ₀ bounds, 32/315, 3/11, 15/143, the table with the first three terms and the last term, the final sums .01644, .01784, .01619, .01085, .01283, .00945) all check. The ratio "below 6.7" is in fact at most 5.90. No constant of the paper fails.

If a certificate has to be changed: `nice3.py`/`nice6.py` search for short coefficients (linear programs, `cert6.py`), `final.py` holds the table, `gen.py` prints the Lean text.

## 5. Risks and definitions

* `firstLength x ξ = √(∑ x_i ξ_i²)`; `lengthVariance x r = ∫((φ-r)²)² - (∫(φ-r)²)²` with `φ`, NOT with the paper's `V_r` expansion. We never divide by `φ`, so `φ = 0` (possible when some `x_i = 0`) is harmless.
* `spread x = (∑ (x_i-1)²)/7`, so `∑ (x_i-1)² = 7 d`; the paper's `Θ` is not used.
* `homExt g` is `g(‖x‖⁻¹ • x)`; `F` is only assumed smooth at the values on the sphere (B6). This is needed for `1/(1+s+ε)`.
* `ring` in the Appendix: degree 14, integers up to 32 digits (one_large). If one piece is too slow, substitute `φ = α + w` first (`obtain ⟨w, rfl⟩ : ∃ w, φ = α + w := ⟨φ - α, by ring⟩`), then only the powers of `β - α - w` expand; or split the piece's identity into two halves of the sum. Do not raise `maxHeartbeats`.
* `positivity` must find `0 ≤ 1 - φ` etc. in the context (it does compare hypotheses with atoms). If it does not, `generalize 1 - φ = v at *` before it, or use `mul_nonneg`/`pow_nonneg` terms.
* `le_of_le_of_eq h₁ h₂ : a ≤ c` from `a ≤ b`, `b = c`; equivalent: `h₁.trans_eq h₂`.
* (IBP) (B7) is general; II.C.1 can use it for relations between `Γ_i, χ_i, ν_ij` if wanted.

Size: 30 lemmas; B ≈ 330 lines, C ≈ 470 (415 generated), D ≈ 290 with the target; about 1100 lines.

## Appendix: the eight endpoint lemmas (generated, exact)

```lean
private theorem lengthCertificate_one_small_left {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate 1 (-1 + 0 * 0) (1 / 8) (567 / 50000)
      (11 / 1000 * 0) (203 / 12500 + (-1 / 200) * 0)
      (-13 / 1000 + (-1 / 100) * 0) (-1 / 250) (19 / 250) 0 φ := by
  unfold lengthCertificate
  rcases le_total φ 1 with h | h
  · have hv : 0 ≤ 1 - φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (φ - 1) ^ 2 * (83 * (1 - φ) ^ 12 + 101162 * φ * (1 - φ) ^ 11 +
          673991 * φ ^ 2 * (1 - φ) ^ 10 + 2727468 * φ ^ 3 * (1 - φ) ^ 9 +
          6072638 * φ ^ 4 * (1 - φ) ^ 8 + 8428996 * φ ^ 5 * (1 - φ) ^ 7 +
          6190634 * φ ^ 6 * (1 - φ) ^ 6 + 5625072 * φ ^ 7 * (1 - φ) ^ 5 +
          26383683 * φ ^ 8 * (1 - φ) ^ 4 + 49983698 * φ ^ 9 * (1 - φ) ^ 3 +
          34773743 * φ ^ 10 * (1 - φ) ^ 2 + 6754212 * φ ^ 11 * (1 - φ) + 498636 * φ ^ 12)
          / 12800000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith
  have hv : 0 ≤ 3 - 2 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (φ - 1) ^ 2 * (498636 * (3 - 2 * φ) ^ 12 + 11196684 * (φ - 1) * (3 - 2 * φ) ^ 11 +
        108074531 * (φ - 1) ^ 2 * (3 - 2 * φ) ^ 10 + 611791492 * (φ - 1) ^ 3 * (3 - 2 * φ) ^ 9 +
        2662985712 * (φ - 1) ^ 4 * (3 - 2 * φ) ^ 8 +
        12525195744 * (φ - 1) ^ 5 * (3 - 2 * φ) ^ 7 +
        62285944268 * (φ - 1) ^ 6 * (3 - 2 * φ) ^ 6 +
        247087614032 * (φ - 1) ^ 7 * (3 - 2 * φ) ^ 5 +
        682941914864 * (φ - 1) ^ 8 * (3 - 2 * φ) ^ 4 +
        1258305949824 * (φ - 1) ^ 9 * (3 - 2 * φ) ^ 3 +
        1478273735744 * (φ - 1) ^ 10 * (3 - 2 * φ) ^ 2 +
        1004989323520 * (φ - 1) ^ 11 * (3 - 2 * φ) + 301722886400 * (φ - 1) ^ 12)
        / 12800000 by positivity) ?_
  ring

private theorem lengthCertificate_one_small_right {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate 1 (-1 + 0 * (1 / 5)) (1 / 8) (567 / 50000)
      (11 / 1000 * (1 / 5)) (203 / 12500 + (-1 / 200) * (1 / 5))
      (-13 / 1000 + (-1 / 100) * (1 / 5)) (-1 / 250) (19 / 250) (1 / 5) φ := by
  unfold lengthCertificate
  rcases le_total φ 1 with h | h
  · have hv : 0 ≤ 1 - φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (93545 * (1 - φ) ^ 14 + 3809630 * φ * (1 - φ) ^ 13 + 24825356 * φ ^ 2 * (1 - φ) ^ 12 +
          97303512 * φ ^ 3 * (1 - φ) ^ 11 + 219962616 * φ ^ 4 * (1 - φ) ^ 10 +
          312902960 * φ ^ 5 * (1 - φ) ^ 9 + 238265855 * φ ^ 6 * (1 - φ) ^ 8 +
          132378552 * φ ^ 7 * (1 - φ) ^ 7 + 542052549 * φ ^ 8 * (1 - φ) ^ 6 +
          1091802542 * φ ^ 9 * (1 - φ) ^ 5 + 757482190 * φ ^ 10 * (1 - φ) ^ 4 +
          125253200 * φ ^ 11 * (1 - φ) ^ 3 + 5216346 * φ ^ 12 * (1 - φ) ^ 2 +
          231012 * φ ^ 13 * (1 - φ) + 102951 * φ ^ 14)
          / 320000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith
  have hv : 0 ≤ 3 - 2 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (102951 * (3 - 2 * φ) ^ 14 + 4092930 * (φ - 1) * (3 - 2 * φ) ^ 13 +
        80523747 * (φ - 1) ^ 2 * (3 - 2 * φ) ^ 12 + 912167260 * (φ - 1) ^ 3 * (3 - 2 * φ) ^ 11 +
        6286131481 * (φ - 1) ^ 4 * (3 - 2 * φ) ^ 10 +
        27322584604 * (φ - 1) ^ 5 * (3 - 2 * φ) ^ 9 +
        82122124680 * (φ - 1) ^ 6 * (3 - 2 * φ) ^ 8 +
        253014477408 * (φ - 1) ^ 7 * (3 - 2 * φ) ^ 7 +
        1156101325100 * (φ - 1) ^ 8 * (3 - 2 * φ) ^ 6 +
        4997163841744 * (φ - 1) ^ 9 * (3 - 2 * φ) ^ 5 +
        14888905793904 * (φ - 1) ^ 10 * (3 - 2 * φ) ^ 4 +
        28770513728640 * (φ - 1) ^ 11 * (3 - 2 * φ) ^ 3 +
        34809333489728 * (φ - 1) ^ 12 * (3 - 2 * φ) ^ 2 +
        24109336725760 * (φ - 1) ^ 13 * (3 - 2 * φ) + 7326628753664 * (φ - 1) ^ 14)
        / 320000000 by positivity) ?_
  ring

private theorem lengthCertificate_one_large_left {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate 1 (-1 + (3 / 50) * (1 / 5)) (1 / 9) (1 / 125)
      (33 / 2000 * (1 / 5)) (123 / 10000 + (-11 / 1000) * (1 / 5))
      (-87 / 10000 + (-81 / 5000) * (1 / 5)) (-153 / 10000) (551 / 10000) (1 / 5) φ := by
  unfold lengthCertificate
  rcases le_total φ (2 / 5) with h | h
  · have hv : 0 ≤ 2 - 5 * φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (57953 * (2 - 5 * φ) ^ 14 + 17888710 * φ * (2 - 5 * φ) ^ 13 +
          834131439 * φ ^ 2 * (2 - 5 * φ) ^ 12 + 19351619340 * φ ^ 3 * (2 - 5 * φ) ^ 11 +
          280307805249 * φ ^ 4 * (2 - 5 * φ) ^ 10 + 2773906233450 * φ ^ 5 * (2 - 5 * φ) ^ 9 +
          19527030940663 * φ ^ 6 * (2 - 5 * φ) ^ 8 + 99147213948520 * φ ^ 7 * (2 - 5 * φ) ^ 7 +
          361098621890475 * φ ^ 8 * (2 - 5 * φ) ^ 6 +
          920497925032250 * φ ^ 9 * (2 - 5 * φ) ^ 5 +
          1563178833300405 * φ ^ 10 * (2 - 5 * φ) ^ 4 +
          1615430870033100 * φ ^ 11 * (2 - 5 * φ) ^ 3 +
          868603538765875 * φ ^ 12 * (2 - 5 * φ) ^ 2 + 253186144753750 * φ ^ 13 * (2 - 5 * φ) +
          159465075581925 * φ ^ 14)
          / 20901888000000 by positivity) ?_
    ring
  rcases le_total φ (6 / 5) with h' | h'
  · have hu : 0 ≤ 5 * φ - 2 := by linarith
    have hv : 0 ≤ 6 - 5 * φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (6378603023277 * (6 - 5 * φ) ^ 14 + 166626869076134 * (5 * φ - 2) * (6 - 5 * φ) ^ 13 +
          4748786172968863 * (5 * φ - 2) ^ 2 * (6 - 5 * φ) ^ 12 +
          52055915846875356 * (5 * φ - 2) ^ 3 * (6 - 5 * φ) ^ 11 +
          291846940799128437 * (5 * φ - 2) ^ 4 * (6 - 5 * φ) ^ 10 +
          966433994914232122 * (5 * φ - 2) ^ 5 * (6 - 5 * φ) ^ 9 +
          1993274052319916799 * (5 * φ - 2) ^ 6 * (6 - 5 * φ) ^ 8 +
          2549128498659404168 * (5 * φ - 2) ^ 7 * (6 - 5 * φ) ^ 7 +
          1893726610760996191 * (5 * φ - 2) ^ 8 * (6 - 5 * φ) ^ 6 +
          705742979671677882 * (5 * φ - 2) ^ 9 * (6 - 5 * φ) ^ 5 +
          183168821697711573 * (5 * φ - 2) ^ 10 * (6 - 5 * φ) ^ 4 +
          211409894096170716 * (5 * φ - 2) ^ 11 * (6 - 5 * φ) ^ 3 +
          139875214101436287 * (5 * φ - 2) ^ 12 * (6 - 5 * φ) ^ 2 +
          22274110914829094 * (5 * φ - 2) ^ 13 * (6 - 5 * φ) +
          1319990715798413 * (5 * φ - 2) ^ 14)
          / 83607552000000000000000000 by positivity) ?_
    ring
  have hu : 0 ≤ 5 * φ - 6 := by linarith
  have hv : 0 ≤ 13 - 8 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (32999767894960325 * (13 - 8 * φ) ^ 14 +
        658567181857020900 * (5 * φ - 6) * (13 - 8 * φ) ^ 13 +
        5476480079008867675 * (5 * φ - 6) ^ 2 * (13 - 8 * φ) ^ 12 +
        26073581117893059400 * (5 * φ - 6) ^ 3 * (13 - 8 * φ) ^ 11 +
        115214628046584895695 * (5 * φ - 6) ^ 4 * (13 - 8 * φ) ^ 10 +
        791567659700531727800 * (5 * φ - 6) ^ 5 * (13 - 8 * φ) ^ 9 +
        5333123679763496712850 * (5 * φ - 6) ^ 6 * (13 - 8 * φ) ^ 8 +
        25247464080462235590560 * (5 * φ - 6) ^ 7 * (13 - 8 * φ) ^ 7 +
        81865429582334138266812 * (5 * φ - 6) ^ 8 * (13 - 8 * φ) ^ 6 +
        185214067815350684464936 * (5 * φ - 6) ^ 9 * (13 - 8 * φ) ^ 5 +
        294153765482353735427326 * (5 * φ - 6) ^ 10 * (13 - 8 * φ) ^ 4 +
        322995275133342636782752 * (5 * φ - 6) ^ 11 * (13 - 8 * φ) ^ 3 +
        234324662147669224359860 * (5 * φ - 6) ^ 12 * (13 - 8 * φ) ^ 2 +
        101309093416337526514820 * (5 * φ - 6) ^ 13 * (13 - 8 * φ) +
        19804117217134108430105 * (5 * φ - 6) ^ 14)
        / 214808012233155735171750000 by positivity) ?_
  ring

private theorem lengthCertificate_one_large_right {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate 1 (-1 + (3 / 50) * (27 / 20)) (1 / 9) (1 / 125)
      (33 / 2000 * (27 / 20)) (123 / 10000 + (-11 / 1000) * (27 / 20))
      (-87 / 10000 + (-81 / 5000) * (27 / 20)) (-153 / 10000) (551 / 10000) (27 / 20) φ := by
  unfold lengthCertificate
  rcases le_total φ (1 / 2) with h | h
  · have hv : 0 ≤ 1 - 2 * φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (3230129 * (1 - 2 * φ) ^ 14 + 103309612 * φ * (1 - 2 * φ) ^ 13 +
          1396758014 * φ ^ 2 * (1 - 2 * φ) ^ 12 + 11057111040 * φ ^ 3 * (1 - 2 * φ) ^ 11 +
          57896752883 * φ ^ 4 * (1 - 2 * φ) ^ 10 + 212242194476 * φ ^ 5 * (1 - 2 * φ) ^ 9 +
          558688880309 * φ ^ 6 * (1 - 2 * φ) ^ 8 + 1060806898592 * φ ^ 7 * (1 - 2 * φ) ^ 7 +
          1433980535232 * φ ^ 8 * (1 - 2 * φ) ^ 6 + 1336378964160 * φ ^ 9 * (1 - 2 * φ) ^ 5 +
          809466259951 * φ ^ 10 * (1 - 2 * φ) ^ 4 + 286911116920 * φ ^ 11 * (1 - 2 * φ) ^ 3 +
          50770451768 * φ ^ 12 * (1 - 2 * φ) ^ 2 + 7148922144 * φ ^ 13 * (1 - 2 * φ) +
          2448772018 * φ ^ 14)
          / 2551500000 by positivity) ?_
    ring
  rcases le_total φ (11 / 10) with h' | h'
  · have hu : 0 ≤ 2 * φ - 1 := by linarith
    have hv : 0 ≤ 11 - 10 * φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (1224386009 * (11 - 10 * φ) ^ 14 + 145661912522 * (2 * φ - 1) * (11 - 10 * φ) ^ 13 +
          11003411672843 * (2 * φ - 1) ^ 2 * (11 - 10 * φ) ^ 12 +
          422997436598116 * (2 * φ - 1) ^ 3 * (11 - 10 * φ) ^ 11 +
          9206366190992689 * (2 * φ - 1) ^ 4 * (11 - 10 * φ) ^ 10 +
          123341196956138998 * (2 * φ - 1) ^ 5 * (11 - 10 * φ) ^ 9 +
          1052645682838842363 * (2 * φ - 1) ^ 6 * (11 - 10 * φ) ^ 8 +
          5655613208964134520 * (2 * φ - 1) ^ 7 * (11 - 10 * φ) ^ 7 +
          17687431708301165475 * (2 * φ - 1) ^ 8 * (11 - 10 * φ) ^ 6 +
          24823666527803785750 * (2 * φ - 1) ^ 9 * (11 - 10 * φ) ^ 5 +
          3233719505463725785 * (2 * φ - 1) ^ 10 * (11 - 10 * φ) ^ 4 +
          82063332506516150500 * (2 * φ - 1) ^ 11 * (11 - 10 * φ) ^ 3 +
          525604626418170389075 * (2 * φ - 1) ^ 12 * (11 - 10 * φ) ^ 2 +
          874449537235569075050 * (2 * φ - 1) ^ 13 * (11 - 10 * φ) +
          470366233212160961825 * (2 * φ - 1) ^ 14)
          / 1637958981148213248000000 by positivity) ?_
    ring
  have hu : 0 ≤ 10 * φ - 11 := by linarith
  have hv : 0 ≤ 13 - 8 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (470366233212160961825 * (13 - 8 * φ) ^ 14 +
        6817117517130888435650 * (10 * φ - 11) * (13 - 8 * φ) ^ 13 +
        43064962007484954827675 * (10 * φ - 11) ^ 2 * (13 - 8 * φ) ^ 12 +
        153091643998181128090900 * (10 * φ - 11) ^ 3 * (13 - 8 * φ) ^ 11 +
        327962926610150100343585 * (10 * φ - 11) ^ 4 * (13 - 8 * φ) ^ 10 +
        412045181117657486764750 * (10 * φ - 11) ^ 5 * (13 - 8 * φ) ^ 9 +
        259069092229734891013875 * (10 * φ - 11) ^ 6 * (13 - 8 * φ) ^ 8 +
        98753707040105987192280 * (10 * φ - 11) ^ 7 * (13 - 8 * φ) ^ 7 +
        398965402519222243788363 * (10 * φ - 11) ^ 8 * (13 - 8 * φ) ^ 6 +
        1103947918108136588774014 * (10 * φ - 11) ^ 9 * (13 - 8 * φ) ^ 5 +
        1508769496120390507151449 * (10 * φ - 11) ^ 10 * (13 - 8 * φ) ^ 4 +
        1205840688378936541679188 * (10 * φ - 11) ^ 11 * (13 - 8 * φ) ^ 3 +
        581776107091269389612915 * (10 * φ - 11) ^ 12 * (13 - 8 * φ) ^ 2 +
        158394438771114605316530 * (10 * φ - 11) ^ 13 * (13 - 8 * φ) +
        18812341679652021118745 * (10 * φ - 11) ^ 14)
        / 67804051110532132041289728000000 by positivity) ?_
  ring

private theorem lengthCertificate_low_small_left {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate (17 / 20) (-7 / 10 + 0 * 0) (1 / 20) (441 / 500000)
      (1 / 500 * 0) (13 / 10000 + (1 / 125) * 0)
      (19 / 500 + (-3 / 200) * 0) (1 / 200) (33 / 500) 0 φ := by
  unfold lengthCertificate
  rcases le_total φ (1 / 2) with h | h
  · have hv : 0 ≤ 1 - 2 * φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (φ - 1) ^ 2 * (23 * (1 - 2 * φ) ^ 12 + 12498 * φ * (1 - 2 * φ) ^ 11 +
          170422 * φ ^ 2 * (1 - 2 * φ) ^ 10 + 1221490 * φ ^ 3 * (1 - 2 * φ) ^ 9 +
          5045355 * φ ^ 4 * (1 - 2 * φ) ^ 8 + 12646172 * φ ^ 5 * (1 - 2 * φ) ^ 7 +
          21826342 * φ ^ 6 * (1 - 2 * φ) ^ 6 + 66942248 * φ ^ 7 * (1 - 2 * φ) ^ 5 +
          368083280 * φ ^ 8 * (1 - 2 * φ) ^ 4 + 1234869760 * φ ^ 9 * (1 - 2 * φ) ^ 3 +
          2162938752 * φ ^ 10 * (1 - 2 * φ) ^ 2 + 1871534592 * φ ^ 11 * (1 - 2 * φ) +
          632337408 * φ ^ 12)
          / 40000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h' | h'
  · have hu : 0 ≤ 2 * φ - 1 := by linarith
    have hv : 0 ≤ 1 - φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (φ - 1) ^ 2 * (632337408 * (1 - φ) ^ 12 + 5716514304 * (2 * φ - 1) * (1 - φ) ^ 11 +
          23310327168 * (2 * φ - 1) ^ 2 * (1 - φ) ^ 10 +
          56574344960 * (2 * φ - 1) ^ 3 * (1 - φ) ^ 9 +
          90790308560 * (2 * φ - 1) ^ 4 * (1 - φ) ^ 8 +
          101179874648 * (2 * φ - 1) ^ 5 * (1 - φ) ^ 7 +
          79978424014 * (2 * φ - 1) ^ 6 * (1 - φ) ^ 6 +
          44954409728 * (2 * φ - 1) ^ 7 * (1 - φ) ^ 5 +
          17716210305 * (2 * φ - 1) ^ 8 * (1 - φ) ^ 4 +
          4733322530 * (2 * φ - 1) ^ 9 * (1 - φ) ^ 3 +
          805054972 * (2 * φ - 1) ^ 10 * (1 - φ) ^ 2 + 77371056 * (2 * φ - 1) ^ 11 * (1 - φ) +
          3174822 * (2 * φ - 1) ^ 12)
          / 40000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith
  have hv : 0 ≤ 3 - 2 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (φ - 1) ^ 2 * (3174822 * (3 - 2 * φ) ^ 12 + 75020400 * (φ - 1) * (3 - 2 * φ) ^ 11 +
        753340540 * (φ - 1) ^ 2 * (3 - 2 * φ) ^ 10 +
        4083840830 * (φ - 1) ^ 3 * (3 - 2 * φ) ^ 9 +
        12231271545 * (φ - 1) ^ 4 * (3 - 2 * φ) ^ 8 +
        16891957408 * (φ - 1) ^ 5 * (3 - 2 * φ) ^ 7 +
        3973923470 * (φ - 1) ^ 6 * (3 - 2 * φ) ^ 6 +
        56916338680 * (φ - 1) ^ 7 * (3 - 2 * φ) ^ 5 +
        471109785360 * (φ - 1) ^ 8 * (3 - 2 * φ) ^ 4 +
        1393168989440 * (φ - 1) ^ 9 * (3 - 2 * φ) ^ 3 +
        2122994412928 * (φ - 1) ^ 10 * (3 - 2 * φ) ^ 2 +
        1697340157440 * (φ - 1) ^ 11 * (3 - 2 * φ) + 568400921600 * (φ - 1) ^ 12)
        / 40000000 by positivity) ?_
  ring

private theorem lengthCertificate_low_small_right {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate (17 / 20) (-7 / 10 + 0 * (1 / 5)) (1 / 20) (441 / 500000)
      (1 / 500 * (1 / 5)) (13 / 10000 + (1 / 125) * (1 / 5))
      (19 / 500 + (-3 / 200) * (1 / 5)) (1 / 200) (33 / 500) (1 / 5) φ := by
  unfold lengthCertificate
  rcases le_total φ (1 / 2) with h | h
  · have hv : 0 ≤ 1 - 2 * φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (1774 * (1 - 2 * φ) ^ 14 + 109172 * φ * (1 - 2 * φ) ^ 13 +
          1562371 * φ ^ 2 * (1 - 2 * φ) ^ 12 + 12256128 * φ ^ 3 * (1 - 2 * φ) ^ 11 +
          59779974 * φ ^ 4 * (1 - 2 * φ) ^ 10 + 190246136 * φ ^ 5 * (1 - 2 * φ) ^ 9 +
          404782333 * φ ^ 6 * (1 - 2 * φ) ^ 8 + 721828944 * φ ^ 7 * (1 - 2 * φ) ^ 7 +
          2233389742 * φ ^ 8 * (1 - 2 * φ) ^ 6 + 8566036136 * φ ^ 9 * (1 - 2 * φ) ^ 5 +
          21780453776 * φ ^ 10 * (1 - 2 * φ) ^ 4 + 33183990528 * φ ^ 11 * (1 - 2 * φ) ^ 3 +
          29600210304 * φ ^ 12 * (1 - 2 * φ) ^ 2 + 14293596672 * φ ^ 13 * (1 - 2 * φ) +
          2887934976 * φ ^ 14)
          / 200000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h' | h'
  · have hu : 0 ≤ 2 * φ - 1 := by linarith
    have hv : 0 ≤ 1 - φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (2887934976 * (1 - φ) ^ 14 + 26137492992 * (2 * φ - 1) * (1 - φ) ^ 13 +
          106585536384 * (2 * φ - 1) ^ 2 * (1 - φ) ^ 12 +
          258326323968 * (2 * φ - 1) ^ 3 * (1 - φ) ^ 11 +
          413224700816 * (2 * φ - 1) ^ 4 * (1 - φ) ^ 10 +
          457889490936 * (2 * φ - 1) ^ 5 * (1 - φ) ^ 9 +
          358614963862 * (2 * φ - 1) ^ 6 * (1 - φ) ^ 8 +
          198653076224 * (2 * φ - 1) ^ 7 * (1 - φ) ^ 7 +
          76482690773 * (2 * φ - 1) ^ 8 * (1 - φ) ^ 6 +
          19653505926 * (2 * φ - 1) ^ 9 * (1 - φ) ^ 5 +
          3116809749 * (2 * φ - 1) ^ 10 * (1 - φ) ^ 4 +
          260792108 * (2 * φ - 1) ^ 11 * (1 - φ) ^ 3 +
          8314866 * (2 * φ - 1) ^ 12 * (1 - φ) ^ 2 + 319032 * (2 * φ - 1) ^ 13 * (1 - φ) +
          51534 * (2 * φ - 1) ^ 14)
          / 200000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith
  have hv : 0 ≤ 3 - 2 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (51534 * (3 - 2 * φ) ^ 14 + 2566872 * (φ - 1) * (3 - 2 * φ) ^ 13 +
        66758706 * (φ - 1) ^ 2 * (3 - 2 * φ) ^ 12 + 940705588 * (φ - 1) ^ 3 * (3 - 2 * φ) ^ 11 +
        7788790469 * (φ - 1) ^ 4 * (3 - 2 * φ) ^ 10 +
        39846698626 * (φ - 1) ^ 5 * (3 - 2 * φ) ^ 9 +
        126189253133 * (φ - 1) ^ 6 * (3 - 2 * φ) ^ 8 +
        232537393184 * (φ - 1) ^ 7 * (3 - 2 * φ) ^ 7 +
        227270218582 * (φ - 1) ^ 8 * (3 - 2 * φ) ^ 6 +
        379709089816 * (φ - 1) ^ 9 * (3 - 2 * φ) ^ 5 +
        2092327659216 * (φ - 1) ^ 10 * (3 - 2 * φ) ^ 4 +
        6318840195328 * (φ - 1) ^ 11 * (3 - 2 * φ) ^ 3 +
        9920193922944 * (φ - 1) ^ 12 * (3 - 2 * φ) ^ 2 +
        8095158400512 * (φ - 1) ^ 13 * (3 - 2 * φ) + 2747860857856 * (φ - 1) ^ 14)
        / 200000000 by positivity) ?_
  ring

private theorem lengthCertificate_low_large_left {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate (17 / 20) (-7 / 10 + (51 / 2000) * (1 / 5)) (1 / 16) (7 / 5000)
      (43 / 10000 * (1 / 5)) (53 / 10000 + (-17 / 2000) * (1 / 5))
      (7 / 200 + (-91 / 10000) * (1 / 5)) (219 / 10000) (77 / 2500) (1 / 5) φ := by
  unfold lengthCertificate
  rcases le_total φ (1 / 4) with h | h
  · have hv : 0 ≤ 1 - 4 * φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (4253399 * (1 - 4 * φ) ^ 14 + 474456344 * φ * (1 - 4 * φ) ^ 13 +
          16177766896 * φ ^ 2 * (1 - 4 * φ) ^ 12 + 295179244800 * φ ^ 3 * (1 - 4 * φ) ^ 11 +
          3443548257888 * φ ^ 4 * (1 - 4 * φ) ^ 10 + 27840107982592 * φ ^ 5 * (1 - 4 * φ) ^ 9 +
          162373340683696 * φ ^ 6 * (1 - 4 * φ) ^ 8 +
          695619727996416 * φ ^ 7 * (1 - 4 * φ) ^ 7 +
          2195418576053312 * φ ^ 8 * (1 - 4 * φ) ^ 6 +
          5055515809687040 * φ ^ 9 * (1 - 4 * φ) ^ 5 +
          8310927862155264 * φ ^ 10 * (1 - 4 * φ) ^ 4 +
          9428334024458240 * φ ^ 11 * (1 - 4 * φ) ^ 3 +
          7072695419731968 * φ ^ 12 * (1 - 4 * φ) ^ 2 +
          3364035761799168 * φ ^ 13 * (1 - 4 * φ) + 904213511012352 * φ ^ 14)
          / 409600000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h' | h'
  · have hu : 0 ≤ 4 * φ - 1 := by linarith
    have hv : 0 ≤ 1 - φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (301404503670784 * (1 - φ) ^ 14 + 855627289591808 * (4 * φ - 1) * (1 - φ) ^ 13 +
          4913431189848064 * (4 * φ - 1) ^ 2 * (1 - φ) ^ 12 +
          17078478806056960 * (4 * φ - 1) ^ 3 * (1 - φ) ^ 11 +
          30975357263648768 * (4 * φ - 1) ^ 4 * (1 - φ) ^ 10 +
          33533623776045568 * (4 * φ - 1) ^ 5 * (1 - φ) ^ 9 +
          23273412307069632 * (4 * φ - 1) ^ 6 * (1 - φ) ^ 8 +
          10616256466839552 * (4 * φ - 1) ^ 7 * (1 - φ) ^ 7 +
          3153611961639312 * (4 * φ - 1) ^ 8 * (1 - φ) ^ 6 +
          585649951670368 * (4 * φ - 1) ^ 9 * (1 - φ) ^ 5 +
          62286861475088 * (4 * φ - 1) ^ 10 * (1 - φ) ^ 4 +
          3128522411200 * (4 * φ - 1) ^ 11 * (1 - φ) ^ 3 +
          42199229824 * (4 * φ - 1) ^ 12 * (1 - φ) ^ 2 +
          273704168 * (4 * φ - 1) ^ 13 * (1 - φ) + 91592029 * (4 * φ - 1) ^ 14)
          / 653034700800000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith
  have hv : 0 ≤ 13 - 8 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (274776087 * (13 - 8 * φ) ^ 14 + 55052169024 * (φ - 1) * (13 - 8 * φ) ^ 13 +
        5469501375408 * (φ - 1) ^ 2 * (13 - 8 * φ) ^ 12 +
        311033198029376 * (φ - 1) ^ 3 * (13 - 8 * φ) ^ 11 +
        10916783588049712 * (φ - 1) ^ 4 * (13 - 8 * φ) ^ 10 +
        246934478885052832 * (φ - 1) ^ 5 * (13 - 8 * φ) ^ 9 +
        3630427138173046064 * (φ - 1) ^ 6 * (13 - 8 * φ) ^ 8 +
        33359286014695679488 * (φ - 1) ^ 7 * (13 - 8 * φ) ^ 7 +
        165653055610614735936 * (φ - 1) ^ 8 * (13 - 8 * φ) ^ 6 +
        240490371802779640832 * (φ - 1) ^ 9 * (13 - 8 * φ) ^ 5 +
        952056771632123788288 * (φ - 1) ^ 10 * (13 - 8 * φ) ^ 4 +
        46735102773843304677376 * (φ - 1) ^ 11 * (13 - 8 * φ) ^ 3 +
        462550868236320950894592 * (φ - 1) ^ 12 * (13 - 8 * φ) ^ 2 +
        1924542647185173517697024 * (φ - 1) ^ 13 * (13 - 8 * φ) +
        3074505627339347296780288 * (φ - 1) ^ 14)
        / 2500000000000000000000 by positivity) ?_
  ring

private theorem lengthCertificate_low_large_right {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate (17 / 20) (-7 / 10 + (51 / 2000) * (27 / 20)) (1 / 16) (7 / 5000)
      (43 / 10000 * (27 / 20)) (53 / 10000 + (-17 / 2000) * (27 / 20))
      (7 / 200 + (-91 / 10000) * (27 / 20)) (219 / 10000) (77 / 2500) (27 / 20) φ := by
  unfold lengthCertificate
  rcases le_total φ (3 / 10) with h | h
  · have hv : 0 ≤ 3 - 10 * φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (798151871 * (3 - 10 * φ) ^ 14 + 122603445940 * φ * (3 - 10 * φ) ^ 13 +
          8265897175172 * φ ^ 2 * (3 - 10 * φ) ^ 12 +
          330967407220640 * φ ^ 3 * (3 - 10 * φ) ^ 11 +
          8859255414632368 * φ ^ 4 * (3 - 10 * φ) ^ 10 +
          168016713293028800 * φ ^ 5 * (3 - 10 * φ) ^ 9 +
          2324656935446528064 * φ ^ 6 * (3 - 10 * φ) ^ 8 +
          23736279580562181120 * φ ^ 7 * (3 - 10 * φ) ^ 7 +
          178469883898121683200 * φ ^ 8 * (3 - 10 * φ) ^ 6 +
          973210625252157824000 * φ ^ 9 * (3 - 10 * φ) ^ 5 +
          3734744303336569216000 * φ ^ 10 * (3 - 10 * φ) ^ 4 +
          9602423205234775040000 * φ ^ 11 * (3 - 10 * φ) ^ 3 +
          15400115174201807360000 * φ ^ 12 * (3 - 10 * φ) ^ 2 +
          14319866565736499200000 * φ ^ 13 * (3 - 10 * φ) + 7671139512992798720000 * φ ^ 14)
          / 31345665638400000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h' | h'
  · have hu : 0 ≤ 10 * φ - 3 := by linarith
    have hv : 0 ≤ 1 - φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (7671139512992798720000 * (1 - φ) ^ 14 +
          2385629073914562560000 * (10 * φ - 3) * (1 - φ) ^ 13 +
          16619053526245757440000 * (10 * φ - 3) ^ 2 * (1 - φ) ^ 12 +
          27232748180458705920000 * (10 * φ - 3) ^ 3 * (1 - φ) ^ 11 +
          19155414570743970176000 * (10 * φ - 3) ^ 4 * (1 - φ) ^ 10 +
          7673566663127025024000 * (10 * φ - 3) ^ 5 * (1 - φ) ^ 9 +
          1942248469153069011200 * (10 * φ - 3) ^ 6 * (1 - φ) ^ 8 +
          322164709352427883520 * (10 * φ - 3) ^ 7 * (1 - φ) ^ 7 +
          34950081148274442304 * (10 * φ - 3) ^ 8 * (1 - φ) ^ 6 +
          2394740850903368128 * (10 * φ - 3) ^ 9 * (1 - φ) ^ 5 +
          96083644245759408 * (10 * φ - 3) ^ 10 * (1 - φ) ^ 4 +
          2005544606412704 * (10 * φ - 3) ^ 11 * (1 - φ) ^ 3 +
          26166560269444 * (10 * φ - 3) ^ 12 * (1 - φ) ^ 2 +
          715079967252 * (10 * φ - 3) ^ 13 * (1 - φ) + 13600665423 * (10 * φ - 3) ^ 14)
          / 4444802730223206400000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith
  have hv : 0 ≤ 13 - 8 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (13600665423 * (13 - 8 * φ) ^ 14 + 2372569664496 * (φ - 1) * (13 - 8 * φ) ^ 13 +
        196604428804432 * (φ - 1) ^ 2 * (13 - 8 * φ) ^ 12 +
        9749821015119104 * (φ - 1) ^ 3 * (13 - 8 * φ) ^ 11 +
        313925739053338048 * (φ - 1) ^ 4 * (13 - 8 * φ) ^ 10 +
        6800326998813142528 * (φ - 1) ^ 5 * (13 - 8 * φ) ^ 9 +
        99809780685531686656 * (φ - 1) ^ 6 * (13 - 8 * φ) ^ 8 +
        969042531704356298752 * (φ - 1) ^ 7 * (13 - 8 * φ) ^ 7 +
        5762894567887392441344 * (φ - 1) ^ 8 * (13 - 8 * φ) ^ 6 +
        17223315836197257494528 * (φ - 1) ^ 9 * (13 - 8 * φ) ^ 5 +
        28919106597379190013952 * (φ - 1) ^ 10 * (13 - 8 * φ) ^ 4 +
        535102814731005713711104 * (φ - 1) ^ 11 * (13 - 8 * φ) ^ 3 +
        6017595190736156556525568 * (φ - 1) ^ 12 * (13 - 8 * φ) ^ 2 +
        27021950600333477330026496 * (φ - 1) ^ 13 * (13 - 8 * φ) +
        45068871532301261001981952 * (φ - 1) ^ 14)
        / 40000000000000000000000 by positivity) ?_
  ring
```
