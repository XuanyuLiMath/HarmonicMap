# Plan II.6 — `sevenTest_trace_nonneg` (one omitted column whose mean need not vanish)

Paper: main.tex 2290–2551. Nothing below was compiled. Every identity was checked with exact fractions and every numerical inequality at its worst point (§5; scripts in `p2/py/II.6/`).
✔ = I read the statement in the repository (or in `lib/P2`, or found it by grep in Mathlib). New names were grepped: none of them exists.

## 0. Target and verdict

`HarmonicMap/SixSphere/SevenColumns.lean`:
```lean
theorem sevenTest_trace_nonneg {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) (h17 : (sixScalars u x).SpreadBounds)
    {τ : ℝ} (hτ : τ = 0.030 ∨ τ = 0.0475 ∧ spread x < 0.08) :
    0 ≤ testTrace u e x (sevenTest τ x)
```
**TRUE exactly as stated.** No hypothesis is missing. Used from `h1`: `B ≥ 0`, `s + B ≤ 1`, `t > 0`, `s > .759`, `∑ x = 7`; from `h13`: only `B/s < .0036`; from `h17`: everything. All constants of the paper in
lines 2312–2551 check (`paper.py`, 31 of 31).

**Route (much shorter than the paper; the paper's infinite sums (E.22)–(E.23), the split into degrees 3 and ≥ 4, parity, and `∫ y_L⁴` all disappear):**
1. `λ = 4/3` instead of `1.24`. Then `r' = 23/4`, `b' = 5/3`, `h + r' = 12`, `6/(h+r') = 1/2`, `36/(h+r') = 3`: all rational and simple, and it is also (numerically) the best choice.
2. Only ONE splitting `y = β + q + h`: mean, component of degree two `q = ⟨ξ,Tξ⟩`, rest. No projection of degree ≥ 3 of `y` is used, no parity of `y`.
3. `χ₀ ≥ 1 + .23 Z₀` is used (the paper uses only `χ₀ ≥ 1`). It pays for the cruder estimate of the mean. **This is essential**: with `χ₀ ≥ 1` alone the form in §2.6 is not positive.
4. The mean `β = ∫y` is estimated by `36 β² ≤ Z₀ (3.276 ‖q‖ + 9.896 ‖h‖)²` from two elementary facts: an integration by parts for `q`, and
   `∫ (6⟨ξ,v⟩φ - 2∂_vφ)² ≤ 4∫|∇φ|² + 12∫φ²` for the residual components `φ` (in place of raising and lowering norms in all degrees).
5. The retained square is used through the pointwise inequality `12|w|²y² ≥ 12 ⟨u,w⟩ y y_L - 3 y_L²`, `y_L = β + q` (weight `μ = 1/2`), and `u·p` through `|.6u - p|² ≥ 0`, which has a small INTEGRAL; so only
   `sup |q| ≤ √27 ‖q‖` is needed, no fourth moments of `q`.
6. The final inequality is a quadratic form in three numbers `(|β|, ‖q‖, ‖h‖)`, linear in `Z₀ ∈ [0,.16]`: two explicit sums of squares (at `Z₀ = 0` and `Z₀ = .16`).

No special choice of the omitted directions is needed or possible (for `k = 7` there is one): all `k - 6` vectors are perpendicular to `range (firstHarmonic u)` (dimension `≤ 7`), each column is estimated separately.

## 1. Dictionary

`𝔼 n = EuclideanSpace ℝ (Fin (n+1))`; `∫` = integral over the sphere with `sphereMeasure (𝔼 6)` (total mass 1); `A = firstHarmonic u`, `V = normalizedHarmonic u = (√s)⁻¹ • A`, `ū = sphereAverage u`, `B = ‖ū‖²`,
`s = firstHarmonicMass u`, `σ = √s`, `t = linkEnergy u - 6`, `Z = Z₀ = (t + 6B)/s = (linkEnergy u - 6*(1 - B))/s`, `ρ_c ξ = ⟪c, linkResidual u ξ⟫`.

| paper | Lean |
|---|---|
| `a=.60, b=.40, c=1.55, k_Z=14/9` | fields of `sevenTest τ x` (`r = 6`, `ℓ = 1`) |
| `p_i = τ(1/x_i - 1)` | `(sevenTest τ x).p i` (all `x i > .16`, so no junk division) |
| vector `p = (aA+Z)ξ/√s` | `N ξ`, `N = V.comp (sourceDiag e fun i => 0.60 + τ*(1/x i - 1))`, `N e_i = (.6+p_i) • V e_i` |
| `c ū/√s` | `w₀ = (1.55/√s) • ū` |
| `f = V·ū` | `⟪ξ, a⟫`, `a = V.adjoint ū` (up to the factor `ℓ = 1`: `a = (1:ℝ) • V.adjoint ū`) |
| `χ`, `F - χu`, scalar `q` | `χ₀ + ⟪ξ,a⟫`, `columnField u N w₀ a χ₀`, `⟪u ξ, columnField … ξ⟫` |
| `y, b_y, Π₂y, y_H` | `⟪u ξ, b⟫`, `β`, `⟪ξ, T ξ⟫`, `h ξ` (NOT `h = 25/4`) |
| `S = 7a² + T_p` | `∑ c i`, `c i = ⟪N e_i, N e_i⟫ = (.6+p_i)² x_i` |
| `Λ` | not used; only its seven components, with `c_i = (√(x i))⁻¹ • V e_i` (orthonormal) |

`y` is not normalized; `y = 0` is allowed everywhere (nothing is divided by `‖y‖`).

## 2. The argument

Fix a unit `b` with `⟪A v, b⟫ = 0` for all `v`. `y = ⟪u,b⟫`, `β = ∫y = ⟪ū,b⟫`, `∫ ⟨ξ,v⟩ y = 0`. `f = ⟨ξ,a⟩`, `χ = χ₀+f`, `p = ⟪u,Nξ⟫`, `Y = ∫y²`.

**2.1 Splitting.** `T v = (63/2) ∫ (y-β)⟨ξ,v⟩ ξ`, `q = ⟨ξ,Tξ⟩`, `h = y-β-q`. `T` is symmetric with trace 0 and by the fourth moments `∫⟨ξ,v⟩⟨ξ,w⟩q = (2/63)⟨Tv,w⟩`; so `h` is orthogonal to all polynomials of degree ≤ 2. Put `G² = ∫q²`, `H² = ∫h²`:
`Y = β²+G²+H²`; `G² = (2/63)∑|Te_i|²`; `|Tv|² ≤ 27|v|²G²`; `11∫⟨ξ,v⟩²q² = |v|²G² + (8/63)|Tv|²`; and for `g` without moments of degree 1 `(∫ g⟨ξ,v⟩q)² ≤ ‖Π₃g‖² (|v|²G² + (4/81)|Tv|²)/11`.

**2.2 The column.** `column_excess_ge` with `λ = 4/3`, the energy identity `∫|∇(χy)|² = ∫y²(χ²|∇u|²+|a|²-f²)` and 5. above give
```
shifted - scalar ≥ (5/3)∫|∇(χy)|² + ∫y²(12.5⟨Nξ,w₀⟩ - 12χf - (37/4)χ²) + ∫(6χ y y_L - 3y_L²) + 12∫p y y_L
                   + (6.25|w₀|² - (2/3)|a|² - (23/4)S - .13) Y - 12.5⟨w₀,b⟩∫y⟨u,F-χu⟩.                      (1)
```
**2.3 Gap.** `∫|∇g|² ≥ 14∫g² - 14‖Π₀g‖² - 8‖Π₁g‖² + 10(2∫g h̃ - ∫h̃²)` if `h̃ ⟂` degrees 0, 1, 2 (termwise by Parseval). For `g = χy`, `h̃ = χ₀h`: `Π₀g = χ₀β`, `‖Π₁g‖² ≤ |a|²Y/3`.
With `J = ∫fqh`, `J5 = ∫fh²`, `g₀ = Nᵗw₀`, `J' = ∫⟨ξ,g₀⟩qh`, `J5' = ∫⟨ξ,g₀⟩h²` (all other integrals of a linear function vanish: `∫f y² = 2J+J5`, `∫f y h = J+J5`, `∫f y y_L = J`, `∫fy = 0`) the first four integrals of (1) without `12∫p y y_L` are
```
≥ (169/12)χ₀²Y - (70/3)χ₀²β² + (50/3)χ₀²H² + χ₀((197/3)J + (99/2)J5) + 25J' + (25/2)J5' + 6J + 6χ₀(β²+G²) - 3(β²+G²) - (40/9)|a|²Y.   (2)
```
(the dropped term is `(25/12)∫f²y² ≥ 0`). `(46/9)|a|² ≤ 6.25|w₀|²` kills the `|a|²` terms.
`|J| ≤ √(7/33)|a|GH ≤ .0375 GH`, `|J5| ≤ .0815H²`, `|J'| ≤ .0341GH`, `|J5'| ≤ .074H²`.

**2.4 The square.** `p = (.36 + |Nξ|² - |.6u-Nξ|²)/1.2`, `∫p = .6σ`, `∫|Nξ|² = S/7`. `|Nξ|² = ∑ c_i⟨ξ,e_i⟩²` and 2.1 give exactly
`∫|Nξ|²y_L² = (S/7)β² + (4/63)β∑c_i⟨Te_i,e_i⟩ + (S/11)G² + (8/693)∑c_i|Te_i|²`. With `∑⟨Te_i,e_i⟩ = 0`, `∑(c_i-.36)² ≤ .10669`, `c_i ≥ .086`, `∑|Te_i|² = (63/2)G²`, `|y_L| ≤ |β|+5.197G`, `∫|.6u-Nξ|² = .36-.72σ+S/7 ≤ .009481`:
`I1 = ∫p y_L² ≥ .6β² + .5169G² - .098|β|G - .00792(|β|+5.197G)²`.
`R = p-.6σ`: `∫R² ≤ S/7-.36s ≤ .00943`, and `∫h y_L = 0`, so `|I2| = |∫p h y_L| = |∫R h y_L| ≤ .0973(|β|+5.197G)H`.

**2.5 The mean term.** `∫y⟨u,F-χu⟩ = (.6σ+⟨ū,w₀⟩-χ₀)β + E₁`, `E₁ = ∫(q+h)(R + ⟨linkResidual u,w₀⟩)`, `E₁² ≤ .0124(G²+H²)`. `⟨w₀,b⟩ = (1.55/σ)β`, `12.5·1.55 = 19.375`. So the last term of (1) is `M - βE`,
`E = (19.375/σ)E₁`, `E² ≤ 4.8(G²+H²)`, `M = (19.375/σ)(χ₀-.6σ-⟨ū,w₀⟩)β² ≥ 19.375(χ₀-.6056)β²`.

**The bound of β.** For `v`, `c`: test the equation of `⟪u,c⟫⟨ξ,v⟩` with `y`. Since `-Δy = |∇u|²y`,
`∫y(6⟨ξ,v⟩ρ_c - 2∂_vρ_c) = ∫y(2⟨Av,c⟩ - 8⟨ξ,v⟩⟨Aξ,c⟩)`.   (3)
For `v = e_i`, `c = c_i` the right side is `σ√x_i ∫y(2-8⟨ξ,e_i⟩²)`; multiply by `1/√x_i` and sum: `6σβ = ∑ (1/√x_i) t_i`, `t_i = ∫y(6⟨ξ,e_i⟩ρ_i - 2∂_iρ_i) = a_i + b_i` (`a_i` with `y_L`, `b_i` with `h`).
Integration by parts: `a_i = -10∫ρ_i⟨ξ,e_i⟩q`, so by 2.1 and `18‖Π₃ρ_i‖² ≤ 𝓔_i`: `a_i² ≤ (100/18)𝓔_i(G²+(4/81)|Te_i|²)/11`, `𝓔_i = ∫|∇ρ_i|²-6∫ρ_i² = 8 residualMass + residualExcess`.
Commutator bound: `b_i² ≤ H²(4∫|∇ρ_i|²+12∫ρ_i²) ≤ (17/2)𝓔_iH²`. `∑𝓔_i ≤ t+6B = sZ`, `∑1/x_i ≤ 11.52`, `1/x_i ≤ 6.25`, Cauchy–Schwarz over `i`:
`(∑a_i/√x_i)² ≤ sZ·(100/198)(11.52+(4/81)(6.25)(31.5))G² ≤ sZ(3.276G)²`, `(∑b_i/√x_i)² ≤ sZ·11.52·8.5·H² ≤ sZ(9.896H)²`. Hence `36β² ≤ Z(3.276G+9.896H)²`.

**2.6 The final form.** Everything is collected in E4 below: `(2) - (.13+(23/4)S)Y + 12(I1+I2) + M - βE ≥ 0`.

## 3. Files, order, independence

| file (P2 name) | lemmas | lines | needs |
|---|---|---|---|
| `Defs/QuadraticSplit.lean` (`DefsQuadraticSplit`) | A1 | 35 | — |
| `Sphere/QuadraticPart.lean` | B1–B9 | 430 | A1, `P2.Isometry` (chain rule), `LinearHeight` |
| `Sphere/DegreeGap.lean` | C1–C4 | 180 | A1, B1; C1, C2 need nothing new |
| `Link/MeanOfHeight.lean` | D1–D8 | 390 | A1, B3, B8; D1–D5 need nothing new |
| `SixSphere/SevenScalar.lean` | E1–E4 | 205 | nothing (real numbers; E2, E3 use `spread`) |
| `SixSphere/SeventhPairings.lean` | F1–F6 | 270 | A1, B2–B5 |
| `SixSphere/SeventhColumn.lean` | F7–F9 | 285 | all above |
| `SixSphere/SevenColumns.lean` | G1, target | 155 | all above, `P2.NormalizedFrame`, `EightColumns` |

**Parallel start: B | C1, C2 | D1–D5 | E | F7 (needs only the existing column formula).** Four provers: (B, F1–F6), (C, F8), (D), (E, F7, F9, G). In all 38 statements, about 1950 lines.
Header, notations and `open` lines as in `SixSphere/LinearHeight.lean`: `open MeasureTheory Metric`, `open scoped ContDiff Laplacian RealInnerProductSpace`,
`local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))`, `variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}`. Below `μ` abbreviates `sphereMeasure (𝔼 6)` and `ξ` under `∫` stands for `(ξ : 𝔼 6)`; write both out in Lean.

## 4. Lemmas

### A1 `Defs/QuadraticSplit.lean` (imports `Defs.Sphere`, `Defs.Calculus`, Mathlib `ContDiff`; `open scoped ContDiff`)
```lean
/-- `y = β + ⟨ξ, T ξ⟩ + h` on `S⁶`: the mean, the component of degree two, and a rest that is orthogonal to all polynomials of degree at most two. -/
structure QuadraticSplit (y : EuclideanSpace ℝ (Fin 7) → ℝ) (β : ℝ)
    (T : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)) (h : EuclideanSpace ℝ (Fin 7) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (homExt h) {0}ᶜ
  eq : ∀ ξ, y ξ = β + ⟪ξ, T ξ⟫ + h ξ
  moment : ∀ v w, ∫ ξ, ⟪ξ, v⟫ * ⟪ξ, w⟫ * ⟪ξ, T ξ⟫ ∂μ = 2 / 63 * ⟪T v, w⟫
  mean : ∫ ξ, ⟪ξ, T ξ⟫ ∂μ = 0
  rest_zero : ∫ ξ, h ξ ∂μ = 0
  rest_one : ∀ v, ∫ ξ, ⟪ξ, v⟫ * h ξ ∂μ = 0
  rest_two : ∀ v w, ∫ ξ, ⟪ξ, v⟫ * ⟪ξ, w⟫ * h ξ ∂μ = 0
```
In all later lemmas `hs : QuadraticSplit y β T h`. Write `Q := ∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ` and `R := ∫ ξ, h ξ ^ 2 ∂μ` (text only; in Lean write the integrals).

### B `Sphere/QuadraticPart.lean`

**B1** (40), general `d`; needs nothing new.
```lean
theorem sphere_fourth_moment {d : ℕ} (v w a b : 𝔼 d) :
    ((d : ℝ) + 1) * ((d : ℝ) + 3) * ∫ ξ, ⟪(ξ : 𝔼 d), v⟫ * ⟪(ξ : 𝔼 d), w⟫ * (⟪(ξ : 𝔼 d), a⟫ * ⟪(ξ : 𝔼 d), b⟫) ∂(sphereMeasure (𝔼 d))
      = ⟪v, w⟫ * ⟪a, b⟫ + ⟪v, a⟫ * ⟪w, b⟫ + ⟪v, b⟫ * ⟪w, a⟫
```
(i) `sq : ∀ v a, (d+1)(d+3) ∫⟪ξ,v⟫²⟪ξ,a⟫² = ‖v‖²‖a‖² + 2⟪v,a⟫²`: `v = 0` by `simp`; else `sphere_inner_sq_mul_inner_sq` ✔ (Sphere/QuadraticMoment) for the unit vector `(‖v‖)⁻¹ • v`; copy lines `h4` of
`normSq_integral_linear_mul_le` (SixSphere/LinearHeight.lean). (ii) Pointwise `16·(product) = S(v+w,a+b) - S(v+w,a-b) - S(v-w,a+b) + S(v-w,a-b)`, `S(x,z) = ⟪ξ,x⟫²⟪ξ,z⟫²` (`inner_add_right, inner_sub_right`, `ring`).
Integrate with `integral_combination_five` ✔ (SixSphere/ColumnFormula) with fifth function 0, use (i), expand `norm_add_sq_real, norm_sub_sq_real, inner_add_left, …`, `linear_combination`.

**B2** (95) → B1
```lean
theorem exists_quadraticSplit {y : (𝔼 6) → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (h1 : ∀ v, ∫ ξ, ⟪ξ, v⟫ * y ξ ∂μ = 0)
    {β : ℝ} (hβ : ∫ ξ, y ξ ∂μ = β) : ∃ T h, QuadraticSplit y β T h
```
`E := EuclideanSpace.basisFun (Fin 7) ℝ`, `c i j := 63/2 * ∫ ⟪ξ,E i⟫*⟪ξ,E j⟫*(y ξ - β)`, `T := ∑ i, ∑ j, c i j • (innerSL ℝ (E i)).smulRight (E j)`, `h := fun ξ => y ξ - β - ⟪ξ, T ξ⟫`.
 * `e1 : ⟪T v, w⟫ = ∑ i, ∑ j, c i j * (⟪E i, v⟫ * ⟪E j, w⟫)`; `e2 : ⟪ξ, T ξ⟫ = ∑ i, ∑ j, c i j * (⟪ξ, E i⟫ * ⟪ξ, E j⟫)` (`simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner, inner_sum, real_inner_smul_left, …]`).
 * `c i j = c j i` (`mul_comm` in the integrand). `∑ i, c i i = 63/2 ∫ (y-β) = 0`: `∑ ⟪ξ,E i⟫² = 1` (`E.sum_sq_inner_left` ✔, `‖ξ‖ = 1`), `integral_finsetSum`.
 * moment: e2, `integral_finsetSum` twice, B1 (`d = 6`: `7*9 = 63`, `push_cast`, `norm_num`), `E.inner_eq_ite`: `∑∑ c i j (⟪v,w⟫δ_ij + ⟪v,E i⟫⟪w,E j⟫ + ⟪v,E j⟫⟪w,E i⟫) = 0 + 2⟪T v,w⟫` (symmetry of `c`, `Finset.sum_comm`).
 * mean: e2, `sphere_inner_moment` ✔ (Sphere/Moments), trace 0. rest_zero: linearity.
 * rest_one: `h1`, `sphere_inner_mean_zero` ✔, and `∫⟪ξ,v⟫⟪ξ,Tξ⟫ = 0` by `sphere_integral_eq_zero_of_odd` ✔ (`inner_neg_left, map_neg`).
 * rest_two: `⟪ξ,v⟫ = ∑ i, ⟪ξ,E i⟫*⟪E i,v⟫` (`E.sum_inner_mul_inner` ✔) for `v` and `w`: `∫⟪ξ,v⟫⟪ξ,w⟫(y-β) = ∑∑ ⟪E i,v⟫⟪E j,w⟫ (2/63) c i j = 2/63 ⟪T v,w⟫`; subtract `moment`.
 * smooth: `(hy.sub contDiffOn_const).sub (B6)`.
 If this gets long, prove `e1, e2, moment` in a lemma about an arbitrary symmetric trace-free matrix `c`.

**B3** (60) → B1. Easy consequences, all for `hs : QuadraticSplit y β T h`, `e : OrthonormalBasis ι ℝ (𝔼 6)`, `[Fintype ι]`:
```lean
theorem QuadraticSplit.symm (v w : 𝔼 6) : ⟪T v, w⟫ = ⟪v, T w⟫                                    -- moment v w = moment w v
theorem QuadraticSplit.integral_quadratic_sq (e) : ∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ = 2 / 63 * ∑ i, ‖T (e i)‖ ^ 2
theorem QuadraticSplit.sum_inner_apply (e) : ∑ i, ⟪T (e i), e i⟫ = 0                              -- ∑ moment (e i) (e i), ∑⟪ξ,e i⟫² = 1, mean
theorem QuadraticSplit.integral_quadratic_mul_rest : ∫ ξ, ⟪ξ, T ξ⟫ * h ξ ∂μ = 0
theorem QuadraticSplit.integral_sq : ∫ ξ, y ξ ^ 2 ∂μ = β ^ 2 + (∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ) + ∫ ξ, h ξ ^ 2 ∂μ
```
Key pointwise identity: `⟪ξ, T ξ⟫ = ∑ i, ⟪ξ, e i⟫ * ⟪ξ, T (e i)⟫` (`e.sum_inner_mul_inner` ✔ + symm). Second: multiply by `⟪ξ,Tξ⟫` and use `moment (e i) (T (e i))`. Fourth: `rest_two (e i) (T (e i))`.
Continuity: `cq : Continuous fun ξ : sphere (0:𝔼 6) 1 => (⟪ξ, T ξ⟫ : ℝ)`, `ch := continuous_sphere_restrict hs.smooth.continuousOn` ✔. Export `cq` as a small lemma.

**B4** (25)
```lean
theorem QuadraticSplit.normSq_apply_le (v : 𝔼 6) : ‖T v‖ ^ 2 ≤ 27 * ‖v‖ ^ 2 * ∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ
theorem QuadraticSplit.sq_quadratic_le {ξ : 𝔼 6} (hξ : ‖ξ‖ = 1) : ⟪ξ, T ξ⟫ ^ 2 ≤ 27 * ∫ ζ, ⟪ζ, T ζ⟫ ^ 2 ∂μ
```
`normSq_integral_linear_mul_le` ✔ (SixSphere/LinearHeight) with `y := fun ξ => ⟪ξ, T ξ⟫`, `a := v`, `hy0 := hs.mean`; and `∫ (⟪ξ,v⟫*⟪ξ,Tξ⟫) • ξ = (2/63) • T v` (`ext_inner_right ℝ`, `integral_inner`, `moment`): `(2/63)²‖Tv‖² ≤ (4/147)‖v‖²Q`, and `(4/147)/(4/3969) = 27`.
Second: `real_inner_le_norm`, first with `v = ξ`.

**B5** (50) → B6
```lean
theorem QuadraticSplit.integral_sq_linear_mul (v : 𝔼 6) :
    11 * ∫ ξ, (⟪ξ, v⟫ * ⟪ξ, T ξ⟫) ^ 2 ∂μ = ‖v‖ ^ 2 * (∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ) + 8 / 63 * ‖T v‖ ^ 2
```
`sphere_integral_fderiv_homExt_apply (d := 6)` ✔ (Sphere/FirstMoment) with `g ζ = ⟪ζ,v⟫ * ⟪ζ,Tζ⟫^2`, `a = v`. On the sphere (product rule, `conformalField_clm (innerSL ℝ v)` ✔, B6)
`D(homExt g)ξ v = (‖v‖²-⟪ξ,v⟫²)q² + 2⟪ξ,v⟫q(2⟪ξ,Tv⟫-2⟪ξ,v⟫q)`. So `6N = ‖v‖²Q - N + 4∫⟪ξ,v⟫⟪ξ,Tv⟫q - 4N`, and `∫⟪ξ,v⟫⟪ξ,Tv⟫q = (2/63)‖Tv‖²` by `moment`.

**B6** (30)
```lean
theorem contDiffOn_homExt_quadratic (T : (𝔼 6) →L[ℝ] 𝔼 6) : ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 6 => (⟪ζ, T ζ⟫ : ℝ)) {0}ᶜ
theorem fderiv_homExt_quadratic {T : (𝔼 6) →L[ℝ] 𝔼 6} (hT : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫) {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) (v : 𝔼 6) :
    fderiv ℝ (homExt fun ζ : 𝔼 6 => (⟪ζ, T ζ⟫ : ℝ)) ξ v = 2 * ⟪ξ, T v⟫ - 2 * ⟪ξ, v⟫ * ⟪ξ, T ξ⟫
```
`contDiffOn_homExt_of_contDiffOn` ✔ (`contDiff_id.inner ℝ T.contDiff`). Second: `fderiv_homExt_of_differentiableAt` ✔ (`P2/Isometry.lean`, final `Sphere/Isometry.lean`), `(hasFDerivAt_id ξ).inner ℝ T.hasFDerivAt`; value at `w = v - ⟪ξ,v⟫•ξ`: `⟪ξ,Tw⟫+⟪w,Tξ⟫`.
(B2 uses only the first statement; put B6 before B2.)

**B7** (45) `theorem QuadraticSplit.exists_mem : ∃ φ ∈ sphericalHarmonic 6 2, φ =ᵐ[μ] fun ξ => (⟪ξ, T ξ⟫ : ℝ)`
`exists_mem_of_harmonicPoly` ✔ (Sphere/HarmonicPoly) with `P = ∑ i, X i * L i`, `L i = ∑ j, C ⟪T (single i 1), single j 1⟫ * X j`. Homogeneous: `IsHomogeneous.sum`, `.mul`, `isHomogeneous_X`, `isHomogeneous_C`. `L i` has second derivatives 0, so
`laplacian_X_mul` ✔ (Calculus/EvalPoly) gives `∑∂∂P = ∑ i, 2 * pderiv i (L i) = 2 C (∑ ⟪T(single i 1), single i 1⟫) = 0` by B3 for `basisFun`. `eval P = ⟪ξ,Tξ⟫` by B3's pointwise identity in coordinates (`EuclideanSpace.inner_single_right`).

**B8** (70) → B5, B7. The cubic pairing (used for `J`, `J'` and for `β`).
```lean
theorem QuadraticSplit.sq_integral_cubic_le {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪ξ, v⟫ • g ξ ∂μ = 0) (v : 𝔼 6) :
    (∫ ξ, g ξ * (⟪ξ, v⟫ * ⟪ξ, T ξ⟫) ∂μ) ^ 2
      ≤ harmonicComponentSq 6 3 g * ((‖v‖ ^ 2 * (∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ) + 4 / 81 * ‖T v‖ ^ 2) / 11)
```
`v = 0`: both sides 0 (`harmonicComponentSq_nonneg`). Else reduce to a unit vector `ε = ‖v‖⁻¹ • v` (`⟪ξ,v⟫ = ‖v‖⟪ξ,ε⟫`, `T v = ‖v‖ • T ε`). Unit case, `S := sphereMul 6 ε`, `φ` from B7:
`(sphere_harmonicLadder hε).succ 1 φ hφ` ✔ (Sphere/Ladder) gives `p ∈ H 3`, `r ∈ H 1`, `S φ = p + r`, `11‖p‖² = ‖φ‖² + 7‖r‖²` (casts!); `HarmonicLadder.norm_sq_add` ✔: `‖Sφ‖² = ‖p‖²+‖r‖²`; `‖φ‖² = Q`, `‖Sφ‖² = ∫(⟪ξ,ε⟫q)²`
(`real_inner_self_eq_norm_sq`, `inner_eq_integral_of_aeeq` ✔, `coeFn_sphereMul` ✔). With B5: `18‖p‖² = Q + 7‖Sφ‖²`, so `‖p‖² = (Q + (4/81)‖Tε‖²)/11`.
`γ := (memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn).toLp _`: `∫ g·(⟪ξ,ε⟫q) = ⟪γ, Sφ⟫ = ⟪γ, p⟫` (`inner_toLp_eq_zero_of_one` ✔ kills `r`), `abs_inner_le_proj` ✔ (Analysis/HarmonicLadder), `norm_sq_proj_toLp` ✔.
Pitfall: keep the `Lp` elements opaque (`obtain ⟨p, hp, r, hr, hpr, hid⟩`), never `rw` inside `Lp`; do the Hilbert-space computation in a private lemma for an abstract `𝓗` with `HarmonicLadder 6 H m`.

**B9** (15) → B4, B8
```lean
theorem QuadraticSplit.sq_integral_linear_mul_le (v : 𝔼 6) :
    (∫ ξ, ⟪ξ, v⟫ * (⟪ξ, T ξ⟫ * h ξ) ∂μ) ^ 2 ≤ 7 / 33 * ‖v‖ ^ 2 * (∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ) * ∫ ξ, h ξ ^ 2 ∂μ
```
B8 with `g = h`; `harmonicComponentSq 6 3 h ≤ ∫h²` from `sum_harmonicComponentSq_le hs.smooth 4` ✔ (SixSphere/OmittedColumns); `(1 + (4/81)·27)/11 = 7/33`.

### C `Sphere/DegreeGap.lean`

**C1** (35)
```lean
theorem harmonicComponentSq_two_eq_zero {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h2 : ∀ v w : 𝔼 6, ∫ ξ, ⟪ξ, v⟫ * ⟪ξ, w⟫ * g ξ ∂μ = 0) : harmonicComponentSq 6 2 g = 0
```
`harmonicComponentSq_eq_normSq` ✔; `ψ := harmonicProj 6 2 fun ξ => g ξ ∈ sphericalHarmonic 6 2` (`harmonicProj_mem` ✔); `P` from `exists_harmonicPoly_of_mem` ✔; `⟪ψ,ψ⟫ = ∫ eval P * g` (`inner_harmonicProj_eq_integral` ✔).
Euler `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv` ✔ (Mathlib): `2 eval P ξ = ∑ i, ξ i * eval (pderiv i P) ξ`; `IsHomogeneous.pderiv` ✔ and `evalPoly_homogeneous_one_linear` ✔ (Sphere/RoundHarmonics): `eval (pderiv i P) ξ = ⟪ξ, a i⟫`; `ξ i = ⟪ξ, single i 1⟫`. So the integral is `½∑ h2 = 0`.

**C2** (50)
```lean
theorem gradNormSq_gap_three {g h : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (hh : ContDiffOn ℝ ∞ (homExt h) {0}ᶜ)
    (h0 : harmonicComponentSq 6 0 h = 0) (h1 : harmonicComponentSq 6 1 h = 0) (h2 : harmonicComponentSq 6 2 h = 0) :
    14 * (∫ ξ, g ξ ^ 2 ∂μ) - 14 * harmonicComponentSq 6 0 g - 8 * harmonicComponentSq 6 1 g
        + 10 * (2 * (∫ ξ, g ξ * h ξ ∂μ) - ∫ ξ, h ξ ^ 2 ∂μ) ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂μ
```
`hasSum_le` between `f j = 14 c_j(g) - (if j = 0 then 14 c_0(g) else 0) - (if j = 1 then 8 c_1(g) else 0) + 10(2⟪P_jg,P_jh⟫ - c_j(h))` and `λ_j c_j(g)`. Sums: `sphere_l2_parseval` ✔, `hasSum_ite_eq`, `hasSum_inner_harmonicProj hg hh` ✔ (Link/DegreeMass),
`sphere_dirichlet_parseval` ✔. Termwise `rcases j with _|_|_|j`: for `j ≤ 2` `harmonicProj 6 j h = 0` (from h0,h1,h2 by `harmonicComponentSq_eq_normSq`, `norm_eq_zero`), eigenvalues `0, 6, 14`; for `j+3`: `λ ≥ 24` and `0 ≤ ‖P g - P h‖²` (`norm_sub_sq_real`).

**C3** (45) → B1
```lean
theorem harmonicComponentSq_one_linear_mul_le {y : (𝔼 6) → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪ξ, v⟫ * y ξ ∂μ = 0) (a : 𝔼 6) (χ₀ : ℝ) :
    harmonicComponentSq 6 1 (fun ξ => (χ₀ + ⟪ξ, a⟫) * y ξ) ≤ 1 / 3 * ‖a‖ ^ 2 * ∫ ξ, y ξ ^ 2 ∂μ
```
`harmonicComponentSq_one` ✔ (Link/DegreeMass) `= 7‖m‖²`, `m = ∫(χy)•ξ = ∫(⟪ξ,a⟫y)•ξ` (as `e1` in `linear_mul_height_gap`, SixSphere/LinearHeight). `‖m‖² = ∫ ⟪ξ,a⟫⟪ξ,m⟫ y`, `sq_integral_le_of_sq_le` ✔: `‖m‖⁴ ≤ (∫⟪ξ,a⟫²⟪ξ,m⟫²) Y`,
B1: `= (‖a‖²‖m‖²+2⟪a,m⟫²)/63 ≤ ‖a‖²‖m‖²/21`; cancel `‖m‖²` (case `m = 0`). `7/21 = 1/3`.

**C4** (50) → C1–C3, B3
```lean
theorem energy_linear_mul_ge {y h : (𝔼 6) → ℝ} {β : ℝ} {T} (hs : QuadraticSplit y β T h) (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪ξ, v⟫ * y ξ ∂μ = 0) (a : 𝔼 6) (χ₀ : ℝ) :
    14 * (∫ ξ, ((χ₀ + ⟪ξ, a⟫) * y ξ) ^ 2 ∂μ) - 14 * (χ₀ * β) ^ 2 - 8 / 3 * ‖a‖ ^ 2 * (∫ ξ, y ξ ^ 2 ∂μ)
        + 10 * (2 * χ₀ * (∫ ξ, (χ₀ + ⟪ξ, a⟫) * y ξ * h ξ ∂μ) - χ₀ ^ 2 * ∫ ξ, h ξ ^ 2 ∂μ)
      ≤ ∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * y ζ) ξ ∂μ
```
C2 with `g = χy` (smooth: `(contDiffOn_const.add …).mul hy`, see `integral_gradNormSq_linear_mul_height`) and `χ₀ * h`. Its components vanish: `harmonicComponentSq_zero_eq_zero`, `harmonicComponentSq_one_eq_zero` ✔ (Sphere/Parseval; the second wants `⟪ξ,a⟫ • g ξ`), C1.
`harmonicComponentSq_zero` ✔: `(∫χy)² = (χ₀β)²` since `∫y = β` (`hs.eq, mean, rest_zero`) and `h1 a`.

### D `Link/MeanOfHeight.lean`

**D1** (12) `theorem sq_fderiv_le_gradNormSq (φ : (𝔼 6) → ℝ) (x v : 𝔼 6) (hv : ‖v‖ = 1) : fderiv ℝ φ x v ^ 2 ≤ gradNormSq φ x` — `gradNormSq` is the sum over `stdOrthonormalBasis`; `v = ∑⟪b i,v⟫ b i`, `Finset.sum_mul_sq_le_sq_mul_sq` ✔, `∑⟪b i,v⟫² = 1`.

**D2** (35)
```lean
theorem fderiv_homExt_mul {φ ψ : (𝔼 6) → ℝ} (hφ hψ : smooth) {ξ} (hξ : ξ ∈ sphere (0:𝔼 6) 1) (v) : fderiv ℝ (homExt fun ζ => ψ ζ * φ ζ) ξ v = ψ ξ * fderiv ℝ (homExt φ) ξ v + φ ξ * fderiv ℝ (homExt ψ) ξ v
theorem integral_mul_commutator {φ ψ : (𝔼 6) → ℝ} (hφ : ContDiffOn ℝ ∞ (homExt φ) {0}ᶜ) (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) (v : 𝔼 6) :
    ∫ ξ, ψ ξ * (6 * ⟪ξ, v⟫ * φ ξ - 2 * fderiv ℝ (homExt φ) ξ v) ∂μ = ∫ ξ, φ ξ * (2 * fderiv ℝ (homExt ψ) ξ v - 6 * ⟪ξ, v⟫ * ψ ξ) ∂μ
```
First: `hasFDerivAt_homExt_sphere`, `homExt_apply_sphere` ✔ (Link/ColumnForms), `HasFDerivAt.mul` (pattern `e1` in `integral_gradNormSq_linear_mul_height`). Second: `sphere_integral_fderiv_homExt_apply` ✔ for `ψφ`:
left − right `= 12∫⟪ξ,v⟫ψφ - 2∫D(ψφ)v = 0`. Continuity of `ξ ↦ fderiv ℝ (homExt φ) ξ v`: `(contDiffOn_conformalField hφ v).continuousOn.comp_continuous …` ✔ (`conformalField φ v x` unfolds to it).

**D3** (55) → D1, D2
```lean
theorem integral_sq_commutator_le {φ : (𝔼 6) → ℝ} (hφ : ContDiffOn ℝ ∞ (homExt φ) {0}ᶜ) {v : 𝔼 6} (hv : ‖v‖ = 1) :
    ∫ ξ, (6 * ⟪ξ, v⟫ * φ ξ - 2 * fderiv ℝ (homExt φ) ξ v) ^ 2 ∂μ ≤ 4 * (∫ ξ, gradNormSq (homExt φ) ξ ∂μ) + 12 * ∫ ξ, φ ξ ^ 2 ∂μ
```
Divergence for `⟪ξ,v⟫φ²`: `6∫⟪ξ,v⟫²φ² = ∫(1-⟪ξ,v⟫²)φ² + 2∫⟪ξ,v⟫φ·Dφ`. Then `∫(…)² = 4∫(Dφ)² - 24∫⟪ξ,v⟫φDφ + 36∫⟪ξ,v⟫²φ² = 4∫(Dφ)² + 12∫φ² - 48∫⟪ξ,v⟫²φ²`; drop the last term; D1.

**D4** (65)
```lean
theorem height_commutator_eq (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼 k}
    (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0) (v : 𝔼 6) (c : 𝔼 k) :
    ∫ ξ, ⟪u ξ, b⟫ * (6 * ⟪ξ, v⟫ * ⟪c, linkResidual u ξ⟫ - 2 * fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ v) ∂μ
      = ∫ ξ, ⟪u ξ, b⟫ * (2 * ⟪firstHarmonic u v, c⟫ - 8 * ⟪ξ, v⟫ * ⟪firstHarmonic u ξ, c⟫) ∂μ
```
`L := (innerSL ℝ v).smulRight c`, so `L ζ = ⟪v,ζ⟫ • c`. `scalarJacobiBilin_inner_clm (d := 6) hu hharm 0 L hy` ✔ (Link/ColumnForms) and, after `scalarJacobiBilin_comm` ✔, `scalarJacobiBilin_const (d := 6) hu hharm 0 b hq` ✔ (Link/ArrayLinear) `= 0 * _ = 0`: so
`0 = ∫ y((6+0)⟪u,Lξ⟫ - 2∑_i⟪conformalField u (single i 1) ξ, L (single i 1)⟫)`. `∑_i ⟪v,single i 1⟫ • D(single i 1) = D v` (linearity of `fderiv`, `basisFun.sum_repr'`), so the sum is `⟪conformalField u v ξ, c⟫`.
On the sphere `⟪u,c⟫ = ⟪ū,c⟫ + ⟪Aξ,c⟫ + ρ_c`, `⟪conformalField u v ξ,c⟫ = ⟪Av,c⟫ - ⟪ξ,v⟫⟪Aξ,c⟫ + Dρ_c v` (`linkResidual` unfolded; `conformalField_clm` ✔; `homExt` of a constant is constant). `∫y⟪ξ,v⟫⟪ū,c⟫ = 0` by `sphere_integral_inner_mul_inner` ✔ and `hb1`.

**D5** (55)
```lean
theorem sum_residual_frame_le (hu : IsSmoothLink 6 k u) (hharm : …) {c : Fin 7 → 𝔼 k} (hc : Orthonormal ℝ c) :
    ∑ i, (8 * residualMass u (c i) + residualExcess u (c i)) ≤ linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2)
theorem residual_component_three_le (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (c : 𝔼 k) :
    18 * harmonicComponentSq 6 3 (fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ≤ 8 * residualMass u c + residualExcess u c
```
First: `Orthonormal.exists_orthonormalBasis_extension` (Mathlib) gives a basis `bb` indexed by a finite set `w ⊇ Set.range c`; the total over `bb` is computed as `hsum` in `residual_le_total` (Link/DegreeMass.lean; copy: `sum_residualMass`, `sum_residualExcess`, `sphere_pythagoras`);
`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_image` (injective: `hc.linearIndependent.injective`), nonnegativity `residualMass_nonneg`, `residualExcess_nonneg` ✔.
(Alternative: a basis `Fin (k+1)` as in `exists_basis_perp` ✔, `SixSphere/FirstColumn.lean`.) Second: `hasSum_degree_tail` ✔ for `ρ_c` (`contDiffOn_homExt_inner_linkResidual` ✔): `∑(λ_{j+2}-6)c_{j+2} = ∫|∇ρ|²-6∫ρ²`, degrees 0 and 1 vanish
(`inner_linkResidual_moments` ✔), single term `j = 1` by `le_hasSum`. By definition `∫|∇ρ_c|² = residualExcess + 14 residualMass` (`finrank = 7`).

**D6** (65) → B8, D2, D3, D5. For `hs : QuadraticSplit y β T h`, `hu : ContDiffOn … (homExt u) …`, `c : 𝔼 k`, `v : 𝔼 6`:
```lean
theorem residual_low_pairing_sq_le (hs) (hu) (c) (v) :
    (∫ ξ, (β + ⟪ξ, T ξ⟫) * (6 * ⟪ξ, v⟫ * ⟪c, linkResidual u ξ⟫ - 2 * fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ v) ∂μ) ^ 2
      ≤ 100 / 18 * (8 * residualMass u c + residualExcess u c) * ((‖v‖ ^ 2 * (∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ) + 4 / 81 * ‖T v‖ ^ 2) / 11)
theorem residual_rest_pairing_sq_le (hs) (hu) (c) (hv : ‖v‖ = 1) :
    (∫ ξ, h ξ * (6 * ⟪ξ, v⟫ * ⟪c, linkResidual u ξ⟫ - 2 * fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ v) ∂μ) ^ 2
      ≤ 17 / 2 * (8 * residualMass u c + residualExcess u c) * ∫ ξ, h ξ ^ 2 ∂μ
```
First: `integral_mul_commutator` with `ψ ζ = β + ⟪ζ,Tζ⟫` (D of it by B6; the constant has derivative 0): integrand `ρ(4⟪ξ,Tv⟫ - 10⟪ξ,v⟫q - 6β⟪ξ,v⟫)`, linear moments of `ρ` vanish, so the integral is `-10∫ρ⟪ξ,v⟫q`; B8 with `g = ρ_c`, D5.
Second: `sq_integral_le_of_sq_le`, D3, `4(X+14m)+12m = 4X+68m ≤ (17/2)(8m+X)`.

**D7** (15) `theorem sq_add_le_of_sq_le {P Q E a b : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : P ^ 2 ≤ E * a ^ 2) (hQ : Q ^ 2 ≤ E * b ^ 2) : (P + Q) ^ 2 ≤ E * (a + b) ^ 2`
 `(PQ)² ≤ (Eab)²` (`mul_le_mul`), `abs_le_of_sq_le_sq` ✔, `P*Q ≤ E*a*b`; `linarith` after `ring_nf`.

**D8** (90) → B3, D4–D7. The bound of the mean.
```lean
theorem mean_height_sq_le (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs0 : 0 < firstHarmonicMass u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hV : ∀ i j, ⟪normalizedHarmonic u (e i), normalizedHarmonic u (e j)⟫ = if i = j then x i else 0)
    (hx : ∀ i, 0.16 < x i) (hr : ∑ i, 1 / x i ≤ 11.52) {b : 𝔼 k} (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0) {β : ℝ} {T} {h}
    (hs : QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) β T h) {G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hG2 : G ^ 2 = ∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ) (hH2 : H ^ 2 = ∫ ξ, h ξ ^ 2 ∂μ) :
    36 * firstHarmonicMass u * β ^ 2 ≤ (linkEnergy u - 6 * (1 - ‖sphereAverage u‖ ^ 2)) * (3.276 * G + 9.896 * H) ^ 2
```
`c i := (√(x i))⁻¹ • V (e i)`: orthonormal (`orthonormal_iff_ite`, `field_simp`, `Real.sq_sqrt`). `A v = σ • V v` (`σ = √s`). `⟪A(e i), c i⟫ = σ√(x i)`; `⟪Aξ, c i⟫ = σ√(x i)⟪ξ, e i⟫` (expand `ξ` in `e`, `hV`).
D4 with `v = e i`, `c = c i`: `t i = σ√(x i) ∫y(2-8⟪ξ,e i⟫²)`; `∑(√(x i))⁻¹ t i = σ∫y(14-8) = 6σβ` (`∑⟪ξ,e i⟫² = 1`, `∫y = β` from `hs`).
`t i = a i + b i` by `hs.eq` and `integral_add`. `(∑ (√x_i)⁻¹ a i)² ≤ (∑ 𝓔 i)(∑ (1/x i)(100/198)(G²+(4/81)‖T(e i)‖²))` by `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` ✔; `∑(1/x i)‖T(e i)‖² ≤ 6.25·(63/2)G²` (B3); result `≤ (∑𝓔)(3.276G)²` (`10.7284 ≤ 10.7322`).
`(∑ (√x_i)⁻¹ b i)² ≤ (∑ 𝓔 i)(∑ (17/2)(1/x i)H²) ≤ (∑𝓔)(9.896H)²` (`97.920 ≤ 97.9308`). D7, D5, `(6σβ)² = 36 s β²`.

### E `SixSphere/SevenScalar.lean` (only real numbers; imports `Defs.SixSphere`)

**E1** (40)
```lean
theorem seven_chi_ge {s B t ρ Z : ℝ} (hs : 0.976 < s) (hs1 : s + B ≤ 1) (hB : 0 ≤ B) (ht : 0 < t) (hgap : 8 * (1 - B - s) ≤ t + 6 * B)
    (hZ : Z = (t + 6 * B) / s) (hZ1 : Z < 0.16) (hρ : 0 < ρ) (hρs : ρ ^ 2 = s) :
    1 + 0.23 * Z ≤ (13.5 * s + 58.125 * B) / ((13.5 - 4 * t) * ρ)
```
`P := t+6B = Z s`, `P < .16` (as `s ≤ 1`), `a := 1-s`, `B ≤ a ≤ P/8+B ≤ .047`, `B ≤ P/6`, `t = P-6B`, `ρ ≤ 1-a/2` (`nlinarith [sq_nonneg (ρ-1)]`). `le_div_iff₀`, multiply by `s`: enough `0 ≤ Ex`,
`Ex = (13.5(1-a)+58.125B)(1-a) - (1-a+.23P)(13.5-4t)(1-a/2)`. EXACT identity with `ς = P/8+B-a ≥ 0`:
`Ex = .05125P + 27.375B + 6.75ς + 6.75a² - 22.125aB - 4.4475aP + .92P² - 5.52BP + 4t(a²/2 - .115aP)`.
Bounds: `22.125aB ≤ 1.04B`; `4.4475aP = 4.4475P(P/8+B-ς) ≤ .556P² + .712B`; `5.52BP ≤ .884B`; `4t·.115aP ≤ .46·P·a·P ≤ .0217P²`. Sum `≥ .05125P + 24.7B + .342P² ≥ 0`. Products to give: `mul_nonneg hB (.047-a ≥ 0)`, `mul_nonneg hP hς`, `mul_nonneg hB (.16-P ≥ 0)`,
`mul_nonneg (mul_nonneg hP hP) (.047-a ≥ 0)`, `mul_nonneg (mul_nonneg ha hP) (P-t ≥ 0)`, `mul_nonneg ht (sq_nonneg a)`; then `linarith`.

**E2** (30) `theorem sum_inv_le {x : Fin 7 → ℝ} (hx : ∀ i, 0.16 < x i) (hsum : ∑ i, x i = 7) (hd : spread x < 0.1176) : ∑ i, 1 / x i ≤ 11.52`
Pointwise `1/x ≤ 4.81(x² - 2.44x + 1.6644)`: `div_le_iff₀`, and `4.81x(x²-2.44x+1.6644) - 1 = 4.81(x-.16)(x-1.14)² + .00017216`. Sum: `∑x² = 7+7d` (from `spread`: `∑(x-1)² = 7d`), value `≤ 11.51514`.

**E3** (60). `c := fun i => (0.6 + τ * (1 / x i - 1)) ^ 2 * x i`.
```lean
theorem seven_coeff_bounds {x : Fin 7 → ℝ} {τ : ℝ} (hx : ∀ i, 0.16 < x i) (hx1 : ∀ i, x i < 1.84) (hsum : ∑ i, x i = 7) (hd : spread x < 0.1176)
    (hτ : τ = 0.030 ∨ τ = 0.0475 ∧ spread x < 0.08) :
    (∀ i, 0.086 ≤ (0.6 + τ * (1 / x i - 1)) ^ 2 * x i ∧ (0.6 + τ * (1 / x i - 1)) ^ 2 * x i ≤ 0.6326) ∧
      ∑ i, ((0.6 + τ * (1 / x i - 1)) ^ 2 * x i - 0.36) ^ 2 ≤ 0.10669 ∧
      2.52 ≤ ∑ i, (0.6 + τ * (1 / x i - 1)) ^ 2 * x i ∧ ∑ i, (0.6 + τ * (1 / x i - 1)) ^ 2 * x i ≤ 2.5279 ∧
      ∑ i, (0.6 + τ * (1 / x i - 1)) * x i = 4.2
```
With `v = 1/x i` (`v*x = 1`, `0 < v < 6.25`), `α = .6-τ`: `c = α²x + 2τα + τ²v` and `c-.36 = (x-1)(α²-τ²v)`. Do it for each of the two numerical `τ` (`rcases`, one private lemma with `α, τ` and the needed numerical inequalities as hypotheses).
 * lower: `c ≥ α²·.16 + 2τα` (`.0862`, `.1013`); upper: `v ≤ (2-x)/.2944` from `(x-.16)(1.84-x) ≥ 0`, then linear in `x < 1.84`: `.632506`, `.615386`.
 * `0 ≤ α²-τ²v ≤ .36`, so `(c-.36)² ≤ .1296(x-1)²`, `∑(x-1)² = 7d ≤ .8232`, `.1296·.8232 = .10668672`.
 * `c = .36x + 1.2τ(1-x) + τ²(1-x)²v` (this is `7a²+2a∑x_ip_i+T_p`); `∑ = 2.52 + τ²∑(1-x)²v`, `0 ≤ … ≤ 6.25τ²·7d`: `.0046305` for `τ=.03`, `.0078969` for `τ=.0475, d<.08`; both `≤ .0079`. NO bound `x_i ≥ .307` is needed.
 * last: `(.6+τ(v-1))x = .6x + τ(1-x)`.

**E4** (75). The final form. **Do not change any constant** (§5 for the slack).
```lean
theorem seven_column_scalar {β G H χ₀ Z S J J5 J' J5' I1 I2 E M : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 0.16)
    (hχ : 1 + 0.23 * Z ≤ χ₀) (hS : S ≤ 2.5279) (hβ : 36 * β ^ 2 ≤ Z * (3.276 * G + 9.896 * H) ^ 2)
    (hJ : |J| ≤ 0.0375 * (G * H)) (hJ5 : |J5| ≤ 0.0815 * H ^ 2) (hJ' : |J'| ≤ 0.0341 * (G * H)) (hJ5' : |J5'| ≤ 0.074 * H ^ 2)
    (hI1 : 0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G) - 0.00792 * (|β| + 5.197 * G) ^ 2 ≤ I1)
    (hI2 : |I2| ≤ 0.0973 * ((|β| + 5.197 * G) * H)) (hE : E ^ 2 ≤ 4.8 * (G ^ 2 + H ^ 2))
    (hM : 19.375 * (χ₀ - 0.6056) * β ^ 2 ≤ M) :
    0 ≤ 169 / 12 * χ₀ ^ 2 * (β ^ 2 + G ^ 2 + H ^ 2) - 70 / 3 * χ₀ ^ 2 * β ^ 2 + 50 / 3 * χ₀ ^ 2 * H ^ 2
      + χ₀ * (197 / 3 * J + 99 / 2 * J5) + 25 * J' + 25 / 2 * J5' + 6 * J + 12 * I1 + 12 * I2
      + 6 * χ₀ * (β ^ 2 + G ^ 2) - 3 * (β ^ 2 + G ^ 2) - (0.13 + 23 / 4 * S) * (β ^ 2 + G ^ 2 + H ^ 2) + M - β * E
```
Proof (all steps are linear in monomials once the listed products are given):
1. `b := |β|`, `0 ≤ b`, `β^2 = b^2` (`sq_abs`). Rewrite `|β|` and `β^2` (keep `β*E`). `βE ≤ 2b² + .6(G²+H²)`: `sq_nonneg (β - E/4)`, hE. Put `X := (3.276*G + 9.896*H)^2`, `q1 := b*G, q2 := b*H, q3 := G*H ≥ 0`.
2. Three forms (write them out as `have` with these numbers)
```
B2 = -(37/4) b² + (169/12) G² + (123/4) H²
B1 = 25.375 b² + 6 G² - 2.4625 G H - 4.03425 H²
B0 = -24.293965 b² - 14.62955 G² - 16.190425 H² - 2.16385 b G - 1.1676 b H - 7.14552 G H
```
   `t1 : χ₀*(-2.4625*(G*H) - 4.03425*H^2) ≤ χ₀*(197/3*J + 99/2*J5)` (`mul_le_mul_of_nonneg_left`, `0 ≤ χ₀`), `t2 : (0.13+23/4*S)*(b²+G²+H²) ≤ 14.665425*(b²+G²+H²)`. Then the goal's expression is `≥ χ₀²*B2 + χ₀*B1 + B0` by `linarith` (use both halves of `abs_le`).
3. `0 ≤ B2`: `36b² ≤ Z X ≤ .16 X` and `X ≤ 2(10.732176G²+97.930816H²)` (`sq_nonneg (3.276*G-9.896*H)`): `9.25b² ≤ .8825G²+8.0522H²`.
4. `N1 := 6.875b² + 34.1666G² + 57.4657H² - 2.4625GH ≤ 2*B2 + B1`, `0 ≤ N1` (`sq_nonneg (G-H)`). `N0 := -8.169b² + 5.4537G² + 10.5253H² - 9.6081GH - 2.1639bG - 1.1676bH ≤ B2 + B1 + B0`.
5. `a := χ₀-1 ≥ .23Z ≥ 0`: `χ₀²B2+χ₀B1+B0 = (B2+B1+B0) + a(2B2+B1) + a²B2 ≥ N0 + a N1 ≥ N0 + .23 Z N1` (`mul_nonneg (sq_nonneg a) hB2`, `mul_le_mul_of_nonneg_left hN1' ha`, `mul_le_mul_of_nonneg_right (.23Z ≤ a) hN1`).
6. Certificates (exact, all remaining coefficients `≥ 0`, so `linarith` with the two squares and `b²,G²,H²,q1,q2,q3 ≥ 0`):
```
P0 := N0 + 10 b²                                    ≥ 1.83 (b - 0.6 G - 0.33 H)² + 4.79 (G - 1.08 H)²
P1 := N0 + 0.0368 N1 + 10 b² - (1.6/36) X           ≥ 2.08 (b - 0.53 G - 0.29 H)² + 5.64 (G - 1.18 H)²
```
   remainders `(b²,G²,H²,GH,bG,bH)`: P0 `(.001,.0049,4.739,.0136,.0321,.0402)`, P1 `(.004,.00977,.2595,.0906,.0409,.0388)`.
7. `(.16-Z)P0 + Z P1 = .16(N0 + .23 Z N1) + (1.6/36)(36b² - Z X)`, both products `≥ 0` and `36b² ≤ Z X`, so `0 ≤ N0 + .23 Z N1`. `linarith`.

### F `SixSphere/SeventhPairings.lean` (F1–F6), `SixSphere/SeventhColumn.lean` (F7–F9)

Frame hypothesis `hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0`, `N : (𝔼 6) →L[ℝ] 𝔼 k`, `e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)`, `c : Fin 7 → ℝ`.

**F1** (15) `theorem normSq_apply_of_frame (hN) (v : 𝔼 6) : ‖N v‖ ^ 2 = ∑ i, c i * ⟪v, e i⟫ ^ 2` — copy `h1` of `normSq_normalizedHarmonic_le` ✔ (SixSphere/EightColumns.lean).

**F2** (50) → B3, B5, F1
```lean
theorem integral_normSq_mul_low_sq (hs : QuadraticSplit y β T h) (hN) :
    ∫ ξ, ‖N ξ‖ ^ 2 * (β + ⟪ξ, T ξ⟫) ^ 2 ∂μ = (∑ i, c i) / 7 * β ^ 2 + 4 / 63 * β * (∑ i, c i * ⟪T (e i), e i⟫)
      + (∑ i, c i) / 11 * (∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ) + 8 / 693 * ∑ i, c i * ‖T (e i)‖ ^ 2
```
For each `i`: `∫⟪ξ,e i⟫²(β+q)² = β²/7 + 2β(2/63)⟪T(e i),e i⟫ + (Q+(8/63)‖T(e i)‖²)/11` (`sphere_inner_moment`, `moment (e i) (e i)`, B5). `integral_finsetSum`, `Finset.sum_add_distrib`, `← Finset.mul_sum`.

**F3** (30) `theorem integral_sq_pairing_sub_le (hu : IsSmoothLink 6 k u) (hN) (hcS : ∑ i, c i ≤ 2.5279) {σ : ℝ} (hσ : 0.976944 ≤ σ ^ 2) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂μ = 0.6 * σ) : ∫ ξ, (⟪u ξ, N ξ⟫ - 0.6 * σ) ^ 2 ∂μ ≤ 0.00943`
`∫p² ≤ ∫‖Nξ‖² = (∑c)/7` (`‖u‖ = 1`; F1 or `integral_normSq_clm` ✔ (Link/ArrayLinear) with `hN i i`), `∫(p-.6σ)² = ∫p² - .36σ²`. `.36112857-.35169984 = .00942873`.

**F4** (70) → F2, B4
```lean
theorem pairing_low_ge (hu) (hs) (hN) (hc0 : ∀ i, 0.086 ≤ c i) (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669) (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279)
    {σ : ℝ} (hσ : 0.9884 ≤ σ) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂μ = 0.6 * σ) {G : ℝ} (hG : 0 ≤ G) (hG2 : G ^ 2 = ∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ) :
    0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G) - 0.00792 * (|β| + 5.197 * G) ^ 2 ≤ ∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪ξ, T ξ⟫) ^ 2 ∂μ
```
 1. pointwise `1.2 p z² = .36z² + ‖Nξ‖²z² - ‖.6•u-Nξ‖²z²`, `z = β+q` (`norm_sub_sq_real`, `‖u‖=1`). 2. `|z| ≤ |β|+5.197G` (B4, `5.197² ≥ 27`, `abs_le_of_sq_le_sq`), so `∫‖.6u-Nξ‖²z² ≤ (|β|+5.197G)²(.36-.72σ+(∑c)/7)` and the bracket is `≤ .009481`.
 3. F2. `(∑ c_i⟪T e_i,e_i⟫)² = (∑(c_i-.36)⟪T e_i,e_i⟫)² ≤ .10669·(63/2)G² ≤ (1.8334G)²` (`QuadraticSplit.sum_inner_apply`, `Finset.sum_mul_sq_le_sq_mul_sq`, `⟪T e_i,e_i⟫² ≤ ‖T e_i‖²`). 4. `∑c_i‖T e_i‖² ≥ .086(63/2)G²`.
 5. `∫z² = β²+G²`. Numbers: `(.36+2.52/7)/1.2 = .6`; `(.36+2.52/11+(8/693)(2.709))/1.2 = .51697`; `(4/63)(1.8334)/1.2 = .0970`; `.009481/1.2 = .0079009`.

**F5** (30) → F3, B4. `theorem pairing_high_sq_le (hu hs hN hcS hσ2 hp) (hG) (hG2) : (∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪ξ, T ξ⟫)) ∂μ) ^ 2 ≤ 0.0973 ^ 2 * ((|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂μ)`
`∫h z = 0` (`rest_zero`, `integral_quadratic_mul_rest`), so replace `p` by `p-.6σ`; `sq_integral_le_of_sq_le` with `f = (p-.6σ)²`, `g = (h z)²`; `z² ≤ (|β|+5.197G)²`. `.00943 ≤ .0973²`.

**F6** (75) → F3
```lean
theorem mean_term_eq (hu) (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0) (hs : QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) β T h) (hN) (hcS) (hσ2) (hp)
    (w₀ : 𝔼 k) (a : 𝔼 6) (χ₀ : ℝ) (hw : ‖w₀‖ ^ 2 ≤ 0.00865) (hres : ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂μ ≤ 0.02306) :
    ∃ E₁ : ℝ, ∫ ξ, ⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ ∂μ = (0.6 * σ + ⟪sphereAverage u, w₀⟫ - χ₀) * β + E₁ ∧
      E₁ ^ 2 ≤ 0.0124 * ((∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ) + ∫ ξ, h ξ ^ 2 ∂μ)
```
`E₁ := ∫ (q+h)((p-.6σ) + ⟪linkResidual u ξ, w₀⟫)`. On the sphere `⟪u,columnField⟫ = p + ⟪ū,w₀⟫ + ⟪Aξ,w₀⟫ + ⟪linkResidual,w₀⟫ - χ₀ - ⟪ξ,a⟫`. `∫y⟪ξ,·⟫ = 0` (`sphere_integral_inner_mul_inner`, hb1; `⟪Aξ,w₀⟫ = ⟪ξ, A.adjoint w₀⟫`), `∫⟪linkResidual,w₀⟫ = 0`
(`inner_linkResidual_moments` .1), `∫(q+h) = 0`, `∫p = .6σ`. Bound: `sq_integral_le_of_sq_le`; `∫(q+h)² = Q+R`; pointwise `(P+r)² = 1.15P² + (23/3)r² - .15(P-(20/3)r)²`; `∫r² ≤ ‖w₀‖²·.02306`; `1.15·.00943+(23/3)(.00865)(.02306) = .0123738`.

**F7** (90; model: the last two thirds of `first_column_ge` ✔, SixSphere/FirstColumn.lean). Formula (1), for any `z` continuous on the sphere.
```lean
theorem seventh_excess_ge (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (N : (𝔼 6) →L[ℝ] 𝔼 k) (w₀ : 𝔼 k) (a : 𝔼 6) (χ₀ : ℝ)
    {b : 𝔼 k} (hb : ‖b‖ = 1) (hNb : ∀ v, ⟪N v, b⟫ = 0) {S : ℝ} (hS : S = ∑ i, ‖N (EuclideanSpace.single i 1)‖ ^ 2)
    (hNa : ∀ v : 𝔼 6, ‖v‖ ^ 2 ≤ ‖a‖ ^ 2 → 4 * ‖N v‖ ^ 2 ≤ 0.13 ^ 2) {z : (𝔼 6) → ℝ} (hz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => z ξ) :
    5 / 3 * (∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ ∂μ)
      + (∫ ξ, ⟪u ξ, b⟫ ^ 2 * (12.5 * ⟪N ξ, w₀⟫ - 12 * (χ₀ + ⟪ξ, a⟫) * ⟪ξ, a⟫ - 37 / 4 * (χ₀ + ⟪ξ, a⟫) ^ 2) ∂μ)
      + (∫ ξ, (6 * (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ * z ξ) - 3 * z ξ ^ 2) ∂μ) + 12 * (∫ ξ, ⟪u ξ, N ξ⟫ * (⟪u ξ, b⟫ * z ξ) ∂μ)
      + (6.25 * ‖w₀‖ ^ 2 - 2 / 3 * ‖a‖ ^ 2 - 23 / 4 * S - 0.13) * (∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂μ)
      - 12.5 * ⟪w₀, b⟫ * (∫ ξ, ⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ ∂μ)
    ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ)
        - scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
```
`column_excess_ge` ✔ with `(lam := 4/3) (r' := 23/4) (b' := 5/3)` (`9/(4/3)-1 = 23/4` by `norm_num`), `integral_gradNormSq_linear_mul_height` ✔ .2. Pointwise, with `w = Nξ + (6χ/12)•u`: `12‖w‖²y² ≥ 12(p+χ/2) y z - 3z²` from `0 ≤ ‖(2y)•w - z•u‖²·3`
(expand: `12y²‖w‖² - 12yz⟪u,w⟫ + 3z²`); `-(2/3)(‖a‖²-f²) ≥ -(2/3)‖a‖²`; `2⟪u,N(a-f•ξ)⟫ ≤ .13` from `hNa` (`‖a-f•ξ‖² = ‖a‖²-f²`), `abs_real_inner_le_norm`, `abs_le_of_sq_le_sq`. Integrate the difference (`integral_nonneg`), splitting as in `first_column_ge` (`iT, j4`).
Before `ring`: `generalize` the vector norm `‖w‖²`, the inner products and `6.25 + 23/4`-fractions; prove `36/(6.25+23/4) = 3`, `6*χ/(6.25+23/4) = χ/2` by `norm_num`/`ring` first.

**F8** (75) → B3, B9, C4. Formula (2). For `hs : QuadraticSplit y β T h`, `hy` smooth, `h1 : ∀ v, ∫⟪ξ,v⟫*y ξ = 0`, `a g₀ : 𝔼 6`, `χ₀ : ℝ`:
 * **F8a** (35) `theorem QuadraticSplit.linear_integrals (hs) (v : 𝔼 6) : (∫ ⟪ξ,v⟫*y ξ^2 = 2*(∫ ⟪ξ,v⟫*(⟪ξ,Tξ⟫*h ξ)) + ∫ ⟪ξ,v⟫*h ξ^2) ∧ (∫ ⟪ξ,v⟫*(y ξ*h ξ) = (∫ ⟪ξ,v⟫*(⟪ξ,Tξ⟫*h ξ)) + ∫ ⟪ξ,v⟫*h ξ^2) ∧ (∫ ⟪ξ,v⟫*(y ξ*(β+⟪ξ,Tξ⟫)) = ∫ ⟪ξ,v⟫*(⟪ξ,Tξ⟫*h ξ)) ∧ |∫ ⟪ξ,v⟫*h ξ^2| ≤ ‖v‖*∫ h ξ^2`
   (`hs.eq`; `∫⟪ξ,v⟫ = ∫⟪ξ,v⟫q = ∫⟪ξ,v⟫q² = 0` by `sphere_integral_eq_zero_of_odd`; `∫⟪ξ,v⟫h = 0` = `rest_one`; `|⟪ξ,v⟫| ≤ ‖v‖`).
 * **F8b** (60) `theorem product_part_ge`: with `J = ∫⟪ξ,a⟫*(q*h)`, `J5 = ∫⟪ξ,a⟫*h²`, `J' = ∫⟪ξ,g₀⟫*(q*h)`, `J5' = ∫⟪ξ,g₀⟫*h²`, `Q, R` as above:
```
169/12*χ₀^2*(β^2+Q+R) - 70/3*χ₀^2*β^2 + 50/3*χ₀^2*R + χ₀*(197/3*J+99/2*J5) + 25*J' + 25/2*J5' + 6*J + 6*χ₀*(β^2+Q) - 3*(β^2+Q) - 40/9*‖a‖^2*(β^2+Q+R)
 ≤ 5/3*∫ gradNormSq (homExt fun ζ => (χ₀+⟪ζ,a⟫)*y ζ) + ∫ y^2*(12.5*⟪ξ,g₀⟫ - 12*(χ₀+⟪ξ,a⟫)*⟪ξ,a⟫ - 37/4*(χ₀+⟪ξ,a⟫)^2) + ∫ (6*(χ₀+⟪ξ,a⟫)*(y*(β+q)) - 3*(β+q)^2)
```
   With `Φ = ∫fy² = 2J+J5`, `F₂ = ∫f²y² ≥ 0`: `∫(χy)² = χ₀²Y+2χ₀Φ+F₂`, `∫χyh = χ₀R+J+J5` (`∫yh = R`), second integral `= 12.5(2J'+J5') - 12(χ₀Φ+F₂) - (37/4)∫(χy)²`, third `= 6χ₀(β²+Q)+6J-3(β²+Q)`. C4 times `5/3`. `linarith` with `F₂ ≥ 0` (coefficient `169/12-12 = 25/12`).

**F9** (100) → everything. The omitted column.
```lean
theorem seventh_column_ge (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {N : (𝔼 6) →L[ℝ] 𝔼 k} {w₀ : 𝔼 k} {a : 𝔼 6} {χ₀ σ Z : ℝ}
    {b : 𝔼 k} (hb : ‖b‖ = 1) (hNb : ∀ v, ⟪N v, b⟫ = 0) (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ} (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0)
    (hc0 : ∀ i, 0.086 ≤ c i ∧ c i ≤ 0.6326) (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669) (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hσ2 : 0.976944 ≤ σ ^ 2) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂μ = 0.6 * σ) (hres : ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂μ ≤ 0.02306)
    (ha : ‖a‖ ^ 2 ≤ 0.006624) (hw : ‖w₀‖ ^ 2 ≤ 0.00865) (haw : 46 / 9 * ‖a‖ ^ 2 ≤ 6.25 * ‖w₀‖ ^ 2)
    (hwb : ⟪w₀, b⟫ = 1.55 / σ * ⟪sphereAverage u, b⟫) (hwu : ⟪sphereAverage u, w₀⟫ ≤ 0.0056 * σ)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 0.16) (hχ : 1 + 0.23 * Z ≤ χ₀)
    (hmean : ∀ T h G H, QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) ⟪sphereAverage u, b⟫ T h → 0 ≤ G → 0 ≤ H → G ^ 2 = ∫ ξ, ⟪ξ, T ξ⟫ ^ 2 ∂μ →
      H ^ 2 = ∫ ξ, h ξ ^ 2 ∂μ → 36 * ⟪sphereAverage u, b⟫ ^ 2 ≤ Z * (3.276 * G + 9.896 * H) ^ 2) :
    scalarJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫)
      ≤ shiftedJacobiForm 6.25 u (fun ξ => ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ • b - ⟪u ξ, b⟫ • columnField u N w₀ a χ₀ ξ)
```
 1. `β := ⟪ū,b⟫ = ∫y` (first lines `hy0` of `linear_mul_height_gap`), `h1` from `sphere_integral_inner_mul_inner`, `hb1`. `obtain ⟨T, h, hs⟩ := exists_quadraticSplit …`. `G := √Q`, `H := √R`.
 2. F7 with `z ζ = β + ⟪ζ,Tζ⟫`, `S = ∑‖N single‖² = ∑ c i` (`sum_normSq_apply_orthonormalBasis` ✔, LinearAlgebra/OrthonormalTrace), `hNa`: `‖Nv‖² ≤ .6326‖v‖²` (F1), `4·.6326·.006624 = .01676137 ≤ .0169`.
 3. F8b with `g₀ = N.adjoint w₀` (`⟪Nξ,w₀⟫ = ⟪ξ,g₀⟫`, `ContinuousLinearMap.adjoint_inner_right`). `‖g₀‖² ≤ .6326‖w₀‖²` (as in `normSq_normalizedHarmonic_adjoint_le` ✔).
 4. `∫p y z = ∫p z² + ∫p(h z)` (`I1`, `I2`; F4, F5; `.9884 ≤ σ` from `hσ2`). 5. F6, `E := 19.375/σ*E₁`, `M := 19.375/σ*(χ₀-.6σ-⟪ū,w₀⟫)*β²`; `E² ≤ (375.390625/.976944)(.0124)(G²+H²) ≤ 4.8(G²+H²)`; `M ≥ 19.375(χ₀-.6056)β²` because `χ₀/σ ≥ χ₀` and `⟪ū,w₀⟫/σ ≤ .0056`.
 6. `|J| ≤ .0375GH`: B9, `(7/33)(.006624) = .00140509 ≤ .0375²`; `|J'| ≤ .0341GH`: `(7/33)(.6326)(.00865) = .00116073 ≤ .0341²`; `|J5| ≤ .0815H²`, `|J5'| ≤ .074H²`: F8a, `.006624 ≤ .0815²`, `.6326·.00865 = .00547199 ≤ .074²`.
 7. E4 with `S = ∑ c i`. The left side of F7 is (after F8b) `≥` E4's expression `+ (6.25‖w₀‖²-(46/9)‖a‖²)Y`; `Y ≥ 0`, haw; `linarith` after rewriting `Q = G²`, `R = H²` and `12.5*⟪w₀,b⟫*(…) = 19.375/σ*β*(…)`.
 To keep `linarith` small, first state E4's instance with `set`/`generalize` for the eight integrals.

### G `SixSphere/SevenColumns.lean`

**G1** (15) `theorem finrank_range_firstHarmonic_le (u : (𝔼 6) → 𝔼 k) : Module.finrank ℝ ↥(firstHarmonic u).range ≤ 7` — `h2` in `finrank_harmonic_range_le` ✔ (EightColumns).

**Target** (140; copy the frame of `firstTest_trace_nonneg` ✔ in SixSphere/EightColumns.lean)
 1. Unfold `h1, h13.mean_lt, h17` with `simp only [SixScalars.Z₀, SixScalars.w, sixScalars] at …`. `s > .976944` from `(1-s)/s < .0236` (`div_lt_iff₀`; `.976944·1.0236 < 1`). `σ := √s`, `σ² = s`, `σ ≤ 1`. `Z := (t+6B)/s`.
 2. `energy_splitting hu.toIsSmoothLink` ✔ (SixSphere/InitialBounds) `.2.1`: `8(1-B-s) ≤ E-6(1-B) = t+6B`. `sphere_pythagoras 6 u` ✔ and `∫‖u‖² = 1` (`sphere_integral_normSq_one` ✔): `∫‖linkResidual‖² = 1-B-s ≤ .023056`.
 3. `normalized_frame hF hs` ✔ (`P2/NormalizedFrame.lean`): `hV`, `∑ x = 7`. E2, E3. `(sourceDiag e m) (e i) = m i • e i`: `sourceDiag_apply_basis` ✔ (SixSphere/MatchedTest). So `N (e i) = (.6+p_i) • V (e i)`, `hN` with `c i = (.6+τ(1/x i-1))² x i`.
 4. `∫⟪u,Nξ⟫ = (∑⟪A e_i, N e_i⟫)/7` (`integral_inner_clm hu.toIsSmoothLink hu.harmonic N e` ✔ .1) `= σ(∑(.6+p_i)x_i)/7 = .6σ` (E3 last).
 5. `exists_basis_perp (m := k - 6) (firstHarmonic u).range` ✔ (SixSphere/FirstColumn), G1; `testField_eq_columnField` ✔, `contDiffOn_columnField` ✔, `reducedTrace_nonneg_of_omitted` ✔ (`J.card = k - 6`: `Nat.cast_sub`, `(sevenTest τ x).r = 6`). `(testMatrix u e _).adjoint (b α) = 0` as there.
 6. For each `α`: F9 with `w₀ = (1.55/σ) • ū`, `a = (1:ℝ) • V.adjoint ū`: `‖a‖² ≤ x 0 * B ≤ 1.84B` (`normSq_normalizedHarmonic_adjoint_le` ✔, `x 0 < 1.84`), `B < .0036 s ≤ .0036`; `‖w₀‖² = 2.4025 B/s ≤ .008649`; haw: `(46/9)1.84B ≤ 15.015625 B ≤ 15.015625 B/s`;
    `⟪ū,w₀⟫ = 1.55B/σ ≤ .0056σ`. `hχ`: E1, and `(sevenTest τ x).χ₀ (sixScalars u x) = (13.5s+58.125B)/((13.5-4t)σ)` by `simp only [TestCoeffs.χ₀, C₁, Pc, Dp, Dc, sevenTest, sixScalars]`, `congr 1 <;> ring`.
 7. `hmean`: D8, divide by `s`: `36β² ≤ ((t+6B)/s)(…)²` (`E - 6(1-B) = t+6B`).
 `hShift 6 = 6.25` by `norm_num [hShift]`.

## 5. Numerical checks (`p2/py/II.6/`, run `sh run.sh <file>`; every script < 20 s)

* `idt.py` (exact fractions, random symmetric trace-free `T`, random harmonic polynomials of degree 2–4, 12 cases): `moment`, B3, B4, B5, B6, the norm `(|v|²G²+(4/81)|Tv|²)/11` of the cubic part, D3 (identity and inequality `≤ (17/2)𝓔`), `a_i = -10∫ρ⟨ξ,v⟩q`. All exact.
* `idt2.py` (exact): `∫g`, C3, F8a, the identity behind (2) including `(25/12)F₂`, C2 for `g = χy`, B8, and the decomposition `6σβ = ∑…` of 2.5 for a random polynomial map `u`. `d7.py` (exact): D6 for all `i`, F2; the total bound of D8 with `x = (.161,1.14,…)`, zonal `T` and `ρ_i` adapted to `q`: ratio `≤ .25`, low part alone `≤ .67`.
* `consts.py` (fractions): all numbers in F3–F9, E2, E3 with their slacks. Tightest: `J 1.40509e-3 ≤ 1.40625e-3`, `J' 1.16073e-3 ≤ 1.16281e-3`, `a_i 10.72840 ≤ 10.73218`, `b_i 97.920 ≤ 97.9308`, `T_p .0078969 ≤ .0079`, `√s .9884² = .97693456 ≤ .976944`, `∑1/x_i 11.51514 ≤ 11.52`, `E² 4.754 ≤ 4.8`.
  E1 on a grid of `(P,B,a)`: `min Ex/P = .0517`; `chiid.py` checks the identities of E1, E2, E3 exactly.
* `final.py`, `cert.py`, `cert2.py` (fractions): the numbers `B2, B1, B0, N0, N1` and both certificates of E4. Margin: after eliminating `b` and `G` the coefficient of `H²` in `P1` is `.46` (of `8.12`); in `P0` it is `4.83`. Random search over the admissible region
  (`4·10⁵` points, `Z ≤ .16`, `|β|` up to its bound, `χ₀ ≥ 1+.23Z`, worst signs): minimum of E4's expression divided by `G²+H²` is `+.2196`, at `Z=.16`, `H/G ≈ .83`, `|β|/G ≈ .76`.
* If somebody needs more room: (i) `x_i ≥ .307` for `τ = .0475` gives `S ≤ 2.52464` and doubles the margin; (ii) `χ₀ ≥ 1+.23Z+2.0 B/s` is true (`chi2.py`) and adds about `.3(G²+H²)` at the worst point.
* `paper.py`: constants of the paper; 31 of 31 hold: (E.21), `U_n, V_n`, (E.23), `T_f`, 2.49, 1.43, 9.87, `∫g⁴`, `∫g³`, .82, .64, 8.90, 4.87, the discriminant (`323.6 < 360.9`), `r⁴+6r²+8.84r+5.86 ≤ 8(1+r²)²`, `χ₀ < 1.067`.

## 6. Risks and differences from the paper

1. `h` in `QuadraticSplit` is a function; the shift is the number `6.25`. `q` of the paper's (E.8) is `⟪u, columnField …⟫`; `q` here is `⟪ξ,Tξ⟫`.
2. The constants in E4 are tied together; a prover who changes one must rerun `cert2.py`. The hypotheses of F9 have exactly the strength of E4.
3. `testField` has `(T.c/√s) • ū` and `T.ℓ * ⟪V ξ, ū⟫`; `testField_eq_columnField` turns it into `a = T.ℓ • V.adjoint ū`. `reducedTrace` subtracts `(k - r)` scalar forms with `r = 6`, so `J.card = k - 6`.
4. General-`d` lemmas need `(d := 6)`; `EuclideanSpace ℝ (Fin 7)` and `𝔼 6` are defeq but not syntactically equal: state F, G lemmas with `𝔼 6` and use `show`/`change` in the target as `EightColumns.lean` does. Casts `((6:ℕ):ℝ)+1 = 7`: `push_cast; norm_num`.
5. `sphereMul`/`Lp` appear only in B7, B8; keep the computation abstract (time-outs).
6. Integrability: every integrand is continuous on the sphere: `integrable_sphere_of_continuous 6 _ (…)`. Give explicit lambdas before `rw [integral_add …]`. For derivative terms use continuity of `conformalField`.
7. `norm_num` with decimals like `0.13 ^ 2`, `5.197 ^ 2` is fine; `linarith` accepts decimals. In E4 avoid `nlinarith`: give the squares and products and use `linarith`.
8. The other plans: B1, B7, C1, D5 are not in the lists of II.B.*, II.3, II.5 (grep on 23 Dec); `normalized_frame` and `fderiv_homExt_of_differentiableAt` already exist in `lib/P2`. II.5 has its own gap lemma with parity; it does not replace C2 (there the mean vanishes).
