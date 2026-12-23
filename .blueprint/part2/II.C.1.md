# Plan II.C.1 — `inverseMomentConstant_table` (main.tex 3447–3571)

Target: `HarmonicMap/SixSphere/LengthMoments.lean`, first theorem (statement fixed, true). Definitions: `Defs/SixSphereMoments.lean`.
A first prover has written a complete reduction in `w2/LengthRatio.lean`, `w2/InverseMoments.lean` (compiled; six rows, `isInverseMomentConstant_of`). It uses the Gamma
quotient `R(k)` and seven unproved facts, three of them monotonicity and convexity of `R`. **Do not prove those.** Replace `R(kVal x i)` by the numbers of section 4. No Gamma
functions and no Gaussian integrals are needed. All statements below were checked numerically (`py/II.C.1/check.py`).

Notation: `s(ξ) = ∑ x_k ξ_k² = firstLength x ξ ^ 2 ≥ 0`, `∫` over the sphere of `𝔼 6` for `sphereMeasure`, `d = spread x`, `μ_i = (7 + 2 x_i)/9`,
`J t = ∏ k, (1 + x_k t)^(-1/2)` (write it as `(√(∏ k, (1 + x k * t)))⁻¹`), `Z_i t = J t / (1 + x_i t)`; `m` is a real number `> 2`.

## 1. Laplace formulas (file `LengthLaplace`, final place `HarmonicMap/SixSphere/LengthLaplace.lean`)

Input: one-coordinate integration by parts on the sphere. For smooth `F` near the values of `s`: `∫ [(1 - 7 ξ_i²) F(s) + 2 ξ_i² (x_i - s) F'(s)] = 0`. It is lemma B6 (`zeroMean_coord_ibp`) of
`plans/II.C.2.md`, written by the prover of II.C.2 in `P2/PowerForm.lean` (`powerForm x 1 ξ = s`). If it is not there yet, state it in a stub and go on. The version with a second coordinate
(`g(y) = y_j y_i² F(s(y))`, direction `e_j`): `∫ [(ξ_i² (1 + 2 δ_ij) - 9 ξ_i² ξ_j²) F(s) + 2 ξ_i² ξ_j² (x_j - s) F'(s)] = 0` (check: `D(homExt g)(ξ)e_j = ∂_j g - ξ_j ⟨∇g, ξ⟩`, `g` has degree 3 apart from `F`).
* **L0'** `F(s) = (1 + t s)^(-7/2)`, `F' = -(7/2) t (1 + t s)^(-9/2)`, `t ≥ 0`: `∫ (1+ts)^(-7/2) = 7 (1 + x_i t) ∫ ξ_i² (1+ts)^(-9/2)`. Pointwise: `(1+ts) + t x_i - t s = 1 + t x_i`.
* **L0** `I t := ∫ (1+ts)^(-7/2) = J t`: `I 0 = 1`; `I' t = -(7/2) ∫ s (1+ts)^(-9/2) = -(1/2) I t ∑ x_k/(1 + x_k t)` by L0' (derivative under the integral: `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, everything is bounded on compact `t`-intervals);
 so `(I t)² ∏ (1 + x_k t)` has derivative 0 on `[0, ∞)`. (Work on `t > -ε` or with one-sided derivatives, or avoid the point 0: constancy on `(0,∞)` and continuity at 0.)
* **L1** `7 ∫ ξ_i² (1+ts)^(-9/2) = Z_i t`.
* **L2** `F(s) = (1+ts)^(-9/2)`: `63 ∫ ξ_i² ξ_j² (1+ts)^(-11/2) = (1 + 2 δ_ij) J t / ((1 + x_i t)(1 + x_j t))`.
Use `Real.rpow` with exponents `-(7/2)` etc., or `(√(1+ts))⁻¹ ^ 7`; choose what makes derivatives and the `t`-integrals easiest.

## 2. Integration in `t` (same file)

For `r > 0`: `∫_0^∞ (1 + t r)^(-9/2) dt = 2/(7r)`, `∫_0^∞ t^(-1/2) (1 + t r)^(-9/2) dt = (32/35) r^(-1/2)`, `∫_0^∞ (1 + t r)^(-11/2) dt = 2/(9 r)`.
(`integral_Ioi_of_hasDerivAt_of_tendsto`; for `t^(-1/2)` the antiderivative with `v = √(t/(1+t))` is `2 (v - v³ + 3v⁵/5 - v⁷/7)`, value `2 · 16/35 = 32/35`; scaling `integral_comp_mul_left_Ioi`.)
Three entries of `x` are positive when `d ≤ 1.35`, `∑ x = 7` (if at most two were positive, `∑ x² ≥ 49/2`, `d ≥ 5/2`). Hence `J t ≤ C (1+t)^(-3/2)`, and `Z_i`, `t^(-1/2) Z_i`, `J/((1+x_i t)(1+x_j t))` are integrable on `(0,∞)`.
Tonelli (`integral_integral_swap` after `integrable_prod_iff'`, or `lintegral_lintegral_swap`; the integrands are `≥ 0`), and `s ≠ 0` almost everywhere (lemma D5 of `plans/II.B.45.md`, in `P2/AxisIntegrals.lean` when it is ready, or from finiteness):
* **C1** `lengthChi x i = (7/2) ∫_0^∞ Z_i`, **C2** `lengthGamma x i = (35/32) ∫_0^∞ t^(-1/2) Z_i > 0`, **C3** `lengthNu x i j = (9/2) ∫_0^∞ J/((1+x_i t)(1+x_j t))` for `i ≠ j`,
 and `N_i := (9/2) ∫_0^∞ J/(1+x_i t)²` (define `N_i` by this integral; the sphere integral `21 ∫ ξ_i⁴/φ²` is not needed). The value of `ξ_i²/φ²` at `φ = 0` is `0`; that set has measure zero.

## 3. Comparisons (file `LengthComparison`, final place `HarmonicMap/SixSphere/LengthComparison.lean`)

* **(a)** `1 ≤ μ_i (lengthGamma x i)²`: lemma D7a of `plans/II.B.45.md` (another prover, `P2/AxisIntegrals.lean`). Proof: `ξ_i²/φ ≥ ξ_i² ((3/2) l - (1/2) l³ φ²)` a.e., `l = μ_i^(-1/2)`, `7∫ξ_i² φ² = μ_i`.
* **(b)** Reverse Hölder. Let `w` be the nine numbers `x_1, …, x_7, x_i, x_i`, `S_p(t) = ∑ (w_j/(1 + w_j t))^p`. `Z_i' = -(1/2) S_1 Z_i`, `S_p' = -p S_{p+1}`. `(S_1²/S_2)' = 2 S_1 (S_1 S_3 - S_2²)/S_2² ≥ 0` (Cauchy), so
 `S_1(t)² ≥ k_i S_2(t)`, `k_i = (7+2x_i)²/(7(1+d)+2x_i²) = S_1(0)²/S_2(0)`. For `0 < m ≤ k_i` the function `G = Z_i^(-2/m)` has `G'' = G (S_1² - m S_2)/m² ≥ 0`, `G(0) = 1`: convex on `[0,∞)`.
 Single crossing: for `b > 0` put `Z⁰ t = (1 + b t)^(-m/2)`. If `G(t₀) = 1 + b t₀` for some `t₀ > 0`, then `G ≤ 1 + bt` on `[0,t₀]` and `≥` after, so `(Z_i - Z⁰)(√t - √t₀) ≤ 0` for all `t > 0`; if there is no such `t₀`, then `Z_i - Z⁰` has a constant strict sign on `(0,∞)`.
 Let `A = ∫ t^(-1/2) Z_i`, `B = ∫ t^(-1/2) (1+t)^(-m/2)` (finite, `m > 1`), `b = (B/A)²`; then `∫ t^(-1/2)(Z_i - Z⁰) = 0`, the second case is impossible, and `∫ (Z_i - Z⁰) = ∫ t^(-1/2) (Z_i - Z⁰)(√t - √t₀) ≤ 0`. So for `m > 2`
 `∫ Z_i ≤ 2/(b(m-2)) = 2A²/((m-2)B²)`, that is **`lengthChi x i ≤ (7168/1225)/((m-2) B²) · (lengthGamma x i)²` for `2 < m ≤ k_i`, and also with any `0 < B' ≤ B` in place of `B`.**
* **(c)** `lengthNu x i j ≤ (l N_i + N_j / l)/2` for every `l > 0`, `i ≠ j` (`1/(AB) ≤ (l/A² + 1/(l B²))/2`), hence `lengthNu x i j ≤ √N_i √N_j`.
* **(d)** `N_i μ_i ≤ b(x_i) lengthChi x i`, `b(x) = (49 + 42x + 8x²)/(49 + 50x)` (`bVal`). `P t = (1 + μ_i t)^(-9/2)`. `Z_i/P` is nondecreasing: `(log)' = -(1/2) S_1 + (9/2) μ_i/(1+μ_i t) ≥ 0` by concavity of `w ↦ w/(1+wt)` (nine numbers with mean `μ_i`;
 tangent line `w/(1+wt) ≤ μ/(1+μt) + (w-μ)/(1+μt)²`). `h t = 1/(1+x_i t)` is nonincreasing. Chebyshev for the measure `P dt`: `(∫ Z_i h)(∫ P) ≤ (∫ Z_i)(∫ h P)` (integrate `(ρ(t)-ρ(t'))(h(t)-h(t')) ≤ 0`, or, simpler,
 choose `t₀` with `h(t₀) = ∫hP/∫P` (h is continuous with range `(0,1]`) and integrate `(ρ(t) - ρ(t₀))(h(t) - h(t₀)) P ≤ 0`). `∫ P = 2/(7μ)`.
 With `T = μt/(1+μt)`, `r = x_i/μ`: `h = 1 - rT/(1+(r-1)T)`, `T/(1+(r-1)T) ≥ 2λT - λ²(T + (r-1)T²)` with `λ = (2/9)/(2/9 + (r-1) 8/99)`; `∫TP/∫P = 2/9`, `∫T²P/∫P = 8/99`. Result `∫hP/∫P ≤ 1 - (22/9) r/(7+4r) = 7(7+4x)/(49+50x)`,
 and `(9/2)·(2/7)·μ·7(7+4x)/(49+50x) = b(x)`.
 With (a): `N_i ≤ b(x_i) lengthChi x i (lengthGamma x i)²`.

## 4. The table (file `InverseMoments`, final place `HarmonicMap/SixSphere/InverseMoments.lean`; then the target replaces the `sorry` in `LengthMoments.lean`)

One-dimensional integrals: with `v = √(t/(1+t))`, `∫ t^(-1/2)(1+t)^(-m/2) dt = 2∫_0^1 (1-v²)^((m-3)/2) dv`. Needed lower bounds `B'` for `B(m)` and the resulting factor `R = (7168/1225)/((m-2)B'²)`:

| m | B' | R | used for |
|---|---|---|---|
| `140/47` (`≤ 3`, so `(1+t)^(-m/2) ≥ (1+t)^(-3/2)`) | `B(3) = 2` | `≤ 1.4947` | `k_i ≥ 7/(1+d) ≥ 140/47` |
| `5` | `4/3` | `= 192/175` | `d ≤ .4` |
| `35/6` | `73π/192`: `(1+t)^(1/12) ≥ 1 + (1/12) t/(1+t)`, `B(6) = 3π/8`, `∫ t^(1/2) (1+t)^(-4) = π/16` | `≤ 1.0699` (`π > 3.1415`) | `d ≤ .2` |
| `6` | `3π/8` | `≤ 1.055` | row 5 |
| `7` | `16/15` | `= 36/35` | rows 5, 6 |

Rows `(C, s, η, c_inv)`: (.17, .759, .5, .099), (.10, .797, .098, .073), (.09, .84, **.0699, .0714**), (.082, .955, **.0699, .0665**), (.078, .9769, .055, .063), (.074, .9769, .029, .063). The bold values differ from `w2/InverseMoments.lean`, because
`R(35/6) ≤ 1.0699` is used instead of `1.063`; margins of the third condition `4.2e-4` and `6.2e-4`; `b ≤ 1.2` in row 3, `b ≤ 1.117` in row 4. The bounds `k_i ≥ m` in each row are proved in `w2/InverseMoments.lean` (`kVal_ge`, `kVal_ge_k0`), and `isInverseMomentConstant_of` needs only: `lengthChi x i ≤ R Γ_i²`, `N_i ≤ b_i R Γ_i⁴`, (c).

Sizes: section 1 250 lines, section 2 250, section 3 350, section 4 400 (mostly there). Split the files so that each compiles in less than a minute.
