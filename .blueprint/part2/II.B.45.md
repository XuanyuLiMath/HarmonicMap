> **UPDATE: target 2 (II.B.5) is COMPLETE.** Block F is proved in QuadraticLength.lean, LengthPairing.lean, WeightedMean.lean (`normSq_weightedEvenMean_le`), and AngularInverse.lean compiles without any stub or sorry.
> A prover of target 2 has NOTHING left to do: check that `sh lean.sh AngularInverse` compiles, report PROVEN, and stop.

> **STATUS 2026-12-25 (read this first).** Block D is FINISHED and assembled: AxisIntegrals, AxisIntegrability, AxisInequalities, AngularVariance, AxisCrossMoment, WeightedOddMoment, InverseDefect
> (`inverse_defect_bound`, `evenContractionMass_le_defect`), all compiled without sorry. `AngularInverse.lean` no longer uses Stub_DBlock; its ONLY open input is `energy_momentum_estimate` in Stub_LengthPairing.
> So for target 2 only block F is left: the file LengthPairing.lean with `energy_momentum_estimate` exactly as stated in Stub_LengthPairing. Do not re-assemble the Work_D files, do not edit the files above; replace the
> import of Stub_LengthPairing in AngularInverse.lean when LengthPairing.lean compiles.

# Plan II.B.45: `angular_energy_estimates` (II.B.4) and `angular_inverse_estimates` (II.B.5)

Nothing here was run in Lean. "exists" = I read the statement in the repository or in Mathlib. New names are proposals.

## 0. Verdict

* **Both statements are true exactly as written.** No hypothesis is missing and no constant fails.
* `angular_energy_estimates` uses neither `hharm` nor `hF` (the variance `d = spread x` cancels, only smoothness is used).
  Lean will report unused variables: rename them `_hharm`, `_hF` in that theorem (nobody passes them by name; log it in FILL.md).
  `angular_inverse_estimates` uses everything (`hharm` through `integral_inner_clm`).
* Departures from the paper, all checked in section 5:
  1. No derivative of `φ = |V|` in the spectral estimate. `|dφ|²` has a closed formula at EVERY point (also where `V ξ = 0`, where Lean's
     `fderiv` is 0 and the formula reads `0/0 - 0 = 0`), and `|d√(φ²+c)|² ≤ |dφ|²` everywhere. The limit `c → 0` is then only
     continuity of parametric integrals.
  2. (E.IA) is not needed. `ℐ` is an algebraic expression in `χ_i` (D8), and the only analytic input is one inequality for a pair of axes (D6).
  3. The first half of (E.EM2) does not use `γ_i - γ_7`, an ordering, or a frame. Green gives `16 ∫ φ P = ∫ ⟨Vξ, V∇P⟩/φ` for a degree-two
     harmonic `P`, and Cauchy–Schwarz gives `14 (∫ φ P)² ≤ (63/64) θ n`. The paper's constant is 1.
  4. `‖Π_{≥4} φ‖` is not used: `∫ φ R = -(1/2) ∫ (φ-1)² R` for `R ⟂` degrees ≤ 2.
  5. Integrability of `1/φ²` (three positive axes) comes from the rotation formula with `g(r) = 1/r`, not from Gaussian integrals.
* The Laplace formulas of the other prover are **not needed**. (They could replace D3–D6, but D6 needs Cauchy–Schwarz in `ξ`, not in `t`:
  Cauchy–Schwarz in `t` loses the factor `(32/35)² · 7/8 = .73`, so the Laplace route alone does not give the constant `1/18`.)

## 1. Targets (copied from the repository)

File `HarmonicMap/SixSphere/AngularEnergy.lean`, theorem `angular_energy_estimates`. With `D = sixHarmonics u x`, `t = linkEnergy u - 6`,
`s = firstHarmonicMass u`, `σ = sphereMeasure (𝔼 6)`, `V = normalizedHarmonic u`, `p = evenPart u`, `z = oddPart u`, `v = firstHarmonic u`:
1. `angularDefect u x + 18 * cubicTail u + 8 * ∫ ‖V ξ‖^2 * ‖p ξ‖^2 - 14 * ‖∫ ‖V ξ‖ • p ξ‖^2 ≤ t * D.deltaPhi`
2. `(∫ ‖z ξ - v ξ‖^2) / t ≤ D.R₀ * (1 - D.vStar) / 18`
3. `evenContractionMass u ≤ (∫ ‖z ξ - v ξ‖^2) / s`
4. `firstHarmonicMass (evenContraction u) / t ≤ 0.015 * D.Z₀ * D.R₀ * D.vStar * (1 - D.vStar)`

File `HarmonicMap/SixSphere/AngularInverse.lean`, theorem `angular_inverse_estimates` (extra hypothesis `hd : spread x ≤ 1.35`):
1. `√s / lengthMean x ≤ lengthWeight s x ∧ lengthWeight s x ≤ √(s * (1 + 2 * spread x / 9))`
2. for `C` with `IsInverseMomentConstant s x C`: `∫ ‖weightedOdd u ξ - lengthWeight s x • V ξ‖^2 ≤ s * C * (angularDefect u x + 18 * cubicTail u)`
   and `evenContractionMass u ≤ C * (angularDefect u x + 18 * cubicTail u)`
3. (E.PM) for unit `e₀`, real `a`; 4. the same for `L : 𝔼 6 →L[ℝ] 𝔼 k`, `a = 0`
5. `14 * ‖weightedEvenMean u‖^2 / t ≤ 1.2 * D.θ * D.q 2 + 21 * lengthVariance x 1 * D.U`

## 2. Dictionary and conventions

`𝔼 n = EuclideanSpace ℝ (Fin (n+1))`; `∂i P = MvPolynomial.pderiv i P`; "harmonic of degree j" = `P.IsHomogeneous j` and `∑ i, ∂i(∂i P) = 0`;
`P(ξ) = MvPolynomial.eval (fun i => ξ i) P`. All integrals are over `sphere (0 : 𝔼 6) 1` for `σ` (probability measure, instance exists).

| paper | Lean | formula used |
|---|---|---|
| `φ` | `‖V ξ‖`, or `firstLength x η` with `η = e.repr ξ` | `φ² = ∑ x_i c_i²`, `c_i = ⟪ξ, e i⟫` |
| `E, t, B` | `linkEnergy u`, `linkEnergy u - 6`, `‖sphereAverage u‖^2` | |
| `n_j` | `degreeMass u j = ∑ α, harmonicComponentSq 6 j (fun ξ => u ξ α)` | `q j = n_j / t` for `j ≠ 1` |
| `R₀`, `Z₀` | `1 + 6 * (B / t)`, `(t + 6 B) / s` | `t R₀ = t + 6B`, `Z₀ = (t/s) R₀` |
| `v_*` | `(8 * q 2 + 30 * U) / R₀`, `U = ∑' i, q (2 i + 4)` | `t R₀ v_* = 8 n_2 + 30 (∫‖p‖² - B - n_2)` |
| `m` | `spread x / (t / s)` | `m / s = spread x / t` |
| `k_e` | `(∫ |∇u|² (1 - φ²)) / t` | `t k_e = E - ∫ |∇u|² φ²` |
| `ℐ` | `angularDefect u x = spread x - ∫ gradNormSq (homExt fun η => ‖V η‖)` | `= 1 + d - (1/7) ∑ x_i² χ_i` |
| `ℱ` | `cubicTail u = ∫ ‖w‖² - firstHarmonicMass w`, `w = weightedOdd u` | `= ∫ ‖w - G ξ‖²`, `G = firstHarmonic w` |
| `Γ_i, χ_i, ν_ij` | `7 ∫ ξ_i²/φ`, `7 ∫ ξ_i²/φ²`, `63 ∫ ξ_i² ξ_j²/φ²` with `φ = firstLength x ξ` | standard coordinates |
| `θ` | `if q 2 = 0 then 0 else 1 - 11 M 2 / (4 q 2)` | `θ n_2 = n_2 - (11/4) ∫ (1-φ²)‖u_2‖²` |

Junk values. `ξ_i²/φ = 0` where `φ = 0`. For `x_i > 0` this is harmless (`φ = 0` forces `ξ_i = 0`). For `x_i = 0` one needs `φ ≠ 0` a.e. and integrability of
`1/φ²`; `hd` gives three positive axes. A pointwise inequality `1/φ ≥ ...` is FALSE at `φ = 0`; always keep the factor `ξ_i²` or use a.e.

Pointwise facts on the sphere, used throughout: `‖u ξ‖ = ‖u (-ξ)‖ = 1`, so `⟪p, z⟫ = 0`, `‖p‖² + ‖z‖² = 1`, `u = p + z`; `p(-ξ) = p ξ`, `z(-ξ) = -z ξ` for all `ξ`.

## 3. Mathematical argument

### 3.1 Target 1

**(1.1)** By the dictionary `t δ_φ = d - 6 + ∫ |∇u|² φ²`. After cancelling `d` the claim is
`18 ℱ + 8 ∫ φ²|p|² - 14 |∫ φ p|² ≤ ∫ |dφ|² + ∫ φ² |∇u|² - 6`.
For `c > 0` let `ψ = √(φ² + c)`, smooth. (a) `|d(ψu)|² = |dψ|² + ψ²|∇u|²` since `|u| = 1`, `u ⟂ du`. (b) `|dψ|² ≤ |dφ|²` at every point of the sphere.
(c) Gap by parity for the smooth map `ψp + ψz`: `∫ |d(ψu)|² - 6 ∫ ψ² ≥ 18 (∫ ψ²|z|² - ‖Π₁(ψz)‖²) + 8 ∫ ψ²|p|² - 14 |∫ ψ p|²`, because
`λ_0 - 6 = -6 = 8 - 14`, `λ_1 - 6 = 0`, `λ_j - 6 ≥ 18` for odd `j ≥ 3`, `≥ 8` for even `j ≥ 2`. (d) `c → 0`, with `∫ φ² = 1`.

**(1.2)** `n_0 = B`, `n_1 = s`, `∑ λ_j n_j = E`, `∑ n_j = 1`. So `t + 6B = ∑_{j≥2} (λ_j - 6) n_j` and
`t R₀ (1 - v_*) = ∑_{j≥2}(λ_j - 6) n_j - 8 n_2 - 30 ∑_{even ≥4} n_j ≥ 18 n_3 + 44 (Y - n_3) ≥ 18 Y`, `Y = ∫‖z - v‖² = ∑_{odd ≥ 3} n_j`.

**(1.3)** `√s V·p = v·p = (v - z)·p` as `z ⟂ p`; `|p| ≤ 1`.

**(1.4)** Put `W_α = z_α - v_α`, `P_α = p_α - ū_α`. For a unit vector `b`:
`√s ∫ (V·p) ⟪ξ,b⟫ = -∑_α ∫ W_α ⟪ξ,b⟫ P_α`. Indeed `(z - v)·(p - ū) = -v·p - (z - v)·ū` and `∫ ⟪ξ,b⟫ (z - v) = 0`.
In `L²` let `m = sphereMul 6 b`, `w = W_α` (orthogonal to degree 1), `P = P_α`, `w₃ = Π₃ w`, `w' = w - w₃`, `P₂ = Π₂ P`, `P' = P - P₂`.
`m w₃ = r + q` (`r` degree 4, `q` degree 2). Then `⟪w, mP⟫ = ⟪q,P₂⟫ + ⟪r,P'⟫ + ⟪w', mP'⟫`: the term `⟪w', mP₂⟫` vanishes because `mP₂` has degrees 3 and 1.
Norms: `‖q‖² ≤ (7/33)‖w₃‖²`, `‖r‖² ≤ (32/143)‖w₃‖²`, `‖m‖ ≤ 1`. Hence, with `a = ‖P₂‖`, `β = ‖P'‖`, `ω = ‖w₃‖`, `ω' = ‖w'‖`,
`⟪w,mP⟫² ≤ (18 ω² + 44 ω'²) · (3/1400)(8a² + 30β²)`. Sum over `α` by Cauchy–Schwarz:
`s (∫ (V·p)⟪ξ,b⟫)² ≤ [18 n_3 + 44 (Y - n_3)] · (3/1400) [8 n_2 + 30 (∫‖p‖² - B - n_2)] ≤ (3/1400) (tR₀(1-v_*)) (tR₀v_*)`.
With `b` along `y = ∫ (V·p) ξ` this bounds `s‖y‖²`, and `firstHarmonicMass (V·p) = 7‖y‖²`. Divide by `s t`: `7·3/1400 = .015` and `Z₀ = (t/s) R₀`.

### 3.2 Target 2

**Rotation formula.** `q(ξ) = ∑ x_k ξ_k²`, `i ≠ j`, `c > 0`: `∫ (ξ_i² - ξ_j²) g(q+c) = 2 (x_i - x_j) ∫ ξ_i² ξ_j² g'(q+c)`. It is `∫ (ξ_i∂_j - ξ_j∂_i) F = 0` for `F = ξ_i ξ_j g(q+c)`.

**Integrability.** Let `x_0, x_1, x_2 > 0`, `x_j = 0`, `g(r) = 1/r`. Sum the formula over `i = 0,1,2`:
`3 ∫ ξ_j²/(q+c) = ∑_{i<3} ∫ ξ_i²/(q+c) + 2 ∫ (∑_{i<3} x_i ξ_i²) ξ_j²/(q+c)² ≤ ∑_{i<3} 1/x_i + 2 ∫ ξ_j²/(q+c)`. So `∫ ξ_j²/(q+c) ≤ ∑_{i<3} 1/x_i` for every `c`; Fatou.
For `x_j > 0`, `ξ_j²/q ≤ 1/x_j`.

**Pair inequality (D6).** For `x_i, x_j > 0`: `0 ≤ (x_i - x_j)(χ_j - χ_i)` and `(Γ_i - Γ_j)² ≤ (ν_ij/18) (x_i - x_j)(χ_j - χ_i)`.
Proof for `c > 0`: with `R = ∫ ξ_i²ξ_j² (q+c)^{-3/2}`, `Q = ∫ ξ_i²ξ_j² (q+c)^{-2}`, `N = ∫ ξ_i²ξ_j² (q+c)^{-1}` the rotation formula gives
`∫(ξ_i²-ξ_j²)(q+c)^{-1/2} = -(x_i-x_j) R` and `∫(ξ_i²-ξ_j²)(q+c)^{-1} = -2(x_i-x_j) Q`; `R² ≤ N Q`. Then `c → 0` by dominated convergence with constant bounds.

**Weights.** `μ = ∑ x_i Γ_i/7`. Cauchy: `1 = (∑ x_i/7)² ≤ (∑ x_i/(7Γ_i)) (∑ x_iΓ_i/7)`. Tangent line: `2C³/y ≥ 3C² - y²` for `y > 0`, `C > 0`
(`(y-C)²(y+2C) ≥ 0`), integrated against `7ξ_i²` with `C² = μ_i = 7∫ξ_i²φ² = (7+2x_i)/9`, gives `√μ_i Γ_i ≥ 1`. Then
`(∑ x_i/(7Γ_i))² ≤ ∑ (x_i/7)/Γ_i² ≤ ∑ x_i(7+2x_i)/63 = 1 + 2d/9`.

**The defect.** `|dφ|² = ‖VᵗVξ‖²/φ² - φ²`, so `ℐ = 1 + d - (1/7)∑ x_i²χ_i`; with `∑ x_iχ_i = 7`, `∑ x_i = 7`, `∑ x_i² = 7(1+d)`:
`ℐ = (1/98) ∑_{i,j} x_i x_j (x_i - x_j)(χ_j - χ_i)`. Hence `ℐ ≥ 0`, and by D6 with `ν_ij ≤ 18 c (Γ_iΓ_j)²`:
`∑_i (x_i/7)(1/Γ_i - ḡ)² = (1/98)∑_{i,j} x_ix_j (1/Γ_i - 1/Γ_j)² ≤ c ℐ`, `ḡ = ∑ x_j/(7Γ_j)`.

**(E.ID).** `w = φ z`, `G = firstHarmonic w`, `f = w - Gξ`, `ℱ = ∫‖f‖²`, `h_i = c_i (φ⁻¹/Γ_i - 1)`. As `7∫c_i z = A e_i`, `z = φ⁻¹(Gξ + f)` a.e., `7∫c_ic_j/φ = Γ_i δ_ij`, `∫ c_i f = 0`:
`G e_i = Γ_i⁻¹ A e_i - 7 ∫ h_i f`. The `h_i` are orthogonal (flip `c_i`), `7∫h_i² = χ_i/Γ_i² - 1 ≤ η`, so by Bessel `7 ∑_i |∫ h_i f|² ≤ η ℱ`. So, with `T_i = (Γ_i⁻¹ - ḡ) A e_i`, `E_i = 7∫h_i f`, `a_* = √s ḡ`:
`∫‖w - a_*V‖² = ℱ + (1/7)∑‖T_i - E_i‖²`, `(1/7)∑‖T_i‖² ≤ s c ℐ`, `(1/7)∑‖E_i‖² ≤ η ℱ`; then D11. Second estimate: `a_* V·p = (a_*V - w)·p`, `|p| ≤ 1`, `a_*² ≥ s/μ² ≥ s`.

**(E.PM).** General `L`, `a`. `φ = ‖Lξ‖`, `g = ⟪L,z⟫`, `b = ⟪L,p⟫`, `P = ⟪p,e₀⟫`, `Z = ⟪z,e₀⟫`, `κ = ∫g`, `μ = ∫φ`, `κ' = κ - aμ`. The scalar on the left is
`∫ [(g - aφ - κ')(P - ⟪ū,e₀⟫) + bZ]` (odd terms `gZ`, `bP` integrate to 0; `∫(P - ⟪ū,e₀⟫) = 0`). Pointwise
`(bZ)² ≤ (‖p‖² - P²)(‖z‖²φ² - g²)`, so the integrand squared is `≤ [(P-⟪ū,e₀⟫)² + ‖p‖² - P²] · [(g-aφ-κ')² + ‖z‖²φ² - g²]`. The two integrals are
`∫‖p‖² - ⟪ū,e₀⟫²` and `∫‖aL - φz‖² - κ'²`. For `L = V`: `κ = ∫⟪V,u⟫ = √s`.

**(E.EM2).** For harmonic `P` of degree two, with `S = ⟪Lξ, L∇P(ξ)⟫`, `L∇P(ξ) = ∑_i ∂iP(ξ) L(e_i)` (standard basis): Green with `ψ = √(φ²+c)` gives
`14 ∫ Pψ + 2 ∫ Pφ²/ψ = ∫ S/ψ`, `|S/ψ| ≤ ‖L∇P‖`; as `φ²/ψ = ψ - c/ψ`, `0 ≤ c/ψ ≤ √c`: `16|∫Pψ| ≤ (∫‖L∇P‖²)^{1/2} + 2√c ∫|P|`. Limit: `256 (∫φP)² ≤ ∫‖L∇P‖²`.
Moments: `11 ∫ ξ_iξ_j P² = δ_ij ∫P² + (2/9) ∫ ∂iP ∂jP`, so for `L = V` (`∑‖V e_i‖² = 7`) `∫(1-φ²)P² = (4/11)∫P² - (2/99)∫‖V∇P‖²`.
Summing over components: `θ n_2 = (1/18) ∑_α ∫‖V∇P_α‖²`. Hence `14 ∑_α (∫φP_α)² ≤ (14·18/256) θ n_2 ≤ θ n_2`.
Rest `R_α = p_α - ū_α - P_α` is orthogonal to 1 and to degree two, and `φ² - 1` is harmonic of degree two, so `∫φR_α = -(1/2)∫((φ-1)² - mean) R_α`, `(∫φR_α)² ≤ (1/4) Var((φ-1)²) ∫R_α²`,
`∑∫R_α² = t U`. Finally `(a+b)² ≤ 1.2a² + 6b²`, `14·6/4 = 21`.

## 4. Lemmas

Opening lines for the new files as in `Sphere/CurrentOperator.lean` (`module`, `public import`, `open MeasureTheory Metric`, `open scoped ContDiff RealInnerProductSpace`, local notations `𝔼`, `𝓛`).
Useful existing tools for all: `integrable_sphere_of_continuous`, `integrable_sphere_of_continuousOn`, `continuous_sphere_restrict` (Calculus/HomExt.lean), `sq_integral_le_of_sq_le` (Analysis/IntegralCauchySchwarz.lean),
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` (Mathlib), `sphere_integral_eq_zero_of_odd` (Sphere/Moments.lean).

### 4.0 Shared block S (independent of everything; `Sphere/Isometry.lean`, `Sphere/ParityParts.lean`)

**S0** (15 lines)
```lean
theorem fderiv_homExt_of_differentiableAt {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : 𝔼 d → F} {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) (hf : DifferentiableAt ℝ f ξ) (v : 𝔼 d) :
    fderiv ℝ (homExt f) ξ v = fderiv ℝ f ξ (v - ⟪ξ, v⟫ • ξ)
```
`homExt f = f ∘ homExt (fun ζ => ζ)` is `rfl`; `homExt (fun ζ => ζ) ξ = ξ`; differentiable at `ξ` by `contDiffOn_homExt_clm (ContinuousLinearMap.id ℝ _)`; `fderiv_comp`; `conformalField_clm` (Calculus/LinearHomExt.lean) with `M = id`.

**S1** (45 lines, or 15 if done inside `Sphere/Moments.lean`). The facts exist there as PRIVATE theorems (`sphereIsoEquiv`, `measurePreserving_sphereMeasure_iso`, `reflCoord`). Cheapest: add the public corollaries at the end of `Moments.lean`
(forces a rebuild of its dependents once); otherwise copy the ~45 lines into the new file, keeping the TauCeti attribution comment.
```lean
theorem sphere_integral_comp_isometry {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (R : 𝔼 d ≃ₗᵢ[ℝ] 𝔼 d)
    (f : 𝔼 d → G) : ∫ ξ, f (R ξ) ∂(sphereMeasure (𝔼 d)) = ∫ ξ, f ξ ∂(sphereMeasure (𝔼 d))
theorem integrable_comp_isometry_iff (R : 𝔼 d ≃ₗᵢ[ℝ] 𝔼 d) (f : 𝔼 d → ℝ) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => f (R ξ)) (sphereMeasure (𝔼 d)) ↔ Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => f ξ) (sphereMeasure (𝔼 d))
theorem sphere_integral_eq_zero_of_flip (i : Fin (d + 1)) {f : 𝔼 d → ℝ}
    (hf : ∀ x y : 𝔼 d, y i = -x i → (∀ l, l ≠ i → y l = x l) → f y = -f x) : ∫ ξ, f ξ ∂(sphereMeasure (𝔼 d)) = 0
theorem sphere_integral_eq_zero_of_odd' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : 𝔼 d → G}
    (hf : ∀ x, f (-x) = -f x) : ∫ ξ, f ξ ∂(sphereMeasure (𝔼 d)) = 0
```
First two: `MeasurePreserving.integral_comp'` / `MeasurePreserving.integrable_comp_emb` for the measurable equivalence. Third: `R = reflCoord d i` as in `moment_offdiag`. Fourth: `R = LinearIsometryEquiv.neg ℝ`.
Use with a frame: `R = e.repr` (type `𝔼 6 ≃ₗᵢ[ℝ] 𝔼 6`), `(e.repr ξ) i = ⟪e i, ξ⟫` (`OrthonormalBasis.repr_apply_apply`).

**S2** (25) `theorem ae_coord_ne_zero (i : Fin (d + 1)) : ∀ᵐ ξ ∂(sphereMeasure (𝔼 d)), (ξ : 𝔼 d) i ≠ 0`
The bad set `N` is closed; `Measure.toSphere_apply'` gives `toSphere N = finrank * volume (Ioo 0 1 • (coe '' N))`, contained in the submodule `ker (EuclideanSpace.proj i) ≠ ⊤` (contains no `single i 1`), null by `Measure.addHaar_submodule`. `sphereMeasure` is a multiple of `toSphere`.

**S3** (30)
```lean
theorem harmonicProj_congr {j : ℕ} {f g : 𝔼 d → ℝ} (hf : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => f ξ) 2 (sphereMeasure (𝔼 d)))
    (hg : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) 2 (sphereMeasure (𝔼 d)))
    (h : ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.IsHomogeneous j → (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 →
      ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * f ξ ∂(sphereMeasure (𝔼 d))
        = ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g ξ ∂(sphereMeasure (𝔼 d))) :
    harmonicProj d j (fun ξ => f ξ) = harmonicProj d j (fun ξ => g ξ)
```
`δ` = difference, in `H_j` by `harmonicProj_mem`; take its polynomial (`exists_harmonicPoly_of_mem`); `⟪δ, δ⟫ = 0` by `inner_harmonicProj_eq_integral` twice (all in Sphere/CurrentOperator.lean, HarmonicPoly.lean).

**S4** (50) for `g` with `ContDiffOn ℝ ∞ (homExt g) {0}ᶜ`:
```lean
theorem harmonicComponentSq_evenPart (j : ℕ) : harmonicComponentSq d j (fun ξ => 1 / 2 * (g ξ + g (-ξ))) = if Even j then harmonicComponentSq d j g else 0
theorem harmonicComponentSq_oddPart (j : ℕ) : harmonicComponentSq d j (fun ξ => 1 / 2 * (g ξ - g (-ξ))) = if Even j then 0 else harmonicComponentSq d j g
```
`harmonicComponentSq_eq_normSq` + S3. `P(-ξ) = (-1)^j P(ξ)`: `MvPolynomial.IsHomogeneous.eval_smul` with `c = -1`. For `Even j`, `∫ P g_o = 0` (odd) hence `∫ P g_e = ∫ P g`; for odd `j` compare `g_e` with `0`. Also export the smoothness of `ξ ↦ g (-ξ)`: `homExt (fun ξ => g (-ξ)) x = homExt g (-x)`.

**S5** (25) for `j ≥ 2`: `harmonicComponentSq d j (fun ξ => g ξ - c - ⟪ξ, a⟫) = harmonicComponentSq d j g`. S3 with `∫ P c = 0` and `∫ P ⟪ξ,a⟫ = 0`: `harmonicPoly_integral_orthogonal` (Sphere/Parseval.lean) with the polynomials `C c` and `∑ a_i X_i` (or `exists_linear_mem` + `(sphere_harmonicLadder _).orthogonal`).

### 4.1 Block C, ladder norms (independent; `Analysis/LadderNorms.lean`, abstract Hilbert space, no `Lp`)

**C1** (55), `d ≥ 2`, in the setting of Analysis/HarmonicLadder.lean:
```lean
theorem HarmonicLadder.down_le {d : ℕ} (hd : 2 ≤ d) (hm : HarmonicLadder d H m) (l : ℕ) {φ p q : 𝓗} (hφ : φ ∈ H (l + 1)) (hp : p ∈ H (l + 2))
    (hq : q ∈ H l) (hpq : m φ = p + q) : ‖q‖ ^ 2 ≤ ((l : ℝ) + 1) * (l + d - 1) / ((2 * l + d - 1) * (2 * l + d + 1)) * ‖φ‖ ^ 2
theorem HarmonicLadder.up_le ... (same hypotheses) : ‖p‖ ^ 2 ≤ ((l : ℝ) + 2) * (l + d) / ((2 * l + d + 1) * (2 * l + d + 3)) * ‖φ‖ ^ 2
```
Induction on `l` for `down_le`; `up_le` follows from `hm.succ` + `parts_unique`: `(2l+d+3)‖p‖² = ‖φ‖² + (2l+d-1)‖q‖²` and `(l+1)(l+d-1) + (2l+d+1) = (l+2)(l+d)`. `down_le 0`: copy `down_one_le` (constant `1/(d+1)`).
Step: `m q = p' + q'`, `‖q‖² = ⟪φ, p'⟫`, `up_le` for `q`, `sq_le_of_adjoint` (copy `down_two_le`). For `d = 6`, `l = 2`: down `7/33`, up `32/143`. (If II.B.1 delivers this lemma, use that one.)

**C2** (70) with `[∀ j, (H j).HasOrthogonalProjection]`:
```lean
theorem HarmonicLadder.coupling_le (hm : HarmonicLadder 6 H m) {w P : 𝓗} (h1 : ∀ φ ∈ H 1, ⟪φ, w⟫ = 0) :
    ⟪w, m P⟫ ^ 2 ≤ (18 * ‖(H 3).starProjection w‖ ^ 2 + 44 * (‖w‖ ^ 2 - ‖(H 3).starProjection w‖ ^ 2))
      * (3 / 1400 * (8 * ‖(H 2).starProjection P‖ ^ 2 + 30 * (‖P‖ ^ 2 - ‖(H 2).starProjection P‖ ^ 2)))
```
Set `w₃, w', P₂, P'`. `hm.succ 2 w₃` gives `r ∈ H 4`, `q ∈ H 2`; `hm.succ 1 P₂` gives parts in `H 3`, `H 1`. Expand as in (1.4); `⟪x, w'⟫ = 0` for `x ∈ H 3` by `Submodule.sub_starProjection_mem_orthogonal`; `‖w'‖² = ‖w‖² - ‖w₃‖²`. Then `|⟪w,mP⟫| ≤ ‖q‖a + ‖r‖β + ω'β` and C3.

**C3** (30) scalar: for `0 ≤ Q, r, a, β, ω, ω'` with `Q² ≤ 7/33 ω²`, `r² ≤ 32/143 ω²`: `(Q a + r β + ω' β)² ≤ (18ω² + 44ω'²) * (3/1400 * (8a² + 30β²))`.
With `T = .3085 a² + .748 β²`: `(Qa + rβ)² ≤ (Q²/.3085 + r²/.748) T ≤ ω² T` (`.98676 ≤ 1`). Put `K = Qa + rβ`; `2K·ω'β ≤ 44ω'²T/18 + 18ω²β²/44` since `(Kω'β)² ≤ (44ω'²T/18)(18ω²β²/44)` (`abs_le_of_sq_le_sq'` or `Real.abs_le_sqrt`).
So the square is `≤ (18ω²+44ω'²)(T/18 + β²/44)`, and `T/18 + β²/44 ≤ (3/1400)(8a²+30β²)` (`.0171389 ≤ .0171429`, `.0642828 ≤ .0642857`, `norm_num`). Do NOT give the whole goal to `nlinarith`.

### 4.2 Block B, degree sums (after S4, S5; `SixSphere/DegreeSums.lean`; useful for II.3 and II.B.3 too)

All for `hu : IsSmoothLink 6 k u`. Coordinates: `evenPart u ξ α = 1/2 * (u ξ α + u (-ξ) α)`.

**B1** (50) `HasSum (degreeMass u) 1 ∧ HasSum (fun j => sphericalEigenvalue 6 j * degreeMass u j) (linkEnergy u) ∧ degreeMass u 0 = ‖sphereAverage u‖ ^ 2 ∧ degreeMass u 1 = firstHarmonicMass u ∧ ∀ j, 0 ≤ degreeMass u j`
`hasSum_sum` over `α` of `sphere_l2_parseval`, `sphere_dirichlet_parseval`; `harmonicComponentSq_inner` with `b = EuclideanSpace.single α 1`; `sum_normSq_adjoint_eq_sphere_integral`; `gradNormSq_homExt_inner` (Link/SingularValues.lean) for the energy.

**B2** (50) `HasSum (fun j => if Even j then degreeMass u j else 0) (∫ ‖evenPart u ξ‖^2) ∧ HasSum (fun j => if Even j then 0 else degreeMass u j) (∫ ‖oddPart u ξ‖^2)`. S4 + `sphere_l2_parseval` per coordinate.

**B3** (45) `(∫‖p‖²) + ∫‖z‖² = 1`; `∫‖p ξ - sphereAverage u‖² = (∫‖p‖²) - ‖sphereAverage u‖²`; `∫‖z ξ - firstHarmonic u ξ‖² = (∫‖z‖²) - firstHarmonicMass u`; `∀ a, ∫ ⟪ξ,a⟫ • (z ξ - firstHarmonic u ξ) = 0`.
`∫ p = ū` (S1, `neg`); `7∫⟪ξ,a⟫ z = A a` from `firstHarmonic_apply` and S1 (odd'); cross term by `sphere_integral_inner_mul_inner`.

**B4** (75) with `D = sixHarmonics u x`, `t = linkEnergy u - 6 > 0`, `P = ∫‖p‖²`, `Y = ∫‖z - v‖²`, `n = degreeMass u`, `B = ‖ū‖²`:
```
t * D.R₀ = t + 6 * B ∧ t * D.U = P - B - n 2 ∧ t * (D.R₀ * D.vStar) = 8 * n 2 + 30 * (P - B - n 2) ∧
  18 * n 3 + 44 * (Y - n 3) ≤ t * (D.R₀ * (1 - D.vStar)) ∧ n 3 ≤ Y ∧ 0 ≤ P - B - n 2 ∧ 0 < D.R₀
```
`U`: shift the first series of B2 by 4 (`hasSum_nat_add_iff'`), then `Function.Injective.hasSum_iff` for `i ↦ 2 i` (terms at odd indices vanish). Inequality: `hasSum_le` for
`(λ_j - 6) n_j + 6 [j=0] n_0 ≥ 8 [j=2] n_2 + 30 ([Even j] n_j - [j=0] n_0 - [j=2] n_2) + 18 [j=3] n_3 + 44 ([Odd j] n_j - [j=1] n_1 - [j=3] n_3)`; single terms by `hasSum_ite_eq`; `j = 0,1,2,3` by `simp`/`norm_num`, `j ≥ 4` from `λ_j ≥ 36`, odd `j ≥ 5` from `λ_j ≥ 50`.

### 4.3 Target 1, block A (`SixSphere/AngularLength.lean`; A0–A2, A3, A4 are independent of each other)

**A0** (35) for `w : 𝔼 d → 𝔼 k` continuous on the sphere and an orthonormal basis `e` of `𝔼 d`:
`firstHarmonicMass w = ((d:ℝ)+1) * ∑ i, ‖∫ ξ, ⟪(ξ:𝔼 d), e i⟫ • w ξ‖^2` (`integral_normSq_clm` (Link/ArrayLinear.lean) + `firstHarmonic_apply`), and
`∫ ‖w ξ - firstHarmonic w ξ‖^2 = (∫ ‖w ξ‖^2) - firstHarmonicMass w` (write `firstHarmonic w ξ = ∑ i, ⟪ξ, e i⟫ • firstHarmonic w (e i)`).
The existing `firstHarmonic_inner_residual_zero` needs smoothness, which `weightedOdd u` does not have.

**A1** (40)
```lean
theorem fderiv_homExt_sqrt_normSq_add (L : 𝔼 d →L[ℝ] 𝔼 k) {c : ℝ} {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) (h : 0 < ‖L ξ‖ ^ 2 + c) (v : 𝔼 d) :
    fderiv ℝ (homExt fun η => √(‖L η‖ ^ 2 + c)) ξ v = ⟪L.adjoint (L ξ) - ‖L ξ‖ ^ 2 • ξ, v⟫ / √(‖L ξ‖ ^ 2 + c)
```
S0; `(L.hasFDerivAt.norm_sq.add_const c).sqrt`. Also: `√(‖L η‖²+c)` is smooth on `𝔼 d` for `c > 0`, so its `homExt` is smooth off 0 (`contDiffOn_homExt_of_contDiffOn`).

**A2** (80, three statements, `hξ` as above, `c > 0`)
```lean
theorem gradNormSq_homExt_norm_clm : gradNormSq (homExt fun η => ‖L η‖) ξ = ‖L.adjoint (L ξ)‖ ^ 2 / ‖L ξ‖ ^ 2 - ‖L ξ‖ ^ 2
theorem gradNormSq_homExt_sqrt_le : gradNormSq (homExt fun η => √(‖L η‖ ^ 2 + c)) ξ ≤ gradNormSq (homExt fun η => ‖L η‖) ξ
theorem integrable_gradNormSq_homExt_norm_clm : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt fun η => ‖L η‖) ξ) (sphereMeasure (𝔼 d))
```
`∑ i, ⟪y, b i⟫² = ‖y‖²` with `y = LᵗLξ - ‖Lξ‖²ξ`, `‖y‖² = ‖LᵗLξ‖² - ‖Lξ‖⁴` (`⟪ξ, LᵗLξ⟫ = ‖Lξ‖²`, `‖ξ‖ = 1`). If `L ξ ≠ 0` use A1 with `c = 0` (`‖Lη‖ = √(‖Lη‖²+0)`).
If `L ξ = 0`: `homExt (‖L ·‖)` is `≥ 0` and vanishes at `ξ`, so it has a local minimum and `IsLocalMin.fderiv_eq_zero` (no differentiability needed) gives 0; the right side is `0/0 - 0`. For `c > 0` and `L ξ = 0`, A1 gives 0.
Integrable: rewrite by the first statement; bounded by `‖L‖²`; measurable as quotient of continuous functions.

**A3s** (60) scalar, `g` smooth, `g_e, g_o` its even and odd part, `N j = harmonicComponentSq 6 j g`:
`18 * ((∫ g_o^2) - N 1) + 8 * (∫ g_e^2) - 14 * N 0 ≤ (∫ gradNormSq (homExt g) ξ) - 6 * ∫ g^2`. `hasSum_le` as in B4, with S4.

**A3** (60)
```lean
theorem spectral_gap_parity {p z : 𝔼 6 → 𝔼 k} (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ) (hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ)
    (hpe : ∀ ξ, p (-ξ) = p ξ) (hzo : ∀ ξ, z (-ξ) = -z ξ) :
    18 * ((∫ ξ, ‖z ξ‖ ^ 2 ∂σ) - firstHarmonicMass z) + 8 * (∫ ξ, ‖p ξ‖ ^ 2 ∂σ) - 14 * ‖∫ ξ, p ξ ∂σ‖ ^ 2
      ≤ (∫ ξ, gradNormSq (homExt fun ζ => p ζ + z ζ) ξ ∂σ) - 6 * ((∫ ξ, ‖p ξ‖ ^ 2 ∂σ) + ∫ ξ, ‖z ξ‖ ^ 2 ∂σ)
```
Sum A3s over the coordinates `α`: `g_e = p_α`, `g_o = z_α`; `∑ N_α 1 = firstHarmonicMass z` by S4 at `j = 1` and `harmonicComponentSq_inner` for `z`; energy by `gradNormSq_homExt_inner`; `N_α 0 = (∫ p_α)²`.

**A4** (25) `gradNormSq (homExt fun ζ => ψ ζ • u ζ) ξ = gradNormSq (homExt ψ) ξ + ψ ξ ^ 2 * gradNormSq (homExt u) ξ` on the sphere, `hu : IsSmoothLink d k u`, `ψ` smooth. `gradNormSq_homExt_eq_sum_conformalField'`, `fderiv_homExt_smul_field` (Link/HomExtHessian.lean), `inner_conformalField_eq_zero` (Link/Conformal.lean).

**A5** (100, `AngularEnergy.lean`) `18 * cubicTail u + 8 * (∫ ‖V ξ‖^2 * ‖p ξ‖^2) - 14 * ‖∫ ‖V ξ‖ • p ξ‖^2 ≤ (∫ gradNormSq (homExt fun η => ‖V η‖) ξ) + (∫ ‖V ξ‖^2 * gradNormSq (homExt u) ξ) - 6`.
For `δ ≠ 0` put `ψ_δ ξ = √(‖Vξ‖² + δ²)`; A3 for `ψ_δ • p`, `ψ_δ • z`; A4; A2 integrated. Everything except `∫ gradNormSq (homExt ‖V·‖)` is a continuous function of `δ ∈ ℝ`: write `firstHarmonicMass (ψ_δ • z)` by A0 and use
`continuous_parametric_integral_of_continuous` with `s = Set.univ` (`isCompact_univ`, `Measure.restrict_univ`), integrands jointly continuous on `ℝ × sphere`. At `δ = 0`, `ψ_0 = ‖V ξ‖` (`Real.sqrt_sq`). Conclude by `le_of_tendsto_of_tendsto` along `𝓝[≠] 0`. Finally `∫‖V‖² = 1`.

**A6** (35) `(linkEnergy u - 6) * (sixHarmonics u x).deltaPhi = spread x - 6 + ∫ ‖V ξ‖^2 * gradNormSq (homExt u) ξ` for `0 < s`, `6 < linkEnergy u`. Unfold; `field_simp`. Conjunct 1 is A5 + A6 (`angularDefect` unfolds to `spread x - ∫ ...`; 5 lines).

**C4** (110; after B3, C2, S5) with the names of B4:
`firstHarmonicMass u * firstHarmonicMass (evenContraction u) ≤ 7 * ((18 * n 3 + 44 * (Y - n 3)) * (3 / 1400 * (8 * n 2 + 30 * (P - B - n 2))))`
1. For `g : 𝔼 6 → ℝ` continuous on the sphere, `firstHarmonicMass g = 7 * ‖∫ g ξ • ξ‖²` (`firstHarmonic g y = ⟪7 • ∫ g ξ • ξ, y⟫`, then `sphere_inner_moment`; 15 lines; note `F = ℝ` here, A0 does not apply).
2. For unit `b`: `√s * ∫ evenContraction u ξ * ⟪ξ,b⟫ = -∑ α, ∫ W_α ξ * (⟪ξ,b⟫ * P_α ξ)` with `W_α ξ = z ξ α - v ξ α`, `P_α ξ = p ξ α - ū α`.
3. Each term is `⟪W, sphereMul 6 b P⟫` for the classes `toLp` (`sphereMul_toLp`, `inner_eq_integral_of_aeeq`); `h1` from `inner_toLp_eq_zero_of_one` and B3; C2 with `sphere_harmonicLadder`; norms by `norm_sq_toLp_eq_integral`, `norm_sq_proj_toLp`, and S4+S5 for `j = 3, 2`.
4. `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` over `α`. 5. `y = ∫ (V·p) ξ • ξ`; if `y ≠ 0` take `b = y/‖y‖`, `∫ (V·p)⟪ξ,b⟫ = ‖y‖`.

**Conjunct 3** (25): pointwise `s * evenContraction² = ⟪v, p⟫² = ⟪v - z, p⟫² ≤ ‖z - v‖²`; integrate, `le_div_iff₀`.
**Final assembly** (40): conjunct 2 from B4 (`18Y ≤ 18 n₃ + 44 (Y - n₃)`), conjunct 4 from C4 and B4: `7·3/1400·(tR₀(1-v))(tR₀v)/(s t) = .015·Z₀R₀v(1-v)` with `Z₀ = t R₀/s`; both factors are `≥ 0`.

### 4.4 Target 2, block D (`Sphere/AxisIntegrals.lean` for D3–D7, statements about `x : Fin 7 → ℝ` only, independent of links)

**D1** (55; `SixSphere/AngularFrame.lean`) from `hF`, `hs`: `(∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧ (∀ i j, ⟪V (e i), V (e j)⟫ = if i = j then x i else 0) ∧ (∀ ξ, ‖V ξ‖ = firstLength x (e.repr ξ)) ∧ ∀ ξ, ‖V.adjoint (V ξ)‖ ^ 2 = ∑ i, x i ^ 2 * ⟪e i, ξ⟫ ^ 2`.
`s x_i = ‖A e_i‖²`; the sum by `integral_normSq_clm`. Also `spread x ≤ 1.35 → 0 < x 2` (else `x 2 = … = x 6 = 0`, `x 0 + x 1 = 7`, `∑ x_i² ≥ 24.5 > 7·2.35`; uses `antitone`), hence `0 < x 0, x 1, x 2`.

**D2** (60) by S1 with `R = e.repr`: `lengthMean x = ∫ ‖V ξ‖`; `lengthGamma x i = 7 * ∫ ⟪e i,ξ⟫^2 / ‖V ξ‖`; `lengthChi x i = 7 * ∫ ⟪e i,ξ⟫^2 / ‖V ξ‖^2`; `lengthVariance x r = (∫ ((‖V ξ‖ - r)^2)^2) - (∫ (‖V ξ‖ - r)^2)^2`;
for `i ≠ j` and any `h : ℝ → ℝ`, `∫ ⟪e i,ξ⟫ * ⟪e j,ξ⟫ * h ‖V ξ‖ = 0` (S1 flip in standard coordinates).

**D3** (80) with `q ξ = ∑ k, x k * ξ k ^ 2`:
```lean
theorem integral_axis_rotation {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) {i j : Fin 7} (hij : i ≠ j) {g g' : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioi 0)) (hg' : ∀ r, 0 < r → HasDerivAt g (g' r) r) {c : ℝ} (hc : 0 < c) :
    ∫ ξ, ((ξ : 𝔼 6) i ^ 2 - (ξ : 𝔼 6) j ^ 2) * g ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ∂(sphereMeasure (𝔼 6))
      = 2 * (x i - x j) * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * g' ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ∂(sphereMeasure (𝔼 6))
```
`F ξ = ξ i * ξ j * g (q ξ + c)`, smooth. `integral_mul_angularDeriv i j` with `f = fun _ => 1` gives `∫ angularDeriv i j F = 0`. By S0 the radial parts cancel in `angularDeriv`: it equals `ξ_i DF(e_j) - ξ_j DF(e_i) = (ξ_i² - ξ_j²) g + 2 (x_j - x_i) ξ_i² ξ_j² g'`.
Split the integral: the first summand is continuous, the second is integrable as a difference (`integrable_mul_angularDeriv`).

**D4** (90) `0 < x 0`, `0 < x 1`, `0 < x 2`, `hx`: `∀ j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) j ^ 2 / firstLength x ξ ^ 2) σ`; hence `1/φ²` (sum over `j`), `1/φ ≤ 1 + 1/φ²`, `ξ_j²/φ`, `ξ_iξ_j/φ` are integrable.
Uniform bound as in 3.2 with `g = (·)⁻¹`, `g' r = -(r^2)⁻¹` for `i ∈ {0,1,2}`. Fatou: `lintegral_liminf_le` for `ENNReal.ofReal (ξ_j²/(q + 1/(n+1)))`; pointwise `ofReal (ξ_j²/q) ≤ liminf` also at `q = 0` (left side 0); `ofReal_integral_eq_lintegral_ofReal`.
(Mathlib's `integrable_of_tendsto` is stated only for functions on `ℝ`.)

**D5** (12) `∀ᵐ ξ, firstLength x ξ ≠ 0` if `0 < x 0`: S2 with `i = 0`.

**DT** (35), dominated convergence, once:
```lean
theorem tendsto_integral_regularized {q w : sphere (0 : 𝔼 6) 1 → ℝ} (hq : Continuous q) (hq0 : ∀ ξ, 0 ≤ q ξ) (hw : Continuous w) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ioi 0)) {M : ℝ}
    (hb : ∀ ξ c, 0 < c → |w ξ * h (q ξ + c)| ≤ M) (h0 : ∀ ξ, q ξ = 0 → w ξ = 0) :
    Filter.Tendsto (fun c => ∫ ξ, w ξ * h (q ξ + c) ∂(sphereMeasure (𝔼 6))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ξ, w ξ * h (q ξ) ∂(sphereMeasure (𝔼 6))))
```
`tendsto_integral_filter_of_dominated_convergence (fun _ => M)`.

**D6** (110) for `i ≠ j`, `0 < x i`, `0 < x j`:
`0 ≤ (x i - x j) * (lengthChi x j - lengthChi x i) ∧ (lengthGamma x i - lengthGamma x j) ^ 2 ≤ lengthNu x i j / 18 * ((x i - x j) * (lengthChi x j - lengthChi x i))`.
First for `c > 0` (D3 with `g = (√·)⁻¹`, `g' r = -(1/2) (√r)⁻¹ r⁻¹`, and with `g = (·)⁻¹`; `R² ≤ N Q` by `sq_integral_le_of_sq_le`), then `le_of_tendsto_of_tendsto` with DT for `w = ξ_i², ξ_j², ξ_i²ξ_j²`.
Bounds: `ξ_i²/(q+c) ≤ 1/x_i`; `ξ_i²(√(q+c))⁻¹ ≤ 1 + 1/x_i` from `t ≤ 1 + t²`. Constants: `49·(1/2)·(1/63)·(1/7) = 1/18`. Split into the `c > 0` lemma (60) and the limit (50).

**D7a** (50) under the hypotheses of D4 and `∑ x = 7`: `0 < lengthGamma x i ∧ 1 ≤ lengthGamma x i ^ 2 * ((7 + 2 * x i) / 9)`. Tangent line a.e. (D5); `7∫ξ_i² q = (7+2x_i)/9` by `sphere_inner_sq_mul_inner_sq` (Sphere/QuadraticMoment.lean; `63∫ξ_i²ξ_j² = 1 + 2δ_ij`).
**D7b** (60) conjunct 1 and `s ≤ lengthWeight s x ^ 2`. `∑ x_i Γ_i = 7 μ` (each `x_i ξ_i²/φ` integrable; `q/√q = √q`), `μ > 0`, `μ² ≤ ∫φ² = 1`; the two Cauchy inequalities of 3.2 with `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` (terms `x_i = 0` are `0`).

**D8** (60; `SixSphere/AngularVariance.lean`) `angularDefect u x = (1/98) * ∑ i, ∑ j, x i * x j * ((x i - x j) * (lengthChi x j - lengthChi x i))` and `0 ≤ angularDefect u x`. A2 + D1 + D2; `∑ x_i χ_i = 7` (a.e. `φ ≠ 0`); expand the double sum with `Finset.sum_mul_sum`; terms with `x_i x_j = 0` vanish, others `≥ 0` by D6 (`i = j` trivial).

**D9** (40) for `0 ≤ c`, `∀ i j, i ≠ j → lengthNu x i j ≤ 18 * c * (Γ_i Γ_j)^2`, `ḡ = ∑ j, x j / (7 * Γ_j)`: `∑ i, x i / 7 * ((Γ_i)⁻¹ - ḡ) ^ 2 ≤ c * angularDefect u x`. Variance identity (needs `∑ x = 7`), then termwise with D6, D7a.

**DB** (35) Bessel, any measure: `h i, g ∈ L²`, `∫ h i * h j = 0` for `i ≠ j`, `∫ (h i)^2 ≤ κ`, `0 ≤ κ` ⇒ `∑ i, (∫ h i * g)^2 ≤ κ * ∫ g^2`. With `y_i = ∫ h_i g`, `S = ∑ y_i²`: `S² = (∫ (∑ y_i h_i) g)² ≤ κ S ∫ g²`.

**D10** (110) with `w = weightedOdd u`, `G = firstHarmonic w`, `Γ_i = lengthGamma x i`, `h_i ξ = ⟪ξ, e i⟫ * (‖V ξ‖⁻¹ / Γ_i - 1)`:
`G (e i) α = Γ_i⁻¹ * firstHarmonic u (e i) α - 7 * ∫ ξ, h_i ξ * (w ξ - G ξ) α`; `∫ h_i h_j = 0` (`i ≠ j`); `7 * ∫ h_i^2 = lengthChi x i / Γ_i ^ 2 - 1`; `MemLp h_i 2`.
Scalar in `α` on purpose (no vector-valued integrability). `z ξ α = ‖Vξ‖⁻¹ * w ξ α` a.e.; `7∫⟪ξ,e i⟫ z_α = (A e_i)_α`; `G ξ = ∑ j, ⟪ξ,e j⟫ • G (e j)`; D2 for the off-diagonal terms; products `(c_i/φ)·f_α` integrable (`f_α` bounded).

**D11** (25) scalar:
```lean
theorem inverse_moment_scalar {s c C η I F X Y Z : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hη : 0 ≤ η) (hI : 0 ≤ I) (hF : 0 ≤ F) (h1 : c ≤ C) (h2 : 1 + η ≤ 18 * s * C)
    (h3 : c * η ≤ (C - c) * (18 * s * C - 1 - η)) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : X ≤ s * c * I) (hY : Y ≤ η * F) (hZ : Z ^ 2 ≤ X * Y) :
    F + X + 2 * Z + Y ≤ s * C * (I + 18 * F)
```
`a = s I (C-c)`, `b = F (18sC-1-η)`; `(2Z)² ≤ 4 (scI)(ηF) ≤ 4ab ≤ (a+b)²`, so `2Z ≤ a+b` (`abs_le_of_sq_le_sq'`); the rest is linear.

**D12** (100) first (E.ID) estimate. `∫‖w - a_*V‖² = ∫‖w - Gξ‖² + (1/7) ∑ i, ‖G (e i) - a_* • V (e i)‖²` (A0, `integral_normSq_clm` for `G - a_* • V`); coordinates `T_iα - E_iα`; `X = (1/7)∑T² = s ∑ (x_i/7)(Γ_i⁻¹-ḡ)²` (`‖A e_i‖² = s x_i`), D9; `Y = (1/7)∑E² ≤ ηℱ` from DB with `κ = η/7`; `Z = -(1/7)∑TE`, `Finset.sum_mul_sq_le_sq_mul_sq`; D11.
**D13** (35) second (E.ID) estimate: pointwise `(a_*⟪V,p⟫)² = ⟪a_*V - w, p⟫² ≤ ‖a_*V - w‖²`; D7b; cancel `s`.

### 4.5 Target 2, block E (independent of D; `SixSphere/ProductMean.lean`)

**E1** (35) `⟪p, z⟫ = 0 → ‖e‖ = 1 → (⟪V, p⟫ * ⟪z, e⟫) ^ 2 ≤ (‖p‖ ^ 2 - ⟪p, e⟫ ^ 2) * (‖z‖ ^ 2 * ‖V‖ ^ 2 - ⟪V, z⟫ ^ 2)` in a real inner product space. `p = 0` or `z = 0`: both sides 0. Otherwise Cauchy for `‖z‖²V - ⟪V,z⟫z` against `p`, and for `‖p‖²e - ⟪p,e⟫p` against `z`; multiply, cancel `‖p‖²‖z‖²`.

**E2** (110) for `hu : IsSmoothLink d k u`, `L : 𝔼 d →L[ℝ] 𝔼 k`, `‖e₀‖ = 1`, `a : ℝ`:
```
⟪e₀, (∫ ξ, ⟪L ξ, u ξ⟫ • u ξ) - (∫ ξ, ⟪L ξ, oddPart' u ξ⟫) • sphereAverage u - a • ∫ ξ, ‖L ξ‖ • (evenPart' u ξ - sphereAverage u)⟫ ^ 2
  ≤ ((∫ ‖p ξ‖^2) - ⟪sphereAverage u, e₀⟫^2) * ((∫ ‖a • L ξ - ‖L ξ‖ • z ξ‖^2) - ((∫ ⟪L ξ, z ξ⟫) - a * ∫ ‖L ξ‖)^2)
```
(`evenPart`, `oddPart` are defined for `d = 6` only; state it for `d = 6`.) `sq_integral_le_of_sq_le` with the three functions of 3.2; nonnegativity: `⟪p,e₀⟫² ≤ ‖p‖²`, `⟪L,z⟫² ≤ ‖z‖²‖L‖²`; pointwise bound: `(x₁y₁+x₂y₂)² ≤ (x₁²+α)(y₁²+β)` if `(x₂y₂)² ≤ αβ`, E1.
All integrands are continuous on the sphere. Pull `⟪e₀, ·⟫` inside with `integral_inner`; odd terms by `sphere_integral_eq_zero_of_odd`.

**E3** (40) conjuncts 3 and 4. For `L = V`: `∫⟪Vξ, zξ⟫ = ∫⟪Vξ,uξ⟫ = (1/7)∑⟪A e_i, V e_i⟫ = √s` (`integral_inner_clm`, uses `hharm`; `real_inner_comm`), `lengthMean x = ∫‖V‖`, `weightedOdd u ξ = ‖Vξ‖ • zξ` (rfl). For `a = 0`: `‖0 - ‖L‖•z‖² = ‖L‖²‖z‖²`, `simp`.

### 4.6 Target 2, block F (`SixSphere/LengthPairing.lean`; F1, F2 independent of D and E)

Write `L∇P(ξ) := ∑ i, MvPolynomial.eval (fun j => ξ j) (MvPolynomial.pderiv i P) • L (EuclideanSpace.single i 1)` (no new definition). `P` harmonic of degree 2.

**F1a** (70) for `c > 0`, `ψ = √(‖Lξ‖²+c)`: `14 * (∫ P ψ) + 2 * ∫ P ‖L ξ‖^2/ψ = ∫ ⟪L ξ, L∇P(ξ)⟫/ψ`.
`sphere_green_identity` with `f = P`, `g = ψ`; `laplacian_homExt_harmonicPoly` with `sphericalEigenvalue 6 2 = 14`. `gradInner` on the sphere: `D(homExt P) v = ⟪∇P - 2P•ξ, v⟫` (S0, `hasFDerivAt_evalPoly`, Euler `IsHomogeneous.sum_X_mul_pderiv`), A1 for `ψ`; `∑ i, ⟪y, b i⟫⟪y', b i⟫ = ⟪y, y'⟫` (`OrthonormalBasis.sum_inner_mul_inner`):
`⟪∇P - 2Pξ, LᵗLξ - ‖Lξ‖²ξ⟫ = ⟪Lξ, L∇P⟫ - 2P‖Lξ‖²` (Euler: `⟪∇P, ξ⟫ = 2P`).
**F1b** (50) `256 * (∫ ‖L ξ‖ * P ξ) ^ 2 ≤ ∫ ‖L∇P(ξ)‖ ^ 2`. With `c = δ²`: `|16 ∫Pψ| ≤ √(∫‖L∇P‖²) + 2|δ| ∫|P|` (`‖Lξ‖²/ψ = ψ - δ²/ψ`, `δ²/ψ ≤ |δ|`, `|⟪Lξ,L∇P⟫/ψ| ≤ ‖L∇P‖`, `(∫‖y‖)² ≤ ∫‖y‖²`), then `δ → 0` by `continuous_parametric_integral_of_continuous`.

**F2a** (45) `11 * ∫ ξ i * ξ j * P^2 = (if i = j then ∫ P^2 else 0) + 2/9 * ∫ ∂iP * ∂jP`. Class `φ ∈ H_2` of `P` (`exists_mem_of_harmonicPoly`); `inner_sphereMul_split`, `ladder_polar` (`l = 1`, `d = 6`, `φ = ψ`), `degreeStep_ae_eq_pderiv` (`2l+d+1 = 9`). [General form for II.B.1: `(2l+d+3)∫ξ_iξ_jP² = δ_ij∫P² + (2/(2l+d+1))∫∂iP∂jP` in degree `l+1`.]
**F2** (35) `∑ i, ‖L (single i 1)‖^2 = 7 → ∫ (1 - ‖L ξ‖^2) * P^2 = 4/11 * (∫ P^2) - 2/99 * ∫ ‖L∇P(ξ)‖^2`. Expand `‖Lξ‖² = ∑∑ ξ_iξ_j ⟪L e_i, L e_j⟫`. For `V`: `sum_normSq_apply_orthonormalBasis` moves `∑‖V e_i‖² = ∑ x_i = 7` to the standard basis.

**F3** (60) For each `α` let `P_α` be the polynomial of `harmonicProj 6 2 (fun ξ => u ξ α)` (`harmonicProj_mem`, `exists_harmonicPoly_of_mem`), `R_α = p_α - ū_α - P_α`. Then `∫R_α = 0`, `∫ Q R_α = 0` for `Q` harmonic of degree 2 (parity; `inner_harmonicProj_eq_integral`), `∫R_α² = ∫p_α² - ū_α² - ∫P_α²`,
`∫ ‖Vξ‖² R_α = 0`: `exists_weighted_quadratic e` (SixSphere/ConformalMass.lean) with weights `3/7 * x i` (sum 3) is a harmonic polynomial equal to `(3/7)(‖Vξ‖² - 1)` on the sphere. Also `degreeMass u 2 = ∑∫P_α²`, `weightedMass u 2 = ∑∫(1-‖Vξ‖²)P_α²` (both a.e. from the definition of `harmonicPart`).

**F4** (120) conjunct 5 in the form `14 * ‖weightedEvenMean u‖^2 ≤ 1.2 * (t * D.θ * D.q 2) + 21 * lengthVariance x 1 * (t * D.U)`.
(i) `t * D.θ * D.q 2 = (1/18) ∑∫‖V∇P_α‖²` if `q 2 ≠ 0`; if `q 2 = 0` then `n_2 = 0`, all `∫P_α² = 0` and `(∫φP_α)² ≤ ∫φ²∫P_α² = 0`; in both cases `14 ∑(∫φP_α)² ≤ t θ q_2`. (ii) `(∫φR_α)² ≤ (1/4) lengthVariance x 1 * ∫R_α²`: from `φ = φ²/2 + 1/2 - (φ-1)²/2`, subtract the mean, `sq_integral_le_of_sq_le`.
(iii) `(weightedEvenMean u) α = ∫φP_α + ∫φR_α`; `(a+b)² ≤ 1.2a² + 6b²`; B4 for `t U = P - B - n_2`. Split (i) off as its own lemma (45).

**Final assembly** (50).

### 4.7 Order and independence

Parallel from the start: S | C1–C3 | A0–A2, A4 | D3, DT, DB, D11 | E1–E2 | F2a. Then B (needs S4, S5), A3 (S4), D4–D7 (S1, S2, D3, DT), F1 (S0, A1). Then A5, C4, D8–D13, F3–F4, E3 (D1, D2).
Target 1 needs S, C, B, A. Target 2 needs S0–S2, A0–A2, B4, D, E, F. The two targets share S, A0–A2, B.

| block | lemmas | lines |
|---|---|---|
| S | 6 | 210 |
| C (C1–C3) | 3 | 155 |
| B | 4 | 220 |
| A0–A6 | 8 | 440 |
| C4, conjunct 3, assembly (target 1) | 3 | 175 |
| D (with DT, DB) | 16 | 960 |
| E | 3 | 185 |
| F, assembly (target 2) | 7 | 430 |

About 2,800 lines, 50 lemmas (target 1 about 1,200, target 2 about 1,600).

## 5. Numerical checks

Scripts in `p2/py/II.B.45/` (`poly.py` exact polynomial calculus on `S⁶`; `t1`–`t7`). Results:
* `t1` (exact fractions, random data): rotation formula D3 with `g = r^m`, `m = 1,2,3`; Green identity F1a in the form `14∫G(q)P = ∫G'(q)(2S - 4Pq)` for `G = q, q²`; F2 and `θ n = (9/2)D = (2/63)∑x_i(T²)_ii`; ladder identity for degrees 1–3; raising norms `1/7, 4/21, 7/33, 32/143, 3/13` = `(j+1)(j+5)/((2j+5)(2j+7))`, attained by zonal harmonics; `μ_i = (7+2x_i)/9`, `∑x_iμ_i/7 = 1+2d/9`.
* `t2` (one-dimensional Laplace quadrature, compared with Monte Carlo): formula for `|dφ|²` against finite differences; D8 on 160 random `x` (with 3–7 positive axes); D6: largest ratio `.99996` (equality as all `x_i` agree, so the constant `1/18` is sharp); E.INV bounds; `Γ_i⁻² ≤ μ_i`; D4 bound (largest ratio `.23`).
* `t3`: C3 constants: `.98676 ≤ 1`, `.0171389 ≤ .0171429`, `.0642828 ≤ .0642857`; `7·3/1400 = .015` exactly. Paper's `.0385`: true (determinant `+.0026`), best constant `.038128`, times `7/18` is `.014827 ≤ .015`. `14·81/256 = 4.4297 ≤ 4.5`. E1 on 20,000 random vectors (ratio ≤ 1, equality occurs). D11 on 100,000 random data at the smallest admissible `C`: ratio up to `1.0000` (sharp).
* `t4`, `t5` (Monte Carlo, smooth non-harmonic maps `S⁶ → S⁹, S⁸`; harmonicity is not used in these inequalities): all conjuncts of both targets hold in every run with `t > 0`; the smallest relative margin was in `Y/t` (`.01083 ≤ .01156`) and (E.ID) (`.007101 ≤ .007658`).
* `t6`: C2 in the zonal sector: sup ratio `.9025`. `t7`: `16∫φP = (2/7)∑x_iD_iΓ_i` by quadrature on 60 cases, and `256(∫φP)²/∫‖V∇P‖² ≤ .903` in the sample.

No constant of the paper in lines 3297–3445 fails.

## 6. Risks

1. `Lp` unification (known timeouts): keep C2 abstract; in C4 introduce the classes with `obtain`/`set` and use only their norm and inner-product equations.
2. S1 is private in `Moments.lean`. Decide once for all chapters (II.C may need it too) to avoid two copies.
3. D10 is the longest bookkeeping step; keep `α` scalar and collect integrability of `c_i/φ`, `c_ic_j/φ`, `c_i²/φ²` first.
4. `nlinarith` margins in C3 are `1e-4` relative; use the explicit multipliers given.
5. `norm_num` on `0.015`, `1.2`, `1.35`: rewrite as fractions first.
6. The casts `((6 : ℕ) : ℝ) + 1 = 7` in lemmas for general `d`: `push_cast; norm_num`.
7. `evenPart`, `oddPart`, `cubicTail` are fixed at source dimension 6; the general-`d` lemmas must not mention them.
8. The conjuncts order in the file for `IsInverseMomentConstant` gives `lengthNu x i j ≤ 18 * cinv * (Γ_iΓ_j)^2` for ALL `i ≠ j`; it is used only when `x_i x_j > 0`.

## 7. Overlap with the plans of II.B.1 and II.B.3 (they appeared while this plan was written; I read only their lemma lists)

Prove each of these once; whoever comes first puts it in a shared file.
* II.B.3 **B11** (`harmonicProj d j (g ∘ neg) = (-1)^j • harmonicProj d j g`) and **E7** (even part of `u`) give S4 here in a few lines; S3 is then needed only for S5.
* II.B.1 **G2** (`frame_weights`) is the first half of D1 here.
* II.B.1 **Q6** / II.B.3 **D2**, **T8** (formula for `weightedMass`) with `l + 1 = 2`, and II.B.3 **D7** (`theta_mul`: `θ n_2 = n_2 - 11/4 weightedMass u 2`) cover step (i) of F4 up to the identification
  `∑_α ∫‖V∇P_α‖² = 81 ∑_α ∑_{i,j} ⟪V e_i, V e_j⟫ ⟪degreeStep 6 1 i φ_α, degreeStep 6 1 j φ_α⟫` (`degreeStep_ae_eq_pderiv`). F2a/F2 are self-contained and need none of them.
* C1 (norm of one ladder step, every `d ≥ 2`) is not in either list. It is also the `4/21` of II.2 (`up_le`, `l = 0`, `d = 6`) and the `7/33` of II.6.
* B1–B4 (series of `degreeMass`, parity, `t R₀ v_*`, `t U`) should be shared with II.3.
