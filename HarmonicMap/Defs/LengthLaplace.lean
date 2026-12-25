module

public import HarmonicMap.Defs.LengthCertificate
public import HarmonicMap.Defs.SixSphereMoments
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Constants for the inverse-moment comparisons

`main.tex` lines 3464–3531.  For seven numbers `x_i ≥ 0` with `∑ x_i = 7` and `d = spread x`, the
negative moments of `φ = (∑ x_i ξ_i²)^{1/2}` on `S⁶` are controlled, after passing to the Laplace
variable `t`, by the one-dimensional integral `lapB m = ∫₀^∞ t^{-1/2} (1+t)^{-m/2} dt`.  This file
collects the constants of that comparison: the Beta integral `lapB`, the reverse-Hölder constant
`chiRatioBound`, the shape parameter `kVal`, the diagonal factor `bVal`, the diagonal second
moment `lengthNuDiag`, and the kernels `I`, `J` and power sums `S_p` in the variable `t`.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- The one-dimensional integral `∫₀^∞ t^{-1/2} (1+t)^{-m/2} dt` (`main.tex` line 3496). -/
noncomputable def lapB (m : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-m / 2)

/-- The reverse-Hölder constant `(7168/1225)/((m-2)·(lapB m)²)` controlling `χ_i/Γ_i²`
(`main.tex` lines 3493–3509). -/
noncomputable def chiRatioBound (m : ℝ) : ℝ :=
  7168 / 1225 / ((m - 2) * lapB m ^ 2)

/-- `k_i = (7 + 2 x_i)² / (7 (1 + d) + 2 x_i²)` with `d = spread x` (`main.tex` line 3476). -/
noncomputable def kVal (x : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  (7 + 2 * x i) ^ 2 / (7 * (1 + spread x) + 2 * (x i) ^ 2)

/-- `b(x) = 1 + 8 x (x - 1) / (49 + 50 x)` (`main.tex` line 3470). -/
noncomputable def bVal (x : ℝ) : ℝ := 1 + 8 * x * (x - 1) / (49 + 50 * x)

/-- `ν_ii = 21 ∫ ξ_i⁴ / φ²` (`main.tex` line 3467), the diagonal companion of `lengthNu`. -/
noncomputable def lengthNuDiag (x : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  21 * ∫ ξ, (ξ : EuclideanSpace ℝ (Fin 7)) i ^ 4 / firstLength x ξ ^ 2
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `I(t) = ∫ (1 + t φ²)^{-7/2}` over `S⁶`, `φ² = ∑ x_k ξ_k²`. -/
noncomputable def iKer (x : Fin 7 → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ, (1 + t * powerForm x 1 (ξ : EuclideanSpace ℝ (Fin 7))) ^ (-(7 : ℝ) / 2)
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `P(t) = ∏_k (1 + x_k t)`. -/
noncomputable def prodKernel (x : Fin 7 → ℝ) (t : ℝ) : ℝ := ∏ k, (1 + x k * t)

/-- `J(t) = (∏_k (1 + x_k t))^{-1/2}`. -/
noncomputable def jKer (x : Fin 7 → ℝ) (t : ℝ) : ℝ := (Real.sqrt (prodKernel x t))⁻¹

/-- `S_1(t) = ∑ w_k x_k / (1 + x_k t)` with `w_i = 3`, `w_k = 1` (`k ≠ i`). -/
noncomputable def sOne (x : Fin 7 → ℝ) (i : Fin 7) (t : ℝ) : ℝ :=
  ∑ k, (if k = i then 3 else 1) * (x k / (1 + x k * t))

/-- `S_2(t) = ∑ w_k (x_k / (1 + x_k t))²`, `w_i = 3`, `w_k = 1` otherwise. -/
noncomputable def sTwo (x : Fin 7 → ℝ) (i : Fin 7) (t : ℝ) : ℝ :=
  ∑ k, (if k = i then 3 else 1) * (x k / (1 + x k * t)) ^ 2

/-- `S_3(t) = ∑ w_k (x_k / (1 + x_k t))³`, `w_i = 3`, `w_k = 1` otherwise. -/
noncomputable def sThree (x : Fin 7 → ℝ) (i : Fin 7) (t : ℝ) : ℝ :=
  ∑ k, (if k = i then 3 else 1) * (x k / (1 + x k * t)) ^ 3

end HarmonicMap
