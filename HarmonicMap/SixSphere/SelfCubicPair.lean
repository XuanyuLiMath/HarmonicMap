module

public import HarmonicMap.SixSphere.CubicCoupling
public import HarmonicMap.SixSphere.EvenWeighted

/-!
# The defect of the first harmonic

III.1.4 of `main.tex`. For the length of the first harmonic, the defect from its mean square is the
mass times the length defect.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The unnormalized weight `ψ = s - |v|²` equals `s ζ`. -/
theorem firstHarmonicMass_sub_normSq_eq (hs : 0 < firstHarmonicMass u) (ξ : 𝔼 6) :
    firstHarmonicMass u - ‖firstHarmonic u ξ‖ ^ 2 = firstHarmonicMass u * lengthDefect u ξ := by
  rw [lengthDefect, normalizedHarmonic, smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, inv_pow, Real.sq_sqrt hs.le, mul_sub, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]

end HarmonicMap
