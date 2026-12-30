module

public import HarmonicMap.Defs.SelfLR
public import HarmonicMap.SixSphere.SelfZonalDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# The weighted derivative of the fixed shift

III.7B.5 of `main.tex`. The constant coefficient drops out and the
two other modes have continuous weighted derivatives up to the poles.
-/

open Set

public section

namespace HarmonicMap

/-- Differentiate the first three even modes with vector coefficients. -/
theorem self_mq_poly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y z : E) :
    let d := fun (j : ℕ) (t : ℝ) => (2 * (j : ℝ) + 5) * selfZonalLower j *
      selfZonal (j - 1) t - (j : ℝ) * t * selfZonal j t
    let D := fun t => d 2 t • y + d 4 t • z
    Continuous (selfLRPoly x y z) ∧ Continuous D ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (selfLRPoly x y z) ((1 - t ^ 2)⁻¹ • D t) t := by
  intro d D
  have cd (j : ℕ) : Continuous (d j) :=
    (continuous_const.mul (self_zonal_continuous (j - 1))).sub
      ((continuous_const.mul continuous_id).mul (self_zonal_continuous j))
  refine ⟨(continuous_const.add ((self_zonal_continuous 2).smul continuous_const)).add
    ((self_zonal_continuous 4).smul continuous_const),
    ((cd 2).smul continuous_const).add ((cd 4).smul continuous_const), ?_⟩
  intro t ht
  have hs : 1 - t ^ 2 ≠ 0 := by
    linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  have hd (j : ℕ) : HasDerivAt (selfZonal j) (d j t / (1 - t ^ 2)) t :=
    self_zonal_derivative j t hs
  unfold D
  rw [smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]
  exact (((hd 2).smul_const y).const_add x).add ((hd 4).smul_const z)

end HarmonicMap
