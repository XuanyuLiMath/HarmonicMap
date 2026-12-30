module

public import HarmonicMap.Defs.SelfRE
import HarmonicMap.Sphere.LadderPolar

/-!
# Symmetric coordinate factors for the rotation multiplier

III.3A.2, (SN1), `main.tex` lines 11957–11990. Each skew entry can
be split equally between the two orders of the coordinate factors,
since the multiplication operators commute.
-/

open Finset MeasureTheory

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Represent one row of the combined multiplier by its quadratic coefficients. -/
theorem self_sn_field (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (D b : Fin 7 → Fin 7 → ℝ) (h : ℝ) (V : Fin 7 → 𝓛) (r : Fin 7) :
    let Q := fun p q : Fin 7 => D p q • V r - (h / 2) •
      ((if q = r then b p r • V p else 0) + (if p = r then b q r • V q else 0))
    selfREField e D b h V r =
      ∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q) (Q p q)) := by
  intro Q
  have h₁ : (∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q)
      (if q = r then b p r • V p else 0))) = selfRESkew e b V r := by
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single r]
    · rw [ite_eq_left rfl, map_smul, map_smul, sphereMul_comm]
    · exact fun q _ hq => by rw [ite_eq_right hq, map_zero, map_zero]
    · simp
  have h₂ : (∑ p, ∑ q, sphereMul 6 (e p) (sphereMul 6 (e q)
      (if p = r then b q r • V q else 0))) = selfRESkew e b V r := by
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single r]
    · rw [ite_eq_left rfl, map_smul, map_smul]
    · exact fun p _ hp => by rw [ite_eq_right hp, map_zero, map_zero]
    · simp
  have hh : h • selfRESkew e b V r =
      (h / 2) • (selfRESkew e b V r + selfRESkew e b V r) := by
    rw [smul_add, ← add_smul, add_halves]
  simp only [selfREField, Q, map_sub, map_add, map_smul, sum_sub_distrib,
    ← smul_sum, sum_add_distrib, h₁, h₂, hh]

end HarmonicMap
