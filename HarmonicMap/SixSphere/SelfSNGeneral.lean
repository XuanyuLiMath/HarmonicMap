module

public import HarmonicMap.SixSphere.SelfSNTensor
public import HarmonicMap.SixSphere.SelfSNProject
public import HarmonicMap.SixSphere.SelfSNField
import Mathlib.Tactic.FieldSimp

/-!
# The projection estimate for a scalar matrix and a skew multiplier

III.3A.2, `main.tex` lines 11957–11991. The sum of the cross terms is
zero before projection, even with off-diagonal scalar coefficients.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The general form of (SN1), with the squared skew coefficients
summed over the output rows for each input component. -/
theorem self_sn_general (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {j : ℕ}
    (D b : Fin 7 → Fin 7 → ℝ) (hb : ∀ i r, b i r = -b r i)
    (h : ℝ) (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 j) :
    let k := (j : ℝ) + 2
    let Γ₂ := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
    (∑ r, ‖(sphericalHarmonic 6 (j + 2)).starProjection (selfREField e D b h V r)‖ ^ 2) ≤
      Γ₂ * ∑ i, (2 / 63 * (∑ p, ∑ q, D p q ^ 2) + h ^ 2 * ((∑ r, b i r ^ 2) / 63)) *
        ‖V i‖ ^ 2 := by
  intro k Γ₂
  let Q := fun r p q : Fin 7 => D p q • V r - (h / 2) •
    ((if q = r then b p r • V p else 0) + (if p = r then b q r • V q else 0))
  have hQ (r p q : Fin 7) : Q r p q ∈ sphericalHarmonic 6 j := by
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (hV r)) (Submodule.smul_mem _ _
      (Submodule.add_mem _ ?_ ?_))
    · split
      · exact Submodule.smul_mem _ _ (hV _)
      · exact Submodule.zero_mem _
    · split
      · exact Submodule.smul_mem _ _ (hV _)
      · exact Submodule.zero_mem _
  let c := ((j : ℝ) + 2) * (j + 1) / ((2 * j + 7) * (2 * j + 9))
  have hc : Γ₂ = 63 / 2 * c := by
    dsimp only [Γ₂, k, c]
    field_simp
    ring
  calc
    _ ≤ c * ∑ r, ∑ p, ∑ q, ‖Q r p q‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      rw [self_sn_field]
      exact self_sn_project e (Q r) (hQ r)
    _ = _ := by
      have hT := self_sn_tensor D b hb h V
      change (∑ r, ∑ p, ∑ q, ‖Q r p q‖ ^ 2) = _ at hT
      rw [hT, hc, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring

end HarmonicMap
