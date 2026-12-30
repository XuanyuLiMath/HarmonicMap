module

public import HarmonicMap.SixSphere.CubicCoupling
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The cubic square completion with modified row multipliers

In `main.tex` III.1.19, lines 8838–8897, divide both the multiplier
and the common shift by 0.44. The cubic pairing scales linearly and
the row cost scales quadratically, giving the factor 35/22 in (LR).
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem lr_cost_scale (x : Fin 7 → ℝ) (F : Fin 7 → Fin 7 → ℝ) (r a : ℝ) :
    rowCost x (fun i j => r * F i j) (r * a) = r ^ 2 * rowCost x F a := by
  have h (i j) : x i * ((x i - x j) * (r * F i j) - r * a * x i) ^ 2 / (x i + 2 * x j) =
      r ^ 2 * (x i * ((x i - x j) * F i j - a * x i) ^ 2 / (x i + 2 * x j)) := by ring
  unfold rowCost
  simp only [h, ← Finset.mul_sum]
  ring

/-- The linear cubic term with an arbitrary row multiplier and its normalized cost. -/
theorem self_lr_completion {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (F : Fin 7 → Fin 7 → ℝ) (a : ℝ) :
    let D := sixHarmonics u x
    9 / D.t * (∑ i, ∑ j, (x i - x j) * F i j * cubicEntry u e i j) -
        (35 / 22) / (49 * D.z) * rowCost x F a ≤
      11.7 * (6 / 13 * D.q 3 - D.M 3) := by
  intro D
  let r : ℝ := 1 / 0.44
  have h := cubic_square_completion hu hF hs (fun i j => r * F i j) (r * a)
  have hsum : (∑ i, ∑ j, (x i - x j) * (r * F i j) * cubicEntry u e i j) =
      r * ∑ i, ∑ j, (x i - x j) * F i j * cubicEntry u e i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [lr_cost_scale, hsum] at h
  unfold r at h
  have hz : (35 / 22) / (49 * D.z) =
      (35 / 22 / 49) * firstHarmonicMass u / (linkEnergy u - 6) := by
    rw [show D.z = (linkEnergy u - 6) / firstHarmonicMass u from rfl, ← div_div,
      div_div_eq_mul_div]
  have ht' := sub_pos.mpr ht
  rw [hz]
  simp only [D, sixHarmonics, sixScalars, ite_eq_right (by decide : (3 : ℕ) ≠ 1)]
  linear_combination (1 / (linkEnergy u - 6)) * h

end HarmonicMap
