module

public import HarmonicMap.SixSphere.SelfEvenMiddle
public import HarmonicMap.SixSphere.SelfEvenMiddleSquare
public import HarmonicMap.SixSphere.SelfEvenConstant
import HarmonicMap.Sphere.QuadraticEnergy
import HarmonicMap.Analysis.QuadraticLadder

/-!
# Exact scalar fourth projection

III.3C.2, `main.tex` lines 12489–12517. The three-degree energy
identity determines the fourth squared norm from the constant
and quadratic projections. Both orderings of the mixed trace
remain separate.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_fourth_scalar {Z Y X D n A B t S : ℝ}
    (he : 13 * Z + 2 * Y = 5 * X + 2 * S) (hs : 11 * S = D * n + 4 * A)
    (hx : X = 2 / 63 * t ^ 2) (hy : Y = 8 / 121 * (A + B - 2 / 7 * t ^ 2)) :
    Z = 2 / 143 * D * n + (4 / 143 - 2 / 63 + 16 / 847) * t ^ 2 +
      (16 / 143 - 8 / 121) * A + (8 / 143 - 8 / 121) * B := by
  linarith only [he, hs, hx, hy]

/-- The degree-two squared norm before computing the fourth projection. -/
theorem self_even_middle_norm (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let T := selfEvenEntry e φ
    let t := ∑ k, c k * T k k
    let A := ∑ i, c i ^ 2 * ∑ j, T i j ^ 2
    let B := ∑ i, ∑ j, c i * c j * T i j ^ 2
    ‖(sphericalHarmonic 6 2).starProjection (Q φ)‖ ^ 2 =
      8 / 121 * (A + B - 2 / 7 * t ^ 2) := by
  intro Q T t A B
  rw [← self_even_entry_mass e (Submodule.starProjection_apply_mem _ _)]
  unfold Q
  simp only [self_even_multiplier_entry e hc hφ]
  exact self_even_middle_square c T (self_even_entry_symm e φ)

/-- **(3C.2)** in the normalized entries, component by component. -/
theorem self_even_fourth (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let T := selfEvenEntry e φ
    let D := ∑ i, c i ^ 2
    let t := ∑ k, c k * T k k
    let A := ∑ i, c i ^ 2 * ∑ j, T i j ^ 2
    let B := ∑ i, ∑ j, c i * c j * T i j ^ 2
    ‖(sphericalHarmonic 6 4).starProjection (Q φ)‖ ^ 2 =
      2 / 143 * D * ‖φ‖ ^ 2 + (4 / 143 - 2 / 63 + 16 / 847) * t ^ 2 +
      (16 / 143 - 8 / 121) * A + (8 / 143 - 8 / 121) * B := by
  intro Q T D t A B
  have hm := fun i => sphere_harmonicLadder (d := 6) (e := e i) (e.norm_eq_one i)
  have hs := self_even_expectation e (fun i => c i ^ 2) hφ
  rw [inner_quadraticOp hm] at hs
  simp only [real_inner_self_eq_norm_sq] at hs
  have he := quadraticOp_energy_succ hm 0 hφ (hasSum_quadraticOp e c hφ)
  refine even_fourth_scalar ?_ hs (self_even_constant e c hφ) (self_even_middle_norm e hc hφ)
  norm_num at he
  exact he

end HarmonicMap
