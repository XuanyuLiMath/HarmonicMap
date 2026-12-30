module

public import HarmonicMap.SixSphere.SelfECLeft
public import HarmonicMap.SixSphere.SelfECMatrix
public import HarmonicMap.SixSphere.SelfECDerivative
public import HarmonicMap.SixSphere.SelfECLowerMass
public import HarmonicMap.SixSphere.SelfECPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The even quadratic-to-cubic operator estimate

III.5G.2 of `main.tex`. Test the operator against an arbitrary cubic.
The right side uses the dual mass associated with the two eigenvalues
100 and 150 of the cubic form.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Dual form of (5G.2) with the actual derivative on the quadratic. -/
theorem self_ec_two (b v : 𝔽) {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B D T : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 2)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 3) (ht : ∀ l, T l ∈ sphericalHarmonic 5 2) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := (51.8925 * r - 4.7175 * r ^ 3) • b +
      ((-298.03125) * r + 27.09375 * r ^ 3) • v
    let L := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B k))
    let N := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (D k))
    let X := (∑ k, ‖B k‖ ^ 2) - 0.5 * ‖L‖ ^ 2
    let Y := (∑ k, ‖D k‖ ^ 2) + 0.5 * ‖N‖ ^ 2
    selfPairLeft 2 z 0 J M (selfPairDOne b v z) (selfPairD b v z)
        (selfPairP b v z) B D T ^ 2 ≤
      400 * r * (g / r ^ 2 * (0.30 * (∑ l, ‖T l‖ ^ 2) + 3.1 * X)) * Y := by
  intro g J M L N X Y
  let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
  let x := 1 - r ^ 2
  let U := ∑ l, ‖T l‖ ^ 2
  have hs : 0 ≤ σ := by unfold σ; positivity
  have hg : σ ≤ 0.60 * g := by
    unfold σ g
    linarith only [sq_nonneg ‖v‖]
  have hu : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ X := (self_ec_lower_mass hb).2
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hp := self_ec_price hr hr' hs hg (Real.sqrt X) (Real.sqrt U)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hx, Real.sq_sqrt hu] at hp
  have he := self_ec_left b v hz B D T
  dsimp only at he
  unfold J M
  rw [he, ← sq_abs]
  have hm := self_ec_matrix b v hr hr' hb hD
  have hd := self_ec_derivative b v hr.le hr' hz ht hD
  refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add hm hd)) 2).trans ?_
  change (Real.sqrt (400 * 3.1 * g * (1 / r - 0.42 * x)) * Real.sqrt X * Real.sqrt Y +
    Real.sqrt (0.655 * (4 * x) * (31.7 * σ)) * Real.sqrt U * Real.sqrt Y) ^ 2 ≤ _
  rw [← add_mul, mul_pow, Real.sq_sqrt hy]
  exact mul_le_mul_of_nonneg_right hp hy

end HarmonicMap
