module

public import HarmonicMap.SixSphere.SelfHBRoundProfile

/-!
# The second angular projection in the two antipodal sectors

III.5D.2 and III.6A.1 of `main.tex`. The subtracted angular position
has zero degree-two projection. Angular reversal acts as the identity on
this degree. The projected derivatives agree on interior latitudes.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Degree two and its weighted velocity in the scalar round decomposition agree
with the corresponding coordinate of the reflected strong displacement. -/
theorem self_hb_two_profile {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 6) (odd : Bool) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let c : ℝ := if odd then -1 else 1
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t i => harmonicProj 5 2 (fun η : 𝕋 => F t η i)
    let X := fun t i => harmonicProj 5 2 (fun η : 𝕋 => D t η i)
    let y := fun ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := if odd then (fun ξ => (y ξ - y (-ξ)) / 2) else (fun ξ => (y ξ + y (-ξ)) / 2)
    let V := fun t => harmonicProj 5 2 (fun η : 𝕋 => H (Z t η))
    let W := fun t => harmonicProj 5 2 (fun η : 𝕋 => fderiv ℝ (homExt H) (Z t η) a)
    (∀ t ∈ Icc (-1 : ℝ) 1, V t = x t k) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, W t = X t k := by
  simpa only [neg_one_sq, mul_one] using
    self_hb_round_profile hu e f k odd 2 (Or.inl (by decide))

end HarmonicMap
