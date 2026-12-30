module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.SixSphere.SelfOddAngularPrice
import HarmonicMap.SixSphere.SelfAngularCoordinates

/-!
# Angular costs in the source frame at round degree five

III.3B.3 and III.5B, `main.tex` lines 12273–12289, 12344–12362 and 16872–16878.
Use the same source chart for every target row. In (RE12) the degree-five
term then pays for angular degrees one and five, with no higher modes.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The two angular costs and the cutoff for the seven rows of round degree five. -/
theorem self_odd_angular_rows (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 5) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let J := sphericalHarmonic 6 5 ⊓ LinearMap.ker (dirStep 6 4 a).toLinearMap
    let N := ∑ r, ‖J.starProjection (V r)‖ ^ 2
    ∃ f : Fin 7 → 𝔼 → ℝ, (∀ r, Continuous (f r)) ∧
      (∀ r, ⇑(V r) =ᵐ[μ] fun ξ => f r ξ) ∧
      let Y := fun r k z => harmonicProj 5 k (fun η => f r (F z η))
      (∀ r k, 5 < k → ∀ z, Y r k z = 0) ∧
        18.8 * (∑ r, ∫ z, ‖Y r 1 z‖ ^ 2 ∂ν) + 30 * (∑ r, ∫ z, ‖Y r 5 z‖ ^ 2 ∂ν) ≤
          18.8 * (selfOddMass V - N) + 30 * N := by
  intro B a ν F J N
  obtain ⟨B', P, hB, h, -, hp, -⟩ := self_angular_coordinates e
  have he : ⇑B' = B := funext hB
  have hr (r : Fin 7) := self_odd_angular_price B' a h (e.norm_eq_one _) P hp (hV r)
  rw [he] at hr
  choose f hf hrep hrow using hr
  refine ⟨f, hf, hrep, ?_⟩
  intro Y
  refine ⟨fun r => (hrow r).1, ?_⟩
  have hs := sum_le_sum (s := univ) fun r _ => (hrow r).2
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hs
  exact hs

end HarmonicMap
