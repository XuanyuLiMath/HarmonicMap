module

public import HarmonicMap.SixSphere.SelfWHVectorSeries
public import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.Linarith

/-!
# The centered vector pairing on a latitude of the link

III.4E.2, `main.tex` lines 15225–15256. The first term of (4C.5)
uses the strong target coordinates. After separating the first
harmonic, the remaining costs involve the displacement modes.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The same-degree costs on the link, with the degree-one pairing left explicit. -/
theorem self_wh_vector_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔽) (β Y α z : ℝ)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let y := fun w => (⟪U z w, a'⟫ : ℝ)
    let g := fun i (η : 𝕋) => p z η i - (η : 𝔽) i
    let D := fun n i => harmonicProj 5 n (g i)
    let V := fun n => harmonicProj 5 n (fun η : 𝕋 => y η)
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • (m + (0.2 : ℝ) • b)
    let w := 0.69 * β - 3.5 * (Y / 10) + (z ^ 2 - 1 / 7) * (0.45 * β + 1.5 * (Y / 10))
    let Q := 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * z ^ 2) + 0.369 * Real.sqrt R)
    let c := 62.5 * (α * z - w)
    let J := ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η => p z η i)
    let K := c * (∫ η : 𝕋, (y η - ∫ ξ : 𝕋, y ξ ∂σ) * ⟪p z η, j⟫ ∂σ)
    let M := fun n => ∑ i : Fin 6, ‖D n i‖ ^ 2
    let F := fun n => 3.2 * M n + 5 * ‖V n‖ ^ 2
    P + R ≤ 1 - 1.63 * α ^ 2 → Summable F ∧
      |K - c * ⟪V 1, J⟫| ≤ (2 * M 2 + Q ^ 2 / 8 * ‖V 2‖ ^ 2) +
        (2 * M 3 + Q ^ 2 / 8 * ‖V 3‖ ^ 2) + ∑' i, F (i + 4) := by
  intro B a a' r U p y
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  obtain ⟨hy, hp⟩ := self_aw_coordinates hu e f
  have cy : Continuous (fun η : 𝕋 => y η) := self_aw_slice hy hz'
  have cp : Continuous (fun η : 𝕋 => p z η) := self_aw_slice hp hz'
  exact self_wh_vector_series _ _ cy cp b m β Y α z hl hz

end HarmonicMap
