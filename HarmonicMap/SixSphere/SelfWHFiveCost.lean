module

public import HarmonicMap.SixSphere.SelfWHAmplitude
public import HarmonicMap.SixSphere.SelfGPRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cost of the same-degree term before angular summation

III.4E.2 and (FR4) of `main.tex`. The combined moment budget
makes the bound uniform in height. The degree-two and degree-three
rows retain the sharper height-dependent cost.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Apply both (4C.5) cost estimates to the actual shifted strong moment. -/
theorem self_wh_five_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin 6 → E) (V : E) (b m : 𝔽) (β Y α z : ℝ)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) :
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • (m + (0.2 : ℝ) • b)
    let w := 0.69 * β - 3.5 * (Y / 10) + (z ^ 2 - 1 / 7) * (0.45 * β + 1.5 * (Y / 10))
    let Q := 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * z ^ 2) + 0.369 * Real.sqrt R)
    let H := |62.5 * (α * z - w) * ⟪V, ∑ i, j i • B i⟫|
    P + R ≤ 1 - 1.63 * α ^ 2 →
    Q ^ 2 < 64 ∧ H ≤ 2 * (∑ i, ‖B i‖ ^ 2) + Q ^ 2 / 8 * ‖V‖ ^ 2 ∧
      H ≤ 3.2 * (∑ i, ‖B i‖ ^ 2) + 5 * ‖V‖ ^ 2 := by
  intro P R j w Q H hs
  have hP : 0 ≤ P := by unfold P; positivity
  have hR : 0 ≤ R := by unfold R selfWRSixR; positivity
  have hj : ‖j‖ ^ 2 ≤ 0.11030 * P := (self_gp_ratio b m).2.2.1
  obtain ⟨hq, hq'⟩ := self_wh_q (α ^ 2) (z ^ 2) R P ‖j‖ (sq_nonneg _) (sq_nonneg _)
    hR hP hl hz hs (by linarith only [hj, hP])
  have hu : Q ^ 2 < 64 := hq.trans_lt hq'
  exact ⟨hu, self_wh_vector B V j (62.5 * (α * z - w)) Q
    (self_wh_amplitude β Y α z hz j) hu.le⟩

end HarmonicMap
