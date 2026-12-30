module

public import HarmonicMap.SixSphere.SelfWHMixedSeries
public import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.Linarith

/-!
# The high mixed series on the link

III.4E.2 of `main.tex`. Apply the angular estimate to the
strong deviation from the identity. These are precisely the
projections used by the mixed series of (4C.4).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- The (AW3) estimate for a single latitude of a smooth link. -/
theorem self_wh_mixed_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α z : ℝ) (hz : z ^ 2 ≤ 1)
    (hR : selfWRSixR β Y ≤ 1 - 1.63 * α ^ 2) (hl : α ^ 2 ≤ 0.10) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let y := fun w => (⟪U z w, b⟫ : ℝ)
    let g := fun i (η : 𝕋) => p z η i - (η : 𝔽) i
    let C := fun i => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let D := fun n k => harmonicProj 5 n (g k)
    let Q := fun n j => ∑ k, degreeStep 5 (n + 1) k (D j k)
    let A := fun n => (selfModeU n)⁻¹ • Q n n
    let L := fun n => (selfModeV (n + 2))⁻¹ • Q n (n + 2)
    let V := fun n => harmonicProj 5 (n + 1) (fun η : 𝕋 => y η)
    let T := fun n : ℕ => C (-(n : ℝ)) * ⟪Q n n, V n⟫ +
      C ((n : ℝ) + 6) * ⟪Q n (n + 2), V n⟫
    let F := fun n : ℕ => 9 * ‖A n‖ ^ 2 + 9 * ‖L n‖ ^ 2 +
      1.5 * ((n : ℝ) + 1) * (n + 5) * ‖V n‖ ^ 2
    |2 * r z * (∑' n, T n) - 2 * r z * T 0 - 2 * r z * T 1| ≤
      (4.42 * r z * ‖A 2‖ ^ 2 + 12.1 * ‖L 2‖ ^ 2 + 42 * ‖V 2‖ ^ 2) +
      (5.6 * ‖A 3‖ ^ 2 + 11.6 * ‖L 3‖ ^ 2 + 46 * ‖V 3‖ ^ 2) + (∑' i, F (i + 4)) := by
  intro B a b r U p y g C D Q A L V T F
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  have cp : Continuous (fun η : 𝕋 => p z η) := self_aw_slice (self_aw_coordinates hu e f).2 hz'
  have h₁ (i) : Continuous (g i) := by
    let J := EuclideanSpace.proj (𝕜 := ℝ) i
    exact (J.continuous.comp cp).sub (J.continuous.comp continuous_subtype_val)
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z hz).inner ℝ contDiffOn_const
  exact self_wh_mixed_series β Y α z hR hl hz g h₁ hy

end HarmonicMap
