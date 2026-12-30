module

public import HarmonicMap.SixSphere.SelfMGOrthogonal
public import HarmonicMap.SixSphere.SelfMGRow
import Mathlib.Tactic.Ring

/-!
# The diagonal term of (ET2)

III.6B.4 of `main.tex`. Test the polarized identity with the
normalized third mode itself.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Normalization in the alternative polynomial syntax used in (RE12). -/
theorem self_mg_five (t : ℝ) :
    selfMGFive t = Real.sqrt (1 - t ^ 2) * (t ^ 4 - 6 / 13 * t ^ 2 + 3 / 143) /
      Real.sqrt (32 / 2079 * (216 / 5577)) := by
  unfold selfMGFive
  ring

/-- The constant-weight energy of the third mode is the diagonal coefficient D₃. -/
theorem self_mg_diagonal (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMGBase ν selfMGThree selfMGT = selfMGD := by
  intro ν
  obtain ⟨h₃, hT, -, -, hd⟩ := self_mg_mode
  obtain ⟨hu, -, hr, -, he⟩ := self_mg_orthogonal a ha
  have hi : (∫ t, selfMGThree t * selfMGThree t ∂ν) = 1 := by
    simp_rw [← sq]
    exact hu
  have hj : (∫ t, selfMGFive t * selfMGThree t ∂ν) = 0 := by
    simp_rw [mul_comm (selfMGFive _) (selfMGThree _)]
    exact he
  have h := self_mg_row a ha h₃.continuousOn hT.continuousOn hd hr
  change selfMGForm ν selfMGThree selfMGT selfMGThree selfMGT =
    selfMGD * (∫ t, selfMGThree t * selfMGThree t ∂ν) -
      selfMGC * (∫ t, selfMGFive t * selfMGThree t ∂ν) at h
  rw [hi, hj, mul_one, mul_zero, sub_zero] at h
  simpa only [selfMGBase, selfMGForm, pow_two] using h

end HarmonicMap
