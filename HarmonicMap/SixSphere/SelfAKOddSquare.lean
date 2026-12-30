module

public import HarmonicMap.Defs.SelfAK
public import HarmonicMap.Defs.SelfAngularL2
import HarmonicMap.SixSphere.SelfAngularL2Mass
import HarmonicMap.SixSphere.SelfAngularL2Matrix
import HarmonicMap.SixSphere.SelfAKShift

/-!
# The shifted square for the radially odd cubic

III.5A.1, (5A.2) of `main.tex`. Continuity of the shifted mass and the cost
gives continuity of the energy on the closed height interval.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Complete the square with weight 155, retaining the continuous shifted mass. -/
theorem self_ak_odd_square (T : 𝕄) {b : ℝ → 𝔽 → 𝔽}
    (cb : IsAngularL2Family (fun z η => b z η)) {A S : ℝ → 𝕄}
    (cA : ContinuousOn A (Icc (-1) 1)) (cS : ContinuousOn S (Icc (-1) 1))
    {t : ℝ → ℝ} (ct : ContinuousOn t (Icc (-1) 1)) :
    let B := fun z => degreePart 5 3 (b z)
    let C := fun z => selfAKCubic T (A z) (S z) (-t z / 4)
    let E := fun z => ∫ η : 𝕋, 155 * ‖B z η‖ ^ 2 + 2 * ⟪C z η, B z η⟫ ∂σ
    let Q := fun z => ∫ η : 𝕋, 155 * ‖B z η + (155 : ℝ)⁻¹ • C z η‖ ^ 2 ∂σ
    ContinuousOn E (Icc (-1) 1) ∧ ContinuousOn Q (Icc (-1) 1) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1, E z = Q z - (∫ η, ‖C z η‖ ^ 2 ∂σ) / 155 := by
  intro B C E Q
  have hB : IsAngularL2Family B := (self_angular_l2_projection (F := b) cb 3).2
  have ca : ContinuousOn (fun z => Real.sqrt 3 * (-t z / 4)) (Icc (-1) 1) :=
    continuousOn_const.mul (ct.neg.div_const 4)
  have hC : IsAngularL2Family C :=
    self_angular_l2_add (self_angular_l2_product T cA).2
      (self_angular_l2_smul ca (self_angular_l2_lower cS))
  have he (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      E z = Q z - (∫ η, ‖C z η‖ ^ 2 ∂σ) / 155 :=
    (self_ak_shift (B z) (C z) (self_angular_l2_mem hB hz)
      (self_angular_l2_mem hC hz) 155 (by norm_num)).2.2.2
  have cq : ContinuousOn Q (Icc (-1) 1) := by
    have hd := self_angular_l2_add hB (self_angular_l2_smul
      (continuousOn_const (c := (155 : ℝ)⁻¹)) hC)
    unfold Q
    simp_rw [integral_const_mul]
    exact continuousOn_const.mul (self_angular_l2_sq hd)
  exact ⟨(cq.sub ((self_angular_l2_sq hC).div_const 155)).congr he, cq, he⟩

end HarmonicMap
