module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Stress contributions to the angular trial

III.2A.3–4, `main.tex` lines 10604–10665, 10714–10730 and 10773–10791.
Combine (Cyl) and (2A.1) to recover the coefficients A and B of (W7).
The angular part may already have been averaged at fixed height.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- Stress substitution when the two terms are integrated over different spaces. -/
theorem self_trial_stress_split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (z₁ : α → ℝ) (z₂ : β → ℝ)
    {G : α → ℝ} {J : β → ℝ} {E : ℝ} (C₀ a m₀ δ : ℝ)
    (hG : Integrable G μ) (hJ : Integrable J ν)
    (hzG : Integrable (fun t => z₁ t ^ 2 * G t) μ)
    (hzJ : Integrable (fun t => z₂ t ^ 2 * J t) ν)
    (hCyl : E - 25 / 4 = 3 / 4 * (∫ t, G t ∂μ) + 5 / 4 * (∫ t, J t ∂ν))
    (hA : (∫ t, (1 - 7 * z₂ t ^ 2) * J t ∂ν) = ∫ t, (1 + z₁ t ^ 2) * G t ∂μ) :
    let A := fun t => 5 / 4 * C₀ + m₀ * (1 - 7 * z₂ t ^ 2)
    let Bc := 3 / 4 * C₀ + δ * a ^ 2 - 2 * m₀
    let B := fun t => Bc + m₀ * (1 - z₁ t ^ 2)
    Integrable (fun t => B t * G t) μ ∧ Integrable (fun t => A t * J t) ν ∧
      C₀ * (E - 25 / 4) + δ * a ^ 2 * (∫ t, G t ∂μ) =
        (∫ t, B t * G t ∂μ) + (∫ t, A t * J t ∂ν) := by
  intro A Bc B
  have iG : Integrable (fun t => (1 + z₁ t ^ 2) * G t) μ := by
    simp only [add_mul, one_mul]
    exact hG.add hzG
  have iJ : Integrable (fun t => (1 - 7 * z₂ t ^ 2) * J t) ν := by
    simp only [sub_mul, one_mul, mul_assoc]
    exact hJ.sub (hzJ.const_mul 7)
  have eB (t : α) : B t * G t =
      (3 / 4 * C₀ + δ * a ^ 2) * G t - m₀ * ((1 + z₁ t ^ 2) * G t) := by
    unfold B Bc
    ring
  have eA (t : β) : A t * J t =
      5 / 4 * C₀ * J t + m₀ * ((1 - 7 * z₂ t ^ 2) * J t) := by
    unfold A
    ring
  simp_rw [eB, eA]
  refine ⟨(hG.const_mul _).sub (iG.const_mul m₀), (hJ.const_mul _).add (iJ.const_mul m₀), ?_⟩
  rw [integral_sub (hG.const_mul _) (iG.const_mul m₀),
    integral_add (hJ.const_mul _) (iJ.const_mul m₀)]
  simp only [integral_const_mul, hCyl, hA]
  ring

/-- Stress substitution for axial and angular energies on the same space. -/
theorem self_trial_stress {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (z : α → ℝ) {G J : α → ℝ} {E : ℝ} (C₀ a m₀ δ : ℝ)
    (hG : Integrable G μ) (hJ : Integrable J μ)
    (hzG : Integrable (fun t => z t ^ 2 * G t) μ)
    (hzJ : Integrable (fun t => z t ^ 2 * J t) μ)
    (hCyl : E - 25 / 4 = 3 / 4 * (∫ t, G t ∂μ) + 5 / 4 * (∫ t, J t ∂μ))
    (hA : (∫ t, (1 - 7 * z t ^ 2) * J t ∂μ) = ∫ t, (1 + z t ^ 2) * G t ∂μ) :
    let A := fun t => 5 / 4 * C₀ + m₀ * (1 - 7 * z t ^ 2)
    let Bc := 3 / 4 * C₀ + δ * a ^ 2 - 2 * m₀
    let B := fun t => Bc + m₀ * (1 - z t ^ 2)
    Integrable (fun t => B t * G t + A t * J t) μ ∧
      C₀ * (E - 25 / 4) + δ * a ^ 2 * (∫ t, G t ∂μ) = ∫ t, B t * G t + A t * J t ∂μ := by
  obtain ⟨iB, iA, h⟩ := self_trial_stress_split z z C₀ a m₀ δ hG hJ hzG hzJ hCyl hA
  exact ⟨iB.add iA, h.trans (integral_add iB iA).symm⟩

end HarmonicMap
