module

public import HarmonicMap.SixSphere.SelfWREvenForm
public import HarmonicMap.SixSphere.SelfWROddForm
public import HarmonicMap.SixSphere.SelfWRWeight
import HarmonicMap.SixSphere.SelfWRSplit
import HarmonicMap.SixSphere.SelfWRProfiles
import Mathlib.Tactic.Linarith

/-!
# Weak angular average in the trial inequality

III.4A.1–3, `main.tex` lines 13618–13837. Combine both
radial parities with the original potential and restore the
constant charge. The derivative is multiplied by
one minus the squared height.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The amended estimate (WR) for the weak radial profile. -/
theorem self_wr_bound (a : 𝔼) (ha : ‖a‖ = 1) {y D : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt y (D t / (1 - t ^ 2)) t) (α : ℝ)
    {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let f := fun t => (y t + y (-t)) / 2
    let g := fun t => (y t - y (-t)) / 2 - α * t
    let m := ∫ t, f t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν)
    let η := fun t => f t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)
    (∫ t, t * y t ∂ν) = α / 7 →
    (∫ t, t ^ 2 * (selfWRW (r t) + 54) ^ 2 ∂ν) < 0.37 ∧
    -83.68 * m ^ 2 + 84.9 / 14 * m * b + 0.7015 * b ^ 2 +
        28.9 * (∫ t, η t ^ 2 ∂ν) + 3.07 * α ^ 2 +
        ((37 + 18 * τ) * (∫ t, g t ^ 2 ∂ν) - 28 * τ * (∫ t, (t * g t) ^ 2 ∂ν)) +
        2 * α * (∫ t, t * (selfWRW (r t) + 54) * g t ∂ν) ≤
      (∫ t, selfWRDensity α t (D t) (y t) ∂ν) +
        (2 * selfWRSeven / 7 - 1.75) * α ^ 2 := by
  intro ν r f g m b η h
  refine ⟨(self_wr_weight a ha).trans (by norm_num), ?_⟩
  obtain ⟨hf, hP, hdf, he, hg, hQ, hdg, ho, h₀⟩ := self_wr_profiles a ha hy hD hd α h
  have h₁ := self_wr_even_form a ha hf hP hdf he
  have h₂ := self_wr_odd_form a ha hg hQ hdg ho ht ht' α h₀
  have hcancel (x y : ℝ) : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
  simp only [hcancel] at h₂
  rw [self_wr_split a ha hy hD α]
  simpa only [add_assoc] using add_le_add h₁ h₂

end HarmonicMap
