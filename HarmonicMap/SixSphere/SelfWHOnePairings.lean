module

public import HarmonicMap.SixSphere.SelfWHOneGram
public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pairings with the first three radial factors

III.4F.2 of `main.tex`, (WH6)–(WH8). Testing a linear combination
against each radial factor recovers the corresponding coefficient
times its squared norm.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓗" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))

/-- Testing the first three modes against a fixed angular vector. -/
theorem self_wh_one_pairings (a : 𝔼) (ha : ‖a‖ = 1) (A B C v : 𝓗) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let p := fun t => r t * t
    let q := fun t => r t * (t ^ 2 - 1 / 9)
    let V := fun t => r t • A + p t • B + q t • C
    (∫ t, r t * ⟪V t, v⟫ ∂ν) = 6 / 7 * ⟪A, v⟫ ∧
      (∫ t, p t * ⟪V t, v⟫ ∂ν) = 2 / 21 * ⟪B, v⟫ ∧
      (∫ t, q t * ⟪V t, v⟫ ∂ν) = 32 / 2079 * ⟪C, v⟫ := by
  intro ν r p q V
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cp : Continuous p := cr.mul continuous_id
  have cq : Continuous q := cr.mul ((continuous_id.pow 2).sub continuous_const)
  have h (w : ℝ → ℝ) (hw : Continuous w) :
      (∫ t, w t * ⟪V t, v⟫ ∂ν) = (∫ t, w t * r t ∂ν) * ⟪A, v⟫ +
        (∫ t, w t * p t ∂ν) * ⟪B, v⟫ + (∫ t, w t * q t ∂ν) * ⟪C, v⟫ := by
    have hi (g : ℝ → ℝ) (hg : Continuous g) (X : 𝓗) :
        Integrable (fun t => w t * g t * ⟪X, v⟫) ν :=
      self_pair_integrable a ha ((hw.mul hg).mul continuous_const).continuousOn
    have iAB : Integrable (fun t => w t * r t * ⟪A, v⟫ + w t * p t * ⟪B, v⟫) ν :=
      (hi r cr A).add (hi p cp B)
    rw [← integral_mul_const, ← integral_mul_const, ← integral_mul_const,
      ← integral_add (hi r cr A) (hi p cp B), ← integral_add iAB (hi q cq C)]
    simp only [V, inner_add_left, real_inner_smul_left, mul_add, ← mul_assoc]
  have flip (g f : ℝ → ℝ) : (∫ t, g t * f t ∂ν) = ∫ t, f t * g t ∂ν :=
    integral_congr_ae (ae_of_all _ fun t => mul_comm (g t) (f t))
  obtain ⟨hr, hp, hq, hrp, hrq, hpq⟩ :
      (∫ t, r t ^ 2 ∂ν) = 6 / 7 ∧ (∫ t, p t ^ 2 ∂ν) = 2 / 21 ∧
      (∫ t, q t ^ 2 ∂ν) = 32 / 2079 ∧ (∫ t, r t * p t ∂ν) = 0 ∧
      (∫ t, r t * q t ∂ν) = 0 ∧ (∫ t, p t * q t ∂ν) = 0 := self_wh_one_gram a ha
  rw [h r cr, h p cp, h q cq, flip p r, flip q r, flip q p]
  simp only [← sq, hr, hp, hq, hrp, hrq, hpq, zero_mul, zero_add, add_zero, and_self]

end HarmonicMap
