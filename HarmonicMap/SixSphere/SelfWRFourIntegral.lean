module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integration of the weak odd comparison

III.4B.4–6, (4B.2) of `main.tex`. Keep the products involving
the low projection Z grouped with their two moments.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- The integrated comparison with the six pairings grouped as in (4B.3). -/
theorem self_wr_four_integral {ν : Measure ℝ} (α l Z Q τ : ℝ)
    {P H V d c w k j u a X E L S : ℝ → ℝ}
    (hP : Integrable P ν) (hH : Integrable H ν) (hV : Integrable V ν)
    (hd : Integrable d ν) (hc : Integrable c ν) (hw : Integrable w ν)
    (hk : Integrable k ν) (hj : Integrable j ν) (hu : Integrable u ν)
    (ha : Integrable a ν) (hX : Integrable X ν) (hE : Integrable E ν)
    (hL : Integrable L ν) (hS : Integrable S ν)
    (h : ∀ᵐ t ∂ν, 2 * α * P t - Q * H t + V t +
      (l * d t + 2 * l * c t + 2 * α * w t + 2 * α * (k t + Z * j t) +
        2 * Z * (α * u t - a t)) -
      (13.5 * X t + 10 * τ * E t + 8 * L t) ≤ S t) :
    2 * α * (∫ t, P t ∂ν) - Q * (∫ t, H t ∂ν) + (∫ t, V t ∂ν) +
      (l * (∫ t, d t ∂ν) + 2 * l * (∫ t, c t ∂ν) + 2 * α * (∫ t, w t ∂ν) +
        2 * α * ((∫ t, k t ∂ν) + Z * (∫ t, j t ∂ν)) +
        2 * Z * (α * (∫ t, u t ∂ν) - (∫ t, a t ∂ν))) -
      (13.5 * (∫ t, X t ∂ν) + 10 * τ * (∫ t, E t ∂ν) + 8 * (∫ t, L t ∂ν)) ≤
    ∫ t, S t ∂ν := by
  have h₁ : Integrable (fun t => 2 * α * P t - Q * H t) ν :=
    (hP.const_mul _).sub (hH.const_mul _)
  have h₂ : Integrable (fun t => 2 * α * P t - Q * H t + V t) ν := h₁.add hV
  have hk' : Integrable (fun t => k t + Z * j t) ν := hk.add (hj.const_mul _)
  have hu' : Integrable (fun t => α * u t - a t) ν := (hu.const_mul _).sub ha
  have h₃ : Integrable (fun t => l * d t + 2 * l * c t) ν :=
    (hd.const_mul _).add (hc.const_mul _)
  have h₄ : Integrable (fun t => l * d t + 2 * l * c t + 2 * α * w t) ν :=
    h₃.add (hw.const_mul _)
  have h₅ : Integrable (fun t => l * d t + 2 * l * c t + 2 * α * w t +
      2 * α * (k t + Z * j t)) ν := h₄.add (hk'.const_mul _)
  have h₆ : Integrable (fun t => l * d t + 2 * l * c t + 2 * α * w t +
      2 * α * (k t + Z * j t) + 2 * Z * (α * u t - a t)) ν := h₅.add (hu'.const_mul _)
  have h₇ : Integrable (fun t => 13.5 * X t + 10 * τ * E t) ν :=
    (hX.const_mul _).add (hE.const_mul _)
  have h₈ : Integrable (fun t => 13.5 * X t + 10 * τ * E t + 8 * L t) ν :=
    h₇.add (hL.const_mul _)
  have hh := integral_mono_ae ((h₂.add h₆).sub h₈) hS h
  have he := integral_sub (h₂.add h₆) h₈
  simp only [Pi.add_apply, Pi.sub_apply] at hh he
  rw [he, integral_add h₂ h₆, integral_add h₁ hV,
    integral_sub (hP.const_mul _) (hH.const_mul _), integral_add h₅ (hu'.const_mul _),
    integral_add h₄ (hk'.const_mul _), integral_add h₃ (hw.const_mul _),
    integral_add (hd.const_mul _) (hc.const_mul _), integral_add h₇ (hL.const_mul _),
    integral_add (hX.const_mul _) (hE.const_mul _)] at hh
  simp only [integral_const_mul, integral_add hk (hj.const_mul Z),
    integral_sub (hu.const_mul α) ha] at hh
  exact hh

end HarmonicMap
