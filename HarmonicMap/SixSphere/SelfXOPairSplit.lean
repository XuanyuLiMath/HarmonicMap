module

public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Separating the strong quadratic profile in the two weak pairings

III.4D.2, `main.tex` lines 14947–14959. The quadratic profile is
multiplied by the height in the odd remainder pairing and by the
weak weight in the even remainder pairing.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two signed terms in (XO) after removing the polynomial from the even strong average. -/
theorem self_xo_pair_split (a : 𝔼) (ha : ‖a‖ = 1) {e η w : ℝ → ℝ} {U V : ℝ → 𝔽}
    (he : ContinuousOn e (Icc (-1) 1)) (hη : ContinuousOn η (Icc (-1) 1))
    (hw : ContinuousOn w (Icc (-1) 1)) (hU : ContinuousOn U (Icc (-1) 1))
    (hV : ContinuousOn V (Icc (-1) 1)) (b v j : 𝔽) (α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun z : ℝ => (2.625 * z ^ 2 - 0.575) * ⟪b, j⟫ + ⟪v, j⟫
    let g := fun z => U z - ((2.625 * z ^ 2 - 0.575) • b + v)
    (∫ z, e z * (α * z * ⟪U z, j⟫ - w z * ⟪V z, j⟫) ∂ν) =
      α * ((∫ z, e z * z * ⟪g z, j⟫ ∂ν) + (∫ z, e z * z * P z ∂ν)) -
        (∫ z, e z * w z * ⟪V z, j⟫ ∂ν) ∧
    (∫ z, η z * (α * z * ⟪V z, j⟫ - w z * ⟪U z, j⟫) ∂ν) =
      α * (∫ z, η z * z * ⟪V z, j⟫ ∂ν) -
        ((∫ z, η z * w z * ⟪g z, j⟫ ∂ν) + (∫ z, η z * w z * P z ∂ν)) := by
  intro ν P g
  have hpair {l : ℝ → ℝ} {F G : ℝ → 𝔽} (hl : ContinuousOn l (Icc (-1) 1))
      (hF : ContinuousOn F (Icc (-1) 1)) (hG : ContinuousOn G (Icc (-1) 1)) :
      (∫ z, l z * (α * z * ⟪F z, j⟫ - w z * ⟪G z, j⟫) ∂ν) =
        α * (∫ z, l z * z * ⟪F z, j⟫ ∂ν) - (∫ z, l z * w z * ⟪G z, j⟫ ∂ν) := by
    have iF : Integrable (fun z => l z * z * ⟪F z, j⟫) ν := self_pair_integrable a ha
      ((hl.mul continuousOn_id).mul (hF.inner continuousOn_const))
    have iG : Integrable (fun z => l z * w z * ⟪G z, j⟫) ν := self_pair_integrable a ha
      ((hl.mul hw).mul (hG.inner continuousOn_const))
    rw [← integral_const_mul, ← integral_sub (iF.const_mul α) iG]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hsplit (d : ℝ → ℝ) (hd : ContinuousOn d (Icc (-1) 1)) :
      (∫ z, d z * ⟪U z, j⟫ ∂ν) =
        (∫ z, d z * ⟪g z, j⟫ ∂ν) + (∫ z, d z * P z ∂ν) := by
    have cg : ContinuousOn g (Icc (-1) 1) := hU.sub (by fun_prop)
    have ig : Integrable (fun z => d z * ⟪g z, j⟫) ν :=
      self_pair_integrable a ha (hd.mul (cg.inner continuousOn_const))
    have ip : Integrable (fun z => d z * P z) ν :=
      self_pair_integrable a ha (hd.mul (by unfold P; fun_prop))
    rw [← integral_add ig ip]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [g, P, inner_sub_left, inner_add_left, real_inner_smul_left]
    ring
  constructor
  · rw [hpair he hU hV, hsplit (fun z => e z * z) (he.mul continuousOn_id)]
  · rw [hpair hη hV hU, hsplit (fun z => η z * w z) (hη.mul hw)]

end HarmonicMap
