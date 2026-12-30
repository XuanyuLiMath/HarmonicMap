module

public import HarmonicMap.SixSphere.SelfAWCoordinates
public import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# The odd angular mean for the zero-to-one pairing

III.5E.2 of `main.tex`, (OC5). The angular displacement cancels
under odd reflection, leaving the odd part of the link average.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Each degree-zero coordinate of the odd displacement represents the odd mean. -/
theorem self_oc_five_mean {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let H := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun i => (H t i - H (-t) i) / 2)
    ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      ⇑(harmonicProj 5 0 (fun η : 𝕋 => F t η k)) =ᵐ[σ] fun _ => W t k := by
  intro ι a r Z q F H W t ht k
  let p := fun z (η : 𝕋) => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪u (Z z η), f i.castSucc⟫ : ℝ))
  let g := fun z (η : 𝕋) => p z η k
  have cg (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous (g z) :=
    (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ).continuous.comp
      (self_aw_slice (g := p) (self_aw_coordinates hu e f).2 hz)
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hF : (fun η : 𝕋 => F t η k) = fun η => (g t η - g (-t) η) / 2 := by
    funext η
    change 1 / 2 * ((g t η - (η : 𝔽) k) + -1 * (g (-t) η - (η : 𝔽) k)) = _
    ring
  rw [hF]
  have hc : Continuous (fun η => (g t η - g (-t) η) / 2) :=
    ((cg t ht).sub (cg (-t) hn)).div_const 2
  have hm := self_mode_mean (memLp_of_continuous_sphere hc)
  rw [integral_div, integral_sub (integrable_sphere_of_continuous 5 _ (cg t ht))
    (integrable_sphere_of_continuous 5 _ (cg (-t) hn))] at hm
  exact hm

end HarmonicMap
