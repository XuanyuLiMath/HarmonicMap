module

public import HarmonicMap.Defs.SelfAKSquare
public import HarmonicMap.Defs.SelfAngularL2
import HarmonicMap.SixSphere.SelfAngularL2Mass
import HarmonicMap.SixSphere.SelfAngularL2Matrix
import HarmonicMap.SixSphere.SelfAKLowerSplit

/-!
# Continuity of the cubic energy and the two shifted squares

III.5A.1 of `main.tex`, (5A.2). The two projections and the shift
are continuous in angular L². The energy uses just their squared
masses and one angular inner product.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_square_mass {F : ℝ → 𝕋 → 𝔽} (hf : IsAngularL2Family F) (c : ℝ) :
    ContinuousOn (fun t => ∫ η, c * ‖F t η‖ ^ 2 ∂σ) (Icc (-1) 1) := by
  simp_rw [integral_const_mul]
  exact continuousOn_const.mul (self_angular_l2_sq hf)

private theorem ak_square_energy {F G P B : ℝ → 𝕋 → 𝔽}
    (hf : IsAngularL2Family F) (hg : IsAngularL2Family G)
    (hp : IsAngularL2Family P) (hb : IsAngularL2Family B) :
    ContinuousOn (fun t => ∫ η, 150 * ‖F t η‖ ^ 2 + 100 * ‖G t η‖ ^ 2 +
      2 * ⟪P t η, B t η⟫ ∂σ) (Icc (-1) 1) := by
  have hc := (continuousOn_const (c := (2 : ℝ))).mul (self_angular_l2_inner hp hb)
  refine (((ak_square_mass hf 150).add (ak_square_mass hg 100)).add hc).congr fun t ht => ?_
  have iF := (self_angular_l2_mem hf ht).norm.integrable_sq.const_mul (150 : ℝ)
  have iG := (self_angular_l2_mem hg ht).norm.integrable_sq.const_mul (100 : ℝ)
  have iFG : Integrable (fun η => 150 * ‖F t η‖ ^ 2 + 100 * ‖G t η‖ ^ 2) σ := iF.add iG
  have iP : Integrable (fun η => 2 * ⟪P t η, B t η⟫) σ :=
    (self_ak_inner_integrable (self_angular_l2_mem hp ht)
      (self_angular_l2_mem hb ht)).const_mul (2 : ℝ)
  rw [integral_add iFG iP, integral_add iF iG, integral_const_mul (2 : ℝ)]
  rfl

/-- All three terms in the square completion (5A.2) vary continuously with height. -/
theorem self_ak_square_continuous {B P : ℝ → 𝕋 → 𝔽}
    (hb : IsAngularL2Family B) (hp : IsAngularL2Family P) {X Y W : ℝ → 𝕄}
    (cx : ContinuousOn X (Icc (-1) 1)) (cy : ContinuousOn Y (Icc (-1) 1))
    (cw : ContinuousOn W (Icc (-1) 1)) (a : ℝ) :
    ContinuousOn (fun t => selfAKCubicEnergy (B t) (P t) (X t) (W t) a) (Icc (-1) 1) ∧
    ContinuousOn (fun t => selfAKLowerSquare (X t) (Y t) (W t) a) (Icc (-1) 1) ∧
    ContinuousOn (fun t => selfAKComplementSquare (B t) (P t) (X t) (Y t)) (Icc (-1) 1) := by
  have hx := self_angular_l2_lower cx
  have hy := self_angular_l2_lower cy
  have hw := self_angular_l2_smul (continuousOn_const (c := a)) (self_angular_l2_lower cw)
  have hd := self_angular_l2_sub hb hx
  have hl := self_angular_l2_smul (continuousOn_const (c := (150 : ℝ)⁻¹))
    (self_angular_l2_add hy hw)
  have hk := self_angular_l2_smul (continuousOn_const (c := (100 : ℝ)⁻¹))
    (self_angular_l2_sub hp hy)
  exact ⟨ak_square_energy hx hd (self_angular_l2_add hp hw) hb,
    ak_square_mass (self_angular_l2_add hx hl) 150,
    ak_square_mass (self_angular_l2_add hd hk) 100⟩

end HarmonicMap
