module

public import HarmonicMap.SixSphere.SelfAKPrimitive
public import HarmonicMap.Defs.SelfWRWeight
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Removal of the equatorial singularity

III.5A.2 of `main.tex`. An odd scalar coefficient vanishes at zero. Its
divided difference gives the continuous representative of the shifted term.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weighted primitive and the regularized square are continuous up to both poles. -/
theorem self_ak_boundary {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1)) (h₀ : f 0 = 0)
    (hd : ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (D z / (1 - z ^ 2)) z) :
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let B := fun z => selfWRBc + 1.14 * s z
    let ν := fun z => 0.8875 - 0.30 * (1 - r z) ^ 2
    let L := fun z => s z / z + ν z * z
    let P := fun z => selfWRBc * (ν z * (6 - ν z) + (8 - ν z) * (1 - ν z) * s z) +
      1.14 * s z * (ν z * (8 - ν z) + (10 - ν z) * (1 - ν z) * s z) +
      B z * r z * z ^ 2 * (0.60 * (1 - r z))
    let F := fun z => s z ^ 3 * B z * L z * f z ^ 2
    let U := fun z => B z * D z ^ 2
    let V := fun z => P z * f z ^ 2
    ContinuousOn F (Icc (-1) 1) ∧ F (-1) = 0 ∧ F 1 = 0 ∧
      ContinuousOn U (Icc (-1) 1) ∧ ContinuousOn V (Icc (-1) 1) ∧
      ∃ W : ℝ → ℝ, ContinuousOn W (Icc (-1) 1) ∧
        ∀ z, z ≠ 0 → W z = B z * (D z - L z * f z) ^ 2 := by
  intro s r B ν L P F U V
  have cs : Continuous s := continuous_const.sub (continuous_id.pow 2)
  have cr : Continuous r := cs.sqrt
  have cB : Continuous B := continuous_const.add (continuous_const.mul cs)
  have cn : Continuous ν :=
    continuous_const.sub (continuous_const.mul ((continuous_const.sub cr).pow 2))
  have cP : Continuous P := by unfold P; fun_prop
  have cq : ContinuousOn (dslope f 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨hf, (hd 0 (by norm_num)).differentiableAt⟩
  let R := fun z => s z * dslope f 0 z + ν z * z * f z
  have cR : ContinuousOn R (Icc (-1) 1) :=
    (cs.continuousOn.mul cq).add ((cn.mul continuous_id).continuousOn.mul hf)
  have eR (z : ℝ) (hz : z ≠ 0) : R z = L z * f z := by
    unfold R L
    rw [dslope_of_ne f hz, slope_def_field, h₀, sub_zero, sub_zero]
    ring
  refine ⟨?_, by norm_num [F, s], by norm_num [F, s], cB.continuousOn.mul (hD.pow 2),
    cP.continuousOn.mul (hf.pow 2), fun z => B z * (D z - R z) ^ 2,
    cB.continuousOn.mul ((hD.sub cR).pow 2), fun z hz => by simp only [eR z hz]⟩
  refine ((((cs.pow 3).mul cB).continuousOn.mul cR).mul hf).congr fun z _ => ?_
  change F z = s z ^ 3 * B z * R z * f z
  by_cases hz : z = 0
  · simp [hz, h₀, F]
  rw [eR z hz]
  unfold F
  ring

end HarmonicMap
