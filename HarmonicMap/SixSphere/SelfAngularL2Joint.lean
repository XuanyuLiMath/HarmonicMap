module

public import HarmonicMap.Defs.SelfAngularL2
public import HarmonicMap.SixSphere.SelfAngularL2
import HarmonicMap.Sphere.Measure
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous angular slices in L²

III.5A.1 of `main.tex`. Restrict to the compact height interval before passing to
continuous angular functions. An ambient extension in height is optional.
-/

open MeasureTheory Metric Matrix Finset Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

/-- Joint continuity on the closed cylinder gives continuity into angular L². -/
theorem self_angular_l2_joint {F : ℝ → 𝕋 → 𝔽}
    (hf : ContinuousOn (Function.uncurry F) (Set.prod (Icc (-1 : ℝ) 1) Set.univ)) :
    IsAngularL2Family F := by
  intro i
  let p := projIcc (-1 : ℝ) 1 (by norm_num)
  have hp : Continuous p := continuous_projIcc
  let q := fun w : ℝ × 𝕋 => ((p w.1 : ℝ), w.2)
  have hq : Continuous q :=
    (continuous_subtype_val.comp (hp.comp continuous_fst)).prodMk continuous_snd
  have h := hf.comp_continuous hq (fun w => ⟨(p w.1).property, mem_univ _⟩)
  let G : C(ℝ × 𝕋, ℝ) :=
    ⟨_, (EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp h⟩
  let P := ContinuousMap.toLp (E := ℝ) 2 σ ℝ
  refine ⟨fun t => P (G.curry t), (P.continuous.comp G.curry.continuous).continuousOn,
    fun t ht => ?_⟩
  refine (ContinuousMap.coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ) (G.curry t)).trans ?_
  refine Filter.Eventually.of_forall fun η => ?_
  change F (projIcc (-1 : ℝ) 1 (by norm_num) t) η i = F t η i
  rw [projIcc_of_mem _ ht]

end HarmonicMap
