module

public import HarmonicMap.Defs.SelfRadialPair
import HarmonicMap.SixSphere.SelfModeDirectional
import HarmonicMap.SixSphere.SelfPairDerivative
import Mathlib.Tactic.FunProp

/-!
# Continuity of the adjacent radial integrand

III.2C.4 (HT2), `main.tex` lines 11444–11482. Before moving derivatives
between the inputs, each term extends continuously to the closed interval.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => Fin 6 → 𝓛

private theorem mode_product_continuous {s : Set ℝ} {J : ℝ → 𝔽} {x y : ℝ → 𝓑}
    (hJ : ContinuousOn J s) (hx : ContinuousOn x s) (hy : ContinuousOn y s) :
    ContinuousOn (fun t => selfModeProduct (J t) (x t) (y t)) s := by
  simp_rw [self_mode_product_sum (J _) _ _]
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hk : ContinuousOn (fun t => J t k) s :=
    (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ).continuous.comp_continuousOn hJ
  refine hk.mul ?_
  unfold selfModeProduct
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact ((sphereMul 5 (EuclideanSpace.single k 1)).continuous.comp_continuousOn
    (continuousOn_pi.mp hx j)).inner (continuousOn_pi.mp hy j)

/-- Continuous angular inputs and radial derivatives give a continuous raw integrand. -/
theorem self_pair_raw_continuous (i : ℕ) (b v : 𝔽) {J M : ℝ → 𝔽} {x y X Y : ℝ → 𝓑}
    (hJ : ContinuousOn J (Icc (-1) 1)) (hM : ContinuousOn M (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1)) :
    ContinuousOn (fun t => selfPairRaw i t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t) (Y t)) (Icc (-1) 1) := by
  have hd : ContinuousOn (selfPairDOne b v) (Icc (-1) 1) := by unfold selfPairDOne; fun_prop
  have hD : ContinuousOn (selfPairD b v) (Icc (-1) 1) := by unfold selfPairD; fun_prop
  have hP : ContinuousOn (selfPairP b v) (Icc (-1) 1) := by unfold selfPairP; fun_prop
  have hL : ContinuousOn (fun t => M t + selfPairP b v t -
      (2 * (i : ℝ) + 8) • selfPairDOne b v t) (Icc (-1) 1) :=
    (hM.add hP).sub (hd.const_smul (2 * (i : ℝ) + 8))
  have hR : ContinuousOn (fun t => M t + selfPairP b v t +
      (2 * (i : ℝ) + 2) • selfPairDOne b v t) (Icc (-1) 1) :=
    (hM.add hP).add (hd.const_smul (2 * (i : ℝ) + 2))
  have ht : ContinuousOn (fun t : ℝ => 2 * t) (Icc (-1) 1) :=
    continuousOn_const.mul continuousOn_id
  exact (((mode_product_continuous hJ hx hy).add (self_pair_continuous hL hx hy)).add
    (self_pair_continuous hR hy hx)).sub (ht.mul
      ((self_pair_continuous hD hX hy).add (self_pair_continuous hD hY hx)))

end HarmonicMap
