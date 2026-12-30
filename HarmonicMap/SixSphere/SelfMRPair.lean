module

public import HarmonicMap.Defs.SelfLS
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Differentiating the three angular pairings

III.6B.4 of `main.tex`, (FL2). The lowering and raising coordinates
and the six tangential coordinates share the same radial scale.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)

private theorem mr_inner {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X Y : ℝ → V} {x y : V} {r t : ℝ}
    (hx : HasDerivAt X (r • x) t) (hy : HasDerivAt Y (r • y) t) (P : V →L[ℝ] E) :
    HasDerivAt (fun z => ⟪P (X z), P (Y z)⟫) (r * (⟪P x, P (Y t)⟫ + ⟪P (X t), P y⟫)) t := by
  have hX : HasDerivAt (fun z => P (X z)) (r • P x) t :=
    (P.hasFDerivAt.comp_hasDerivAt t hx).congr_deriv (map_smul P _ _)
  have hY : HasDerivAt (fun z => P (Y z)) (r • P y) t :=
    (P.hasFDerivAt.comp_hasDerivAt t hy).congr_deriv (map_smul P _ _)
  refine (hX.inner ℝ hY).congr_deriv ?_
  rw [real_inner_smul_right, real_inner_smul_left, ← mul_add, add_comm]

/-- The product rule for angular profiles with a common derivative weight. -/
theorem self_mr_pair {X Y : ℝ → 𝓢} {x y : 𝓢} {r t : ℝ}
    (hx : HasDerivAt X (r • x) t) (hy : HasDerivAt Y (r • y) t) :
    HasDerivAt (fun z => selfLSPair (X z) (Y z))
      (r * (selfLSPair x (Y t) + selfLSPair (X t) y)) t := by
  let J := ContinuousLinearMap.snd ℝ 𝓛 (𝓛 × 𝓑)
  have h₁ : HasDerivAt (fun z => ⟪(X z).1, (Y z).1⟫)
      (r * (⟪x.1, (Y t).1⟫ + ⟪(X t).1, y.1⟫)) t :=
    mr_inner hx hy (ContinuousLinearMap.fst ℝ 𝓛 (𝓛 × 𝓑))
  have h₂ : HasDerivAt (fun z => ⟪(X z).2.1, (Y z).2.1⟫)
      (r * (⟪x.2.1, (Y t).2.1⟫ + ⟪(X t).2.1, y.2.1⟫)) t :=
    mr_inner hx hy ((ContinuousLinearMap.fst ℝ 𝓛 𝓑).comp J)
  have h₃ : HasDerivAt (fun z => ∑ i, ⟪(X z).2.2 i, (Y z).2.2 i⟫)
      (∑ i, r * (⟪x.2.2 i, (Y t).2.2 i⟫ + ⟪(X t).2.2 i, y.2.2 i⟫)) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact mr_inner hx hy ((ContinuousLinearMap.proj i : 𝓑 →L[ℝ] 𝓛).comp
      ((ContinuousLinearMap.snd ℝ 𝓛 𝓑).comp J))
  refine ((h₁.add h₂).add h₃).congr_deriv ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  unfold selfLSPair
  ring

/-- Continuity of the angular pairing on the common parameter set. -/
theorem self_mr_pair_continuous {X Y : ℝ → 𝓢} {s : Set ℝ}
    (hx : ContinuousOn X s) (hy : ContinuousOn Y s) :
    ContinuousOn (fun z => selfLSPair (X z) (Y z)) s := by
  unfold selfLSPair
  refine ((hx.fst.inner hy.fst).add (hx.snd.fst.inner hy.snd.fst)).add ?_
  exact continuousOn_finsetSum _ fun i _ =>
    (continuousOn_pi.mp hx.snd.snd i).inner (continuousOn_pi.mp hy.snd.snd i)

end HarmonicMap
