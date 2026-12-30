module

public import HarmonicMap.SixSphere.SelfMomentFourCenter
public import HarmonicMap.Defs.SelfOdd
import Mathlib.Tactic.Module

/-!
# The strong cubic residual in the singular frame

III.3E.3, `main.tex` lines 13223–13258. Both centers are even
under the seventh-coordinate reflection.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The strong cubic in (M.4), with the squared mass of its residual. -/
theorem self_moment_four_cubic {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    {U F : Fin 6 → 𝓛} {V P : Fin 7 → 𝓛} {b : Fin 6 → ℝ}
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (ht : ∀ i, T (U i) = U i)
    (hV : ∀ r, V r ∈ sphericalHarmonic 6 3)
    (hP : ∀ r, P r ∈ sphericalHarmonic 6 3)
    (hpt : ∀ r, T (P r) = (if Fin.last 6 = r then (-1 : ℝ) else 1) • P r)
    (hf : ∀ i : Fin 6, P i.castSucc = b i • U i + F i)
    (hp : ∀ i j, ⟪U j, F i⟫ = 0)
    (a C B : Fin 6 → ℝ) (c o D : ℝ)
    (hc : ∀ i, c * (99 / 128) * a i - C i / 23.36 = (o + B i) / Real.sqrt 6) :
    let E := selfRadialEven T (selfStrongTarget V)
    let O := selfRadialOdd T (selfStrongTarget V)
    let A := fun i j => ⟪U j, E i⟫
    let Z := fun i => E i - ∑ j, A i j • U j
    let L := fun i j : Fin 6 => A i.castSucc j -
      (if i = j then c * (99 / 128) * a i else 0) + (if i = j then C i / 23.36 else 0)
    let W := fun i : Fin 6 => V i.castSucc - ((o + B i) / Real.sqrt 6) • U i - D⁻¹ • F i
    (∀ i, T (E i) = E i) → (∀ i, T (O i) = -O i) →
    (∀ i, F i ∈ sphericalHarmonic 6 3) ∧ (∀ i, T (F i) = F i) ∧
      (∀ i, W i ∈ sphericalHarmonic 6 3) ∧
      (∑ i, ‖W i‖ ^ 2) = (∑ i, ∑ j, L i j ^ 2) +
        (∑ i : Fin 6, ‖Z i.castSucc - D⁻¹ • F i‖ ^ 2) + selfOddMass O := by
  intro E O A Z L W he ho
  have hF (i) : F i ∈ sphericalHarmonic 6 3 := by
    rw [show F i = P i.castSucc - b i • U i by rw [hf, add_sub_cancel_left]]
    exact Submodule.sub_mem _ (hP _) (Submodule.smul_mem _ _ (hU _))
  have hT (i) : T (F i) = F i := by
    have h := hpt i.castSucc
    rw [ite_eq_right (Fin.castSucc_ne_last i).symm, one_smul, hf, map_add, map_smul, ht] at h
    exact add_left_cancel h
  refine ⟨hF, hT, fun i => Submodule.sub_mem _ (Submodule.sub_mem _ (hV _)
    (Submodule.smul_mem _ _ (hU _))) (Submodule.smul_mem _ _ (hF _)), ?_⟩
  have hO : selfOddMass O = ∑ i : Fin 6, ‖O i.castSucc‖ ^ 2 := by
    have hlast : O (Fin.last 6) = 0 := by simp [O, selfRadialOdd, selfStrongTarget]
    rw [selfOddMass, Fin.sum_univ_castSucc, hlast, norm_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero]
  rw [hO, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : V i.castSucc = E i.castSucc + O i.castSucc := by
    simp only [E, O, selfRadialEven, selfRadialOdd, selfStrongTarget, Fin.castSucc_ne_last,
      ite_false]
    module
  change ‖V i.castSucc - ((o + B i) / Real.sqrt 6) • U i - D⁻¹ • F i‖ ^ 2 = _
  rw [h, ← hc i]
  exact self_moment_four_center hu ht (he _) (ho _) (hT i) (hp i) i
    (c * (99 / 128) * a i) (C i / 23.36) D

end HarmonicMap
