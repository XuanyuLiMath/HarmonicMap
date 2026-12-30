module

public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfG18Parity
import Mathlib.Tactic.NormNum

/-!
# Reflection components of the centered strong cubic

III.3E.5–6, `main.tex` lines 13432–13458. Both centers in (M.4)
are fixed by reflection in the last axis. Subtracting them changes
only the reflection-even component of the cubic in (M.10).
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Split the squared mass of the centered cubic, keeping the two centers in the even part. -/
theorem self_moment_pair_center (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (V : Fin 7 → 𝓛) (U F : Fin 6 → 𝓛)
    (o D : ℝ) (B : Fin 6 → ℝ) (hu : ∀ i, T (U i) = U i) (hf : ∀ i, T (F i) = F i) :
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i =>
      ((o + B i) / Real.sqrt 6) • U i + D⁻¹ • F i
    let W := fun i : Fin 6 =>
      V i.castSucc - ((o + B i) / Real.sqrt 6) • U i - D⁻¹ • F i
    (∑ i, ‖W i‖ ^ 2) = selfOddMass (selfStrongTarget (selfRadialEven T V) - C) +
      selfOddMass (selfStrongTarget (selfRadialOdd T V)) := by
  intro C W
  let P := selfStrongTarget V - C
  have hC (r) : T (C r) = C r := by
    induction r using Fin.lastCases with
    | last => simp only [C, Fin.lastCases_last, map_zero]
    | cast i => simp only [C, Fin.lastCases_castSucc, map_add, map_smul, hu, hf]
  have hP : (∑ i, ‖W i‖ ^ 2) = selfOddMass P := by
    rw [selfOddMass, Fin.sum_univ_castSucc (n := 6)]
    simp only [P, Pi.sub_apply, selfStrongTarget, Fin.castSucc_ne_last, ite_false, ite_true,
      C, Fin.lastCases_castSucc, Fin.lastCases_last, sub_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, sub_add_eq_sub_sub, W]
  have he : selfRadialEven T P = selfStrongTarget (selfRadialEven T V) - C := by
    funext r
    dsimp only [P, Pi.sub_apply, selfRadialEven]
    rw [map_sub, hC, ← add_sub_add_comm, smul_sub, ← two_smul ℝ,
      inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    unfold selfStrongTarget
    split
    · rw [map_zero, zero_add, smul_zero]
    · rfl
  have ho : selfRadialOdd T P = selfStrongTarget (selfRadialOdd T V) := by
    funext r
    dsimp only [P, Pi.sub_apply, selfRadialOdd]
    rw [map_sub, hC, sub_sub_sub_cancel_right]
    unfold selfStrongTarget
    split
    · rw [map_zero, sub_zero, smul_zero]
    · rfl
  rw [hP, ← he, ← ho]
  exact self_g_eighteen_parity_mass T P

end HarmonicMap
