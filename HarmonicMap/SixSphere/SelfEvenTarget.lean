module

public import HarmonicMap.SixSphere.SelfEvenEntry
public import HarmonicMap.SixSphere.SelfG18Target
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.NormNum

/-!
# Quadratic entry masses in the matched target frame

III.3C.2, `main.tex` lines 12469–12533. For each pair of source
indices, two lowering steps recover the entry mass with the same
factor in both target frames.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The squared mass of each quadratic entry is independent of the target frame. -/
theorem self_even_target {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (i j : Fin 7) :
    let P := fun r => harmonicProj 6 2 (fun ξ => ⟪u ξ, f r⟫)
    (∑ r, selfEvenEntry e (P r) i j ^ 2) =
      ∑ α, selfEvenEntry e (componentClass 2 u α) i j ^ 2 := by
  intro P
  let A : 𝓛 →L[ℝ] 𝓛 := dirStep 6 0 (e j) ∘L dirStep 6 1 (e i)
  have hl (r) : ‖A (P r)‖ ^ 2 = 2 / 63 * selfEvenEntry e (P r) i j ^ 2 :=
    (self_even_entry e (harmonicProj_mem 6 2 (fun ξ => ⟪u ξ, f r⟫)) i j).2
  have hr (α) : ‖A (componentClass 2 u α)‖ ^ 2 =
      2 / 63 * selfEvenEntry e (componentClass 2 u α) i j ^ 2 :=
    (self_even_entry e (harmonicProj_mem 6 2 (fun ξ => u ξ α)) i j).2
  have h : (∑ r, ‖A (P r)‖ ^ 2) = ∑ α, ‖A (componentClass 2 u α)‖ ^ 2 :=
    self_g_eighteen_target_mass hu f 2 A
  simp only [hl, hr, ← mul_sum] at h
  exact mul_left_cancel₀ (by norm_num : (2 / 63 : ℝ) ≠ 0) h

end HarmonicMap
