module

public import HarmonicMap.SixSphere.SelfEvenTarget
public import HarmonicMap.SixSphere.SelfEvenAmbient
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The off-diagonal quadratic mass in the matched target frame

III.3C.2, `main.tex` lines 12469–12533, (3C.1). Fix both source
indices before changing the target basis. This keeps the weight on
the first source index and excludes the diagonal in either frame.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The off-diagonal contribution to Θ in the two target frames. -/
theorem self_even_mixed_off {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (x : Fin 7 → ℝ)
    {T : Fin 7 → 𝔼 →L[ℝ] 𝔼} {h : Fin 7 → 𝔼 → ℝ}
    (hT : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (T α) (h α)) :
    let P := fun r => harmonicProj 6 2 (fun ξ => ⟪u ξ, f r⟫)
    (2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪T α (e i), e j⟫ ^ 2) =
      ∑ r, ∑ i, x i * ∑ j ∈ univ.erase i, selfEvenEntry e (P r) i j ^ 2 := by
  intro P
  have rows (A : Fin 7 → Fin 7 → Fin 7 → ℝ) :
      (∑ r, ∑ i, x i * ∑ j ∈ univ.erase i, A r i j) =
        ∑ i, x i * ∑ j ∈ univ.erase i, ∑ r, A r i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, sum_comm]
  rw [rows (fun α i j => ⟪T α (e i), e j⟫ ^ 2),
    rows (fun r i j => selfEvenEntry e (P r) i j ^ 2), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_sum]
  refine congrArg (x i * ·) (sum_congr rfl fun j _ => ?_)
  rw [mul_sum]
  exact (sum_congr rfl fun α _ => (self_even_ambient hu e hT α i j).symm).trans
    (self_even_target hu e f i j).symm

end HarmonicMap
