module

public import HarmonicMap.SixSphere.SelfRotationTheta
public import HarmonicMap.SixSphere.SelfEvenEntry
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.NormNum

/-!
# The full weighted quadratic mass in normalized entries

III.3A.1 and III.3C.2, `main.tex` lines 11811–11816 and 12483–12502.
The factor 2/63 in the mass of two lowering steps cancels the same
factor in the weighted identity, including when the degree-two mass is zero.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The full Θ in (3C.1), summed over an arbitrary orthonormal target frame. -/
theorem self_even_theta {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let P := fun r => harmonicProj 6 2 (fun ξ => ⟪u ξ, f r⟫)
    (sixHarmonics u x).θ * degreeMass u 2 =
      ∑ r, ∑ i, x i * ∑ j, selfEvenEntry e (P r) i j ^ 2 := by
  intro P
  have hP (r) : P r ∈ sphericalHarmonic 6 2 := harmonicProj_mem _ _ _
  apply mul_left_cancel₀ (by norm_num : (2 / 63 : ℝ) ≠ 0)
  refine (self_rotation_theta hu hF hs ht f).symm.trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (2 / 63 : ℝ), mul_sum _ _ (2 / 63 : ℝ)]
  exact congrArg (x i * ·) (sum_congr rfl fun j _ => (self_even_entry e (hP r) i j).2)

end HarmonicMap
