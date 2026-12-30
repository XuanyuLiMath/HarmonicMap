module

public import HarmonicMap.SixSphere.SelfGPTail
import Mathlib.Tactic.Ring

/-!
# Odd masses after the zonal subtraction

III.2A.1 and III.4E.3 of `main.tex`. The tail of the odd component
in (GP2) is a difference of two convergent series.
-/

public section

namespace HarmonicMap

/-- The nonzonal tail in the coordinates of (RE7). -/
theorem self_cyl_difference {N Z : ℕ → ℝ} (hn : Summable N)
    (hE : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * N i)) :
    let E := fun i : ℕ => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let T := 34 * N 1 + ∑' i, E i * N (i + 2)
    let R := 34 * Z 1 ^ 2 + ∑' i, E i * Z (i + 2) ^ 2
    Summable (fun i => E i * Z (i + 2) ^ 2) →
      34 * (N 1 - Z 1 ^ 2) + (∑' i, E i * (N (i + 2) - Z (i + 2) ^ 2)) = T - R := by
  intro E T R hr
  have se : Summable (fun i => sphericalEigenvalue 6 (2 * i + 7) * N (i + 2)) :=
    (summable_nat_add_iff 2).mpr hE
  have sn := (summable_nat_add_iff 2).mpr hn
  have st : Summable (fun i => E i * N (i + 2)) := by
    refine ((se.mul_left 2.33).sub (sn.mul_left 47.78)).congr fun i => ?_
    unfold E
    rw [sub_mul, mul_assoc]
  unfold T R
  simp_rw [mul_sub]
  rw [st.tsum_sub hr]
  ring

end HarmonicMap
