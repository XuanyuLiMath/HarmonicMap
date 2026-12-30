module

public import HarmonicMap.Defs.SelfWD
public import HarmonicMap.SixSphere.SelfWDRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the two weak diagonals

III.4E.3 of `main.tex`. Subtract the costs of (4C.7) and the common
rotation estimate from the degree-two lower bound. The extra 36 on
the odd projection remains in its diagonal coefficient.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The two diagonal coefficients with the common 2.35 restored. -/
theorem self_wd_diagonal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b Y α z p Z : ℝ) (hz : z ^ 2 ≤ 1) (u v : V) :
    let x := z ^ 2
    let r := Real.sqrt (1 - x)
    let R := selfWRSixR b Y
    let l := α ^ 2
    let D := selfWRSixD b Y x
    let C := selfWRFourC b Y x
    let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * R + (395 - 76.5 * x) * l * x
    let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * R + (417 - 134.5 * x) * l * x
    let H := r * ((qE + 37 * p ^ 2) * ‖u‖ ^ 2 + (qO + 52 * p ^ 2) * ‖v‖ ^ 2)
    let M := ‖u‖ ^ 2 + ‖v‖ ^ 2
    (selfWDD false r R l (p ^ 2) Z + 2.35) * ‖u‖ ^ 2 +
      (selfWDD true r R l (p ^ 2) Z + 2.35) * ‖v‖ ^ 2 + H +
      (D + 2.625 + 2.15) * M - 2 * α * z * C * ⟪u, v⟫ + Z * M ≤
      (22.49 + 53.31 * (1 - x) + 9.34 / (1 - x) - 14 * r) * M + 36 * ‖v‖ ^ 2 := by
  intro x r R l D C qE qO H M
  let F := 6.25 * R + l * x * (88 + 62 * x + 286 * x ^ 2) / 8
  let T := 22.49 + 53.31 * (1 - x) + 9.34 / (1 - x) - 14 * r
  have hr : r ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hz)
  have hE : selfWDD false r R l (p ^ 2) Z + 2.35 + r * (qE + 37 * p ^ 2) +
      (F + 2.625 + 2.15) + Z = T := by
    simp [selfWDD, selfWDC, selfWDA, selfWDL, selfWDK, hr, qE, F, T]
    ring
  have hO : selfWDD true r R l (p ^ 2) Z + 2.35 + r * (qO + 52 * p ^ 2) +
      (F + 2.625 + 2.15) + Z = T + 36 := by
    simp [selfWDD, selfWDC, selfWDA, selfWDL, selfWDK, hr, qO, F, T]
    ring
  have h : (D + 2.625 + 2.15) * M - 2 * α * z * C * ⟪u, v⟫ ≤ (F + 2.625 + 2.15) * M :=
    self_wd_rotation b Y α z hz u v
  unfold M at h
  unfold H M
  unfold T at hE hO
  linarith only [h, congrArg (fun t => t * ‖u‖ ^ 2) hE, congrArg (fun t => t * ‖v‖ ^ 2) hO]

end HarmonicMap
