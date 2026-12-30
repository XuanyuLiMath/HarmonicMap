module

public import HarmonicMap.Defs.SelfET
public import HarmonicMap.SixSphere.SelfAKFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combining the three potentials in (ET)

III.5H.1 of `main.tex`. The weak mass and the cubic cost
both apply to the shifted matrix. The remaining charges apply
to its centered components.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The potentials in (AK2) after the payments in (4G.4), (FI25) and (EC2). -/
theorem self_et_point (O D S₀ : 𝕄) (h₀ p l R β hB g z r : ℝ) (hr : r ^ 2 = 1 - z ^ 2) :
    let h := selfAKTrace O
    let H := h - h₀
    let S := selfAKSym O
    let T := S - S₀
    let N := selfAKSkew O
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    let C := 20.3558 + 0.684 * (1 - p ^ 2) * r - (37 - 10 * p) * l +
      z ^ 2 * (42.7562 / (1 + r) - 28.20 + 9.8865 * r)
    let V := (6.3536 + 1.14 * (1 - z ^ 2)) *
      (‖selfAKSym D‖ ^ 2 + ‖selfAKSkew D‖ ^ 2 + selfAKTrace D ^ 2)
    selfETForm O D S₀ h₀ p l R β (hB + 0.494 * p ^ 2 * Real.sqrt g) r =
      V + selfAKEvenBound T N H p r + C * H ^ 2 - 1.04 * Q * H ^ 2 -
        14 * R * ((1 - z ^ 2) / selfWRSixW (z ^ 2) * H ^ 2) -
        (5 + 4 * β) * ‖T‖ ^ 2 - 2.92 * z ^ 2 * ‖N‖ ^ 2 -
        hB * (‖O‖ ^ 2 / 6) - 0.494 * p ^ 2 * Real.sqrt g * ‖P‖ ^ 2 := by
  intro h H S T N P Q C V
  obtain ⟨-, -, -, hO, hm⟩ := self_ak_frame O
  have hp : ‖P‖ ^ 2 = ‖O‖ ^ 2 / 6 := by
    change O = Real.sqrt 6 • P at hO
    rw [hO, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    ring
  have hx : 1 - r ^ 2 = z ^ 2 := by linarith
  have ht : S₀ + T = S := by unfold T; rw [add_comm, sub_add_cancel]
  have hh : -h₀ + -H = -h := by unfold H; ring
  change ‖O‖ ^ 2 / 6 = h ^ 2 + ‖S‖ ^ 2 + ‖N‖ ^ 2 at hm
  rw [hp, hm]
  unfold selfETForm selfETTrace selfETSym selfETSkew selfAKEvenBound V C Q
  dsimp only
  rw [ht, hh, hx, ← hr]
  ring

end HarmonicMap
