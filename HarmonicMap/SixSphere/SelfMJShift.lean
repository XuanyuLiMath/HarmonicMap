module

public import HarmonicMap.Defs.SelfET
import HarmonicMap.SixSphere.SelfAKEvenExpand
import Mathlib.Tactic.Ring

/-!
# Centering the mass term in the even first mode

III.5H.1, III.6B.4 and III.7C.1 of `main.tex`. The trace coordinate
has the opposite sign from the deviation in (ET). Restoring the mean
therefore gives opposite signs in the two mixed terms.
-/

open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The three shifted scalar forms and the two pairings with the mean in (ET). -/
theorem self_mj_shift (O D S₀ : 𝕄) (h₀ p l R β u r : ℝ) :
    let h := h₀ - selfAKTrace O
    let S := selfAKSym O - S₀
    let N := selfAKSkew O
    let A := fun (W F a : ℝ) => (6.3536 + 1.14 * r ^ 2) * F ^ 2 -
      (50.2 + 13.5 * r ^ 2) * W ^ 2 + (a - u) * W ^ 2
    selfETForm O D S₀ h₀ p l R β u r =
      A h (-selfAKTrace D) (selfETTrace p l R r) +
      A ‖S‖ ‖selfAKSym D‖ (selfETSym p β r) +
      A ‖N‖ ‖selfAKSkew D‖ (selfETSkew p r) +
      2 * u * (h₀ * h - (∑ i, ∑ j, S₀ i j * S i j)) - u * (h₀ ^ 2 + ‖S₀‖ ^ 2) := by
  dsimp only [selfETForm]
  rw [self_ak_restore, self_ak_pair]
  ring

end HarmonicMap
