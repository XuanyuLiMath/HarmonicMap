module

public import HarmonicMap.Defs.SelfLZ
public import HarmonicMap.SixSphere.SelfLZRadius
import HarmonicMap.SixSphere.SelfLGSquare
import Mathlib.Tactic.Ring

/-!
# The height coefficients of a radial entry

III.6A.5 and III.6C.3 of `main.tex`. Substitute the radius formulas
for the multipliers in (6A.3), keeping the weighted derivative of
the input separate.
-/

public section

namespace HarmonicMap

/-- The polynomial entry and its height representation agree on the full interval. -/
theorem self_mc_coefficients (i j k l m n d e : ℝ) (W D : ℝ → ℝ) (B V t : ℝ)
    (ht : 0 ≤ 1 - t ^ 2) :
    let c := selfLCNu t
    let U := selfLFU B V t
    let M := selfLFM B V t
    let H := selfLVH B V t
    let A := selfLVA B V t
    selfLZEntry i j k l m n d e W D B V t =
      (i * U + k * M + c * (j * U + l * M) + m * H + n * A) * W t +
        t * ((d + e * c) * selfLFD B V t) * D t := by
  obtain ⟨hc, hh, ha⟩ := self_lz_radius B V t ht
  have hs := Real.sq_sqrt ht
  dsimp only [selfLZEntry, selfLWC, selfLWD]
  rw [self_lg_coefficient i k 0 B V t rfl hs, self_lg_coefficient j l 0 B V t rfl hs,
    hc, hh, ha, hs, selfLFD]
  ring

end HarmonicMap
