module

public import HarmonicMap.SixSphere.SelfAdjacentTransport
import HarmonicMap.SixSphere.SelfAngularDisplacement
import Mathlib.Tactic.Linarith

/-!
# The length constraint in the strong target coordinates

III.2B.3–4, `main.tex` lines 11151–11198. The unit length of the
target gives the pointwise zero used in (2B.2) and (AX5), together
with the squared length of the tangential projection.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The displacement constraint, tangential length and radial component in the target frame. -/
theorem self_adjacent_length (C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ w, ⟪C w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1) (U : 𝔼) (w : 𝔽)
    (hU : ‖U‖ = 1) (hw : ‖w‖ = 1) :
    let p := C.toContinuousLinearMap.adjoint U
    let g := (⟪w, p⟫ : ℝ)
    let b := p - w
    let y := (⟪U, a⟫ : ℝ)
    g - 1 + (‖b‖ ^ 2 + y ^ 2) / 2 = 0 ∧
      ‖p - g • w‖ ^ 2 = ‖b‖ ^ 2 - (g - 1) ^ 2 ∧ ⟪w, b⟫ = g - 1 := by
  intro p g b y
  have he : U = C p + y • a := self_adjacent_frame_inverse C a h ha U
  have hu : ‖C p + y • a‖ = 1 := (congrArg norm he).symm.trans hU
  obtain ⟨hb, hg, -, -, -, ht, -⟩ := self_angular_displacement C a h ha p w y hu hw
  change ‖C p + y • a - C w‖ ^ 2 = 2 * (1 - g) at hb
  rw [add_sub_right_comm, ← map_sub, self_angular_norm C a h ha] at hb
  change ‖b‖ ^ 2 + y ^ 2 = 2 * (1 - g) at hb
  change ⟪w, b⟫ = -(1 - g) at hg
  change ‖p - g • w‖ ^ 2 + y ^ 2 = 2 * (1 - g) - (1 - g) ^ 2 at ht
  exact ⟨by linarith only [hb], by linarith only [hb, ht], by linarith only [hg]⟩

end HarmonicMap
