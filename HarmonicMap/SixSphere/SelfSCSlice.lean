module

public import HarmonicMap.Defs.SelfSCForm
public import HarmonicMap.SixSphere.SelfSCPoint
public import HarmonicMap.SixSphere.SelfSCAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The strong current at an interior height

III.5C.3 of `main.tex`. Use the weighted projection only inside its
error term. The other entries of the current have polynomial
representatives at the endpoints.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The pointwise estimate in (SC3) with the affine test and actual radial weights. -/
theorem self_sc_slice (b m : 𝔽) {t : ℝ} (ht : 0 < 1 - t ^ 2) (F Y D : 𝔽) :
    let s := 1 - t ^ 2
    let r := Real.sqrt s
    let v := m + (0.2 : ℝ) • b
    let P := m + (s⁻¹ - 5 / 4) • b
    let W := (214 - 178 * s) • b + (15 - 251 * s) • v
    let R := selfSCB r • b + selfSCV r • v
    let w := t * (1 - 0.8 * t ^ 2)
    let u := -1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2
    selfSCShift b m t Y D - selfSCCost b m t + (⟪F, W⟫ - ‖R‖ ^ 2 / s / 24) ≤
      6 * (s * ‖F‖ ^ 2) + 24 * (s * ‖F - P‖ ^ 2) + selfSCForm b m t F Y D +
      45 * Real.sqrt 5 / 6 * (w * ⟪D, b⟫ - u * ⟪Y, b⟫) := by
  intro s r v P W R w u
  let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  let Q := m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let A := (63.75 * (1 + 0.10 * t ^ 2) * r) • j + selfPairP b v t
  let B := (30.15375 - 3.2385 * s - 0.14025 * s ^ 2) •
    (s • m + (1 - 1.25 * s) • b)
  let E := (2 : ℝ) • B + (62.4 : ℝ) • Q + (45 * u) • b
  have hp : V • P = B := self_sc_weight ht b m
  have he : A + (1 / 6 : ℝ) • E - W = R := self_sc_affine b m t ht.le
  have h := self_sc_point ht (sub_le_self _ (sq_nonneg t)) b P Q F Y D A W u w
  dsimp only at h
  rw [← he]
  have hr : (30.15375 * (1 - t ^ 2) - 3.2385 * (1 - t ^ 2) ^ 2 -
      0.14025 * (1 - t ^ 2) ^ 3) • P = B := hp
  rw [hr, add_assoc (6 * _ + 24 * _) _ ((26 + _) * _ + _)] at h
  exact h

end HarmonicMap
