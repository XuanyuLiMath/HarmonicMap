module

public import HarmonicMap.Defs.SelfSC
public import HarmonicMap.Defs.SelfRadialPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Polynomial identity for the strong current

III.5C.3 of `main.tex`. Subtract a single affine test in the squared
radius from the source on F. The original multiplier uses the
weighted projection via s times its value.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem sc_source (b v : 𝔽) (r : ℝ) :
    let s := r ^ 2
    let x := 1 - s
    let m := v - (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let P := m + (21 / 8 * (x - 1 / 7)) • b
    let W := (30.15375 - 3.2385 * s - 0.14025 * s ^ 2) •
      (s • m + (1 - 1.25 * s) • b)
    let E := (2 : ℝ) • W + (62.4 : ℝ) • P + (45 * (-1 + 9.4 * x - 7.2 * x ^ 2)) • b
    let D := (11 + 77.5 * x + 54 * x ^ 2) • b + (8 + 112 * x) • v
    let H := (63.75 * (1 + 0.10 * x) * r) • j + D + (1 / 6 : ℝ) • E
    H - ((214 - 178 * s) • b + (15 - 251 * s) • v) =
      selfSCB r • b + selfSCV r • v := by
  intro s x m j P W E D H
  unfold H E D W P j m x s selfSCB selfSCV
  module

/-- The two radius polynomials of (SC3) recover the source minus the affine test. -/
theorem self_sc_affine (b m : 𝔽) (t : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    let s := 1 - t ^ 2
    let r := Real.sqrt s
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let P := m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let W := (30.15375 - 3.2385 * s - 0.14025 * s ^ 2) •
      (s • m + (1 - 1.25 * s) • b)
    let E := (2 : ℝ) • W + (62.4 : ℝ) • P +
      (45 * (-1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2)) • b
    let H := (63.75 * (1 + 0.10 * t ^ 2) * r) • j + selfPairP b v t + (1 / 6 : ℝ) • E
    H - ((214 - 178 * s) • b + (15 - 251 * s) • v) =
      selfSCB r • b + selfSCV r • v := by
  intro s r v j P W E H
  have h := sc_source b v r
  dsimp only at h
  have hr : r ^ 2 = s := Real.sq_sqrt ht
  have hx : 1 - s = t ^ 2 := sub_sub_cancel _ _
  have hm : v - (0.2 : ℝ) • b = m := add_sub_cancel_right _ _
  rw [hr, hx, hm] at h
  exact h

end HarmonicMap
