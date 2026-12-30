module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfTransverseAxis
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared transverse factors between degrees two and three

III.5D.2 of `main.tex`. The six unscaled entries in (5D.1)
are independent of the derivative placement and the radial parity.
-/

public section

namespace HarmonicMap

/-- The unscaled squares in (5D.1), including the top transverse order. -/
theorem self_oc_factors (p : ℕ) (hp : p ≤ 3) :
    let y := (p : ℝ) * (p + 3 : ℝ)
    let a := selfModeU 2 * selfTransverseA 3 p
    let b := -(selfModeU 2 * selfTransverseN 3 p) / 3
    let d := 2 * selfModeU 2 * selfTransverseL 3 p / (3 * 4)
    let c := selfChainWeight 2 p * Real.sqrt (4 * 5 / (3 * 6))
    let e := selfModeV 3 * selfTransverseN 2 p / 6
    let f := selfModeV 3 * selfTransverseL 2 p
    a ^ 2 = 0.21 - 0.0075 * y ∧ b ^ 2 = y / 720 ∧ d ^ 2 = (18 - y) / 7200 ∧
      c ^ 2 = (18 - y) / 72 ∧ e ^ 2 = y / 720 ∧
      (p ≤ 2 → f ^ 2 = 0.1875 - 0.01875 * y) := by
  intro y a b d c e f
  have hw (i : ℕ) (hi : p ≤ i + 1) :
      selfChainWeight i p ^ 2 =
        (((i : ℝ) + 1 - p) * (i + 4 + p)) / ((2 * i + 4) * (2 * i + 6)) := by
    have hn : 0 ≤ (i : ℝ) + 1 - p := sub_nonneg.mpr (by exact_mod_cast hi)
    exact Real.sq_sqrt (by positivity)
  have hu (i : ℕ) : selfModeU i ^ 2 = ((i : ℝ) + 1) / (2 * i + 6) :=
    Real.sq_sqrt (by positivity)
  have hv (i : ℕ) : selfModeV i ^ 2 = ((i : ℝ) + 3) / (2 * i + 2) :=
    Real.sq_sqrt (by positivity)
  have hn (i : ℕ) : selfTransverseN i p ^ 2 = y / (((i : ℝ) + 1) * (i + 3)) := by
    unfold y
    exact Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold a selfTransverseA y
    rw [mul_pow, div_pow, hu, hu, hw 3 (hp.trans (by decide))]
    push_cast
    ring
  · unfold b
    rw [div_pow, neg_sq, mul_pow, hu, hn]
    push_cast
    ring
  · unfold d y
    rw [self_transverse_lower_weight 2 p, div_pow, mul_pow, mul_pow, div_pow, hu, hv, hw 2 hp]
    push_cast
    ring
  · unfold c y
    rw [mul_pow, hw 2 hp, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  · unfold e
    rw [div_pow, mul_pow, hv, hn]
    push_cast
    ring
  · intro hp'
    unfold f y
    rw [self_transverse_lower_weight 1 p, mul_pow, div_pow, hv, hv, hw 1 hp']
    push_cast
    ring

end HarmonicMap
