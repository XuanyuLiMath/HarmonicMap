module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfTransverseAxis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared transverse factors between degrees three and four

III.5B.3 of `main.tex`. Evaluate the six squared factors of (TM)
before substituting the three scalar arguments. The last column
is scaled by the reciprocal of the retained lowering weight.
-/

public section

namespace HarmonicMap

/-- The entries of the scaled Frobenius cost, including the raising input at degree four. -/
theorem self_ht_factors (p : ℕ) (hp : p ≤ 4) :
    let y := (p : ℝ) * (p + 3 : ℝ)
    let a := selfModeU 3 * selfTransverseA 4 p
    let b := -(selfModeU 3 * selfTransverseN 4 p) / 4
    let d := 2 * selfModeU 3 * selfTransverseL 4 p / (4 * 5)
    let c := selfChainWeight 3 p * Real.sqrt (5 * 6 / (4 * 7))
    let e := selfModeV 4 * selfTransverseN 3 p / 7
    let f := selfModeV 4 * selfTransverseL 3 p
    a ^ 2 = 2 / 9 - y / 180 ∧ b ^ 2 = y / 1680 ∧ d ^ 2 = (28 - y) / 25200 ∧
      c ^ 2 = (28 - y) / 112 ∧ e ^ 2 = y / 1680 ∧
      (p ≤ 3 → 1.6 * f ^ 2 = 7 * (18 - y) / 375) := by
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
    rw [mul_pow, div_pow, hu, hu, hw 4 (hp.trans (by decide))]
    push_cast
    ring
  · unfold b
    rw [div_pow, neg_sq, mul_pow, hu, hn]
    push_cast
    ring
  · unfold d y
    rw [self_transverse_lower_weight 3 p, div_pow, mul_pow, mul_pow, div_pow, hu, hv, hw 3 hp]
    push_cast
    ring
  · unfold c y
    rw [mul_pow, hw 3 hp, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  · unfold e
    rw [div_pow, mul_pow, hv, hn]
    push_cast
    ring
  · intro hp'
    unfold f y
    rw [self_transverse_lower_weight 2 p, mul_pow, div_pow, hv, hv, hw 2 hp']
    push_cast
    ring

end HarmonicMap
