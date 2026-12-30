module

public import HarmonicMap.SixSphere.SelfWGParity
public import HarmonicMap.SixSphere.SelfWGNorm
public import HarmonicMap.SixSphere.SelfWGRange
public import HarmonicMap.SixSphere.SelfWGCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The strong pairing at opposite heights

III.4G.1–3 of `main.tex`. Apply the same splitting as in (WH13) and then use
(FI27) without choosing a measurable family of splitting multipliers.
-/

public section

namespace HarmonicMap

/-- The cost before spending the final reserve on the weak first mode. -/
theorem self_wg_initial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E O : V) (x R l j a w s τ υ : ℝ)
    (ha : a ^ 2 = l * x) (hw : w ^ 2 ≤ selfWGRho x * R) (hs : 0 ≤ s)
    (ht : 0 < τ) (hv : 0 < υ) (htv : 1 ≤ τ * υ) :
    let M := fun t => selfWGFirst x R l s (j ^ 2 / 0.1104) t
    let N := ‖E‖ ^ 2 + ‖O‖ ^ 2
    let C := M τ * ‖E‖ ^ 2 + M υ * ‖O‖ ^ 2
    let X := (62.5 * j) ^ 2 *
      (((a - w) ^ 2 * ‖E + O‖ ^ 2 + (-a - w) ^ 2 * ‖O - E‖ ^ 2) / 2)
    2 * N ≤ C ∧ X ≤ 4 * (1 + s) * C := by
  intro M N C X
  constructor
  · have hm (t : ℝ) : 2 ≤ M t := le_max_left _ _
    unfold N C
    linarith only [mul_le_mul_of_nonneg_right (hm τ) (sq_nonneg ‖E‖),
      mul_le_mul_of_nonneg_right (hm υ) (sq_nonneg ‖O‖)]
  · have h := self_wg_parity E O a w τ υ ht hv htv
    have h₁ := self_wg_range x R l j a w s τ ha hw hs ht.le
    have h₂ := self_wg_range x R l j a w s υ ha hw hs hv.le
    unfold X C M
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (62.5 * j)),
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖E‖),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖O‖)]

/-- The squared operator bound with the final constant charge on the strong mode. -/
theorem self_wg_operator {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E O : V) (x R l j a w s τ υ : ℝ) (P L p g : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : a ^ 2 = l * x) (hw : w ^ 2 ≤ selfWGRho x * R) (hs : 0 ≤ s)
    (ht : 0 < τ) (hv : 0 < υ) (htv : 1 ≤ τ * υ)
    (hP : 0 ≤ P) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1 * L)
    (hL : 0 ≤ L) (hL' : L ≤ 1) (hp : p ^ 2 ≤ 1) (hg : 0 ≤ g) (hsg : s ≤ 0.60 * g)
    (hj : j ^ 2 ≤ 0.1104 * P) (hd : P + R + 0.44 * L ≤ 1 - 0.429 * p ^ 2 + 0.277 * L) :
    let M := fun t => selfWGFirst x R l s (j ^ 2 / 0.1104) t
    let N := ‖E‖ ^ 2 + ‖O‖ ^ 2
    let C := M τ * ‖E‖ ^ 2 + M υ * ‖O‖ ^ 2
    let X := (62.5 * j) ^ 2 *
      (((a - w) ^ 2 * ‖E + O‖ ^ 2 + (-a - w) ^ 2 * ‖O - E‖ ^ 2) / 2)
    let H := 3.55 * g + 8.88 * (0.05 + 0.19 * p ^ 2 + 0.08 * (R + L))
    let h := min (min (1 + 0.60 * g)
      (488.28125 * j ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * L)
    0 ≤ h ∧ 0 ≤ C + H * N ∧ X ≤ 4 * h * (C + H * N) := by
  intro M N C X H h
  obtain ⟨hc, hk⟩ := self_wg_initial E O x R l j a w s τ υ ha hw hs ht hv htv
  have hN : 0 ≤ N := by unfold N; positivity
  have hC : 0 ≤ C := (by positivity : 0 ≤ 2 * N).trans hc
  have hH : 0 ≤ H := by unfold H; positivity
  have hq := self_wg_norm E O x R l j a w hx hx' hR hl ha hw
  refine ⟨?_, by positivity, self_wg_cost P R L l p j g s X N C hP hR hl hl' hL hL'
    hp hg hsg hj hd hN hc hq hk⟩
  exact le_min (le_min (by positivity) (by positivity)) (by linarith only [hp, hL])

end HarmonicMap
