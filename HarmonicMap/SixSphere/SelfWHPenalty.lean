module

public import HarmonicMap.SixSphere.SelfWHTailSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The high-degree cost in the scalar projection estimate

III.4A.4, `main.tex` lines 13879–13912. Retain only the zonal
coefficients at odd outputs and the corresponding even inputs.
The first two output degrees of the penalty are still available.
-/

public section

namespace HarmonicMap

private theorem wh_even_sum {f g : ℕ → ℝ} (hg : Summable g)
    (hf : ∀ j, 0 ≤ f j) (hle : ∀ j, f j ≤ g j) :
    Summable (fun i => f (2 * i)) ∧ (∑' i, f (2 * i)) ≤ ∑' j, g j := by
  have hs := Summable.of_nonneg_of_le hf hle hg
  have hi : Function.Injective (fun i : ℕ => 2 * i) := mul_right_injective₀ two_ne_zero
  exact ⟨hs.comp_injective hi, (tsum_comp_le_tsum_of_inj hs hf hi).trans
    (hs.tsum_le_tsum hle hg)⟩

/-- The full high-degree penalty pays for the zonal mass and the weak-sector shift. -/
theorem self_wh_penalty {c d : ℝ} (hc : 4.97 ≤ c) (hd : d ≤ 26.25) (U V F Z : ℕ → ℝ)
    (hF : ∀ j, F j ^ 2 ≤ U j) (hZ : ∀ j, Z j ^ 2 ≤ V j)
    (hz : ∀ j, Z j = selfZonalC j * F (j + 1) + selfZonalLower j * F (j - 1))
    (hE : Summable (fun j => selfWRLambda j * U j))
    (hu : Summable (fun i => U (i + 6)))
    (hv : Summable (fun i => (selfWRLambda (i + 5) - 14) * V (i + 5)))
    (hs : Summable (fun i => Z (2 * i + 5) ^ 2)) :
    32 * F 4 ^ 2 + d * (∑' i, Z (2 * i + 5) ^ 2) ≤
      7.5 * (∑' i, U (i + 6)) +
        2.5 * c * ∑' i, (selfWRLambda (i + 5) - 14) * V (i + 5) := by
  have hl (i : ℕ) : 0 ≤ selfWRLambda (i + 5) - 14 := by
    unfold selfWRLambda
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hΛ (j : ℕ) : 0 ≤ selfWRLambda j := by unfold selfWRLambda; positivity
  have he : Summable (fun j => selfWRLambda j * F j ^ 2) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hΛ j) (sq_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left (hF j) (hΛ j)) hE
  have he' : Summable (fun i => selfWRLambda (2 * i + 6) * F (2 * i + 6) ^ 2) :=
    he.comp_injective (i := fun i => 2 * i + 6) (fun _ _ h => by simpa using h)
  obtain ⟨sf, lf⟩ := wh_even_sum (f := fun i => F (i + 6) ^ 2) hu
    (fun _ => sq_nonneg _) (fun i => hF _)
  obtain ⟨sz, lz⟩ := wh_even_sum
    (f := fun i => (selfWRLambda (i + 5) - 14) * Z (i + 5) ^ 2) hv
    (fun i => mul_nonneg (hl i) (sq_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (hZ _) (hl i))
  have hs' := ((sz.hasSum.mul_left (2.5 * c)).sub (hs.hasSum.mul_left 26.25)).add
    (sf.hasSum.mul_left 7.5)
  have ht := self_wh_tail_sum hc F Z hz he' (hs'.congr_fun fun i => by
    rw [sub_mul, mul_assoc (2.5 * c)])
  have h₁ := mul_le_mul_of_nonneg_left lz (by linarith : 0 ≤ 2.5 * c)
  have h₂ := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ ∑' i, Z (2 * i + 5) ^ 2 from tsum_nonneg fun i => sq_nonneg _)
  linarith only [h₁, h₂, ht, lf]

end HarmonicMap
