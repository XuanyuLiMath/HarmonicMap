module

public import HarmonicMap.SixSphere.SelfWRLimit
import HarmonicMap.SixSphere.SelfWROddRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd radial estimate on the full coefficient sequences

III.4A.3, `main.tex` lines 13780–13817. The two endpoint
pivot chains have different low entries. Pass to the limit
separately and interpolate their conclusions.
-/

open Finset

public section

namespace HarmonicMap

/-- The coefficient version of (WH0), interpolated across the whole interval. -/
theorem self_wr_odd_band (F D Z : ℕ → ℝ)
    (hD : ∀ i, D i = ((i : ℝ) + 6) * selfZonalC i * F (i + 1) +
      (1 - (i : ℝ)) * selfZonalLower i * F (i - 1))
    (hZ : ∀ i, Z i = selfZonalC i * F (i + 1) + selfZonalLower i * F (i - 1))
    {S V L : ℝ} (hs : HasSum (fun j => D j ^ 2) S)
    (hv : HasSum (fun j => Z j ^ 2) V)
    (hl : HasSum (fun j => selfWRLambda j * F j ^ 2) L)
    {M : ℝ} (hm : HasSum (fun i => F (2 * i + 1) ^ 2) M)
    (hf : F 1 = 0) {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    (37 + 18 * τ) * M - 28 * τ * V ≤
      7.0376 * S + 42.45 * V + 0.6763 * L - 89.74 * M := by
  have hp (t : ℝ) (ht : t = 0 ∨ t = 1) :
      0 ≤ 7.0376 * S + (42.45 + 28 * t) * V + 0.6763 * L - (126.74 + 18 * t) * M + 0 := by
    have hb : 0 ≤ 42.45 + 28 * t := by rcases ht with rfl | rfl <;> norm_num
    apply self_wr_limit F D Z hD hZ hs hv hl (by norm_num) hb (by norm_num)
      (126.74 + 18 * t) 1 (by simp [selfWRLower, hf]) hm 2.45
    intro n hn
    rw [add_zero]
    have he : selfWROddP t (2 * n + 1) = 2.45 * selfWRLambda (2 * n + 1) := by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * n + 1 = k + 13 := ⟨2 * n + 1 - 13, by omega⟩
      rw [hk]
      rfl
    rw [← he]
    exact self_wr_odd_rows F hf t ht n
  linarith only [mul_nonneg (sub_nonneg.mpr ht') (hp 0 (Or.inl rfl)),
    mul_nonneg ht (hp 1 (Or.inr rfl))]

end HarmonicMap
