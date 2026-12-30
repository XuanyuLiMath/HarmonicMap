module

public import HarmonicMap.Defs.SelfMG
import HarmonicMap.SixSphere.SelfMGIdentity
import HarmonicMap.SixSphere.SelfLRSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elimination of the fifth mode in (FL3)

III.6B.4 of `main.tex`. Diagonalizing the two-mode form changes
the third source from a to a + kb. Evaluating the same identity
at (1,k) gives positivity of the reduced pivot.
-/

public section

namespace HarmonicMap

private theorem mp_diagonal (Z η t y w : ℝ) :
    let D := Z + 7.12 * t + η * selfMGC ^ 2 / selfMGD
    let k := η * selfMGC / D
    let Q := Z + η * selfMGD - η * selfMGC * k
    0 < D →
    Z * y ^ 2 + (Z + 7.12 * t) * w ^ 2 + η * selfMGD * (y - selfMGC / selfMGD * w) ^ 2 =
      Q * y ^ 2 + D * (w - k * y) ^ 2 := by
  intro D k Q hd
  have hp := self_mg_positive
  have hs : η * selfMGD * (y - selfMGC / selfMGD * w) ^ 2 =
      η * selfMGD * y ^ 2 - 2 * η * selfMGC * y * w + η * selfMGC ^ 2 / selfMGD * w ^ 2 := by
    field_simp
    ring
  have hk : D * k = η * selfMGC := mul_div_cancel₀ _ hd.ne'
  have hD : D = Z + 7.12 * t + η * selfMGC ^ 2 / selfMGD := rfl
  rw [hs]
  unfold Q
  linarith only [congrArg (fun d => d * w ^ 2) hD,
    congrArg (fun c => c * (2 * y * w - k * y ^ 2)) hk]

/-- The inverse quadratic cost for the third and fifth sources in (FL3). -/
theorem self_mp_schur (Z η t y w a b : ℝ) :
    let D := Z + 7.12 * t + η * selfMGC ^ 2 / selfMGD
    let k := η * selfMGC / D
    let Q := Z + η * selfMGD - η * selfMGC * k
    0 < D → 0 < Q →
    -((a + k * b) ^ 2 / Q + b ^ 2 / D) / 4 ≤
      Z * y ^ 2 + (Z + 7.12 * t) * w ^ 2 + η * selfMGD * (y - selfMGC / selfMGD * w) ^ 2 +
        a * y + b * w := by
  intro D k Q hd hq
  have h₁ := self_lr_young hq (a + k * b) y
  have h₂ := self_lr_young hd b (w - k * y)
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at h₁ h₂
  have he : Z * y ^ 2 + (Z + 7.12 * t) * w ^ 2 + η * selfMGD * (y - selfMGC / selfMGD * w) ^ 2 =
      Q * y ^ 2 + D * (w - k * y) ^ 2 := mp_diagonal Z η t y w hd
  linarith only [h₁, h₂, he]

/-- A positive base and nonnegative weights give two positive pivots. -/
theorem self_mp_positive {Z η t : ℝ} (hz : 0 < Z) (he : 0 ≤ η) (ht : 0 ≤ t) :
    let D := Z + 7.12 * t + η * selfMGC ^ 2 / selfMGD
    let k := η * selfMGC / D
    let Q := Z + η * selfMGD - η * selfMGC * k
    0 < D ∧ 0 < Q := by
  intro D k Q
  have hp := self_mg_positive
  have hd : 0 < D := by unfold D; positivity
  refine ⟨hd, ?_⟩
  have h : Z * 1 ^ 2 + (Z + 7.12 * t) * k ^ 2 + η * selfMGD * (1 - selfMGC / selfMGD * k) ^ 2 =
      Q * 1 ^ 2 + D * (k - k * 1) ^ 2 := mp_diagonal Z η t 1 k hd
  simp only [one_pow, mul_one, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
  rw [← h]
  positivity

end HarmonicMap
