module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.SixSphere.SelfHTRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Initial rotation potentials on angular degree two

III.5D.1 of `main.tex`. Apply the rotation gain from III.5B.1 to the
raising component and keep the additional tangential gain on the
remaining mass. The deduction from (AW3) extends to both components.
-/

public section

namespace HarmonicMap

/-- The two initial rows of (HB) with the tangential gain kept separately. -/
theorem self_hb_rotation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P L : E) {M Y C r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : ‖P‖ ^ 2 + Y ≤ M)
    (hc : C = M + 5 * Y - 3 * ‖P‖ ^ 2) (p : ℝ) :
    let s := r ^ 2
    let x := 1 - s
    let κ := 1 + 0.10 * x
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let D₀ := r * (39.6812 - 9.8865 * x)
    let N := M - ‖P‖ ^ 2 - Y
    let Z := M - Y
    let S := ‖selfModeV 4 • P - selfModeU 2 • L‖ ^ 2
    (7 * A + lam + V₀ / 6 - D₀ - 11.5 * p * r - 2) * Y +
        (7 * A - 7 * lam + 14.1 * s - D₀ - 11.5 * p * r - 2 - 4.42 * r) * Z +
        (6.12 + 12.67 * s) * N ≤
      A * (7 * M) + lam * (C - 5 * M) - D₀ * M + V₀ * (Y / 6 + N + S) +
        12 * lam * ‖L‖ ^ 2 - 11.5 * p * r * M - 2 * M - 4.42 * r * ‖P‖ ^ 2 := by
  intro s x κ A lam V₀ D₀ N Z S
  have hs : 0 ≤ s := sq_nonneg r
  have hs' : s ≤ 1 := pow_le_one₀ hr hr'
  have hn : 0 ≤ N := by unfold N; linarith only [hm]
  have hv : selfModeV 4 = Real.sqrt 0.7 := by
    unfold selfModeV
    congr 1
    norm_num
  have hu : selfModeU 2 = Real.sqrt 0.3 := by
    unfold selfModeU
    congr 1
    norm_num
  have hrot := (self_ht_rotation P L hs hs').2.2.2
  have h₁ : 14.1 * s * ‖P‖ ^ 2 ≤ V₀ * S + 12 * lam * ‖L‖ ^ 2 := by
    unfold S
    rw [hv, hu]
    exact hrot.1
  have h₂ : 14.1 * s + 6.12 + 12.67 * s ≤ 3 * lam + V₀ := hrot.2
  have h₃ := mul_le_mul_of_nonneg_right h₂ hn
  have h₄ := mul_nonneg hr hn
  rw [hc]
  unfold Z N
  unfold N at h₃ h₄
  linarith only [h₁, h₃, h₄]

end HarmonicMap
