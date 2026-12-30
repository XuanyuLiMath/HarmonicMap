module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# III.1.5. Collecting the diagonal variation

In (DI) the mixed current has cancelled before collecting the scalar terms.
The two identities (D) eliminate the remaining pure first-harmonic terms.
-/

public section

namespace HarmonicMap

private theorem diagonal_base {a b d s t K p U R J L D : ℝ} (hb : b = 1 - a)
    (hl : L = K - s * t + J)
    (hr : R = t + 6 * (1 - s) ^ 2 + 21 / 4 * D + 75 / 2 * s * (1 - s)
      - 25 / 4 * p - 3 * L - 25 / 4 * U) :
    let h₀ := a * (4.5 - 7.1 * a)
    (5.5 * a ^ 2 - 27 / 7 * d * (a + b)) * (7 * s) + 5 * a ^ 2 * (U + s)
      + 2.25 * b ^ 2 * (s * (t + 6) + 2.5 * K)
      + (4.5 * a * b - 5 * a ^ 2) * (6 * s - L) + (13.5 - 4 * t) * d ^ 2 =
    13.5 * s - 27 * d * s + (13.5 - 4 * t) * d ^ 2
      + 2.25 * b ^ 2 * (s * t + 2.5 * K) - h₀ * (K - s * t)
      + a ^ 2 * (0.8 * (t + 6 * (1 - s) ^ 2) + 4.2 * D + 30 * s * (1 - s)
        - 5 * p - 0.8 * R) - h₀ * J := by
  rw [hr, hl, hb]
  ring

private theorem diagonal_rows (a b c d : ℝ) (α z Y G W : Fin 7 → ℝ) :
    (∑ i, (5.5 + 5 * Y i) * (a * α i + z i) ^ 2)
      + 2.25 * (∑ i, (b * α i + c * z i) ^ 2 * G i)
      - 27 / 7 * d * (∑ i, α i * ((a * α i + z i) + (b * α i + c * z i)))
      + (4.5 * c - 5) * (∑ i, z i ^ 2 * W i) =
    (5.5 * a ^ 2 - 27 / 7 * d * (a + b)) * (∑ i, α i ^ 2)
      + 5 * a ^ 2 * (∑ i, α i ^ 2 * Y i) + 2.25 * b ^ 2 * (∑ i, α i ^ 2 * G i)
      + 2 * (∑ i, z i * α i * (a * (5.5 + 5 * Y i) + 2.25 * b * c * G i
          - 13.5 / 7 * (1 + c) * d))
      + ∑ i, (5.5 + 5 * Y i + 2.25 * c ^ 2 * G i + (4.5 * c - 5) * W i) * z i ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- III.1.5, the scalar step of (DI) after mixed-current cancellation. Here `c = k_Z`,
`d = d₀`, `C` is the current of the correction and `W i` is its diagonal bound from (6).
The exterior masses are `p = p_A` and `P = p_{aA+Z}`. -/
theorem self_diagonal_scalar {a b c d s t K p U R J L C P D : ℝ} {α z Y G W : Fin 7 → ℝ}
    (hb : b = 1 - a) (hc0 : 0 ≤ 4.5 * c - 5)
    (hs : ∑ i, α i ^ 2 = 7 * s) (hu : ∑ i, α i ^ 2 * Y i = U + s)
    (hg : ∑ i, α i ^ 2 * G i = s * (t + 6) + 2.5 * K)
    (hl : L = K - s * t + J)
    (hr : R = t + 6 * (1 - s) ^ 2 + 21 / 4 * D + 75 / 2 * s * (1 - s)
      - 25 / 4 * p - 3 * L - 25 / 4 * U)
    (hC : C ≤ (∑ i, α i * z i) ^ 2 / 7 + ∑ i, z i ^ 2 * W i)
    (h : 0 ≤ (∑ i, (5.5 + 5 * Y i) * (a * α i + z i) ^ 2)
      + 2.25 * (∑ i, (b * α i + c * z i) ^ 2 * G i)
      + (4.5 * a * b - 5 * a ^ 2) * (6 * s - L) + (4.5 * c - 5) * C - 26.25 * P
      + (13.5 - 4 * t) * d ^ 2
      - 27 / 7 * d * (∑ i, α i * ((a * α i + z i) + (b * α i + c * z i)))) :
    let h₀ := a * (4.5 - 7.1 * a)
    let B := 13.5 * s - 27 * d * s + (13.5 - 4 * t) * d ^ 2
      + 2.25 * b ^ 2 * (s * t + 2.5 * K) - h₀ * (K - s * t)
      + a ^ 2 * (0.8 * (t + 6 * (1 - s) ^ 2) + 4.2 * D + 30 * s * (1 - s)
        - 5 * p - 0.8 * R) - h₀ * J
    let Bᵢ := fun i => a * (5.5 + 5 * Y i) + 2.25 * b * c * G i
    let Dᵢ := fun i => 5.5 + 5 * Y i + 2.25 * c ^ 2 * G i + (4.5 * c - 5) * W i
    0 ≤ B + 2 * (∑ i, z i * α i * (Bᵢ i - 13.5 / 7 * (1 + c) * d))
      + (∑ i, Dᵢ i * z i ^ 2) + (4.5 * c - 5) / 7 * (∑ i, α i * z i) ^ 2 - 26.25 * P := by
  have rows := diagonal_rows a b c d α z Y G W
  rw [hs, hu, hg] at rows
  have base := diagonal_base (d := d) hb hl hr
  dsimp only at base ⊢
  rw [← base]
  linarith only [h, rows, mul_le_mul_of_nonneg_left hC hc0]

end HarmonicMap
