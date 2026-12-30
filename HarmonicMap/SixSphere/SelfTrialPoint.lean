module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scalar identities for the integrand of (W7)

III.2A.4, `main.tex` lines 10753–10818. The angular energy and
rotation current remain unshifted here. The two shifts are identities
for the angular averages.
-/

public section

namespace HarmonicMap

private theorem trial_displacement (z r g q y : ℝ)
    (hq : q + y ^ 2 = 2 * (1 - g)) :
    let k := 1 + 0.10 * z ^ 2
    let N := 37.5 * k - 4 * (6 - 2 * 0.10 + 24 * 0.10 * z ^ 2)
    2 * 1.69 * ((N * (r * g) + 0.68 * (13.5 * (r * g))) -
      (N * r + 0.68 * (13.5 * r))) = -(r * (39.6812 - 9.8865 * z ^ 2)) * (q + y ^ 2) := by
  intro k N
  rw [hq]
  unfold N k
  ring

private theorem trial_rotations (D k s r g y R t : ℝ)
    (hr : r ^ 2 = s) (ht : t + y ^ 2 = 1 - g ^ 2) :
    let J := s * D
    let Q := D * (r * g) ^ 2 + k ^ 2 * (1 - y ^ 2 - R)
    (6 * J - 14 * k ^ 2 + 0.10 * (J - 4 * k ^ 2) + 22.5 * 0.68 * k) -
      (J + 6 * k ^ 2 + 5 * Q + 0.10 * (Q + y ^ 2 * (J + 6 * k ^ 2)) +
        4.5 * 0.68 * (k * R)) =
      5.1 * J * t + (5 * J - 21 * k ^ 2 + 22.5 * 0.68 * k) * y ^ 2 +
        (5.1 * k ^ 2 - 4.5 * 0.68 * k) * (R - 5 + 5 * y ^ 2) := by
  intro J Q
  unfold Q J
  rw [mul_pow r, hr]
  linear_combination -5.1 * s * D * ht

/-- Coefficients of the distance, transverse, weak and mixed terms on a single slice. -/
theorem self_trial_point (z r g q t y R α G E D A B c dY P : ℝ)
    (hr : r ^ 2 = 1 - z ^ 2) (hq : q + y ^ 2 = 2 * (1 - g))
    (ht : t + y ^ 2 = 1 - g ^ 2) :
    let a : ℝ := 0.68
    let k := 1 + 0.10 * z ^ 2
    let s := 1 - z ^ 2
    let J := s * D
    let τ := r * g
    let Q := D * τ ^ 2 + k ^ 2 * (1 - y ^ 2 - R)
    let L := r * (2 * P - 5 * g * y)
    let N := 37.5 * k - 4 * (6 - 2 * 0.10 + 24 * 0.10 * z ^ 2)
    let D₀ := r * (39.6812 - 9.8865 * z ^ 2)
    let U₀ := 26.25 * k + 10 * 0.10 * s + 5 * 2.25 * a * 0.10 / (4 + 0.10)
    let W₀ := -2 * 2.25 * a * 0.10 / (4 + 0.10)
    let V := -6.25 * c - D₀ + 5 * J - 21 * k ^ 2 + 22.5 * a * k
    let lam := 5.1 * k ^ 2 - 4.5 * a * k
    B * G + A * (s * E - G - 5) + c * (3 * dY - 25 / 4 * y ^ 2) +
      ((6 * J - 14 * k ^ 2 + 0.10 * (J - 4 * k ^ 2) + 22.5 * a * k) -
        (J + 6 * k ^ 2 + 5 * Q + 0.10 * (Q + y ^ 2 * (J + 6 * k ^ 2)) +
          4.5 * a * (k * R))) +
      2 * 1.69 * ((N * τ + a * (13.5 * τ)) - (N * r + a * (13.5 * r))) -
      α ^ 2 * ((5 + 26.25 * z ^ 2) * y ^ 2) -
      2 * α * (5 * (z * (5.25 * k + 2 * 0.10 * s) * τ * y) -
        2.25 * a * 0.10 / (4 + 0.10) * (z * L)) =
      (B * G - D₀ * q + 5.1 * J * t + 3 * c * dY + V * y ^ 2 -
        α ^ 2 * ((5 + 26.25 * z ^ 2) * y ^ 2) -
        2 * α * (r * z * (U₀ * g * y + W₀ * P))) +
        A * (s * E - G - 5) + lam * (R - 5 + 5 * y ^ 2) := by
  intro a k s J τ Q L N D₀ U₀ W₀ V lam
  have hd := trial_displacement z r g q y hq
  have hR := trial_rotations D k s r g y R t hr ht
  dsimp only at hd hR
  rw [hd, hR]
  unfold V D₀ U₀ W₀ lam τ L a J
  ring

end HarmonicMap
