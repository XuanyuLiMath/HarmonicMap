module

public import HarmonicMap.SixSphere.SelfWJQuadratic
public import HarmonicMap.SixSphere.SelfWJSeries
import Mathlib.Tactic.Linarith

/-!
# Angular energy remaining after the quadratic multiplier

III.4E.1 of `main.tex`. This treats the angular modes at a fixed
interior height. The radial derivative and the rotation potential
in (4C.2) remain available.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem wj_angular_scalar (q p s r m₁ m₂ m₃ m₄ m₅ M a b c V W : ℝ)
    (hr : 0 ≤ r) (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃)
    (hu : 0 ≤ q + 8.62 * p * m₁ + 14 * m₂ + 122 * m₃ + 100 * m₄ + 160 * m₅ +
      Real.sqrt 20 * 7.114 * M)
    (h₂ : 22.49 + 53.31 * s + 9.34 / s - 14 * r ≤ b - 14 * r)
    (h₃ : 82 ≤ c - 17 * r - 105 * r)
    (h₄ : V + 100 * r * m₄ + 160 * r * m₅ + Real.sqrt 20 * 7.114 * r * M ≤ W) :
    (a - 8.62 * p * r) * m₁ + (22.49 + 53.31 * s + 9.34 / s - 14 * r) * m₂ +
      82 * m₃ + V ≤ a * m₁ + b * m₂ + c * m₃ + W + r * q := by
  linarith only [mul_nonneg hr hu, mul_le_mul_of_nonneg_right h₂ hm₂,
    mul_le_mul_of_nonneg_right h₃ hm₃, h₄]

/-- The stated coefficients on all positive degrees, with the infinite tail retained. -/
theorem self_wj_angular (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (hn : ‖T‖ ^ 2 = 24)
    {k p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {z : ℝ} (hz : 0 < 1 - z ^ 2) (y : 𝓛)
    (hL : Summable (fun n : ℕ => ((n : ℝ) + 4) * (n + 8) *
      ‖(sphericalHarmonic 5 (n + 4)).starProjection y‖ ^ 2)) :
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun n => selfWRPotential z + L n * (A + selfWRSigma / s)
    let X := fun i => (sphericalHarmonic 5 i).starProjection y
    let Y := y - X 0
    let m := fun i => ‖X i‖ ^ 2
    let q := k * (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * Y η * Y η ∂σ)
    (W 1 - 8.62 * p * r) * m 1 + (22.49 + 53.31 * s + 9.34 / s - 14 * r) * m 2 +
      82 * m 3 + (∑' n : ℕ, 3 * L (n + 4) * m (n + 4)) ≤
      W 1 * m 1 + W 2 * m 2 + W 3 * m 3 + (∑' n : ℕ, W (n + 4) * m (n + 4)) + r * q := by
  intro s r A L W X Y m q
  let R := Y - X 1 - X 2 - X 3
  have hm (i) : 0 ≤ m i := sq_nonneg _
  obtain ⟨h₂, h₃, -⟩ := self_wj_base hz
  exact wj_angular_scalar q p s r (m 1) (m 2) (m 3) (m 4) (m 5) (‖R‖ ^ 2)
    (W 1) (W 2) (W 3) _ _ (Real.sqrt_nonneg _) (hm 2) (hm 3)
    (self_wj_quadratic T hs ht hn hk hk' hp hp' y) h₂ h₃
    (self_wj_series hz m hm _ (self_wj_parseval y) hL)

end HarmonicMap
