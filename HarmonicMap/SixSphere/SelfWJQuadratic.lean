module

public import HarmonicMap.SixSphere.SelfWJDecomposition
public import HarmonicMap.SixSphere.SelfWJLowPairs
public import HarmonicMap.SixSphere.SelfWJTail
import Mathlib.Tactic.Linarith

/-!
# Cost of the quadratic multiplier on the centered weak field

III.4E.1 of `main.tex`. Estimate the tail as one square and
charge each lower coupling exactly once.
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

/-- The loss due to the centered quadratic multiplier, before multiplying by r. -/
theorem self_wj_quadratic (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (hn : ‖T‖ ^ 2 = 24)
    {k p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (y : 𝓛) :
    let X := fun i => (sphericalHarmonic 5 i).starProjection y
    let Y := y - X 0
    let R := Y - X 1 - X 2 - X 3
    0 ≤ k * (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * Y η * Y η ∂σ) +
      8.62 * p * ‖X 1‖ ^ 2 + 14 * ‖X 2‖ ^ 2 + 122 * ‖X 3‖ ^ 2 +
      100 * ‖X 4‖ ^ 2 + 160 * ‖X 5‖ ^ 2 + Real.sqrt 20 * 7.114 * ‖R‖ ^ 2 := by
  intro X Y R
  let D := fun (φ ψ : 𝓛) =>
    ∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ
  have hx (i) : X i ∈ sphericalHarmonic 5 i := Submodule.starProjection_apply_mem _ _
  have h₁ := self_wj_low_pairs T hs ht hn hk hk' hp hp' hx
  have h₂ : -D R R ≤ Real.sqrt 20 * ‖R‖ ^ 2 :=
    (neg_le_abs _).trans (self_wj_tail T hs ht hn R)
  have hb : k ≤ 7.114 := by linarith only [hk', hp']
  have h₃ := mul_le_mul_of_nonneg_right hb
    (mul_nonneg (Real.sqrt_nonneg 20) (sq_nonneg ‖R‖))
  have he : D Y Y = D R R + (D (X 1) (X 1) + D (X 2) (X 2) + D (X 3) (X 3) +
      2 * D (X 1) (X 3) + 2 * D (X 2) (X 4) + 2 * D (X 3) (X 5)) :=
    self_wj_decomposition T y
  change 0 ≤ k * D Y Y + _
    + 14 * ‖X 2‖ ^ 2 + 122 * ‖X 3‖ ^ 2 + 100 * ‖X 4‖ ^ 2 + 160 * ‖X 5‖ ^ 2 + _
  rw [he]
  dsimp only at h₁
  unfold D at h₂ ⊢
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hk, h₃]

end HarmonicMap
