module

public import HarmonicMap.Defs.SelfMomentTwo
public import HarmonicMap.SixSphere.SelfMomentTwoBase
public import HarmonicMap.SixSphere.SelfMomentTwoRates
public import HarmonicMap.SixSphere.SelfEvenTenForm
public import HarmonicMap.SixSphere.SelfEvenMeanBound
import Mathlib.Tactic.Linarith

/-!
# The interpolated degree-two estimate

III.3E.2, `main.tex` lines 13134–13198. Use (RE10) before
the mean estimate, and leave the entire signed pairing intact.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_two_interpolate {ℓ m X Q A B : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 0.243) (hl₀ : 0 ≤ ℓ) (hl : ℓ ≤ 0.10)
    (hx : 0 ≤ X) (hq : 0 ≤ Q)
    (ha : let P := Real.sqrt (3 / 16) * X
          (4.8 + 15 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 - m * 12.4 * P * Q ≤ A)
    (hb : let P := Real.sqrt (3 / 16) * X
          (8.916 + 10.24 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 - 15.4 * m * P * Q ≤ B) :
    let θ := 0.60 + 0.82 * m
    (1.208 - 0.64 * m + 2.45 * ℓ) * X ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 -
      5.9 * m * X * Q ≤ θ * A + (1 - θ) * B := by
  intro θ
  obtain ⟨hθ, hθ', -⟩ := self_moment_two_rates hm hm'
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ha hθ.le)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hθ')))
  have h := self_moment_two_mix hm hm' hl₀ hl hx hq
  dsimp only [θ] at h ⊢
  linarith only [h]

/-- One block of (M.2) in the coordinate frame of the mean. -/
theorem self_moment_two_block (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (U : Fin 7 → 𝓛) (μ b : Fin 7 → ℝ)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let A := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (112 / 9) U
    selfMomentCost e x U V μ b ≤
      (3.38 + 32.5 * v + 6.72 * ℓ) * (∑ r, μ r ^ 2) + selfMomentForm e x V -
        2 * (∑ r, ⟪A r, V r⟫) := by
  intro ℓ v δ A
  have h₁ := self_even_ten_form e V hV hz hs hl₀ hl hv hv'
  have h₂ := self_moment_two_base e V hV hz hs hl₀ hl hv hv'
  dsimp only at h₁ h₂
  rw [self_even_axis_mass e V b hb] at h₁ h₂
  have h := moment_two_interpolate (Real.sqrt_nonneg _)
    (self_even_deviations hs hl hv hv').1 hl₀ hl
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h₁ h₂
  unfold selfMomentCost
  dsimp only
  refine sub_le_sub ?_ le_rfl
  rw [Real.sq_sqrt hv, add_comm _ ((3.38 + 32.5 * _ + 6.72 * _) * _),
    add_assoc, add_sub_assoc]
  exact add_le_add le_rfl h

end HarmonicMap
