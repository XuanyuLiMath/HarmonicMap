module

public import HarmonicMap.Defs.SelfOB
public import HarmonicMap.SixSphere.SelfODPure
public import HarmonicMap.SixSphere.SelfODCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single axis of the symmetric product

III.7D.3 of `main.tex`. Keep both mixed endpoints.
On each axis the sign of the product determines which of
the two inequalities is used.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- The signed interval gives a bound in terms of the product and its absolute value. -/
theorem self_od_twice {L R a : ℝ} (ha : a ∈ Icc L R) (z : ℝ) :
    2 * a * z ≤ (R + L) * z + (R - L) * |z| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    linarith only [mul_le_mul_of_nonneg_right ha.2 hz]
  · rw [abs_of_nonpos hz]
    linarith only [mul_le_mul_of_nonpos_right ha.1 hz]

/-- The bound on a single axis after replacing the diagonal entry by d. -/
theorem self_od_axis {p k ρ d α β κ γ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 0.33 ≤ k) (hk' : k ≤ 0.71) (hr : 0 ≤ ρ)
    (hd : d ∈ Icc (selfOBLower p) (selfOBUpper p))
    (ha : α ∈ Icc (-selfOBA p k) (selfOBB p k)) (he : β ∈ Icc 21.69 79.2)
    (hf : |κ| ≤ 7.44 * p) (hm : 14 ≤ β + κ) (hg : γ ∈ Icc (-0.45) 35.6)
    (b v : ℝ) :
    let L := selfOBMinus p k ρ
    let R := selfOBPlus p k ρ
    L ≤ R ∧
    ρ * ((α * b + β * v) ^ 2 + (κ * b + γ * v) ^ 2 / 14) +
        2 * d * (α * b ^ 2 + (β + κ) * b * v + γ * v ^ 2) ≤
      selfOBX p k ρ * b ^ 2 + selfOBV p ρ * v ^ 2 +
        (R + L) * (b * v) + (R - L) * |b * v| := by
  intro L R
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hA : 0 ≤ selfOBA p k := by
    unfold selfOBA
    exact add_nonneg (by linarith only [hk']) (by positivity)
  have hB : 0 ≤ selfOBB p k := le_max_right _ _
  have hl : 0 ≤ selfOBLower p := by
    unfold selfOBLower
    linarith only [hp, mul_le_mul_of_nonneg_right hp' hp]
  have hu : ρ * (α ^ 2 + κ ^ 2 / 14) + 2 * d * α ≤ selfOBX p k ρ ∧
      ρ * (β ^ 2 + γ ^ 2 / 14) + 2 * d * γ ≤ selfOBV p ρ :=
    self_od_pure hp hr hA hB hl hd ha he hf hg
  have hc : (d + ρ * α) * β + (d + ρ * γ / 14) * κ ∈ Icc L R :=
    self_od_cross hp hr hB hl hd ha he hf hm hg
  refine ⟨hc.1.trans hc.2, ?_⟩
  linarith only [self_od_twice hc (b * v), mul_le_mul_of_nonneg_right hu.1 (sq_nonneg b),
    mul_le_mul_of_nonneg_right hu.2 (sq_nonneg v)]

end HarmonicMap
