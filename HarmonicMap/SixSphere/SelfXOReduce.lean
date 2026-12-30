module

public import HarmonicMap.SixSphere.SelfXOPenalty
public import HarmonicMap.Defs.SelfOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dropping the nonnegative terms in (RE11)

III.4D.3, (4D.2) of `main.tex`. This use has weight one and
γ equal to zero. Retain the entire even tail and the cubic matrix
term. The degree-five costs are nonnegative even before using
the projection bound.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem xo_mass (P : Fin 7 → 𝓛) : 0 ≤ selfOddMass P :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem xo_odd_tail (P : ℕ → Fin 7 → 𝓛) :
    0 ≤ ∑' i : ℕ,
      (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (P (i + 2)) := by
  refine tsum_nonneg fun i => mul_nonneg ?_ (xo_mass _)
  unfold sphericalEigenvalue
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]

private theorem xo_angular (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (P : Fin 7 → 𝓛) :
    0 ≤ selfEvenAngularMass e P :=
  add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- Consequence of (RE11) used to bound the entire even energy from degree four on. -/
theorem self_xo_reduce {ℓ v l K G Z N Rw U : ℝ}
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {O₂ W₂ : Fin 7 → 𝓛}
    {E O W : ℕ → Fin 7 → 𝓛} {M B : Fin 7 → ℝ} (hl : 0 ≤ ℓ)
    (hv : 0 ≤ v) (hv' : v ≤ 0.059) :
    let m := Real.sqrt v
    let t := 1 / (1 - m)
    let R₁ := U + 18.8 * (selfOddMass (E 1) - N) + 30 * N +
      0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (E (i + 2)))
    let R₀ := 13.5 * selfOddMass (O 0) + 51 * selfOddMass (O 1) +
      ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (O (i + 2))
    let Rᵧ := Rw + 0.671 * (34 * selfOddMass (W 1) + ∑' i : ℕ,
      (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (W (i + 2)))
    let Ps := selfREPenalty ℓ v (0 * (1 - m)) 13.25 (selfStrongMoment M) (selfStrongMoment B)
    let Py := selfREPenalty ℓ v 1.644 8.5 (selfWeakMoment M) (selfWeakMoment B)
    1 * G + 8.88 * 1 * selfOddMass O₂ + 0 * 1 * Z + 1.644 * t * selfEvenAngularMass e W₂ +
      1 * R₀ + t * R₁ + t * Rᵧ + t * (-K + Ps + Py) - 0.0165 * t * l ≤ 0 →
    0 ≤ N → 0 ≤ Rw → t * (K - U + 0.0165 * l) < 0.147 → G < 0.147 := by
  intro m t R₁ R₀ Rᵧ Ps Py h hN hw hU
  have hm : m ≤ 0.243 := Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.trans (by norm_num)⟩
  have ht : 0 ≤ t := (one_div_pos.mpr (by linarith only [hm] : 0 < 1 - m)).le
  have h₁ : U ≤ R₁ := by
    have he : 0 ≤ ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (E (i + 2)) := by
      refine tsum_nonneg fun i => mul_nonneg ?_ (xo_mass _)
      unfold sphericalEigenvalue
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
    unfold R₁
    linarith only [he, xo_mass (E 1), hN]
  have h₀ : 0 ≤ R₀ := by
    unfold R₀
    linarith only [xo_mass (O 0), xo_mass (O 1), xo_odd_tail O]
  have hᵧ : 0 ≤ Rᵧ := by
    unfold Rᵧ
    linarith only [hw, xo_mass (W 1), xo_odd_tail W]
  have hs : 0 ≤ Ps := self_xo_penalty hl hv hv' (by rw [zero_mul]; norm_num)
    (by norm_num) le_rfl _ _
  have hy : 0 ≤ Py := self_xo_penalty hl hv hv' le_rfl (by norm_num) (by norm_num) _ _
  linarith only [h, h₀, xo_mass O₂, hU, mul_le_mul_of_nonneg_left h₁ ht,
    mul_nonneg ht hᵧ, mul_nonneg ht (xo_angular e W₂), mul_nonneg ht hs, mul_nonneg ht hy]

end HarmonicMap
