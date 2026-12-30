module

public import HarmonicMap.Defs.SelfOB
public import HarmonicMap.Defs.SelfNW
public import HarmonicMap.SixSphere.SelfOAMean
public import HarmonicMap.SixSphere.SelfOBWeight
public import HarmonicMap.SixSphere.SelfOBPhi
public import HarmonicMap.SixSphere.SelfOBShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The component of the symmetric cost along the fixed mean

III.7D.3 of `main.tex`. Use the same scalar coefficient
for the squared difference and the shift of the six entries.
No division by the norm of the mean is required.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- Change of the squared norm under a diagonal shift. -/
theorem self_ob_norm (C S : 𝕄) (hc : ∀ i j, i ≠ j → C i j = 0)
    (hs : ∀ i j, i ≠ j → S i j = 0) (K φ : ℝ)
    (hp : (∑ i, C i i * S i i) = -(K * ‖S‖ ^ 2)) :
    ‖C + φ • S‖ ^ 2 - ‖C‖ ^ 2 = (φ ^ 2 - 2 * K * φ) * ‖S‖ ^ 2 := by
  have hd (i j : Fin 6) (hij : i ≠ j) : (C + φ • S) i j = 0 := by
    simp [hc i j hij, hs i j hij]
  have he (i : Fin 6) :
      (C + φ • S) i i ^ 2 = C i i ^ 2 + 2 * φ * (C i i * S i i) + φ ^ 2 * S i i ^ 2 := by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← self_oa_diag _ hd]
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hp, self_oa_diag C hc, self_oa_diag S hs]
  ring

/-- Bound the cost of shifting the cubic term and the resulting diagonal entries. -/
theorem self_ob_parallel (C S : 𝕄) (hc : ∀ i j, i ≠ j → C i j = 0)
    (hs : ∀ i j, i ≠ j → S i j = 0) {p k t u X V Y : ℝ} (hp : 0 ≤ p)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : |Y| ≤ X * V) (hk : 0.33 ≤ k) (hk' : k ≤ 0.71)
    (ht : 0 < t) (hu : 0 ≤ u) (hu' : u ≤ 5 * t) (hg : 20 * X ^ 2 + 280 * V ^ 2 ≤ t)
    {w z : 𝓡} (hw : selfNFWithin w 3 15 (-29) (-1) (-26) (-8))
    (hz : selfNFWithin z (-6.5) (-0.7) (-14.5) (-4.6) (-3.2) 0.6)
    (he : ∃ l : ℝ, 8.4 < l ∧ l < 9 ∧
      ∀ i, C i i + l * S i i ∈ Icc (-(0.402 * p ^ 2)) (0.095 * p ^ 2))
    (hr : ∃ K : ℝ, 5.05 ≤ K ∧ K ≤ 12.35 ∧
      (∑ i, C i i * S i i) = -(K * ‖S‖ ^ 2)) :
    let W := selfOBWeight k X V Y w z
    let φ := selfOBPhi k t u W
    let D := C + φ • S
    t * (‖D‖ ^ 2 - ‖C‖ ^ 2) ≤ ‖S‖ ^ 2 * selfOBShift k t u X V Y ∧
      ∃ q ∈ Icc (6.77 : ℝ) 10.13, ∀ i,
        D i i + q * (S i i + 0.1203 * p) ∈ Icc (selfOBLower p) (selfOBUpper p) := by
  intro W φ D
  obtain ⟨l, hl, hl', hE⟩ := he
  obtain ⟨K, hK, hK', hpair⟩ := hr
  obtain ⟨hW, hW'⟩ := self_ob_weight hx hv hy hk hk' hw hz
  obtain ⟨ha, hb, hm⟩ := self_ob_phi hk hk' ht hu hu' hg hW
  let φ₀ := 37.6 * k * selfMPFive - 2 * (u / t) * (selfNYThree + k * selfMPFive)
  have hφ : φ * t = φ₀ * t + W := by
    change (φ₀ + W / t) * t = _
    rw [add_mul, div_mul_cancel₀ _ ht.ne']
  constructor
  · have h := self_ob_shift hK hK' ha hb hφ (le_max_right _ _) hm (by positivity) hW'
    unfold D
    rw [self_ob_norm C S hc hs K φ hpair, ← mul_assoc, mul_comm _ (‖S‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · refine ⟨l - φ, (self_ob_entry hp hl hl' hb (hE 0)).1, fun i => ?_⟩
    have h := (self_ob_entry hp hl hl' hb (hE i)).2
    rw [show D i i + (l - φ) * (S i i + 0.1203 * p) =
        (l - φ) * (0.1203 * p) + (C i i + l * S i i) by
          simp only [D, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring]
    exact h

end HarmonicMap
