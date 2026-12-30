module

public import HarmonicMap.SixSphere.SelfShortRange
public import HarmonicMap.SixSphere.SelfShortInverse
public import HarmonicMap.SixSphere.SelfShortVariance
public import HarmonicMap.SixSphere.SelfShortEven

/-!
# Analytic inputs to the three short-range comparisons

III.1.9. Specialize the inverse-moment and variance certificates to the
same frame. The last two inverse improvements depend on subsequent
bounds, while all three radii work immediately after (G2).
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem third_radius {s μ d aStar : ℝ} (hs : 0 < s) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hd : d ≤ 0.75) (hlo : √s / μ ≤ aStar) (hhi : aStar ≤ √(s * (1 + 2 * d / 9))) :
    let a : ℝ := 0.56
    let c : ℝ := 1.6
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a)
    let G := fun β γ : ℝ => (0.36 + 3 * γ / 11) + β * T₀
    let W := fun β γ : ℝ =>
      52.5 * (β * a ^ 2) + 16 * G β γ + 135 / 11 * (0.44 + 2 * γ)
    let Lc := fun β : ℝ => 62.5 * β * a * c
    let r := fun β γ : ℝ => (28 * G β γ * μ + Lc β * aStar / √s) / (2 * W β γ)
    0.872 < r 0.47 0.08 ∧ r 0.47 0.08 < 1 := by
  have hs' := Real.sqrt_pos.mpr hs
  have hα0 : 1 / μ ≤ aStar / √s := by
    rw [le_div_iff₀ hs']
    exact (le_of_eq (by ring)).trans hlo
  have hα1 : aStar / √s ≤ 1.2 := by
    rw [div_le_iff₀ hs']
    refine hhi.trans ?_
    rw [Real.sqrt_mul hs.le, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hs'.le
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hd]
  have hα : 2 - μ ≤ aStar / √s := by
    refine le_trans ?_ hα0
    rw [le_div_iff₀ hμ0]
    linarith only [sq_nonneg (μ - 1)]
  dsimp only
  simp only [mul_div_assoc _ aStar]
  rw [lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  constructor <;> linarith only [hμ1, hα, hα1]

/-- The three radius estimates, variance costs, and admissible inverse
constants for the remaining comparisons before (G3). -/
theorem self_short_inputs {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hz : (sixHarmonics u x).z < 0.94) (he : (sixHarmonics u x).eStar < 0.065)
    (hd : spread x ≤ 0.75) :
    let s := firstHarmonicMass u
    let μ := lengthMean x
    let aStar := lengthWeight s x
    let a : ℝ := 0.56
    let c : ℝ := 1.6
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a)
    let G := fun β γ : ℝ => (0.36 + 3 * γ / 11) + β * T₀
    let W := fun β γ : ℝ =>
      52.5 * (β * a ^ 2) + 16 * G β γ + 135 / 11 * (0.44 + 2 * γ)
    let Lc := fun β : ℝ => 62.5 * β * a * c
    let r := fun β γ : ℝ => (28 * G β γ * μ + Lc β * aStar / √s) / (2 * W β γ)
    IsInverseMomentConstant s x 0.108 ∧
      (spread x ≤ 0.47 → IsInverseMomentConstant s x 0.10) ∧
      (spread x ≤ 0.47 → 0.865 ≤ s → IsInverseMomentConstant s x 0.097) ∧
      lengthVariance x (r 0.30 0.02) ≤ 0.0207 * spread x ∧
      lengthVariance x (r 0.42 0.08) ≤ 0.019 * spread x ∧
      lengthVariance x (r 0.47 0.08) ≤ 0.0165 * spread x ∧
      lengthVariance x 1 ≤ 0.0151 * spread x := by
  obtain ⟨-, -, hs', hX, -⟩ := self_short_range hu hF hs ht hz he
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  have hx' : ∀ i, x i ≤ 2.6 := fun i =>
    (hF.antitone (Fin.zero_le i)).trans (hX.le.trans (by norm_num))
  obtain ⟨hI, hII, hIII⟩ := self_short_inverse hx hsum hx' hs'.le
  obtain ⟨h1, h2, h3, h4⟩ := self_short_variance hx hsum hx' hd
  obtain ⟨hlo, hhi⟩ := (angular_inverse_estimates_wide hu.toIsSmoothLink hu.harmonic hF
    hs ht (hd.trans (by norm_num))).1
  have hμ := lengthMean_pos hF hs
  have hμ' := (lengthMean_mem hF hs).2.2
  obtain ⟨⟨hl₁, hu₁⟩, ⟨hl₂, hu₂⟩⟩ :=
    self_radius_bounds hs hμ hμ' (hd.trans (by norm_num)) hlo hhi
  obtain ⟨hl₃, hu₃⟩ := third_radius hs hμ hμ' hd hlo hhi
  exact ⟨hI hd, hII, hIII, h1 _ hl₁.le hu₁.le, h2 _ hl₂.le hu₂.le,
    h3 _ hl₃.le hu₃.le, h4⟩

end HarmonicMap
