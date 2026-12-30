module

public import HarmonicMap.SixSphere.LinkScalars
public import HarmonicMap.SixSphere.SelfLengthVariance

/-!
# Radii in the first two scalar comparisons

III.1.8, `main.tex` lines 6143–6172. With the coefficients of (GC), the
bound (INV) gives `1 / μ ≤ a_* / √s ≤ 1.2`, and hence `0.8 ≤ μ ≤ 1`.
On this interval the tangent bound `2 - μ ≤ 1 / μ` suffices for both rows.
-/

open Metric

public section

namespace HarmonicMap

/-- The strict radius bounds for rows I and II, with the exact coefficients of III.1.7. -/
theorem self_radius_bounds {s μ d aStar : ℝ} (hs : 0 < s) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hd : d ≤ 1.51) (hlo : √s / μ ≤ aStar) (hhi : aStar ≤ √(s * (1 + 2 * d / 9))) :
    let a : ℝ := 0.56
    let c : ℝ := 1.6
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a)
    let G := fun β γ : ℝ => (0.36 + 3 * γ / 11) + β * T₀
    let W := fun β γ : ℝ =>
      52.5 * (β * a ^ 2) + 16 * G β γ + 135 / 11 * (0.44 + 2 * γ)
    let Lc := fun β : ℝ => 62.5 * β * a * c
    let r := fun β γ : ℝ => (28 * G β γ * μ + Lc β * aStar / √s) / (2 * W β γ)
    (0.82 < r 0.30 0.02 ∧ r 0.30 0.02 < 1) ∧
    (0.845 < r 0.42 0.08 ∧ r 0.42 0.08 < 1) := by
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
  have hμ : 0.8 ≤ μ := by
    linarith only [(div_le_iff₀ hμ0).mp (hα0.trans hα1)]
  have hα : 2 - μ ≤ aStar / √s := by
    refine le_trans ?_ hα0
    rw [le_div_iff₀ hμ0]
    linarith only [sq_nonneg (μ - 1)]
  dsimp only
  simp only [mul_div_assoc _ aStar]
  constructor
  · rw [lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    constructor <;> linarith only [hμ, hμ1, hα, hα1]
  · rw [lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    constructor <;> linarith only [hμ, hμ1, hα, hα1]

/-- The radii and variance costs of the two comparisons in III.1.8. -/
theorem self_radius_variance {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hX : x 0 ≤ 2.963) (hd : spread x ≤ 1.51) :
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
    (0.82 < r 0.30 0.02 ∧ r 0.30 0.02 < 1 ∧
      lengthVariance x (r 0.30 0.02) ≤ 0.024 * spread x) ∧
    (0.845 < r 0.42 0.08 ∧ r 0.42 0.08 < 1 ∧
      lengthVariance x (r 0.42 0.08) ≤ 0.022 * spread x) := by
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  obtain ⟨hlo, hhi⟩ := (angular_inverse_estimates_wide hu hharm hF hs ht hd).1
  obtain ⟨⟨hl₁, hu₁⟩, ⟨hl₂, hu₂⟩⟩ :=
    self_radius_bounds hs (lengthMean_pos hF hs) (lengthMean_mem hF hs).2.2 hd hlo hhi
  obtain ⟨hV₁, hV₂, -⟩ :=
    self_lengthVariance_le hx hsum (fun i => (hF.antitone (Fin.zero_le i)).trans hX) hd
  exact ⟨⟨hl₁, hu₁, hV₁ _ hl₁.le hu₁.le⟩, ⟨hl₂, hu₂, hV₂ _ hl₂.le hu₂.le⟩⟩

end HarmonicMap
