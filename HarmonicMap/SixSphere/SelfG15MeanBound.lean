module

public import HarmonicMap.SixSphere.SelfG12MeanWeight
public import HarmonicMap.SixSphere.SelfG12OffBound

/-!
# Mixed mean square for the second localized test

III.1.23, `main.tex` lines 9529–9750. Apply the skew identity and
Young's inequality with weight .33 to the two diagonal factors.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- The variance cost of the diagonal pair of multipliers, including the skew allowance. -/
theorem self_g_fifteen_two_weights {g h : 𝔼 → ℝ} (cg : Continuous fun ξ : 𝕊 => g ξ)
    (ch : Continuous fun ξ : 𝕊 => h ξ) {W : ℝ} (hw : W ^ 2 ≤ 22.87 ^ 2)
    (hg : (∫ ξ, g ξ ^ 2 ∂μ) ≤ 0.0136 * 0.226) (hh : (∫ ξ, h ξ ^ 2 ∂μ) ≤ 2 * 0.059 / 9) :
    (∫ ξ, (W * g ξ + (135 * 0.30 / 11) * h ξ) ^ 2 ∂μ) + (0.893 * (7 / 9)) ^ 2 ≤
      (1.83 : ℝ) ^ 2 := by
  let c : ℝ := 135 * 0.30 / 11
  have hi : Integrable (fun ξ : 𝕊 => (W * g ξ + c * h ξ) ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (((continuous_const.mul cg).add
      (continuous_const.mul ch)).pow 2)
  have hj : Integrable (fun ξ : 𝕊 => 1.33 * 22.87 ^ 2 * g ξ ^ 2) μ :=
    (integrable_sphere_of_continuous 6 _ (cg.pow 2)).const_mul
    (1.33 * (22.87 : ℝ) ^ 2)
  have hk : Integrable (fun ξ : 𝕊 => (1 + 1 / 0.33) * c ^ 2 * h ξ ^ 2) μ :=
    (integrable_sphere_of_continuous 6 _ (ch.pow 2)).const_mul ((1 + 1 / 0.33) * c ^ 2)
  have hpt (ξ : 𝕊) : (W * g ξ + c * h ξ) ^ 2 ≤
      1.33 * 22.87 ^ 2 * g ξ ^ 2 + (1 + 1 / 0.33) * c ^ 2 * h ξ ^ 2 := by
    linarith only [sq_nonneg (0.33 * W * g ξ - c * h ξ),
      mul_le_mul_of_nonneg_right hw (sq_nonneg (g ξ))]
  have hle := integral_mono hi (hj.add hk) hpt
  simp only [Pi.add_apply] at hle
  rw [integral_add hj hk, integral_const_mul, integral_const_mul] at hle
  unfold c at hle
  linarith only [hle, hg, hh]

/-- The three contributions of the mean against the centered even part,
before paying for the separate mean projection. -/
theorem self_g_fifteen_mean_bound {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1)
    {ζ : 𝔼 → ℝ} (cζ : Continuous fun ξ : 𝕊 => ζ ξ)
    (hζ : (∫ ξ, ζ ξ ^ 2 ∂μ) ≤ 2 * 0.059 / 9)
    {W r : ℝ} (hw : W ^ 2 ≤ 22.87 ^ 2) (hr : lengthVariance x r ≤ 0.0136 * 0.226) :
    let v := sphereAverage u
    let p := fun ξ => evenPart u ξ - v
    let R := fun ξ : 𝔼 => Real.sqrt 63 •
      ∑ h, (∑ i, b i h * ⟪v, f i⟫ * ⟪ξ, e i⟫ * ⟪ξ, e h⟫) • f h
    (W * (2 * r * ⟪v, weightedEvenMean u⟫ + weightedPair u 0) +
      (135 * 0.30 / 11) * (∫ ξ, ζ ξ * ⟪p ξ, v⟫ ∂μ) +
      0.893 * (7 / 9) * |∫ ξ, ⟪R ξ, p ξ⟫ ∂μ|) ^ 2 ≤
      1.83 ^ 2 * (‖v‖ ^ 2 * ∫ ξ, ‖p ξ‖ ^ 2 ∂μ) := by
  intro v p R
  obtain ⟨g, cg, hg, hg'⟩ := self_g_twelve_mean_weight hu hF hs r
  have cp : Continuous fun ξ : 𝕊 => p ξ := (continuous_sphere_evenPart hu).sub continuous_const
  let c : ℝ := 135 * 0.30 / 11
  have hi : Continuous fun ξ : 𝕊 => (⟪p ξ, v⟫ : ℝ) := cp.inner continuous_const
  have hp : 0 ≤ ∫ ξ, ‖p ξ‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h := self_g_twelve_off_bound e f v hb hb' p cp (fun ξ => W * g ξ + c * ζ ξ)
    ((continuous_const.mul cg).add (continuous_const.mul cζ)) (0.893 * (7 / 9)) (by norm_num)
  dsimp only at h
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right
    (self_g_fifteen_two_weights cg cζ hw (hg.le.trans hr) hζ) (mul_nonneg (sq_nonneg _) hp)))
  have he : (∫ ξ, (W * g ξ + c * ζ ξ) * ⟪p ξ, v⟫ ∂μ) =
      W * (2 * r * ⟪v, weightedEvenMean u⟫ + weightedPair u 0) +
      c * (∫ ξ, ζ ξ * ⟪p ξ, v⟫ ∂μ) := by
    have i₁ : Integrable (fun ξ : 𝕊 => W * (g ξ * ⟪p ξ, v⟫)) μ :=
      (integrable_sphere_of_continuous 6 _ (cg.mul hi)).const_mul W
    have i₂ : Integrable (fun ξ : 𝕊 => c * (ζ ξ * ⟪p ξ, v⟫)) μ :=
      (integrable_sphere_of_continuous 6 _ (cζ.mul hi)).const_mul c
    simp_rw [add_mul, mul_assoc W, mul_assoc c]
    rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul, ← hg']
  rw [he]

end HarmonicMap
