module

public import HarmonicMap.SixSphere.SelfG12MeanWeight
public import HarmonicMap.SixSphere.SelfG12OffBound

/-!
# Cauchy–Schwarz with the rotated degree-zero term

III.1.20, `main.tex` lines 9119–9134. Use a weighted square with ratio
.52 on the two scalar weights. The skew field contributes just its
squared norm, since it is pointwise perpendicular to the mean.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝕊" => sphere (0 : 𝔼) 1

private theorem g_twelve_two_weights {g h : 𝔼 → ℝ} (cg : Continuous fun ξ : 𝕊 => g ξ)
    (ch : Continuous fun ξ : 𝕊 => h ξ) {W : ℝ} (hw : W ^ 2 ≤ 22.81 ^ 2)
    (hg : (∫ ξ, g ξ ^ 2 ∂μ) ≤ 0.0136 * 0.25) (hh : (∫ ξ, h ξ ^ 2 ∂μ) ≤ 2 * 0.088 / 9) :
    (∫ ξ, (W * g ξ + (135 * 0.4 / 11) * h ξ) ^ 2 ∂μ) + (1.353 * (7 / 9)) ^ 2 ≤
      (2.28 : ℝ) ^ 2 := by
  let c : ℝ := 135 * 0.4 / 11
  have hi : Integrable (fun ξ : 𝕊 => (W * g ξ + c * h ξ) ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (((continuous_const.mul cg).add
      (continuous_const.mul ch)).pow 2)
  have hj : Integrable (fun ξ : 𝕊 => 1.52 * 22.81 ^ 2 * g ξ ^ 2) μ :=
    (integrable_sphere_of_continuous 6 _ (cg.pow 2)).const_mul
    (1.52 * (22.81 : ℝ) ^ 2)
  have hk : Integrable (fun ξ : 𝕊 => (1 + 1 / 0.52) * c ^ 2 * h ξ ^ 2) μ :=
    (integrable_sphere_of_continuous 6 _ (ch.pow 2)).const_mul ((1 + 1 / 0.52) * c ^ 2)
  have hpt (ξ : 𝕊) : (W * g ξ + c * h ξ) ^ 2 ≤
      1.52 * 22.81 ^ 2 * g ξ ^ 2 + (1 + 1 / 0.52) * c ^ 2 * h ξ ^ 2 := by
    linarith only [sq_nonneg (0.52 * W * g ξ - c * h ξ),
      mul_le_mul_of_nonneg_right hw (sq_nonneg (g ξ))]
  have hle := integral_mono hi (hj.add hk) hpt
  simp only [Pi.add_apply] at hle
  rw [integral_add hj hk, integral_const_mul, integral_const_mul] at hle
  unfold c at hle
  linarith only [hle, hg, hh]

/-- The three contributions of the mean against the centered even part,
before paying for the separate mean projection. -/
theorem self_g_twelve_mean_bound {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1)
    {ζ : 𝔼 → ℝ} (cζ : Continuous fun ξ : 𝕊 => ζ ξ)
    (hζ : (∫ ξ, ζ ξ ^ 2 ∂μ) ≤ 2 * 0.088 / 9)
    {W r : ℝ} (hw : W ^ 2 ≤ 22.81 ^ 2) (hr : lengthVariance x r ≤ 0.0136 * 0.25) :
    let v := sphereAverage u
    let p := fun ξ => evenPart u ξ - v
    let R := fun ξ : 𝔼 => Real.sqrt 63 •
      ∑ h, (∑ i, b i h * ⟪v, f i⟫ * ⟪ξ, e i⟫ * ⟪ξ, e h⟫) • f h
    (W * (2 * r * ⟪v, weightedEvenMean u⟫ + weightedPair u 0) +
      (135 * 0.4 / 11) * (∫ ξ, ζ ξ * ⟪p ξ, v⟫ ∂μ) +
      1.353 * (7 / 9) * |∫ ξ, ⟪R ξ, p ξ⟫ ∂μ|) ^ 2 ≤
      2.28 ^ 2 * (‖v‖ ^ 2 * ∫ ξ, ‖p ξ‖ ^ 2 ∂μ) := by
  intro v p R
  obtain ⟨g, cg, hg, hg'⟩ := self_g_twelve_mean_weight hu hF hs r
  have cp : Continuous fun ξ : 𝕊 => p ξ := (continuous_sphere_evenPart hu).sub continuous_const
  let c : ℝ := 135 * 0.4 / 11
  have hi : Continuous fun ξ : 𝕊 => (⟪p ξ, v⟫ : ℝ) := cp.inner continuous_const
  have hp : 0 ≤ ∫ ξ, ‖p ξ‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h := self_g_twelve_off_bound e f v hb hb' p cp (fun ξ => W * g ξ + c * ζ ξ)
    ((continuous_const.mul cg).add (continuous_const.mul cζ)) (1.353 * (7 / 9)) (by norm_num)
  dsimp only at h
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right
    (g_twelve_two_weights cg cζ hw (hg.le.trans hr) hζ) (mul_nonneg (sq_nonneg _) hp)))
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
