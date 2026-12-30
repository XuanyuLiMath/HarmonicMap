module

public import HarmonicMap.SixSphere.SelfG15MeanBound
public import HarmonicMap.SixSphere.SelfG18Length
public import HarmonicMap.SixSphere.SelfG18EvenMean
public import HarmonicMap.SixSphere.SelfG18Centered

/-!
# The reflected mean square in (G18)

III.1.26, `main.tex` lines 10173–10190. The scalar multipliers
are even in the last axis and the skew field uses the first six
axes. Subtract the entire mixed quadratic mass in the mean bound.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- The three contributions of the mean against the centered even part,
before paying for the separate mean projection. -/
theorem self_g_eighteen_mean_bound {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1)
    (hb₇ : ∀ i, b i (Fin.last 6) = 0)
    {A : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {T : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ}
    (he : ∀ ξ : 𝔼, ∀ i, ⟪A ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : Lp ℝ 2 μ, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(T φ) =ᵐ[μ] fun ξ => g (A ξ))
    (hT : ∀ φ, T ((sphericalHarmonic 6 2).starProjection φ) =
      (sphericalHarmonic 6 2).starProjection (T φ))
    {ζ : 𝔼 → ℝ} (cζ : Continuous fun ξ : 𝕊 => ζ ξ)
    (hz : ∀ ξ ∈ sphere (0 : 𝔼) 1, ζ (A ξ) = ζ ξ)
    (hζ : (∫ ξ, ζ ξ ^ 2 ∂μ) ≤ 2 * 0.059 / 9)
    {W r : ℝ} (hw : W ^ 2 ≤ 22.87 ^ 2) (hr : lengthVariance x r ≤ 0.0136 * 0.226) :
    let v := sphereAverage u
    let p := fun ξ => evenPart u ξ - v
    let P := fun i => harmonicProj 6 2 (fun ξ => ⟪u ξ, f i⟫)
    let M := ∑ i, ‖(2 : ℝ)⁻¹ • (P i - T (P i))‖ ^ 2
    let R := fun ξ : 𝔼 => Real.sqrt 63 •
      ∑ h, (∑ i, b i h * ⟪v, f i⟫ * ⟪ξ, e i⟫ * ⟪ξ, e h⟫) • f h
    (W * (2 * r * ⟪v, weightedEvenMean u⟫ + weightedPair u 0) +
      (135 * 0.30 / 11) * (∫ ξ, ζ ξ * ⟪p ξ, v⟫ ∂μ) +
      0.893 * (7 / 9) * |∫ ξ, ⟪R ξ, p ξ⟫ ∂μ|) ^ 2 ≤
      1.83 ^ 2 * (‖v‖ ^ 2 * ((∫ ξ, ‖p ξ‖ ^ 2 ∂μ) - M)) := by
  intro v p P M R
  obtain ⟨g, cg, hg, hg', hgi⟩ := self_g_twelve_mean_weight_invariant hu hF hs r
  have cp : Continuous fun ξ : 𝕊 => p ξ := (continuous_sphere_evenPart hu).sub continuous_const
  let c : ℝ := 135 * 0.30 / 11
  have hi : Continuous fun ξ : 𝕊 => (⟪p ξ, v⟫ : ℝ) := cp.inner continuous_const
  let pp := fun ξ : 𝔼 => (2 : ℝ)⁻¹ • (p ξ + p (A ξ))
  have hp : 0 ≤ ∫ ξ, ‖pp ξ‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hp' : (∫ ξ, ‖pp ξ‖ ^ 2 ∂μ) ≤ (∫ ξ, ‖p ξ‖ ^ 2 ∂μ) - M :=
    le_sub_iff_add_le.mpr (self_g_eighteen_centered hu f ha hT)
  have hgr (ξ) (hξ : ξ ∈ sphere (0 : 𝔼) 1) :
      W * g (A ξ) + c * ζ (A ξ) = W * g ξ + c * ζ ξ := by
    rw [hz ξ hξ, hgi _ _ (self_g_eighteen_length hF hs he ξ)]
  have h := self_g_eighteen_even_mean e f v hb hb' hb₇ p cp (fun ξ => W * g ξ + c * ζ ξ)
    ((continuous_const.mul cg).add (continuous_const.mul cζ)) (0.893 * (7 / 9))
    (by norm_num) A he hgr
  dsimp only at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp' (sq_nonneg _)) (sq_nonneg _))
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
