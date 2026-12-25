module

public import HarmonicMap.SixSphere.TestSlopes
public import HarmonicMap.SixSphere.AngularFrame
public import HarmonicMap.SixSphere.AngularInverse

/-!
# The coupling of the mean

`main.tex` lines 1568–1675 and 2077–2108: the pairings of the mean `ū` with `(V · u) u`, with
`φ (p - ū)`, with the weight `ζ`, and with the diagonal correction, and their absorption by the
costs `κ t R₀ B`, `σ B` and `V_c ‖p - ū‖²`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- `∫ |V|² = 1`, and the mean `μ` of `|V|` lies in `[0, 1]`. -/
theorem lengthMean_mem (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 ∧
      0 ≤ lengthMean x ∧ lengthMean x ≤ 1 := by
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have h1 : ∫ ξ, ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
    rw [integral_normSq_clm (d := 6) (normalizedHarmonic u) e, sum_normSq_normalizedHarmonic hs e]
    norm_num
  have h2 := (length_moments hF hs).1
  have h0 : 0 ≤ lengthMean x := h2 ▸ integral_nonneg fun ξ => norm_nonneg _
  refine ⟨h1, h0, ?_⟩
  have h3 := sq_integral_le_of_sq_le (μ := sphereMeasure (𝔼 6))
    (h := fun ξ => ‖normalizedHarmonic u (ξ : 𝔼 6)‖)
    (f := fun ξ => ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2) (g := fun _ => 1)
    (integrable_sphere_of_continuous 6 _ cV.norm)
    (integrable_sphere_of_continuous 6 _ (cV.norm.pow 2)) (integrable_const _)
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) fun _ => by rw [mul_one]
  rw [← h2, h1, integral_const, probReal_univ, one_smul, mul_one] at h3
  nlinarith

/-- `∫ p = ū`, and `∫ |p - ū|² = ∫ |p|² - |ū|²`. -/
theorem evenPart_mean (hu : IsSmoothLink 6 k u) :
    (∀ w : 𝔼 k, ∫ ξ, ⟪evenPart u ξ - sphereAverage u, w⟫ ∂(sphereMeasure (𝔼 6)) = 0) ∧
      ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6))
        = (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) - ‖sphereAverage u‖ ^ 2 := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cz := continuous_oddPart cu
  have h1 : ∀ w : 𝔼 k, ∫ ξ, ⟪evenPart u ξ - sphereAverage u, w⟫ ∂(sphereMeasure (𝔼 6)) = 0 := by
    intro w
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪w, u ξ⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.inner cu)
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪w, oddPart u ξ⟫ : ℝ))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.inner cz)
    have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪w, u ξ⟫ - ⟪w, oddPart u ξ⟫ : ℝ))
        (sphereMeasure (𝔼 6)) := i1.sub i2
    have h2 : ∫ ξ, (⟪w, oddPart u ξ⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = 0 :=
      sphere_integral_eq_zero_of_odd (d := 6) (f := fun ξ => (⟪w, oddPart u ξ⟫ : ℝ)) fun ξ => by
        rw [oddPart_neg, inner_neg_right]
    have h3 : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪evenPart u ξ - sphereAverage u, w⟫ : ℝ))
        = fun ξ : sphere (0 : 𝔼 6) 1 => (⟪w, u ξ⟫ - ⟪w, oddPart u ξ⟫) - ⟪w, sphereAverage u⟫ := by
      funext ξ
      rw [← evenPart_add_oddPart (u := u) (ξ : 𝔼 6), inner_add_right, inner_sub_left,
        real_inner_comm w, real_inner_comm w]
      ring
    rw [h3, integral_sub i12 (integrable_const _), integral_sub i1 i2, h2,
      integral_inner (integrable_sphere_of_continuous 6 _ cu)]
    simp only [integral_const, probReal_univ, one_smul, sub_zero]
    rw [sphereAverage, sub_self]
  refine ⟨h1, ?_⟩
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖evenPart u ξ‖ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cp.norm.pow 2)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (continuous_const.mul ((cp.sub continuous_const).inner continuous_const))
  have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖evenPart u ξ‖ ^ 2
      - 2 * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    i1.sub i2
  have h4 : (fun ξ : sphere (0 : 𝔼 6) 1 => ‖evenPart u ξ - sphereAverage u‖ ^ 2)
      = fun ξ : sphere (0 : 𝔼 6) 1 => (‖evenPart u ξ‖ ^ 2
        - 2 * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫) - ‖sphereAverage u‖ ^ 2 := by
    funext ξ
    rw [@norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  rw [h4, integral_sub i12 (integrable_const _), integral_sub i1 i2, integral_const_mul,
    h1 (sphereAverage u)]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, sub_zero]

/-- `∫ φ p = μ ū + ∫ φ (p - ū)`. -/
theorem integral_length_smul_evenPart (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ‖normalizedHarmonic u (ξ : 𝔼 6)‖ • evenPart u ξ ∂(sphereMeasure (𝔼 6))
      = lengthMean x • sphereAverage u + weightedEvenMean u := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖normalizedHarmonic u (ξ : 𝔼 6)‖ • sphereAverage u) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cV.smul continuous_const)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖normalizedHarmonic u (ξ : 𝔼 6)‖ • (evenPart u ξ - sphereAverage u)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cV.smul (cp.sub continuous_const))
  rw [(length_moments hF hs).1, ← integral_smul_const, weightedEvenMean, ← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [← smul_add, add_sub_cancel]

/-- The variance bound for the pairings of the mean with `φ (p - ū)` and `ζ (p - ū)`
(`main.tex` lines 1656–1666). -/
theorem sq_mean_pairing_le (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ρ : ℝ) :
    (2 * ρ * ⟪sphereAverage u, weightedEvenMean u⟫
        + ∫ ξ, lengthDefect u ξ * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫
          ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ lengthVariance x ρ * (‖sphereAverage u‖ ^ 2
        * ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ) :=
    (cp.sub continuous_const).inner continuous_const
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ ξ, (‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2
      ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  have cq : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (‖normalizedHarmonic u ξ‖ - ρ) ^ 2 :=
    (cV.sub continuous_const).pow 2
  have hvar : lengthVariance x ρ
      = ∫ ξ, ((‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2 - c) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2) ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cq.pow 2)
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 * c * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cq)
    have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2) ^ 2
          - 2 * c * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2) (sphereMeasure (𝔼 6)) := i1.sub i2
    have h : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2 - c) ^ 2)
        = fun ξ : sphere (0 : 𝔼 6) 1 => (((‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2) ^ 2
          - 2 * c * (‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2) + c ^ 2 := by
      funext ξ; ring
    rw [h, integral_add i12 (integrable_const _), integral_sub i1 i2, integral_const_mul, ← hc,
      (length_moments hF hs).2.2.2.1 ρ, ← hc]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  -- the pairing as one integral
  have hpair : 2 * ρ * ⟪sphereAverage u, weightedEvenMean u⟫
      + ∫ ξ, lengthDefect u ξ * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫
          ∂(sphereMeasure (𝔼 6))
      = -∫ ξ, ((‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2 - c)
          * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ ∂(sphereMeasure (𝔼 6)) := by
    have i0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖normalizedHarmonic u (ξ : 𝔼 6)‖ • (evenPart u ξ - sphereAverage u))
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cV.smul (cp.sub continuous_const))
    have h1 : ⟪sphereAverage u, weightedEvenMean u⟫
        = ∫ ξ, ‖normalizedHarmonic u (ξ : 𝔼 6)‖
            * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ ∂(sphereMeasure (𝔼 6)) := by
      rw [weightedEvenMean, ← integral_inner i0]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [real_inner_smul_right, real_inner_comm (sphereAverage u)]
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * ρ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ))) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cV.mul cg))
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ((continuous_const.sub (cV.pow 2)).mul cg)
    have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (c - 1 - ρ ^ 2)
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cg)
    have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * ρ * (‖normalizedHarmonic u (ξ : 𝔼 6)‖
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) + lengthDefect u ξ
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
      i1.add i2
    have h2 : ∫ ξ, (c - 1 - ρ ^ 2) * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)
        ∂(sphereMeasure (𝔼 6)) = 0 := by
      rw [integral_const_mul, (evenPart_mean hu).1, mul_zero]
    rw [h1, ← integral_const_mul, ← integral_add i1 i2, ← add_zero (∫ _, _ ∂_), ← h2,
      ← integral_add i12 i3, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [lengthDefect]
    ring
  have hCS := sq_integral_le_of_sq_le (μ := sphereMeasure (𝔼 6))
    (h := fun ξ => ((‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2 - c)
      * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫)
    (f := fun ξ => ((‖normalizedHarmonic u (ξ : 𝔼 6)‖ - ρ) ^ 2 - c) ^ 2)
    (g := fun ξ => ‖sphereAverage u‖ ^ 2 * ‖evenPart u ξ - sphereAverage u‖ ^ 2)
    (integrable_sphere_of_continuous 6 _ ((cq.sub continuous_const).mul cg))
    (integrable_sphere_of_continuous 6 _ ((cq.sub continuous_const).pow 2))
    (integrable_sphere_of_continuous 6 _
      (continuous_const.mul ((cp.sub continuous_const).norm.pow 2)))
    (fun ξ => sq_nonneg _) (fun ξ => by positivity) fun ξ => by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h := pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm (evenPart u ξ - sphereAverage u) (sphereAverage u)) 2
      rw [sq_abs, mul_pow] at h
      linarith
  rw [integral_const_mul, ← hvar] at hCS
  rw [hpair, neg_sq]
  exact hCS

/-- (E.PM) for the pairing of the mean with `(V · u) u` (`main.tex` lines 1655–1669). -/
theorem sq_mean_harmonic_pairing_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.35) {C : ℝ}
    (hC : IsInverseMomentConstant (firstHarmonicMass u) x C) :
    ⟪sphereAverage u, (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), u ξ⟫ • u ξ ∂(sphereMeasure (𝔼 6)))
        - √(firstHarmonicMass u) • sphereAverage u
        - lengthWeight (firstHarmonicMass u) x • weightedEvenMean u⟫ ^ 2
      ≤ ‖sphereAverage u‖ ^ 2 * (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        * (firstHarmonicMass u * C * (angularDefect u x + 18 * cubicTail u)) := by
  obtain ⟨-, h2, h3, -, -⟩ := angular_inverse_estimates hu hharm hF hs ht hd
  obtain ⟨h4, -⟩ := h2 C hC
  obtain ⟨-, h5⟩ := evenPart_mean hu
  rcases eq_or_ne (sphereAverage u) 0 with h0 | h0
  · rw [h0]; simp
  have hn : 0 < ‖sphereAverage u‖ := norm_pos_iff.mpr h0
  have h6 := h3 (‖sphereAverage u‖⁻¹ • sphereAverage u)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    (lengthWeight (firstHarmonicMass u) x)
  have h7 : ⟪sphereAverage u, ‖sphereAverage u‖⁻¹ • sphereAverage u⟫ ^ 2
      = ‖sphereAverage u‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [h7, ← h5, real_inner_smul_left, mul_pow] at h6
  have h8 : ∫ ξ, ‖lengthWeight (firstHarmonicMass u) x • normalizedHarmonic u (ξ : 𝔼 6)
      - weightedOdd u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ firstHarmonicMass u * C * (angularDefect u x + 18 * cubicTail u) := by
    simp only [norm_sub_rev (_ • normalizedHarmonic u _)]
    exact h4
  have h9 : 0 ≤ ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  have h10 := h6.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans h8) h9)
  have h11 := mul_le_mul_of_nonneg_left h10 (sq_nonneg ‖sphereAverage u‖)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul, ← mul_assoc] at h11
  exact h11

/-- (E.PM) for a linear map without pairing with `u` (`main.tex` lines 2077–2090). -/
theorem sq_mean_linear_pairing_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.35)
    (W : (𝔼 6) →L[ℝ] 𝔼 k) (hW : ∫ ξ, ⟪W (ξ : 𝔼 6), oddPart u ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0) :
    ⟪sphereAverage u, ∫ ξ, ⟪W (ξ : 𝔼 6), u ξ⟫ • u ξ ∂(sphereMeasure (𝔼 6))⟫ ^ 2
      ≤ ‖sphereAverage u‖ ^ 2 * (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        * ∫ ξ, ‖W (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  obtain ⟨-, -, -, h3, -⟩ := angular_inverse_estimates hu hharm hF hs ht hd
  obtain ⟨-, h5⟩ := evenPart_mean hu
  rcases eq_or_ne (sphereAverage u) 0 with h0 | h0
  · rw [h0]; simp
  have hn : 0 < ‖sphereAverage u‖ := norm_pos_iff.mpr h0
  have h6 := h3 W (‖sphereAverage u‖⁻¹ • sphereAverage u)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  have h7 : ⟪sphereAverage u, ‖sphereAverage u‖⁻¹ • sphereAverage u⟫ ^ 2
      = ‖sphereAverage u‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [h7, ← h5, hW, zero_smul, sub_zero, zero_pow two_ne_zero, sub_zero, real_inner_smul_left,
    mul_pow] at h6
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cz := continuous_oddPart cu
  have cW : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => W ξ := W.continuous.comp continuous_subtype_val
  have h8 : ∫ ξ, ‖W (ξ : 𝔼 6)‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ ∫ ξ, ‖W (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    refine integral_mono
      (integrable_sphere_of_continuous 6 _ ((cW.norm.pow 2).mul (cz.norm.pow 2)))
      (integrable_sphere_of_continuous 6 _ (cW.norm.pow 2)) fun ξ => ?_
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    linarith [(normSq_evenPart_add_oddPart hu ξ.2).1, sq_nonneg ‖evenPart u ξ‖]
  have h9 : 0 ≤ ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  have h10 := h6.trans (mul_le_mul_of_nonneg_left h8 h9)
  have h11 := mul_le_mul_of_nonneg_left h10 (sq_nonneg ‖sphereAverage u‖)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul, ← mul_assoc] at h11
  exact h11

end HarmonicMap
