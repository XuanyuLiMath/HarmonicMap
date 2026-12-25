module

public import HarmonicMap.SixSphere.CoreIntegrals
public import HarmonicMap.SixSphere.TestLinear
public import HarmonicMap.SixSphere.AngularEnergy

/-!
# The estimates of the core inequality for a link

`main.tex` lines 1504–1650 and 2077–2120. The inputs of the collection of terms: the terms of degree
two, the quadratic form in the slopes, the projection cost, the absorption of the mean, and the
series for `1 - 18 w / z`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The exterior terms of degree two (`main.tex` lines 1619–1627). -/
theorem core_degree_two (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {L₀ J Dm' : ℝ} (hL : 0 ≤ L₀) (hLJ : 2.5 * L₀ ≤ J)
    (hD : Dm' ≤ (110 * L₀ + 5 * J) / 7) :
    5 * L₀ * contractionCost u 2 + J * (loweredWedgeMass u + loweredMass u 2)
      ≤ 5 / 3 * L₀ * x 0 * degreeMass u 2
        + (4 / 9 * J - 5 / 9 * L₀) * ((sixHarmonics u x).θ * degreeMass u 2)
        + 14 / 9 * ((110 * L₀ + 5 * J) / 7 - Dm') * ((sixHarmonics u x).θ * degreeMass u 2)
        + Dm' * loweredMass u 2 := by
  obtain ⟨-, -, -, h4, h5, h6, -, -, -⟩ := exterior_product_estimates hu hharm hF hs ht
  have h0 : 0 ≤ loweredMass u 2 := by
    rw [loweredMass, ite_eq_right (by norm_num)]
    exact sq_nonneg _
  have h1 : contractionCost u 2 = 5 / 18 * transposeMass u 2 + 11 / 18 * raisedMass u 2
      + 28 / 9 * loweredMass u 2 := by
    rw [contractionCost]
    norm_num
  rw [h1]
  have e4 : 9 * (loweredWedgeMass u + loweredMass u 2)
      = 2 * ((sixHarmonics u x).θ * degreeMass u 2) + transposeMass u 2 + 7 * loweredMass u 2
        - 11 * raisedMass u 2 := by linarith
  have e5 : loweredWedgeMass u
      ≤ 4 / 9 * ((sixHarmonics u x).θ * degreeMass u 2) - 2 / 7 * loweredMass u 2 := by linarith
  have e6 : loweredMass u 2 ≤ 14 / 9 * ((sixHarmonics u x).θ * degreeMass u 2) := by linarith
  exact degree_two_exterior_le hL hLJ hD e4 (transposeMass_le hF hs 2) e5 e6

/-- The quadratic form in the slopes is nonnegative (`main.tex` lines 1517–1535, 2110–2120). -/
theorem core_slopes (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (T : TestCoeffs) {Af β Q CZ Amin ω' k₁ : ℝ} (hA : 0 < Amin)
    (hω : 0 ≤ ω') (hAi : ∀ i, Amin ≤ Af + 24.5 * β * T.ℓ * T.r * T.p i)
    (hQ : (1 + ω') * k₁ ^ 2 / Amin ≤ Q)
    (hZ : T.p = 0 ∧ 0 ≤ CZ ∨ 0 < ω' ∧
      (1 + 1 / ω') * (β * T.ℓ * T.KZ) ^ 2 * (4 * T.correction x / 21) / Amin ≤ CZ) :
    0 ≤ Af * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 24.5 * β * T.ℓ * T.r * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
            * ⟪sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
        + 2 * k₁ * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
            * ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
        + 2 * (β * T.ℓ * T.KZ) * (∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
            * ⟪u ξ - sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
        + Q * firstHarmonicMass (evenContraction u)
        + CZ * ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  obtain ⟨hV, -, -⟩ := normalized_frame hF hs
  obtain ⟨p1, p2, p3⟩ := slope_pairings hu e (corrMap u e T)
  have p4 := (firstHarmonicMass_evenContraction hu e).1
  have hce : ∀ i, corrMap u e T (e i) = T.p i • normalizedHarmonic u (e i) := fun i => by
    rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul]
  -- the pairing of the mean with the correction
  have p5 : ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫
      * ⟪sphereAverage u, corrMap u e T (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))
      = (∑ i, T.p i * ⟪normalizedHarmonic u (e i), sphereAverage u⟫ ^ 2) / 7 := by
    have h := integral_linear_sq e ((innerSL ℝ (sphereAverage u)).comp (normalizedHarmonic u))
      ((innerSL ℝ (sphereAverage u)).comp (corrMap u e T))
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hce, real_inner_smul_right,
      real_inner_comm (normalizedHarmonic u _) (sphereAverage u)] at h
    rw [h]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hZ0 := sum_correction_slopes_le hu e (corrMap u e T)
  have hTp : ∑ i, ‖corrMap u e T (e i)‖ ^ 2 = T.correction x := by
    rw [TestCoeffs.correction]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hce, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq, hV,
      ite_eq_left rfl]
    ring
  rw [hTp] at hZ0
  have hP : 0 ≤ ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  have key := slope_form_nonneg (A := fun i => Af + 24.5 * β * T.ℓ * T.r * T.p i)
    (g := fun i => ⟪normalizedHarmonic u (e i), sphereAverage u⟫)
    (D := fun i => firstHarmonic (evenContraction u) (e i))
    (Z := fun i => 7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪corrMap u e T (ξ : 𝔼 6), u ξ - sphereAverage u⟫
      ∂(sphereMeasure (𝔼 6))) (k₁ := k₁) (k₂ := β * T.ℓ * T.KZ) (CZ := CZ)
    (T₀ := 4 * T.correction x / 21) hA hω hAi hQ (hZ0.trans (le_of_eq (by ring))) hP
    (hZ.imp (fun h => ⟨fun i => by
      have h0 : corrMap u e T = 0 := corrMap_eq_zero_of_diag hF hs fun j => by simp [h.1]
      simp [h0], h.2⟩) id)
  rw [p1, p2, p3, p4, p5]
  refine key.trans (le_of_eq ?_)
  have h1 : ∀ i, (Af + 24.5 * β * T.ℓ * T.r * T.p i)
        * ⟪normalizedHarmonic u (e i), sphereAverage u⟫ ^ 2
      + 2 * ⟪normalizedHarmonic u (e i), sphereAverage u⟫
        * (k₁ * firstHarmonic (evenContraction u) (e i)
          + β * T.ℓ * T.KZ * (7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫
            * ⟪corrMap u e T (ξ : 𝔼 6), u ξ - sphereAverage u⟫ ∂(sphereMeasure (𝔼 6))))
      = Af * ⟪normalizedHarmonic u (e i), sphereAverage u⟫ ^ 2
        + 24.5 * β * T.ℓ * T.r * (T.p i * ⟪normalizedHarmonic u (e i), sphereAverage u⟫ ^ 2)
        + 2 * k₁ * (⟪normalizedHarmonic u (e i), sphereAverage u⟫
          * firstHarmonic (evenContraction u) (e i))
        + 2 * (β * T.ℓ * T.KZ) * (⟪normalizedHarmonic u (e i), sphereAverage u⟫
          * (7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪corrMap u e T (ξ : 𝔼 6), u ξ - sphereAverage u⟫
            ∂(sphereMeasure (𝔼 6)))) := fun i => by ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The projection cost (`main.tex` lines 1556–1565). -/
theorem core_projections (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (K : Core) (hK : K.D = sixHarmonics u x)
    (hD : K.DH ≤ K.P.DF) :
    (K.P.DF - K.D₀) * firstHarmonicMass (evenContraction u)
        + (K.DH - K.D₀) * (evenContractionMass u - firstHarmonicMass (evenContraction u))
      ≤ (linkEnergy u - 6) * K.projectionCost := by
  have ht0 : 0 < linkEnergy u - 6 := by linarith
  obtain ⟨-, h2, h3, h4⟩ := angular_energy_estimates hu hharm hF hs ht
  obtain ⟨-, h5⟩ := firstHarmonicMass_evenContraction hu e
  have h0 : 0 ≤ firstHarmonicMass (evenContraction u) := integral_nonneg fun ξ => sq_nonneg _
  rw [div_le_iff₀ ht0] at h2 h4
  have h6 : evenContractionMass u ≤ (sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar) / 18
      * (linkEnergy u - 6) / firstHarmonicMass u :=
    h3.trans (div_le_div_of_nonneg_right h2 hs.le)
  refine (projection_cost_ge h0 h5 hD h6 h4).trans (le_of_eq ?_)
  have h7 : (sixHarmonics u x).s = firstHarmonicMass u := rfl
  rw [Core.projectionCost, hK, h7]
  field_simp

/-- The series for `1 - 18 w / z`, multiplied by `t` (`main.tex` lines 3007–3009). -/
theorem core_mean_series (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hx : 0 ≤ x 0) :
    (linkEnergy u - 6) * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
      = (linkEnergy u - 6) * (sixHarmonics u x).rOdd
        + ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i) - 24) * degreeMass u (2 * i) := by
  have ht0 : linkEnergy u - 6 ≠ 0 := by linarith
  obtain ⟨-, -, hn0, -, -⟩ := degreeMass_sums hu
  obtain ⟨h1, -⟩ := even_degree_identity (x := x) hu hs ht
  have w7 := (summable_even_weight hu hF hs hx (C := 30)
    (w := fun i => sphericalEigenvalue 6 (2 * i) - 24) fun i => by
      have : 0 ≤ sphericalEigenvalue 6 (2 * i) := by
        rw [sphericalEigenvalue]; push_cast
        nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      rw [abs_le]; constructor <;> linarith).1
  have h2 := w7.sum_add_tsum_nat_add 2
  have e4 : ∀ i : ℕ, 2 * (i + 2) = 2 * i + 4 := fun i => by ring
  have l0 : sphericalEigenvalue 6 0 = 0 := by norm_num [sphericalEigenvalue]
  have l2 : sphericalEigenvalue 6 2 = 14 := by norm_num [sphericalEigenvalue]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one, hn0, e4, l0,
    l2] at h2
  have h3 : (linkEnergy u - 6) * ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24)
      * (sixHarmonics u x).q (2 * i + 4)
      = ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24) * degreeMass u (2 * i + 4) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [sixHarmonics_q (by omega)]
    field_simp
  have h4 : (linkEnergy u - 6) * (sixHarmonics u x).eStar = ‖sphereAverage u‖ ^ 2 :=
    mul_div_cancel₀ _ ht0
  have h5 : (linkEnergy u - 6) * (sixHarmonics u x).q 2 = degreeMass u 2 := by
    rw [sixHarmonics_q (by norm_num), mul_div_cancel₀ _ ht0]
  rw [← h2, ← h3, h1]
  linear_combination (-24) * h4 - 10 * h5

end HarmonicMap
