module

public import HarmonicMap.SixSphere.EvenSums
public import HarmonicMap.SixSphere.MeanCoupling
public import HarmonicMap.SixSphere.AngularEnergy
public import HarmonicMap.SixSphere.AngularInverse

/-!
# Bounds for the scalars of a link in the comparison

`main.tex` lines 1376–1404, 3289–3300 and 3363–3420: the mass of degree two, the energy gap, the
quotient `w / z`, the mean length `μ`, the angular weight `a_*` and `v_* ≤ 1`. They are used for the
tests of II.5 and II.D.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The mass of degree two is at most `1 - s - B`. -/
theorem degreeMass_two_le (hu : IsSmoothLink 6 k u) :
    degreeMass u 2 ≤ 1 - firstHarmonicMass u - ‖sphereAverage u‖ ^ 2 := by
  obtain ⟨h1, -, h3, h4, h5⟩ := degreeMass_sums hu
  have h6 := sum_le_hasSum (Finset.range 3) (fun j _ => h5 j) h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h3, h4] at h6
  linarith

/-- The gap `8 (1 - B - s) ≤ t + 6 B`. -/
theorem energy_gap (hu : IsSmoothLink 6 k u) :
    8 * (1 - (sixHarmonics u x).B - (sixHarmonics u x).s)
      ≤ (sixHarmonics u x).t + 6 * (sixHarmonics u x).B := by
  have h := (energy_splitting hu).2.1
  change 8 * (1 - ‖sphereAverage u‖ ^ 2 - firstHarmonicMass u)
    ≤ (linkEnergy u - 6) + 6 * ‖sphereAverage u‖ ^ 2
  linarith

/-- `w / z ≤ 1/18 + (5/9) q_2 + (4/3) e_*` (`main.tex` lines 1376–1382). -/
theorem quotient_le (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) :
    (sixHarmonics u x).w / (sixHarmonics u x).z
      ≤ 1 / 18 + 5 / 9 * (sixHarmonics u x).q 2 + 4 / 3 * (sixHarmonics u x).eStar := by
  obtain ⟨h1, -, -, h4, h5⟩ := even_degree_identity (x := x) hu hs ht
  have h6 : 0 ≤ ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24)
      * (sixHarmonics u x).q (2 * i + 4) := tsum_nonneg fun i => by
    refine mul_nonneg ?_ (h4 _)
    rw [sphericalEigenvalue]
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  linarith

/-- `0 < ∫ φ`. -/
theorem lengthMean_pos (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    0 < lengthMean x := by
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have h1 : ∫ ξ, ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ ∫ ξ, ‖normalizedHarmonic u‖ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖
        ∂(sphereMeasure (𝔼 6)) := by
    refine integral_mono (integrable_sphere_of_continuous 6 _ (cV.pow 2))
      (integrable_sphere_of_continuous 6 _ (continuous_const.mul cV)) fun ξ => ?_
    have h2 := (normalizedHarmonic u).le_opNorm (ξ : 𝔼 6)
    rw [mem_sphere_zero_iff_norm.mp ξ.2, mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (normalizedHarmonic u (ξ : 𝔼 6)))
    beta_reduce
    rw [sq]
    exact h3
  rw [integral_const_mul, (lengthMean_mem hF hs).1, ← (length_moments hF hs).1] at h1
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h1) (norm_nonneg _)

/-- The bounds (E.INV) for the angular weight `a_*`, divided by `√s`. -/
theorem lengthWeight_quotient (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.35) :
    1 / lengthMean x ≤ lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u) ∧
      lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u) ≤ √(1 + 2 * spread x / 9) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := angular_inverse_estimates hu hharm hF hs ht hd
  have hq : 0 < √(firstHarmonicMass u) := Real.sqrt_pos.mpr hs
  constructor
  · rw [le_div_iff₀ hq]
    exact (le_of_eq (by ring)).trans h1
  · rw [div_le_iff₀ hq, mul_comm, ← Real.sqrt_mul hs.le]
    exact h2

/-- `√(1 + 2 d / 9) ≤ 1 + d / 9`. -/
theorem sqrt_spread_le (x : Fin 7 → ℝ) : √(1 + 2 * spread x / 9) ≤ 1 + spread x / 9 := by
  have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- `v_* ≤ 1`. -/
theorem vStar_le_one (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (sixHarmonics u x).vStar ≤ 1 := by
  have h1 := (angular_energy_estimates hu hharm hF hs ht).2.1
  have h2 : 0 ≤ (∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      / (linkEnergy u - 6) :=
    div_nonneg (integral_nonneg fun ξ => sq_nonneg _) (by linarith)
  have h3 : 0 < (sixHarmonics u x).R₀ := (reducedScalar_relations hu x hs ht).2.2.2.2.2.2
  have h4 : 0 ≤ (sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar) := by linarith
  have h5 := nonneg_of_mul_nonneg_right h4 h3
  linarith

end HarmonicMap
