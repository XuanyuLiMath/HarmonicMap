module

public import HarmonicMap.Defs.ComparisonCore
public import HarmonicMap.Calculus.Bivector
public import HarmonicMap.SixSphere.EvenOddPart
public import HarmonicMap.SixSphere.EightColumns

/-!
# Exterior squares of the test function and the parity of the link

`main.tex` lines 1408–1431 and 2055–2075. For a linear map `L` the mass `∫ (|Lξ|² - (u · Lξ)²)` is
the sum of the masses with the even and with the odd part of `u`; the even part for `a V + V_Z` is
compared with the exterior mass of `V`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The exterior mass of a linear map splits into the parts of the even and of the odd part. -/
theorem integral_wedge_parity (hu : IsSmoothLink 6 k u) (L : (𝔼 6) →L[ℝ] 𝔼 k) :
    ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6))
      = (∫ ξ, (‖L ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪L ξ, evenPart u ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, (‖L ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 - ⟪L ξ, oddPart u ξ⟫ ^ 2)
            ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cz := continuous_oddPart cu
  have cL : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L ξ := L.continuous.comp continuous_subtype_val
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖L ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - (⟪L ξ, evenPart u ξ⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (((cL.norm.pow 2).mul (cp.norm.pow 2)).sub ((cL.inner cp).pow 2))
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖L ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 - (⟪L ξ, oddPart u ξ⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (((cL.norm.pow 2).mul (cz.norm.pow 2)).sub ((cL.inner cz).pow 2))
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      -(2 * ((⟪L ξ, evenPart u ξ⟫ : ℝ) * ⟪L ξ, oddPart u ξ⟫))) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      ((continuous_const.mul ((cL.inner cp).mul (cL.inner cz))).neg)
  have h0 : ∫ ξ, -(2 * ((⟪L (ξ : 𝔼 6), evenPart u ξ⟫ : ℝ) * ⟪L (ξ : 𝔼 6), oddPart u ξ⟫))
      ∂(sphereMeasure (𝔼 6)) = 0 :=
    sphere_integral_eq_zero_of_odd (d := 6)
      (f := fun ξ => -(2 * ((⟪L ξ, evenPart u ξ⟫ : ℝ) * ⟪L ξ, oddPart u ξ⟫))) fun ξ => by
      rw [evenPart_neg, oddPart_neg, map_neg, inner_neg_left, inner_neg_right, inner_neg_left]
      ring
  have h1 : (fun ξ : sphere (0 : 𝔼 6) 1 => ‖L ξ‖ ^ 2 - (⟪u ξ, L ξ⟫ : ℝ) ^ 2)
      = fun ξ : sphere (0 : 𝔼 6) 1 => ((‖L ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪L ξ, evenPart u ξ⟫ ^ 2)
        + (‖L ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 - ⟪L ξ, oddPart u ξ⟫ ^ 2))
        + -(2 * (⟪L ξ, evenPart u ξ⟫ * ⟪L ξ, oddPart u ξ⟫)) := by
    funext ξ
    obtain ⟨h2, -⟩ := normSq_evenPart_add_oddPart hu ξ.2
    have h3 : (⟪u ξ, L ξ⟫ : ℝ) = ⟪L ξ, evenPart u ξ⟫ + ⟪L ξ, oddPart u ξ⟫ := by
      rw [← inner_add_right, evenPart_add_oddPart, real_inner_comm]
    rw [h3]
    linear_combination (-‖L ξ‖ ^ 2) * h2
  have i12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (‖L ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - (⟪L ξ, evenPart u ξ⟫ : ℝ) ^ 2)
        + (‖L ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 - (⟪L ξ, oddPart u ξ⟫ : ℝ) ^ 2)) (sphereMeasure (𝔼 6)) :=
    i1.add i2
  rw [h1, integral_add i12 i3, h0, add_zero, integral_add i1 i2]

/-- `‖p ∧ v‖² ≤ ‖u ∧ v‖²`. -/
theorem evenWedgeMass_le (hu : IsSmoothLink 6 k u) : evenWedgeMass u ≤ wedgeMass u := by
  have h1 : wedgeMass u = ∫ ξ, (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
      - ⟪u ξ, firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have h : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    simp only [normSq_bivector, h]
    ring
  have h2 : evenWedgeMass u = ∫ ξ, (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
      - ⟪firstHarmonic u (ξ : 𝔼 6), evenPart u ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 6)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [normSq_bivector, real_inner_comm (evenPart u ξ)]
    ring
  rw [h1, h2, integral_wedge_parity hu]
  refine le_add_of_nonneg_right (integral_nonneg fun ξ => sub_nonneg.mpr ?_)
  have h := abs_real_inner_le_norm (firstHarmonic u (ξ : 𝔼 6)) (oddPart u ξ)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, mul_pow] at h3

end HarmonicMap
