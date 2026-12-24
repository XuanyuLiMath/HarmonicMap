module

public import P2.DefsComparisonCore
public import P2.Bivector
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

/-- `u = p + z_o`. -/
theorem evenPart_add_oddPart (ξ : 𝔼 6) : evenPart u ξ + oddPart u ξ = u ξ := by
  rw [evenPart, oddPart, ← smul_add, add_add_sub_cancel, ← two_smul ℝ (u ξ), smul_smul]
  norm_num

/-- The even part is even. -/
theorem evenPart_neg (ξ : 𝔼 6) : evenPart u (-ξ) = evenPart u ξ := by
  rw [evenPart, evenPart, neg_neg, add_comm (u (-ξ))]

/-- The odd part is odd. -/
theorem oddPart_neg (ξ : 𝔼 6) : oddPart u (-ξ) = -oddPart u ξ := by
  rw [oddPart, oddPart, neg_neg, ← smul_neg, neg_sub]

/-- The even part of a continuous map is continuous on the sphere. -/
theorem continuous_evenPart (hu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ := by
  have h : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)) :=
    hu.comp (g := fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) (continuous_neg (G := sphere (0 : 𝔼 6) 1))
  exact (hu.add h).const_smul (1 / 2 : ℝ)

/-- The odd part of a continuous map is continuous on the sphere. -/
theorem continuous_oddPart (hu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u ξ := by
  have h : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)) :=
    hu.comp (g := fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) (continuous_neg (G := sphere (0 : 𝔼 6) 1))
  exact (hu.sub h).const_smul (1 / 2 : ℝ)

/-- On a link `|p|² + |z_o|² = 1` and `p · z_o = 0` at every point of the sphere. -/
theorem normSq_evenPart_add_oddPart (hu : IsSmoothLink 6 k u) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ‖evenPart u ξ‖ ^ 2 + ‖oddPart u ξ‖ ^ 2 = 1 ∧ ⟪evenPart u ξ, oddPart u ξ⟫ = 0 := by
  have h1 : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have hξ' : -ξ ∈ sphere (0 : 𝔼 6) 1 := by
    rw [mem_sphere_zero_iff_norm] at hξ ⊢
    rwa [norm_neg]
  have h2 : ‖u (-ξ)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere (-ξ) hξ')
  constructor
  · rw [evenPart, oddPart, norm_smul, norm_smul, mul_pow, mul_pow, @norm_add_sq_real,
      @norm_sub_sq_real, h1, h2]
    norm_num
    ring
  · rw [evenPart, oddPart, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1,
      h2, real_inner_comm (u ξ) (u (-ξ))]
    ring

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
