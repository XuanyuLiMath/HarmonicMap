module

public import HarmonicMap.SixSphere.ProductMean
public import HarmonicMap.SixSphere.InverseDefect
public import HarmonicMap.SixSphere.WeightedMean
public import HarmonicMap.Link.ArrayLinear
public import HarmonicMap.SixSphere.EightColumns

/-!
# II.B.5: inverting the angular weight

`main.tex` lines 3333–3445: (E.INV), (E.ID), (E.PM) and (E.EM2). The bounds for `a_*` and the two
estimates (E.ID) come from the inverse moments, (E.PM) from `productMean_general` and the identity
`∫ ⟨V, z_o⟩ = √s`, and (E.EM2) from the pairing of `φ` with the even part.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "μS" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {k : ℕ} {u : 𝔼 6 → EuclideanSpace ℝ (Fin (k + 1))}

/-- In a singular frame, `∫ ⟪V, z_o⟫ = √s`: the normalized first harmonic pairs with the odd part
of `u` to the length `√s` (the even part is odd-killed, and `∫⟪V, u⟫ = √s` from `AᵗA = s x`). -/
theorem integral_inner_V_oddPart (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ⟪normalizedHarmonic u ξ, oddPart u ξ⟫ ∂μS = √(firstHarmonicMass u) := by
  have hcV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u (ξ : 𝔼 6) :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have hcp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) :=
    continuous_evenPart_sphere hu
  have hcz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) :=
    continuous_oddPart_sphere hu
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have iVu : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪normalizedHarmonic u (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ : ℝ)) μS :=
    integrable_sphere_of_continuous 6 _ (hcV.inner hcu)
  have iVp : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ)) μS :=
    integrable_sphere_of_continuous 6 _ (hcV.inner hcp)
  -- ∑ x_i = 7
  have hxnorm : ∀ i, ‖normalizedHarmonic u (e i)‖ ^ 2 = x i := fun i => by
    rw [normalizedHarmonic, smul_apply, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow,
      sq_abs, Real.sq_sqrt hs.le, ← real_inner_self_eq_norm_sq, hF.inner_firstHarmonic i i,
      ite_eq_left rfl]
    field_simp
  have hsum7 : ∑ i, x i = 7 := by
    rw [← sum_normSq_normalizedHarmonic hs e]
    exact Finset.sum_congr rfl fun i _ => (hxnorm i).symm
  -- ∫ ⟪u, V⟫ = √s
  have hss : (√(firstHarmonicMass u))⁻¹ * firstHarmonicMass u = √(firstHarmonicMass u) := by
    rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hs)]
    exact (Real.mul_self_sqrt hs.le).symm
  have hterm : ∀ i, ⟪firstHarmonic u (e i), normalizedHarmonic u (e i)⟫
      = (√(firstHarmonicMass u))⁻¹ * (firstHarmonicMass u * x i) := fun i => by
    rw [normalizedHarmonic, smul_apply, real_inner_smul_right, hF.inner_firstHarmonic i i,
      ite_eq_left rfl]
  have hcomm : ∫ ξ, (⟪normalizedHarmonic u (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ : ℝ) ∂μS
      = ∫ ξ, (⟪u (ξ : 𝔼 6), normalizedHarmonic u (ξ : 𝔼 6)⟫ : ℝ) ∂μS :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ : sphere (0 : 𝔼 6) 1 =>
      real_inner_comm (u (ξ : 𝔼 6)) (normalizedHarmonic u (ξ : 𝔼 6)))
  have hVu : ∫ ξ, (⟪normalizedHarmonic u (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ : ℝ) ∂μS
      = √(firstHarmonicMass u) := by
    rw [hcomm, (integral_inner_clm hu hharm (normalizedHarmonic u) e).1,
      Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i), ← Finset.mul_sum,
      ← Finset.mul_sum, hsum7, show ((6 : ℕ) : ℝ) + 1 = 7 from by norm_num, mul_div_assoc,
      mul_div_assoc (firstHarmonicMass u) 7 7, div_self (by norm_num : (7 : ℝ) ≠ 0), mul_one, hss]
  -- ∫ ⟪V, p⟫ = 0 (odd)
  have hVp0 : ∫ ξ, (⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) ∂μS = 0 := by
    refine sphere_integral_eq_zero_of_odd
      (f := fun y => ⟪normalizedHarmonic u y, evenPart u y⟫) fun y => ?_
    rw [map_neg, evenPart_neg, inner_neg_left]
  -- combine
  have hpt : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪normalizedHarmonic u (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ))
      = fun ξ : sphere (0 : 𝔼 6) 1 => ⟪normalizedHarmonic u (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫
          - ⟪normalizedHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ := by
    funext ξ
    rw [show u (ξ : 𝔼 6) = evenPart u (ξ : 𝔼 6) + oddPart u (ξ : 𝔼 6) from
      (evenPart_add_oddPart (ξ : 𝔼 6)).symm, inner_add_right]
    ring
  rw [hpt, integral_sub iVu iVp, hVu, hVp0, sub_zero]

/-- **II.B.5.** For a harmonic link with `s > 0`, `t > 0` and `d ≤ 1.51` (so at least three `x_i`
are positive), in this order: the bounds for `a_*` in (E.INV); the two estimates (E.ID)
for every `C` with `IsInverseMomentConstant s x C`; (E.PM) for every unit target vector `e₀`
and every real `a`, with `j_* = ∫ (V · u) u`; the same estimate with `a = 0` for an arbitrary linear
map `L` in place of `V` (`main.tex` lines 3420–3422; used in II.5.2 and II.D); and (E.EM2). -/
theorem angular_inverse_estimates_wide {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hd : spread x ≤ 1.51) :
    (√(firstHarmonicMass u) / lengthMean x ≤ lengthWeight (firstHarmonicMass u) x ∧
      lengthWeight (firstHarmonicMass u) x
        ≤ √(firstHarmonicMass u * (1 + 2 * spread x / 9))) ∧
    (∀ C, IsInverseMomentConstant (firstHarmonicMass u) x C →
      (∫ ξ, ‖weightedOdd u ξ - lengthWeight (firstHarmonicMass u) x • normalizedHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
        ≤ firstHarmonicMass u * C * (angularDefect u x + 18 * cubicTail u)) ∧
      evenContractionMass u ≤ C * (angularDefect u x + 18 * cubicTail u)) ∧
    (∀ e₀ : EuclideanSpace ℝ (Fin (k + 1)), ‖e₀‖ = 1 → ∀ a : ℝ,
      ⟪e₀, (∫ ξ, ⟪normalizedHarmonic u ξ, u ξ⟫ • u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        - √(firstHarmonicMass u) • sphereAverage u - a • weightedEvenMean u⟫ ^ 2
      ≤ ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - ⟪sphereAverage u, e₀⟫ ^ 2)
        * ((∫ ξ, ‖a • normalizedHarmonic u ξ - weightedOdd u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - (√(firstHarmonicMass u) - a * lengthMean x) ^ 2)) ∧
    (∀ L : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
      ∀ e₀ : EuclideanSpace ℝ (Fin (k + 1)), ‖e₀‖ = 1 →
      ⟪e₀, (∫ ξ, ⟪L ξ, u ξ⟫ • u ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        - (∫ ξ, ⟪L ξ, oddPart u ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          • sphereAverage u⟫ ^ 2
      ≤ ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - ⟪sphereAverage u, e₀⟫ ^ 2)
        * ((∫ ξ, ‖L ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - (∫ ξ, ⟪L ξ, oddPart u ξ⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))) ^ 2)) ∧
    14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 21 * lengthVariance x 1 * (sixHarmonics u x).U := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  refine ⟨(lengthWeight_bounds hxnn hp0 hp1 hp2 hsum7 hs.le).1,
    fun C hC => ⟨inverse_defect_bound hu hF hs hd hC, evenContractionMass_le_defect hu hF hs hd hC⟩,
    ?_, ?_, normSq_weightedEvenMean_le hu hF hs ht⟩
  · -- (E.PM) for `L = V`, using `∫⟪V, z⟫ = √s` and `∫‖V‖ = μ`
    intro e₀ he₀ a
    have h3 := productMean_general hu (normalizedHarmonic u) he₀ a
    rw [integral_inner_V_oddPart hu hharm hF hs, ← (length_moments hF hs).1] at h3
    exact h3
  · -- (E.PM) for general `L`, `a = 0`
    intro L e₀ he₀
    have h4 := productMean_general hu L he₀ 0
    have heq : (∫ ξ, ‖(0 : EuclideanSpace ℝ (Fin (k + 1)))
          - ‖L (ξ : 𝔼 6)‖ • oddPart u (ξ : 𝔼 6)‖ ^ 2 ∂μS)
        = ∫ ξ, ‖L (ξ : 𝔼 6)‖ ^ 2 * ‖oddPart u (ξ : 𝔼 6)‖ ^ 2 ∂μS :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ : sphere (0 : 𝔼 6) 1 => by
        simp only [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_norm, mul_pow])
    simp only [zero_smul, sub_zero, zero_mul, heq] at h4
    exact h4

/-- Part II specialization of `angular_inverse_estimates_wide`. -/
theorem angular_inverse_estimates {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hd : spread x ≤ 1.35) :
    (√(firstHarmonicMass u) / lengthMean x ≤ lengthWeight (firstHarmonicMass u) x ∧
      lengthWeight (firstHarmonicMass u) x
        ≤ √(firstHarmonicMass u * (1 + 2 * spread x / 9))) ∧
    (∀ C, IsInverseMomentConstant (firstHarmonicMass u) x C →
      (∫ ξ, ‖weightedOdd u ξ - lengthWeight (firstHarmonicMass u) x • normalizedHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
        ≤ firstHarmonicMass u * C * (angularDefect u x + 18 * cubicTail u)) ∧
      evenContractionMass u ≤ C * (angularDefect u x + 18 * cubicTail u)) ∧
    (∀ e₀ : EuclideanSpace ℝ (Fin (k + 1)), ‖e₀‖ = 1 → ∀ a : ℝ,
      ⟪e₀, (∫ ξ, ⟪normalizedHarmonic u ξ, u ξ⟫ • u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        - √(firstHarmonicMass u) • sphereAverage u - a • weightedEvenMean u⟫ ^ 2
      ≤ ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - ⟪sphereAverage u, e₀⟫ ^ 2)
        * ((∫ ξ, ‖a • normalizedHarmonic u ξ - weightedOdd u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - (√(firstHarmonicMass u) - a * lengthMean x) ^ 2)) ∧
    (∀ L : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
      ∀ e₀ : EuclideanSpace ℝ (Fin (k + 1)), ‖e₀‖ = 1 →
      ⟪e₀, (∫ ξ, ⟪L ξ, u ξ⟫ • u ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        - (∫ ξ, ⟪L ξ, oddPart u ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          • sphereAverage u⟫ ^ 2
      ≤ ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - ⟪sphereAverage u, e₀⟫ ^ 2)
        * ((∫ ξ, ‖L ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - (∫ ξ, ⟪L ξ, oddPart u ξ⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))) ^ 2)) ∧
    14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 21 * lengthVariance x 1 * (sixHarmonics u x).U :=
  angular_inverse_estimates_wide hu hharm hF hs ht (hd.trans (by norm_num))

end HarmonicMap
