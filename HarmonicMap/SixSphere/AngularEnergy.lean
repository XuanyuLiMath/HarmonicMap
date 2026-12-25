module

public import HarmonicMap.SixSphere.AngularGap
public import HarmonicMap.SixSphere.CouplingMass
public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.Link.SingularValues

/-!
# II.B.4: angular energy and the linear projection

`main.tex` lines 3297–3331: (E.AP) and (E.D1). Used by II.3.4, II.5.2 and II.D.2–II.D.3.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- The dictionary for `δ_φ`: `t δ_φ = d - 6 + ∫ φ² |∇u|²` with `φ = |V|` (`main.tex` line 3301). -/
theorem linkEnergy_sub_mul_deltaPhi (hu : IsSmoothLink 6 k u) {x : Fin 7 → ℝ}
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (linkEnergy u - 6) * (sixHarmonics u x).deltaPhi
      = spread x - 6
        + ∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * gradNormSq (homExt u) ξ
          ∂(sphereMeasure (𝔼 6)) := by
  have htpos : (0 : ℝ) < linkEnergy u - 6 := by linarith
  have htne : (linkEnergy u - 6) ≠ 0 := htpos.ne'
  have hsne : firstHarmonicMass u ≠ 0 := hs.ne'
  have hVcOn : ContinuousOn (fun ξ : 𝔼 6 => ‖normalizedHarmonic u ξ‖ ^ 2) ({0}ᶜ : Set (𝔼 6)) :=
    ((normalizedHarmonic u).continuous.norm.pow 2).continuousOn
  have hGc : ContinuousOn (gradNormSq (homExt u)) ({0}ᶜ : Set (𝔼 6)) :=
    continuousOn_gradNormSq hu.contDiffOn
  have iG : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuousOn 6 _ hGc
  have iGV : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt u) (ξ : 𝔼 6) * ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuousOn 6 _ (hGc.mul hVcOn)
  have hld : ∀ ξ : sphere (0 : 𝔼 6) 1, gradNormSq (homExt u) (ξ : 𝔼 6) * lengthDefect u (ξ : 𝔼 6)
      = gradNormSq (homExt u) (ξ : 𝔼 6)
        - gradNormSq (homExt u) (ξ : 𝔼 6) * ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 := fun ξ => by
    simp only [lengthDefect]; ring
  have hsplit : (∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)))
      = linkEnergy u
        - ∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hld), integral_sub iG iGV]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => mul_comm _ _)
  have hdval : (sixHarmonics u x).deltaPhi
      = 1 + (sixHarmonics u x).m / (sixHarmonics u x).s - (sixHarmonics u x).kE := rfl
  have hmval : (sixHarmonics u x).m
      = spread x / ((linkEnergy u - 6) / firstHarmonicMass u) := rfl
  have hsval : (sixHarmonics u x).s = firstHarmonicMass u := rfl
  have hkval : (sixHarmonics u x).kE
      = (∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6)))
        / (linkEnergy u - 6) := rfl
  rw [hdval, hmval, hsval, hkval, hsplit]
  field_simp
  ring

/-- **Conjunct 3**: pointwise `s (V · p)² = ⟨v, p⟩² = ⟨v - z, p⟩² ≤ |z - v|²`, integrated. -/
theorem firstHarmonicMass_mul_evenContractionMass_le (hu : IsSmoothLink 6 k u)
    (hs : 0 < firstHarmonicMass u) :
    firstHarmonicMass u * evenContractionMass u
      ≤ ∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have hcu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hunegc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)) :=
    continuous_sphere_restrict (contDiffOn_homExt_comp_neg hu.contDiffOn).continuousOn
  have hpc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) := by
    simp only [evenPart]; exact (hcu.add hunegc).const_smul (1 / 2 : ℝ)
  have hzc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) := by
    simp only [oddPart]; exact (hcu.sub hunegc).const_smul (1 / 2 : ℝ)
  have hvc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u (ξ : 𝔼 6) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have hVc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u (ξ : 𝔼 6) :=
    (normalizedHarmonic u).continuous.comp continuous_subtype_val
  have hecc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenContraction u (ξ : 𝔼 6) := by
    simp only [evenContraction]; exact hVc.inner hpc
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      firstHarmonicMass u * evenContraction u (ξ : 𝔼 6) ^ 2
        ≤ ‖oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 := by
    intro ξ
    have hξn : ‖(ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hnegmem : (-(ξ : 𝔼 6)) ∈ sphere (0 : 𝔼 6) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_neg, hξn]
    have hu1 : ‖u (ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere _ ξ.2)
    have hun1 : ‖u (-(ξ : 𝔼 6))‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere _ hnegmem)
    have hzp : (⟪oddPart u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) = 0 := by
      simp only [oddPart, evenPart, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
        inner_add_right, real_inner_self_eq_norm_sq]
      rw [hu1, hun1, real_inner_comm (u (-(ξ : 𝔼 6))) (u (ξ : 𝔼 6))]
      ring
    have hpnorm : ‖evenPart u (ξ : 𝔼 6)‖ ≤ 1 := by
      simp only [evenPart]
      calc ‖(1 / 2 : ℝ) • (u (ξ : 𝔼 6) + u (-(ξ : 𝔼 6)))‖
          = 1 / 2 * ‖u (ξ : 𝔼 6) + u (-(ξ : 𝔼 6))‖ := by rw [norm_smul]; simp
        _ ≤ 1 / 2 * (‖u (ξ : 𝔼 6)‖ + ‖u (-(ξ : 𝔼 6))‖) := by gcongr; exact norm_add_le _ _
        _ = 1 := by rw [hu1, hun1]; ring
    have hec : evenContraction u (ξ : 𝔼 6)
        = (√(firstHarmonicMass u))⁻¹ * ⟪firstHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ := by
      rw [evenContraction, show normalizedHarmonic u (ξ : 𝔼 6)
        = (√(firstHarmonicMass u))⁻¹ • firstHarmonic u (ξ : 𝔼 6) from rfl, real_inner_smul_left]
    have hssqrt : firstHarmonicMass u * ((√(firstHarmonicMass u))⁻¹) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt hs.le, mul_inv_cancel₀ hs.ne']
    have hvp : (⟪firstHarmonic u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ)
        = ⟪firstHarmonic u (ξ : 𝔼 6) - oddPart u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ := by
      rw [inner_sub_left, hzp, sub_zero]
    have hcs : (⟪firstHarmonic u (ξ : 𝔼 6) - oddPart u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) ^ 2
        ≤ ‖firstHarmonic u (ξ : 𝔼 6) - oddPart u (ξ : 𝔼 6)‖ ^ 2 := by
      calc (⟪firstHarmonic u (ξ : 𝔼 6) - oddPart u (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) ^ 2
          ≤ (‖firstHarmonic u (ξ : 𝔼 6) - oddPart u (ξ : 𝔼 6)‖ * ‖evenPart u (ξ : 𝔼 6)‖) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ ≤ ‖firstHarmonic u (ξ : 𝔼 6) - oddPart u (ξ : 𝔼 6)‖ ^ 2 := by
            rw [mul_pow]
            have hp2 : ‖evenPart u (ξ : 𝔼 6)‖ ^ 2 ≤ 1 := by
              nlinarith [hpnorm, norm_nonneg (evenPart u (ξ : 𝔼 6))]
            nlinarith [mul_le_mul_of_nonneg_left hp2
              (sq_nonneg ‖firstHarmonic u (ξ : 𝔼 6) - oddPart u (ξ : 𝔼 6)‖)]
    rw [hec, mul_pow, ← mul_assoc, hssqrt, one_mul, hvp, norm_sub_rev]
    exact hcs
  rw [evenContractionMass, ← integral_const_mul]
  refine integral_mono (integrable_sphere_of_continuous 6 _ (continuous_const.mul (hecc.pow 2)))
    (integrable_sphere_of_continuous 6 _ ((hzc.sub hvc).norm.pow 2)) hpt

set_option linter.unusedVariables false in
/-- **(E.AP) and (E.D1)** for a harmonic link. With `φ = |V|`, `p` and `z_o` the even and odd parts
of `u`, `ℐ = angularDefect u x`, `ℱ = cubicTail u` and `d_1 = Π_1(V · p)`:
`t δ_φ ≥ ℐ + 18 ℱ + 8 ∫ φ² |p|² - 14 |∫ φ p|²`; with `Y = ‖z_o - v‖²`, `Y / t ≤ R₀ (1 - v_*) / 18`
and `‖V · p‖² ≤ Y / s`; and `‖d_1‖² / t ≤ .015 Z₀ R₀ v_* (1 - v_*)`. -/
theorem angular_energy_estimates {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (angularDefect u x + 18 * cubicTail u
        + 8 * (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        - 14 * ‖∫ ξ, ‖normalizedHarmonic u ξ‖ • evenPart u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))‖ ^ 2
      ≤ (linkEnergy u - 6) * (sixHarmonics u x).deltaPhi) ∧
    ((∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        / (linkEnergy u - 6)
      ≤ (sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar) / 18) ∧
    (evenContractionMass u
      ≤ (∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        / firstHarmonicMass u) ∧
    (firstHarmonicMass (evenContraction u) / (linkEnergy u - 6)
      ≤ 0.015 * (sixHarmonics u x).Z₀ * (sixHarmonics u x).R₀ * (sixHarmonics u x).vStar
        * (1 - (sixHarmonics u x).vStar)) := by
  have htpos : (0 : ℝ) < linkEnergy u - 6 := by linarith
  have hsne : firstHarmonicMass u ≠ 0 := hs.ne'
  obtain ⟨hR0eq, -, hvStar, hYle, hn3, hPnn, hR0pos⟩ := reducedScalar_relations hu x hs ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the spectral gap for `φ u`
    have hA6 := linkEnergy_sub_mul_deltaPhi hu (x := x) hs ht
    have hA5 := angular_energy_gap hu hs
    have hdef : angularDefect u x = spread x
        - ∫ ξ, gradNormSq (homExt fun η => ‖normalizedHarmonic u η‖) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) := rfl
    rw [hdef, hA6]
    linarith [hA5]
  · -- the weighted sum over the odd degrees
    rw [div_le_iff₀ htpos, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 18)]
    nlinarith [hYle, hn3]
  · -- conjunct 3
    rw [le_div_iff₀ hs, mul_comm]
    exact firstHarmonicMass_mul_evenContractionMass_le hu hs
  · -- the coupling estimate and the determinant test
    have hC4 := evenContraction_firstHarmonicMass_le hu hs
    have hfac2 : (0 : ℝ) ≤ 8 * degreeMass u 2
        + 30 * ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - ‖sphereAverage u‖ ^ 2 - degreeMass u 2) := by
      have := degreeMass_nonneg u 2; nlinarith [hPnn]
    have hkey : firstHarmonicMass u * firstHarmonicMass (evenContraction u)
        ≤ 21 / 1400 * ((linkEnergy u - 6) * (sixHarmonics u x).R₀) ^ 2
          * (sixHarmonics u x).vStar * (1 - (sixHarmonics u x).vStar) := by
      have h1 := mul_le_mul_of_nonneg_right hYle hfac2
      nlinarith [hC4, h1, hvStar]
    have hZ0 : (sixHarmonics u x).Z₀
        = (linkEnergy u - 6) * (sixHarmonics u x).R₀ / firstHarmonicMass u := by
      rw [show (sixHarmonics u x).Z₀
          = ((sixHarmonics u x).t + 6 * (sixHarmonics u x).B) / (sixHarmonics u x).s from rfl,
        show (sixHarmonics u x).t = linkEnergy u - 6 from rfl,
        show (sixHarmonics u x).B = ‖sphereAverage u‖ ^ 2 from rfl,
        show (sixHarmonics u x).s = firstHarmonicMass u from rfl, hR0eq]
    rw [div_le_iff₀ htpos, show (0.015 : ℝ) = 21 / 1400 from by norm_num, hZ0,
      show (21 / 1400 * ((linkEnergy u - 6) * (sixHarmonics u x).R₀ / firstHarmonicMass u)
          * (sixHarmonics u x).R₀ * (sixHarmonics u x).vStar * (1 - (sixHarmonics u x).vStar))
          * (linkEnergy u - 6)
        = 21 / 1400 * ((linkEnergy u - 6) * (sixHarmonics u x).R₀) ^ 2
          * (sixHarmonics u x).vStar * (1 - (sixHarmonics u x).vStar) / firstHarmonicMass u from by
        field_simp,
      le_div_iff₀ hs]
    nlinarith [hkey]

end HarmonicMap
