module

public import HarmonicMap.SixSphere.SpectralGapParity
public import HarmonicMap.SixSphere.EvenOddPart

/-!
# The spectral gap for the map `√(φ² + δ²) u`

`main.tex` line 3303. The length `φ = |V|` is not smooth at its zeros, so the gap for the even and
odd parts is applied to the smoothed map; the squared gradient of the smoothed length is at most
that of `φ`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- Smoothness of the degree-0 extension of the even part off the origin. -/
private theorem contDiffOn_homExt_evenPart (hu : IsSmoothLink 6 k u) :
    ContDiffOn ℝ ∞ (homExt (evenPart u)) {0}ᶜ := by
  have heq : homExt (evenPart u)
      = fun x => (1 / 2 : ℝ) • (homExt u x + homExt (fun ξ => u (-ξ)) x) := rfl
  rw [heq]
  exact (hu.contDiffOn.add (contDiffOn_homExt_comp_neg hu.contDiffOn)).const_smul (1 / 2 : ℝ)

/-- Smoothness of the degree-0 extension of the odd part off the origin. -/
private theorem contDiffOn_homExt_oddPart (hu : IsSmoothLink 6 k u) :
    ContDiffOn ℝ ∞ (homExt (oddPart u)) {0}ᶜ := by
  have heq : homExt (oddPart u)
      = fun x => (1 / 2 : ℝ) • (homExt u x - homExt (fun ξ => u (-ξ)) x) := rfl
  rw [heq]
  exact (hu.contDiffOn.sub (contDiffOn_homExt_comp_neg hu.contDiffOn)).const_smul (1 / 2 : ℝ)

/-- The regularized length `√(‖Vξ‖²+δ²)` has a smooth degree-0 extension off the origin. -/
private theorem contDiffOn_homExt_regLength (u : 𝔼 6 → 𝔼 k) {δ : ℝ} (hδ : δ ≠ 0) :
    ContDiffOn ℝ ∞ (homExt (fun ξ => √(‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2))) {0}ᶜ := by
  have hδ2 : 0 < δ ^ 2 := lt_of_le_of_ne (sq_nonneg δ) (Ne.symm (pow_ne_zero 2 hδ))
  refine contDiffOn_homExt_of_contDiffOn (ContDiff.contDiffOn ?_)
  refine ContDiff.sqrt ?_ (fun ξ => ne_of_gt (by positivity))
  exact ((contDiff_norm_sq ℝ).comp (normalizedHarmonic u).contDiff).add contDiff_const

/-- For `δ ≠ 0` the smoothed spectral gap of the map
`√(φ²+δ²) u`. -/
theorem angular_energy_gap_reg (hu : IsSmoothLink 6 k u) {δ : ℝ} (hδ : δ ≠ 0) :
    18 * ((∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖oddPart u ξ‖ ^ 2
            ∂(sphereMeasure (𝔼 6)))
          - firstHarmonicMass (fun ζ => √(‖normalizedHarmonic u ζ‖ ^ 2 + δ ^ 2) • oddPart u ζ))
        + 8 * (∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖evenPart u ξ‖ ^ 2
          ∂(sphereMeasure (𝔼 6)))
        - 14 * ‖∫ ξ, √(‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) • evenPart u ξ
          ∂(sphereMeasure (𝔼 6))‖ ^ 2
      ≤ (∫ ξ, gradNormSq (homExt fun η => ‖normalizedHarmonic u η‖) ξ ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * gradNormSq (homExt u) ξ
          ∂(sphereMeasure (𝔼 6)))
        - 6 * ((∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖evenPart u ξ‖ ^ 2
            ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, (‖normalizedHarmonic u ξ‖ ^ 2 + δ ^ 2) * ‖oddPart u ξ‖ ^ 2
            ∂(sphereMeasure (𝔼 6))) := by
  set V := normalizedHarmonic u with hVdef
  set ψ : 𝔼 6 → ℝ := fun ξ => √(‖V ξ‖ ^ 2 + δ ^ 2) with hψdef
  have hδ2 : 0 < δ ^ 2 := lt_of_le_of_ne (sq_nonneg δ) (Ne.symm (pow_ne_zero 2 hδ))
  have hψpos : ∀ ξ, 0 ≤ ‖V ξ‖ ^ 2 + δ ^ 2 := fun ξ => by positivity
  have hψsq : ∀ ξ, ψ ξ ^ 2 = ‖V ξ‖ ^ 2 + δ ^ 2 := fun ξ => Real.sq_sqrt (hψpos ξ)
  -- smoothness
  have hψs : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ := contDiffOn_homExt_regLength u hδ
  have hep : ContDiffOn ℝ ∞ (homExt (evenPart u)) {0}ᶜ := contDiffOn_homExt_evenPart hu
  have hzp : ContDiffOn ℝ ∞ (homExt (oddPart u)) {0}ᶜ := contDiffOn_homExt_oddPart hu
  have hpδ : ContDiffOn ℝ ∞ (homExt fun ζ => ψ ζ • evenPart u ζ) {0}ᶜ := by
    have : (homExt fun ζ => ψ ζ • evenPart u ζ)
        = fun x => homExt ψ x • homExt (evenPart u) x := rfl
    rw [this]; exact hψs.smul hep
  have hzδ : ContDiffOn ℝ ∞ (homExt fun ζ => ψ ζ • oddPart u ζ) {0}ᶜ := by
    have : (homExt fun ζ => ψ ζ • oddPart u ζ)
        = fun x => homExt ψ x • homExt (oddPart u) x := rfl
    rw [this]; exact hψs.smul hzp
  -- parity
  have hVneg : ∀ ξ, V (-ξ) = -V ξ := fun ξ => by rw [hVdef]; exact map_neg _ _
  have hψe : ∀ ξ, ψ (-ξ) = ψ ξ := fun ξ => by rw [hψdef]; simp only [hVneg, norm_neg]
  have hpδe : ∀ ξ, (fun ζ => ψ ζ • evenPart u ζ) (-ξ) = (fun ζ => ψ ζ • evenPart u ζ) ξ :=
    fun ξ => by
    have he : evenPart u (-ξ) = evenPart u ξ := by simp only [evenPart, neg_neg]; module
    simp only [hψe ξ, he]
  have hzδo : ∀ ξ, (fun ζ => ψ ζ • oddPart u ζ) (-ξ) = -(fun ζ => ψ ζ • oddPart u ζ) ξ :=
    fun ξ => by
    have ho : oddPart u (-ξ) = -oddPart u ξ := by simp only [oddPart, neg_neg]; module
    simp only [hψe ξ, ho, smul_neg]
  -- raw spectral gap
  have hgap := spectral_gap_parity hpδ hzδ hpδe hzδo
  -- rewrite the squared-norm integrands to the polynomial form
  have hpnorm : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖ψ (ξ : 𝔼 6) • evenPart u (ξ : 𝔼 6)‖ ^ 2
      = (‖V (ξ : 𝔼 6)‖ ^ 2 + δ ^ 2) * ‖evenPart u (ξ : 𝔼 6)‖ ^ 2 := fun ξ => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hψsq]
  have hznorm : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖ψ (ξ : 𝔼 6) • oddPart u (ξ : 𝔼 6)‖ ^ 2
      = (‖V (ξ : 𝔼 6)‖ ^ 2 + δ ^ 2) * ‖oddPart u (ξ : 𝔼 6)‖ ^ 2 := fun ξ => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hψsq]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpnorm),
    integral_congr_ae (Filter.Eventually.of_forall hznorm)] at hgap
  -- energy identity on the sum
  have hpzu : (fun ζ => ψ ζ • evenPart u ζ + ψ ζ • oddPart u ζ) = fun ζ => ψ ζ • u ζ := by
    funext ζ; rw [← smul_add, evenPart_add_oddPart]
  have hpzuExt : homExt (fun ζ => ψ ζ • evenPart u ζ + ψ ζ • oddPart u ζ)
      = homExt (fun ζ => ψ ζ • u ζ) := congrArg homExt hpzu
  have henergyPt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      gradNormSq (homExt fun ζ => ψ ζ • evenPart u ζ + ψ ζ • oddPart u ζ) (ξ : 𝔼 6)
        = gradNormSq (homExt ψ) (ξ : 𝔼 6)
          + (‖V (ξ : 𝔼 6)‖ ^ 2 + δ ^ 2) * gradNormSq (homExt u) (ξ : 𝔼 6) := fun ξ => by
    rw [hpzuExt, gradNormSq_homExt_smul_unit hψs hu ξ.2, hψsq]
  have iψ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt ψ) (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq hψs)
  have iVu : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (‖V (ξ : 𝔼 6)‖ ^ 2 + δ ^ 2) * gradNormSq (homExt u) (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 _
      ((((normalizedHarmonic u).continuous.norm.pow 2).add continuous_const).continuousOn.mul
        (continuousOn_gradNormSq hu.contDiffOn))
  have henergy : (∫ ξ, gradNormSq (homExt fun ζ => ψ ζ • evenPart u ζ + ψ ζ • oddPart u ζ) ξ
        ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, gradNormSq (homExt ψ) ξ ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, (‖V ξ‖ ^ 2 + δ ^ 2) * gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall henergyPt), integral_add iψ iVu]
  rw [henergy] at hgap
  -- the bound on the regularized gradient
  have hA2 : (∫ ξ, gradNormSq (homExt ψ) ξ ∂(sphereMeasure (𝔼 6)))
      ≤ ∫ ξ, gradNormSq (homExt fun η => ‖V η‖) ξ ∂(sphereMeasure (𝔼 6)) := by
    refine integral_mono iψ (integrable_gradNormSq_homExt_norm_clm V) (fun ξ => ?_)
    exact gradNormSq_homExt_sqrt_le V hδ2 ξ.2
  linarith [hgap, hA2]

end HarmonicMap
