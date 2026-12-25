module

public import HarmonicMap.SixSphere.ExteriorDensity

/-!
# The two differential identities (E.D)

`main.tex` II.B.3, lines 3134–3135. For a harmonic link `u : S⁶ → S^k` with `s > 0` and
`t = E - 6 > 0`, the current defect `ℛ` and the current loss `L_A` have the closed forms (E.D),
obtained by integrating the pointwise densities of `ExteriorDensity` against the nine integrals.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- **(E.D), first identity** (`main.tex` line 3135): the closed form of `ℛ`. -/
theorem currentDefect_eq {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    currentDefect u = (linkEnergy u - 6) + 6 * (1 - firstHarmonicMass u) ^ 2
      + 21 / 4 * (firstHarmonicMass u ^ 2 * spread x)
      + 75 / 2 * firstHarmonicMass u * (1 - firstHarmonicMass u)
      - 25 / 4 * wedgeMass u - 3 * currentLoss u - 25 / 4 * transposeExcess u := by
  set μ := sphereMeasure (𝔼 6) with hμ
  have hpm : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hEq : ∀ ξ : sphere (0 : 𝔼 6) 1, homExt u (ξ : 𝔼 6) = u (ξ : 𝔼 6) := fun ξ => by
    simp [homExt, mem_sphere_zero_iff_norm.mp ξ.2]
  have hu' := hu.contDiffOn
  have hcA : Continuous (fun x : 𝔼 6 => firstHarmonic u x) := (firstHarmonic u).continuous
  have hcAt : Continuous (fun y : 𝔼 k => (firstHarmonic u).adjoint y) :=
    (firstHarmonic u).adjoint.continuous
  -- integrability of the base functions
  have J0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6)) μ :=
    integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq hu')
  have J1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2) μ :=
    integrable_sphere_of_continuousOn 6 _ (hcA.norm.pow 2).continuousOn
  have J2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2) μ :=
    (integrable_sphere_of_continuousOn 6 (fun x => ‖(firstHarmonic u).adjoint (homExt u x)‖ ^ 2)
      ((hcAt.comp_continuousOn hu'.continuousOn).norm.pow 2)).congr
      (Filter.Eventually.of_forall fun ξ => by simp only [hEq])
  have J3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2)
        μ :=
    (integrable_sphere_of_continuousOn 6 (fun x => ⟪homExt u x, firstHarmonic u x⟫ ^ 2)
      ((hu'.continuousOn.inner hcA.continuousOn).pow 2)).congr
      (Filter.Eventually.of_forall fun ξ => by simp only [hEq])
  have J4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖(firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2) μ :=
    integrable_sphere_of_continuousOn 6 _ ((hcAt.comp hcA).norm.pow 2).continuousOn
  have J3' : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫)
        μ :=
    (integrable_sphere_of_continuousOn 6 (fun x => ⟪homExt u x, firstHarmonic u x⟫)
      (hu'.continuousOn.inner hcA.continuousOn)).congr
      (Filter.Eventually.of_forall fun ξ => by simp only [hEq])
  have J7 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(firstHarmonic u).adjoint (u (ξ : 𝔼 6)),
      (firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))⟫) μ :=
    (integrable_sphere_of_continuousOn 6 (fun x => ⟪(firstHarmonic u).adjoint (homExt u x),
      (firstHarmonic u).adjoint (firstHarmonic u x)⟫)
      ((hcAt.comp_continuousOn hu'.continuousOn).inner (hcAt.comp hcA).continuousOn)).congr
      (Filter.Eventually.of_forall fun ξ => by simp only [hEq])
  have J5 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => currentPairing u u (firstHarmonic u)
      (ξ : 𝔼 6))
        μ :=
    integrable_currentPairing hu' hu' (firstHarmonic u)
  have J6 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6)) μ :=
    integrable_currentPairing hu' (contDiffOn_homExt_clm (firstHarmonic u)) (firstHarmonic u)
  -- the trace constant and the pointwise current-pairing identity
  have htrA : ∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2 = 7 * firstHarmonicMass u :=
    sum_normSq_firstHarmonic_single u
  have hPS : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (∑ i, ⟪bivector (u (ξ : 𝔼 6)) (conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6)),
        bivector (firstHarmonic u (ξ : 𝔼 6))
          (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) (ξ : 𝔼 6))⟫)
      = currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6) := fun ξ => by
    rw [← wedgePairing_clm hu' (fun ζ => firstHarmonic u ζ) (firstHarmonic u) ξ.2, wedgePairing]
    exact Finset.sum_congr rfl fun i _ => inner_bivector _ _ _ _
  -- the integral values
  have i1 : ∫ ξ, ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂μ = firstHarmonicMass u := rfl
  have i2 : ∫ ξ, ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2 ∂μ
      = transposeExcess u + firstHarmonicMass u := by rw [hμ, transposeExcess]; ring
  have i3 : ∫ ξ, ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2 ∂μ
      = firstHarmonicMass u - wedgeMass u := by
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖bivector (u (ξ : 𝔼 6)) (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2
        = ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 - ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2 :=
      fun ξ => by
        rw [normSq_bivector, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)]; ring
    have hwm : wedgeMass u = ∫ ξ, (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
        - ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2) ∂μ := by
      rw [hμ, wedgeMass]; exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    rw [hwm, integral_sub J1 J3,
      show (∫ ξ, ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂μ) = firstHarmonicMass u from rfl]; ring
  have i4 : ∫ ξ, ‖(firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2 ∂μ
      = firstHarmonicMass u ^ 2 * (spread x + 1) := by
    rw [hμ]; exact integral_normSq_adjoint_firstHarmonic hF hs
  have i5 : ∫ ξ, currentPairing u u (firstHarmonic u) (ξ : 𝔼 6) ∂μ = 6 * firstHarmonicMass u := by
    rw [hμ]; exact integral_currentPairing_self_firstHarmonic hu hF hs
  have i6 : ∫ ξ, currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6) ∂μ
      = 6 * firstHarmonicMass u - currentLoss u := by
    rw [hμ, currentLoss, integral_congr_ae (Filter.Eventually.of_forall hPS)]; ring
  have i3' : ∫ ξ, ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ∂μ = firstHarmonicMass u := by
    rw [hμ]; exact integral_inner_u_firstHarmonic hu hharm hF hs
  have i7 : ∫ ξ, ⟪(firstHarmonic u).adjoint (u (ξ : 𝔼 6)),
      (firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))⟫ ∂μ
      = firstHarmonicMass u ^ 2 * (spread x + 1) := by
    rw [hμ, ← integral_inner_u_AAtA hu hharm hF hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
  -- the current defect as an integral of the density
  have hcd : currentDefect u = ∫ ξ, (gradNormSq (homExt u) (ξ : 𝔼 6)
      + 25 / 4 * ((∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2
          + ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2)
      + 9 / 4 * (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
          * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖(firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2)
      - 5 * currentPairing u u (firstHarmonic u) (ξ : 𝔼 6)
      + 3 * currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6)
      - 15 / 2 * (⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫
          * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ⟪(firstHarmonic u).adjoint (u (ξ : 𝔼 6)),
            (firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))⟫)) ∂μ := by
    rw [hμ, currentDefect]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      currentDefect_density hu (firstHarmonic u) ξ.2)
  -- integrate the density term by term
  have Ib1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      25 / 4 * ((∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2
        + ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2)) μ :=
    (((((integrable_const _).sub J1).sub J2).add J3)).const_mul _
  have Ib2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      9 / 4 * (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
        * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - ‖(firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2)) μ :=
    ((J1.mul_const _).sub J4).const_mul _
  have Ig5 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      5 * currentPairing u u (firstHarmonic u) (ξ : 𝔼 6)) μ := J5.const_mul _
  have Ig6 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      3 * currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6)) μ :=
    J6.const_mul _
  have Ib3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      15 / 2 * (⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫
        * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - ⟪(firstHarmonic u).adjoint (u (ξ : 𝔼 6)),
          (firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))⟫)) μ :=
    ((J3'.mul_const _).sub J7).const_mul _
  -- chunk integral values
  have iE : ∫ ξ, gradNormSq (homExt u) (ξ : 𝔼 6) ∂μ = linkEnergy u := by rw [hμ]; rfl
  have Cb1 : ∫ ξ, 25 / 4 * ((∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2
        + ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2) ∂μ
      = 25 / 4 * ((∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2) - firstHarmonicMass u
        - (transposeExcess u + firstHarmonicMass u) + (firstHarmonicMass u - wedgeMass u)) := by
    rw [integral_const_mul,
      integral_add (show Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2) - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
          - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2) μ
            from ((integrable_const _).sub J1).sub J2)
        J3,
      integral_sub (show Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2) μ
        from (integrable_const _).sub J1) J2,
      integral_sub (integrable_const _) J1, integral_const, probReal_univ, one_smul, i1, i2, i3]
  have Cb2 : ∫ ξ, 9 / 4 * (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
        * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - ‖(firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2) ∂μ
      = 9 / 4 * (firstHarmonicMass u * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - firstHarmonicMass u ^ 2 * (spread x + 1)) := by
    rw [integral_const_mul, integral_sub (J1.mul_const _) J4, integral_mul_const, i1, i4]
  have Cb3 : ∫ ξ, 15 / 2 * (⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫
        * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - ⟪(firstHarmonic u).adjoint (u (ξ : 𝔼 6)),
          (firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))⟫) ∂μ
      = 15 / 2 * (firstHarmonicMass u * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - firstHarmonicMass u ^ 2 * (spread x + 1)) := by
    rw [integral_const_mul, integral_sub (J3'.mul_const _) J7, integral_mul_const, i3', i7]
  have Cg5 : ∫ ξ, 5 * currentPairing u u (firstHarmonic u) (ξ : 𝔼 6) ∂μ
      = 5 * (6 * firstHarmonicMass u) := by rw [integral_const_mul, i5]
  have Cg6 : ∫ ξ, 3 * currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6) ∂μ
      = 3 * (6 * firstHarmonicMass u - currentLoss u) := by rw [integral_const_mul, i6]
  have IA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6)
      + 25 / 4 * ((∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2
          + ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2)
      + 9 / 4 * (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
          * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖(firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2)
      - 5 * currentPairing u u (firstHarmonic u) (ξ : 𝔼 6)
      + 3 * currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6)) μ :=
    (((J0.add Ib1).add Ib2).sub Ig5).add Ig6
  have IB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6)
      + 25 / 4 * ((∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2
          + ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2)
      + 9 / 4 * (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
          * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖(firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2)
      - 5 * currentPairing u u (firstHarmonic u) (ξ : 𝔼 6)) μ := ((J0.add Ib1).add Ib2).sub Ig5
  have IC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6)
      + 25 / 4 * ((∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2
          + ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2)
      + 9 / 4 * (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
          * (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖(firstHarmonic u).adjoint (firstHarmonic u (ξ : 𝔼 6))‖ ^ 2)) μ := (J0.add Ib1).add Ib2
  have ID : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) (ξ : 𝔼 6)
      + 25 / 4 * ((∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
          - ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2
          + ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2)) μ := J0.add Ib1
  rw [hcd, integral_sub IA Ib3, integral_add IB Ig6, integral_sub IC Ig5, integral_add ID Ib2,
    integral_add J0 Ib1, iE, Cb1, Cb2, Cg5, Cg6, Cb3, htrA]
  ring

/-- **(E.D), second identity** (`main.tex` line 3134): the closed form of `L_A = currentLoss`. -/
theorem currentLoss_eq {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    currentLoss u = firstHarmonicMass u * (linkEnergy u - 6) * (sixHarmonics u x).kE
      - firstHarmonicMass u * (linkEnergy u - 6) + wedgeDefect u := by
  set μ := sphereMeasure (𝔼 6) with hμ
  have hpm : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hEq : ∀ ξ : sphere (0 : 𝔼 6) 1, homExt u (ξ : 𝔼 6) = u (ξ : 𝔼 6) := fun ξ => by
    simp [homExt, mem_sphere_zero_iff_norm.mp ξ.2]
  have hu' := hu.contDiffOn
  have hcA : Continuous (fun x : 𝔼 6 => firstHarmonic u x) := (firstHarmonic u).continuous
  have hcAt : Continuous (fun y : 𝔼 k => (firstHarmonic u).adjoint y) :=
    (firstHarmonic u).adjoint.continuous
  have hcZ : ∀ i : Fin 7, ContinuousOn
      (fun x => conformalField u (EuclideanSpace.single i 1) x) {0}ᶜ := fun i =>
    (hu'.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by exact_mod_cast le_top)).clm_apply
      continuousOn_const
  -- base integrabilities
  have J1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2) μ :=
    integrable_sphere_of_continuousOn 6 _ (hcA.norm.pow 2).continuousOn
  have J2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2) μ :=
    (integrable_sphere_of_continuousOn 6 (fun x => ‖(firstHarmonic u).adjoint (homExt u x)‖ ^ 2)
      ((hcAt.comp_continuousOn hu'.continuousOn).norm.pow 2)).congr
      (Filter.Eventually.of_forall fun ξ => by simp only [hEq])
  have J3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2)
        μ :=
    (integrable_sphere_of_continuousOn 6 (fun x => ⟪homExt u x, firstHarmonic u x⟫ ^ 2)
      ((hu'.continuousOn.inner hcA.continuousOn).pow 2)).congr
      (Filter.Eventually.of_forall fun ξ => by simp only [hEq])
  have Ia : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 * gradNormSq (homExt u) (ξ : 𝔼 6)) μ :=
    integrable_sphere_of_continuousOn 6 _
      ((hcA.norm.pow 2).continuousOn.mul (continuousOn_gradNormSq hu'))
  have Ic4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * (⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫
      * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6),
          firstHarmonic u (EuclideanSpace.single i 1)⟫)) μ :=
    (integrable_sphere_of_continuousOn 6 (fun x => 2 * (⟪homExt u x, firstHarmonic u x⟫
      * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) x,
          firstHarmonic u (EuclideanSpace.single i 1)⟫))
      ((continuousOn_const (c := (2 : ℝ))).mul
        ((hu'.continuousOn.inner hcA.continuousOn).mul
          (continuousOn_finsetSum _ fun i _ => (hcZ i).inner continuousOn_const)))).congr
      (Filter.Eventually.of_forall fun ξ => by simp only [hEq])
  -- the trace, the pointwise current-pairing identity, and the base integral values
  have htrA : ∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2 = 7 * firstHarmonicMass u :=
    sum_normSq_firstHarmonic_single u
  have hPS : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (∑ i, ⟪bivector (u (ξ : 𝔼 6)) (conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6)),
        bivector (firstHarmonic u (ξ : 𝔼 6))
          (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) (ξ : 𝔼 6))⟫)
      = currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6) := fun ξ => by
    rw [← wedgePairing_clm hu' (fun ζ => firstHarmonic u ζ) (firstHarmonic u) ξ.2, wedgePairing]
    exact Finset.sum_congr rfl fun i _ => inner_bivector _ _ _ _
  have i1 : ∫ ξ, ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂μ = firstHarmonicMass u := rfl
  have i6 : ∫ ξ, currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6) ∂μ
      = 6 * firstHarmonicMass u - currentLoss u := by
    rw [hμ, currentLoss, integral_congr_ae (Filter.Eventually.of_forall hPS)]; ring
  -- the cross term `2 ∫ q (∑ ⟨∂ᵢu, A e_i⟩)` via (E.A3)
  have C6 : ∫ ξ, 2 * (⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫
        * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) (ξ : 𝔼 6),
            firstHarmonic u (EuclideanSpace.single i 1)⟫) ∂μ
      = (∫ ξ, currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6) ∂μ)
        + 7 * (∫ ξ, ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2 ∂μ)
        - ∫ ξ, ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2 ∂μ := by
    rw [hμ, integral_const_mul, two_mul_integral_inner_mul_trace hu' (firstHarmonic u)]
    push_cast; ring
  -- `IG = ∫ |∇u|² |v|²`
  set IG := ∫ ξ, ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 * gradNormSq (homExt u) (ξ : 𝔼 6) ∂μ with hIG
  -- integrate the density of `𝒥`
  have hwd : wedgeDefect u = IG
      - ∫ ξ, currentPairing u (fun ζ => firstHarmonic u ζ) (firstHarmonic u) (ξ : 𝔼 6) ∂μ := by
    rw [hμ, wedgeDefect,
      integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
        wedgeDefect_density hu (firstHarmonic u) ξ.2)]
    have IU : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 * gradNormSq (homExt u) (ξ : 𝔼 6)
        + ∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2) μ :=
      Ia.add (integrable_const _)
    have IV : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 * gradNormSq (homExt u) (ξ : 𝔼 6)
        + (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - 7 * ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2) μ := IU.sub (J1.const_mul 7)
    have IW : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 * gradNormSq (homExt u) (ξ : 𝔼 6)
        + (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - 7 * ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
        - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2) μ := IV.sub J2
    have IX : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 * gradNormSq (homExt u) (ξ : 𝔼 6)
        + (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2)
        - 7 * ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
        - ‖(firstHarmonic u).adjoint (u (ξ : 𝔼 6))‖ ^ 2
        + 7 * ⟪u (ξ : 𝔼 6), firstHarmonic u (ξ : 𝔼 6)⟫ ^ 2) μ := IW.add (J3.const_mul 7)
    rw [integral_sub IX Ic4, integral_add IW (J3.const_mul 7), integral_sub IV J2,
      integral_sub IU (J1.const_mul 7),
      integral_add Ia (integrable_const (∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2))]
    rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      C6, i1, htrA, ← hIG, ← hμ]
    ring
  -- the energy-length relation: `s t k_E = s E - IG`
  have hVnorm : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
      = (firstHarmonicMass u)⁻¹ * ‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2 := fun ξ => by
    rw [normalizedHarmonic, smul_apply, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_inv, Real.sq_sqrt (by positivity)]
  have hkE : firstHarmonicMass u * (linkEnergy u - 6) * (sixHarmonics u x).kE
      = firstHarmonicMass u * linkEnergy u - IG := by
    have ht0 : linkEnergy u - 6 ≠ 0 := by linarith
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, gradNormSq (homExt u) (ξ : 𝔼 6) * lengthDefect u (ξ : 𝔼 6)
        = gradNormSq (homExt u) (ξ : 𝔼 6)
          - (firstHarmonicMass u)⁻¹ * (‖firstHarmonic u (ξ : 𝔼 6)‖ ^ 2
            * gradNormSq (homExt u) (ξ : 𝔼 6)) := fun ξ => by
      rw [lengthDefect, hVnorm ξ]; ring
    have hJint : ∫ ξ, gradNormSq (homExt u) (ξ : 𝔼 6) * lengthDefect u (ξ : 𝔼 6) ∂μ
        = linkEnergy u - (firstHarmonicMass u)⁻¹ * IG := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
        integral_sub (integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq hu'))
          (Ia.const_mul _),
        integral_const_mul, hIG,
        show (∫ ξ, gradNormSq (homExt u) (ξ : 𝔼 6) ∂μ) = linkEnergy u from by rw [hμ]; rfl]
    rw [sixHarmonics]
    change firstHarmonicMass u * (linkEnergy u - 6)
      * ((∫ ξ, gradNormSq (homExt u) (ξ : 𝔼 6) * lengthDefect u (ξ : 𝔼 6)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))) / (linkEnergy u - 6)) = _
    rw [← hμ, hJint]
    field_simp
  rw [hkE, hwd, i6]; ring

end HarmonicMap
