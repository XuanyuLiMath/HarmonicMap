module

public import HarmonicMap.SixSphere.TestLinear
public import HarmonicMap.SixSphere.ExteriorIdentities

/-!
# The uncorrected linear trace in III.1.7

At `Z = 0` in (DI), the linear test uses two multiples of the normalized
first harmonic. Specialize the trace computation of Part II to all seven
columns, retaining both coefficients as free variables for (GD).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "E" => EuclideanSpace ℝ (Fin 7)

variable {u : E → E} {e : OrthonormalBasis (Fin 7) ℝ E} {x : Fin 7 → ℝ}

/-- The linear trace with no diagonal correction in `main.tex` lines 5853–5887. -/
theorem self_plain_trace (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (a b : ℝ) :
    let V := normalizedHarmonic u
    let s := firstHarmonicMass u
    let t := linkEnergy u - 6
    reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => (a • V) ξ) (b • V)
      = a ^ 2 * (12.25 + 0.25 * (6 - 1))
        + a ^ 2 * (6 - 1) * (transposeExcess u + currentLoss u - 5.25 * wedgeMass u) / s
        + 4.5 * a * b * (6 - currentLoss u / s)
        + 2.25 * b ^ 2 * (t + 6 + 2.5 * (t * (sixHarmonics u x).kE)) := by
  let T : TestCoeffs := ⟨6, a, b, 0, 0, 0, 0⟩
  have hp : T.p = 0 := rfl
  have hc : corrMap u e T = 0 :=
    corrMap_eq_zero_of_diag hF hs (fun i => by simp [hp])
  have hrot : rotMap u e T = a • normalizedHarmonic u := by
    ext1 v
    rw [rotMap_eq_add, hc, zero_apply, add_zero, smul_apply]
  have hmat : testMatrix u e T = b • normalizedHarmonic u := by
    rw [testMatrix_eq_add, hc, smul_zero, add_zero]
  have hdiag : diagSquare u e x T = 0 := by
    simp [diagSquare, TestCoeffs.correction, hp, hc, currentPairing]
  have hw : ∫ ξ, (‖(a • normalizedHarmonic u) (ξ : E)‖ ^ 2
        - ⟪u ξ, (a • normalizedHarmonic u) (ξ : E)⟫ ^ 2) ∂(sphereMeasure E)
      = a ^ 2 * wedgeMass u / firstHarmonicMass u := by
    have hV : wedgeMass u / firstHarmonicMass u =
        ∫ ξ, (‖normalizedHarmonic u (ξ : E)‖ ^ 2 * ‖u ξ‖ ^ 2
          - ⟪normalizedHarmonic u (ξ : E), u ξ⟫ ^ 2) ∂(sphereMeasure E) :=
      (integral_normalized_wedge (w := u) hs).symm
    rw [mul_div_assoc, hV, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hunit : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    simp only [smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm (u ξ), hunit]
    ring
  have h := linear_trace_eq hu hharm hF hs ht T (η := 0)
    (fun i => by simp [hp]) (zero_mul _)
  rw [hrot, hmat, hdiag, hw] at h
  simpa only [T, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero,
    sub_self, sub_zero] using h

/-- The unshifted trace in (GD), after the two current identities of III.1.5. -/
theorem self_plain_trace_eq (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (a : ℝ) :
    let V := normalizedHarmonic u
    let s := firstHarmonicMass u
    let t := linkEnergy u - 6
    let K := s * t * (sixHarmonics u x).kE
    let h₀ := a * (4.5 - 7.1 * a)
    s * reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => (a • V) ξ) ((1 - a) • V)
      = 13.5 * s + (2.25 * (1 - a) ^ 2 * (s * t + 2.5 * K) - h₀ * (K - s * t)
        + a ^ 2 * (0.8 * (t + 6 * (1 - s) ^ 2) + 4.2 * (s ^ 2 * spread x)
          + 30 * s * (1 - s) - 5 * wedgeMass u - 0.8 * currentDefect u)
        - h₀ * wedgeDefect u - 26.25 * (a ^ 2 * wedgeMass u)) := by
  have h := self_plain_trace hu hharm hF hs ht a (1 - a)
  dsimp only at h ⊢
  rw [h, currentDefect_eq hu hharm hF hs, currentLoss_eq (x := x) hu hs ht]
  field_simp
  ring

end HarmonicMap
