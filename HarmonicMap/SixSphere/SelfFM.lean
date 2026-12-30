module

public import HarmonicMap.SixSphere.SelfVariation
public import HarmonicMap.SixSphere.SelfSlope
public import HarmonicMap.Defs.SixSphereComparison

/-!
# Optimizing the mean and linear harmonic

III.1.7, (MR) and (FM). The vector `g` represents the linear harmonic
`T f_m + K₁ d₁`. Its squared norm on the sphere is `‖g‖² / 7`.
The mean is never divided by its length.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

private theorem self_columns (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (a : ℝ) :
    ∑ i, ⟪firstHarmonic u (e i), (a • normalizedHarmonic u) (e i)⟫ =
      7 * a * √(firstHarmonicMass u) := by
  have hi : ∀ i, ⟪firstHarmonic u (e i), normalizedHarmonic u (e i)⟫ =
      √(firstHarmonicMass u) * x i := by
    intro i
    rw [normalizedHarmonic, smul_apply, real_inner_smul_right, hF.inner_firstHarmonic i i,
      ite_eq_left rfl, ← mul_assoc, inv_mul_eq_div, Real.div_sqrt]
  simp only [smul_apply, real_inner_smul_right, hi, ← Finset.mul_sum, (normalized_frame hF hs).2.2]
  ring

/-- Stated once for its uses here and in `SelfZFM`. -/
theorem self_linear_bound (hu : IsStableLink 6 6 u) {D : ℝ}
    (hD : IsLinearBound u 6 D) (g : 𝔼) :
    reducedTrace (d := 6) 6 (hShift 6) u (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) 0
      ≤ D * (‖g‖ ^ 2 / 7) := by
  rw [reducedTrace_inner_smul hu.toIsSmoothLink hu.harmonic]
  refine (hD g).trans_eq ?_
  have h := sphere_inner_moment 6 g g
  rw [real_inner_self_eq_norm_sq] at h
  norm_num only [Nat.cast_ofNat, show (6 : ℝ) + 1 = 7 by norm_num] at h
  simp_rw [sq] at h ⊢
  rw [h]

/-- Stated once for its uses here and in `SelfZFM`. -/
theorem self_variation_opt {A D p q B H : ℝ} (hp : 0 < p) (hD : 0 < D)
    (hu : H ≤ D * (q / 7))
    (h : 0 ≤ A + p * (B / p) ^ 2 - 2 * (B / p) * B
      - 2 * (1 / D) * (q / 7) + (1 / D) ^ 2 * H) :
    0 ≤ A - B ^ 2 / p - q / (7 * D) := by
  have he : A - B ^ 2 / p - q / (7 * D) =
      A + p * (B / p) ^ 2 - 2 * (B / p) * B
      - 2 * (1 / D) * (q / 7) + (1 / D) ^ 2 * (D * (q / 7)) := by
    field_simp
    ring
  rw [he]
  exact h.trans (by gcongr)

/-- **(MR), (FM)** with the shift and linear harmonic optimized. The trace is
normalized by `s`. In this normalization the linear gain is `‖g‖² / (7 D)`. -/
theorem self_mean_linear (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : linkEnergy u - 6 < 1.8)
    {D : ℝ} (hD : 0 < D) (hlin : IsLinearBound u 6 D) (a c : ℝ) :
    let s := firstHarmonicMass u
    let b := 1 - a
    let t := linkEnergy u - 6
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let B := ‖v‖ ^ 2
    let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂μ
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂μ
    let g := (70 * a - 15.75 * b + 37.5 * c) • V.adjoint v +
      (3.5 * a + 15.75 * b) • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    0 ≤ reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => (a • V) ξ) (b • V)
      + 2 * (c / √s) * (31.25 * (a * j)) + (c / √s) ^ 2 * (6.25 * (B + 5 * Y))
      - (13.5 * √s + 37.5 * (c / √s) * B) ^ 2 / (13.5 - 4 * t)
      - ‖g‖ ^ 2 / (7 * D) := by
  intro s b t V v B Y j g
  let p := 13.5 - 4 * t
  let F := 13.5 * √s + 37.5 * (c / √s) * B
  have hp : 0 < p := by dsimp only [p, t]; linarith
  have h := self_variation_trace hu e (a • V) (b • V) (c / √s) (F / p) (1 / D) g
  dsimp only at h
  rw [self_columns hF hs a, self_columns hF hs b,
    self_mixed_slope hu.toIsSmoothLink hu.harmonic hs a b c g] at h
  have hsum : 13.5 / 7 * (7 * a * √s + 7 * b * √s) + 37.5 * (c / √s) * B = F := by
    dsimp only [F, b]
    ring
  have hj : (∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, (a • V) ξ⟫ ∂μ) = a * j := by
    simp only [smul_apply, real_inner_smul_right, mul_left_comm _ a, integral_const_mul, j]
  erw [hsum, hj, show (⟪g, g⟫ : ℝ) = ‖g‖ ^ 2 from real_inner_self_eq_norm_sq _] at h
  exact self_variation_opt (B := F) hp hD (self_linear_bound hu hlin g) h

end HarmonicMap
