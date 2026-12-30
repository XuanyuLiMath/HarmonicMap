module

public import HarmonicMap.SixSphere.SelfDiagonalTrace
public import HarmonicMap.SixSphere.SelfDiagonalCurrent
public import HarmonicMap.SixSphere.SelfDiagonalScalar
public import HarmonicMap.SixSphere.ExteriorIdentities
public import HarmonicMap.SixSphere.DegreeCoupling

/-!
# III.1.5 — the diagonal inequality (DI)

The axes are the same matched frames for both diagonal maps. No division
by an individual singular value occurs, so the result includes singular matrices.
The upper bound on `a` is only needed later for the sign of `h₀`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α z x : Fin 7 → ℝ}

/-- The squared singular values in matched bases are `s x_i`. -/
theorem self_axis_sq (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (i : Fin 7) :
    α i ^ 2 = firstHarmonicMass u * x i := by
  have h := hF.inner_firstHarmonic i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hA, norm_smul, f.norm_eq_one,
    mul_one, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- **III.1.5, (DI).** Every diagonal correction and scalar shift gives this
nonnegative upper bound on the trace of the shifted Jacobi form. -/
theorem self_diagonal_inequality (hu : IsStableLink 6 6 u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {Z : 𝔼 →L[ℝ] 𝔼} (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hZ : ∀ i, Z (e i) = z i • f i)
    {a : ℝ} (ha : 0 < a) (hc0 : 0 ≤ 4.5 * (20 / 9 - (1 - a) / a) - 5) (d : ℝ) :
    let b := 1 - a
    let c := 20 / 9 - b / a
    let s := firstHarmonicMass u
    let t := linkEnergy u - 6
    let K := s * t * (sixHarmonics u x).kE
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let W := fun i => -(α i ^ 2) / 7 +
      ∑' j : ℕ, ((j : ℝ) + 7) * harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
    let L := a • firstHarmonic u + Z
    let P := ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂μ
    let h₀ := a * (4.5 - 7.1 * a)
    let B := 13.5 * s - 27 * d * s + (13.5 - 4 * t) * d ^ 2
      + 2.25 * b ^ 2 * (s * t + 2.5 * K) - h₀ * (K - s * t)
      + a ^ 2 * (0.8 * (t + 6 * (1 - s) ^ 2) + 4.2 * (s ^ 2 * spread x)
        + 30 * s * (1 - s) - 5 * wedgeMass u - 0.8 * currentDefect u) - h₀ * wedgeDefect u
    let Bᵢ := fun i => a * (5.5 + 5 * Y i) + 2.25 * b * c * G i
    let Dᵢ := fun i => 5.5 + 5 * Y i + 2.25 * c ^ 2 * G i + (4.5 * c - 5) * W i
    0 ≤ B + 2 * (∑ i, z i * α i * (Bᵢ i - 13.5 / 7 * (1 + c) * d))
      + (∑ i, Dᵢ i * z i ^ 2) + (4.5 * c - 5) / 7 * (∑ i, α i * z i) ^ 2 - 26.25 * P := by
  intro b c s t K Y G W L P
  have hu' := hu.toIsSmoothLink
  have hsum : ∑ i, α i ^ 2 = 7 * s := by
    simp_rw [self_axis_sq hF hA]
    rw [← Finset.mul_sum, (frame_weights hF hs).2.2, mul_comm]
  have hY : ∑ i, α i ^ 2 * Y i = transposeExcess u + s := by
    unfold Y
    rw [← self_diag_adjoint hu' hA, transposeExcess, sub_add_cancel]
  have hG : ∑ i, α i ^ 2 * G i = s * (t + 6) + 2.5 * K := by
    simp_rw [self_axis_sq hF hA, mul_assoc]
    rw [← Finset.mul_sum]
    unfold G
    rw [(sum_conformal_energy hu' hu.harmonic hF hs ht).2]
    dsimp only [K, s, t]
    ring
  have hc : 2.25 * (a * c + b) = 5 * a := by
    dsimp only [c]
    field_simp
    ring
  exact self_diagonal_scalar (a := a) (b := b) (c := c) (d := d) (t := t)
    (P := P) (W := W) (z := z) rfl hc0 hsum hY hG (currentLoss_eq (x := x) hu' hs ht)
    (currentDefect_eq hu' hu.harmonic hF hs)
    (self_diagonal_current_le hu' hA hZ) (self_diagonal_trace hu hA hZ hc d)

end HarmonicMap
