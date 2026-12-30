module

public import HarmonicMap.SixSphere.SelfDiagonal
public import HarmonicMap.SixSphere.SelfPlainTrace

/-!
# Exact change of the normalized linear trace under a diagonal variation

III.1.13, `main.tex` lines 7588–7618. The correction can have either
sign. Expose its current and exterior product before estimating them.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Real

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

private theorem z_diag_trace (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {L M : 𝔼 →L[ℝ] 𝔼} {l m : Fin 7 → ℝ}
    (hL : ∀ i, L (e i) = l i • f i) (hM : ∀ i, M (e i) = m i • f i) :
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let J := fun A B : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, currentPairing (d := 6) u (fun ζ => A ζ) B ξ ∂μ
    let P := ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂μ
    reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => L ξ) M =
      (∑ i, ((5.5 + 5 * Y i) * l i ^ 2 + 2.25 * m i ^ 2 * G i)) +
        (4.5 * J L M - 5 * J L L) - 26.25 * P := by
  intro Y G J P
  have hc : (∑ i, ∑ j, ⟪M (e i), M (e j)⟫
      * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂μ)
      = ∑ i, m i ^ 2 * G i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [G, real_inner_self_eq_norm_sq, hM, norm_smul, Real.norm_eq_abs, sq_abs,
        f.norm_eq_one, mul_one]
    · intro j _ hji
      rw [hM, hM, real_inner_smul_left, real_inner_smul_right, f.inner_eq_ite,
        ite_eq_right (Ne.symm hji), mul_zero, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hsum : (∑ i, ((5.5 + 5 * Y i) * l i ^ 2 + 2.25 * m i ^ 2 * G i)) =
      5.5 * (∑ i, l i ^ 2) + 5 * (∑ i, l i ^ 2 * Y i) + 2.25 * ∑ i, m i ^ 2 * G i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [reducedTrace_clm_pair hu hharm _ L M e, hc, self_diag_adjoint hu hL, hsum]
  simp only [hL, norm_smul, Real.norm_eq_abs, sq_abs, f.norm_eq_one, mul_one]
  dsimp only [Y, J, P]
  ring

private theorem z_current_change (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (V W : 𝔼 →L[ℝ] 𝔼)
    {a b k : ℝ} (hc : 2.25 * (a * k + b) = 5 * a) :
    let J := fun A B : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, currentPairing (d := 6) u (fun ζ => A ζ) B ξ ∂μ
    let L := a • V + W
    let M := b • V + k • W
    4.5 * J L M - 5 * J L L =
      (4.5 * J (a • V) (b • V) - 5 * J (a • V) (a • V)) + (4.5 * k - 5) * J W W := by
  intro J L M
  have scale (v w : ℝ) : J (v • V) (w • V) = v * w * J V V := by
    have h := integral_currentPairing_add hu V 0 V 0 v w
    simpa only [J, add_zero, currentPairing, zero_apply, inner_zero_right, mul_zero, zero_mul,
      sub_self, Finset.sum_const_zero, integral_zero] using h
  have h₁ : J L M = a * b * J V V + a * (k * J V W) + b * J V W + k * J W W := by
    dsimp only [J, L, M]
    rw [integral_currentPairing_add hu, integral_currentPairing_smul, integral_currentPairing_smul,
      integral_currentPairing_comm hu hharm V W]
  have h₂ : J L L = a * a * J V V + a * J V W + a * J V W + J W W := by
    dsimp only [J, L]
    rw [integral_currentPairing_add hu, integral_currentPairing_comm hu hharm V W]
  rw [h₁, h₂, scale, scale]
  linear_combination 2 * J V W * hc

/-- Difference between the two unshifted traces in (ZA), before the
projection off P. The last integral is the current of the correction. -/
theorem self_z_trace_change (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (T : TestCoeffs)
    (hc : 2.25 * (T.a * T.kZ + T.b) = 5 * T.a) :
    let V := normalizedHarmonic u
    let W := corrMap u e T
    let L := T.a • V + W
    let M := T.b • V + T.kZ • W
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let B := fun i => T.a * (5.5 + 5 * Y i) + T.ρ * G i
    let Q := fun i => 5.5 + 5 * Y i + 2.25 * T.kZ ^ 2 * G i
    let P := fun A : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖A ξ‖ ^ 2 - ⟪u ξ, A ξ⟫ ^ 2) ∂μ
    let H := reducedTrace (d := 6) 6 (hShift 6) u
    H (fun ξ => L ξ) M = H (fun ξ => (T.a • V) ξ) (T.b • V)
      + 2 * (∑ i, x i * T.p i * B i) + (∑ i, x i * T.p i ^ 2 * Q i)
      + (4.5 * T.kZ - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ)
      - 26.25 * (P L - P (T.a • V)) := by
  intro V W L M Y G B Q P H
  let v := fun i => (√(firstHarmonicMass u))⁻¹ * α i
  have hv (i) : V (e i) = v i • f i := by
    dsimp only [V, v]
    rw [normalizedHarmonic, smul_apply, hA, smul_smul]
  have hv2 (i) : v i ^ 2 = x i := by
    have h := (normalized_frame hF hs).1 i i
    change ⟪V (e i), V (e i)⟫ = _ at h
    rw [ite_eq_left rfl] at h
    simpa only [hv, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, f.norm_eq_one, mul_one] using h
  have hw (i) : W (e i) = (T.p i * v i) • f i := by
    change V (sourceDiag e T.p (e i)) = _
    rw [sourceDiag_apply_basis, map_smul, hv, smul_smul]
  have hL (i) : L (e i) = ((T.a + T.p i) * v i) • f i := by
    simp only [L, add_apply, smul_apply, hv, hw, smul_smul, add_mul, add_smul]
  have hM (i) : M (e i) = ((T.b + T.kZ * T.p i) * v i) • f i := by
    simp only [M, add_apply, smul_apply, hv, hw, smul_smul, add_mul, add_smul, mul_assoc]
  have h₀ (a : ℝ) (i) : (a • V) (e i) = (a * v i) • f i := by
    rw [smul_apply, hv, smul_smul]
  have hrow :
      (∑ i, ((5.5 + 5 * Y i) * ((T.a + T.p i) * v i) ^ 2
        + 2.25 * ((T.b + T.kZ * T.p i) * v i) ^ 2 * G i)) =
      (∑ i, ((5.5 + 5 * Y i) * (T.a * v i) ^ 2 + 2.25 * (T.b * v i) ^ 2 * G i))
      + 2 * (∑ i, x i * T.p i * B i) + (∑ i, x i * T.p i ^ 2 * Q i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, Q, TestCoeffs.ρ, mul_pow, hv2]
    ring
  have hj := z_current_change hu hharm V W hc
  dsimp only [H]
  rw [z_diag_trace hu hharm hL hM, z_diag_trace hu hharm (h₀ T.a) (h₀ T.b)]
  dsimp only [P, L, M, G, Y] at hrow hj ⊢
  linarith only [hrow, hj]

end HarmonicMap
