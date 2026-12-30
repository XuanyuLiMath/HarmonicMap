module

public import HarmonicMap.SixSphere.SelfStressWeighted
public import HarmonicMap.SixSphere.SelfZParity
public import HarmonicMap.Defs.SixSphereExterior
import HarmonicMap.SixSphere.Comparison
import HarmonicMap.SixSphere.StressFrame
import HarmonicMap.SixSphere.EvenOddPart
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.EvenSums

/-!
# The even exterior contribution to (G12)

In `main.tex` III.1.20, lines 9073–9085, shift the correction slopes by
`0.0077` to obtain a nonnegative diagonal operator. The cross term then
retains a multiple of the length defect, even when the last axis vanishes.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝕊" => sphere (0 : 𝔼) 1

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

private theorem g_twelve_exterior_point (v w p : 𝔼)
    (hn : ‖w + (0.0077 : ℝ) • v‖ ^ 2 ≤ 0.0577 * ⟪v, w + (0.0077 : ℝ) • v⟫) :
    0.092169 * ((1 - ‖v‖ ^ 2) * ‖p‖ ^ 2) - 0.093 * ‖p‖ ^ 2 - 0.081 * ⟪v, p⟫ ^ 2 ≤
      26.25 * 0.4 * ((‖(0.57 : ℝ) • v + w‖ ^ 2 * ‖p‖ ^ 2 -
        ⟪(0.57 : ℝ) • v + w, p⟫ ^ 2) -
        (‖(0.57 : ℝ) • v‖ ^ 2 * ‖p‖ ^ 2 - ⟪(0.57 : ℝ) • v, p⟫ ^ 2)) := by
  have h (z : 𝔼) : ⟪z, p⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z p) 2
  have hb := (h _).trans (mul_le_mul_of_nonneg_right hn (sq_nonneg ‖p‖))
  have hsq : ⟪v, p⟫ * ⟪w + (0.0077 : ℝ) • v, p⟫ ≤
      0.0577 / 4 * ⟪v, p⟫ ^ 2 + ⟪v, w + (0.0077 : ℝ) • v⟫ * ‖p‖ ^ 2 := by
    linarith only [hb, sq_nonneg (0.0577 * ⟪v, p⟫ - 2 * ⟪w + (0.0077 : ℝ) • v, p⟫)]
  rw [inner_add_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hsq
  rw [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [hsq, h w, sq_nonneg ‖p‖, sq_nonneg ⟪v, p⟫]

private theorem g_twelve_exterior_shift (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (U : TestCoeffs)
    (hp : ∀ i, -0.0077 ≤ U.p i ∧ U.p i ≤ 0.05) (ξ : 𝔼) :
    let V := normalizedHarmonic u
    let W := corrMap u e U
    ‖W ξ + (0.0077 : ℝ) • V ξ‖ ^ 2 ≤ 0.0577 * ⟪V ξ, W ξ + (0.0077 : ℝ) • V ξ⟫ := by
  intro V W
  let t := fun i => U.p i + 0.0077
  have he : sourceDiag e t ξ = sourceDiag e U.p ξ + (0.0077 : ℝ) • ξ := by
    rw [← sourceDiag_const e 0.0077 ξ]
    simp only [sourceDiag_apply, t, add_mul, add_smul, Finset.sum_add_distrib]
  have hW : W ξ + (0.0077 : ℝ) • V ξ = V (sourceDiag e t ξ) := by
    rw [he, map_add, map_smul]
    rfl
  obtain ⟨h₁, h₂⟩ := normSq_normalizedHarmonic_sourceDiag hF hs t ξ
  rw [hW]
  unfold V
  rw [h₁, h₂, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ht : 0 ≤ t i ∧ t i ≤ 0.0577 := by
    unfold t
    constructor <;> linarith only [(hp i).1, (hp i).2]
  rw [← mul_assoc 0.0577, sq (t i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 ht.1)
    (mul_nonneg ((frame_weights hF hs).1 i) (sq_nonneg _))

private theorem g_twelve_exterior_even (hu : IsSmoothLink 6 6 u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (U : TestCoeffs)
    (hp : ∀ i, -0.0077 ≤ U.p i ∧ U.p i ≤ 0.05) :
    let V := normalizedHarmonic u
    let W := corrMap u e U
    let Pe := fun A : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
    0.092169 * (∫ ξ, (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ) -
        0.093 * (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - 0.081 * evenContractionMass u ≤
      26.25 * 0.4 * (Pe ((0.57 : ℝ) • V + W) - Pe ((0.57 : ℝ) • V)) := by
  intro V W Pe
  have cp := continuous_evenPart_sphere hu
  have ca (A : 𝔼 →L[ℝ] 𝔼) : Continuous fun ξ : 𝕊 => A ξ :=
    A.continuous.comp continuous_subtype_val
  have ia (A : 𝔼 →L[ℝ] 𝔼) : Integrable (fun ξ : 𝕊 =>
      ‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      ((((ca A).norm.pow 2).mul (cp.norm.pow 2)).sub (((ca A).inner cp).pow 2))
  have ib : Integrable (fun ξ : 𝕊 => (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      ((continuous_const.sub ((ca V).norm.pow 2)).mul (cp.norm.pow 2))
  have ip : Integrable (fun ξ : 𝕊 => ‖evenPart u ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (cp.norm.pow 2)
  have ic : Integrable (fun ξ : 𝕊 => ⟪V ξ, evenPart u ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (((ca V).inner cp).pow 2)
  have i₁ : Integrable (fun ξ : 𝕊 => 0.092169 * ((1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2) -
      0.093 * ‖evenPart u ξ‖ ^ 2) μ := (ib.const_mul 0.092169).sub (ip.const_mul 0.093)
  have hmass : evenContractionMass u = ∫ ξ, ⟪V ξ, evenPart u ξ⟫ ^ 2 ∂μ := rfl
  unfold Pe
  rw [hmass]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (ib.const_mul _) (ip.const_mul _), ← integral_sub i₁ (ic.const_mul _),
    ← integral_sub (ia _) (ia _), ← integral_const_mul]
  refine integral_mono (i₁.sub (ic.const_mul _)) (((ia _).sub (ia _)).const_mul _) fun ξ => ?_
  exact g_twelve_exterior_point (V ξ) (W ξ) (evenPart u ξ)
    (g_twelve_exterior_shift hF hs U hp ξ)

/-- The even contribution to (G12), after omitting the nonnegative corrected odd square. -/
theorem self_g_twelve_wedge (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (U : TestCoeffs) (hp : ∀ i, -0.0077 ≤ U.p i ∧ U.p i ≤ 0.05) :
    let W := corrMap u e U
    let V := normalizedHarmonic u
    let D := sixHarmonics u x
    let P := fun M : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖M ξ‖ ^ 2 - ⟪u ξ, M ξ⟫ ^ 2) ∂μ
    let N := ∑' i : ℕ, D.N (2 * i + 2)
    0.4 * (31.25 * 0.57 ^ 2 * evenWedgeMass u / D.s)
      + 0.092169 * (2 * weightedPair u 0 + D.t * (4 / 11 * (1 - D.θ) * D.q 2 -
        (x 0 - 1) * D.U + 2 * N)) - 0.093 * (D.t * (D.eStar + D.q 2 + D.U))
      - 0.081 * evenContractionMass u ≤
      0.4 * (31.25 * 0.57 ^ 2 * wedgeMass u / D.s +
        26.25 * (P ((0.57 : ℝ) • V + W) - P ((0.57 : ℝ) • V))) := by
  intro W V D P N
  let Pe := fun A : 𝔼 →L[ℝ] 𝔼 =>
    ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) = D.t * (D.eStar + D.q 2 + D.U) := by
    have hb : D.t * D.eStar = ‖sphereAverage u‖ ^ 2 := mul_div_cancel₀ _ ht0.ne'
    have hq : D.t * D.q 2 = degreeMass u 2 := by
      have h : D.q 2 = degreeMass u 2 / D.t := sixHarmonics_q (by decide : 2 ≠ 1)
      rw [h, mul_div_cancel₀ _ ht0.ne']
    have hU : D.t * D.U = (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - ‖sphereAverage u‖ ^ 2 -
        degreeMass u 2 := (reducedScalar_relations hu x hs ht).2.1
    rw [mul_add, mul_add, hb, hq, hU]
    ring
  have hw : 0.092169 * (∫ ξ, (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ) -
      0.093 * (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - 0.081 * evenContractionMass u ≤
        26.25 * 0.4 * (Pe ((0.57 : ℝ) • V + W) - Pe ((0.57 : ℝ) • V)) :=
    g_twelve_exterior_even hu hF hs U hp
  let T : TestCoeffs := { U with a := 0.57 }
  have hpar : 31.25 * 0.57 ^ 2 * evenWedgeMass u / D.s +
      26.25 * (Pe ((0.57 : ℝ) • V + W) - Pe ((0.57 : ℝ) • V) + oddReserve u e T) ≤
      31.25 * 0.57 ^ 2 * wedgeMass u / D.s +
        26.25 * (P ((0.57 : ℝ) • V + W) - P ((0.57 : ℝ) • V)) :=
    self_z_parity hu hs e T
  have hW : 2 * weightedPair u 0 + D.t * (4 / 11 * (1 - D.θ) * D.q 2 -
        (x 0 - 1) * D.U + 2 * N) ≤
      ∫ ξ, (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ :=
    self_stress_weighted hu hF hs ht
  rw [he] at hw
  linarith only [oddReserve_nonneg u e T, hpar, hw, hW]

end HarmonicMap
