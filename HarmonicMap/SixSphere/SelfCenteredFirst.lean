module

public import HarmonicMap.Defs.ComparisonCore
public import HarmonicMap.SixSphere.SelfFirstCost
import HarmonicMap.SixSphere.MatchedTest
import HarmonicMap.SixSphere.SelfZC

/-!
# Linear projection for the centered six-axis variation

In `main.tex` III.1.14 the signed adjustment lowers the slope in (ZC).
Use `92.07` in the cost estimate and retain the actual slope in the
linear harmonic paired with the mean.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem centered_coordinate (m d z : ℝ) {p : ℝ} (hp : -0.026 ≤ p) :
    let β : ℝ := 0.4
    let a : ℝ := 0.58
    let b : ℝ := 0.42
    let k : ℝ := 391 / 261
    let c : ℝ := 1.6
    let Df : ℝ := 61.5
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let KZ := 3.5 + 15.75 * k
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := 0.72 * ((110 * L + 5 * J) / 7)
    let Tf_min : ℝ := 92.07
    let Af := β * (Tf_min ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - D'
    let DF := 26.25 * L + D' - β * K ^ 2 / Df + (β * Tf_min * K / Df + D') ^ 2 / Af
    (-(DF - 26.25 * L) * d ^ 2 - 11.7 * z ^ 2 - 12.2 * |z| * |d|) ≤
      β * ((Tf + 73.5 * p) * m + K * d + KZ * z) ^ 2 / Df -
        β * 31.25 * c ^ 2 * m ^ 2 - 35 * L * m ^ 2 - D' * (d - m) ^ 2 := by
  intro β a b k c Df Tf K KZ L J D' Tf_min Af DF
  let B := β / Df
  let C := β * 31.25 * c ^ 2 + 35 * L + D'
  have hE : |K * d + KZ * z| ≤ K * |d| + KZ * |z| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ K by unfold K a b; norm_num),
      abs_of_nonneg (show 0 ≤ KZ by unfold KZ k; norm_num)]
  have ht : Tf_min ≤ Tf + 73.5 * p := by
    unfold Tf_min Tf a b c
    linarith only [hp]
  have hconst : 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D' ∧ 0 ≤ Tf_min ∧ 0 < B * Tf_min ^ 2 - C := by
    unfold B C Tf_min D' L J Df c a β
    norm_num
  obtain ⟨hB, hC, hD, hT, hA⟩ := hconst
  refine le_trans ?_ ((self_zc_monotone hB hC hD hT ht hA hE m d).trans_eq ?_)
  · unfold DF Af B C Tf_min K KZ D' L J Df c k a b β
    norm_num
    ring_nf
    rw [sq_abs, sq_abs]
    linarith only [sq_nonneg z, mul_nonneg (abs_nonneg d) (abs_nonneg z)]
  · unfold B C
    ring

/-- Stated once for its uses here and in `SelfG12First`, `SelfG15First`, `SelfStressFirst`,
`SelfZFirst`. -/
theorem self_centered_first_mixed (z d : Fin 7 → ℝ) :
    (∑ i, |z i| * |d i|) / 7 ≤ √((∑ i, z i ^ 2) / 7) * √((∑ i, d i ^ 2) / 7) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |z i|) (fun i => |d i|)
  simp only [sq_abs] at h
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 7),
    div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- The signed version of (ZC) used in (J4), summed over the seven directions. -/
theorem self_centered_first_projection_cost {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : TestCoeffs) (hp : ∀ i, -0.026 ≤ T.p i) :
    let β : ℝ := 0.4
    let a : ℝ := 0.58
    let b : ℝ := 0.42
    let k : ℝ := 391 / 261
    let c : ℝ := 1.6
    let Df : ℝ := 61.5
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let KZ := 3.5 + 15.75 * k
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := 0.72 * ((110 * L + 5 * J) / 7)
    let Tf_min : ℝ := 92.07
    let Af := β * (Tf_min ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - D'
    let DF := 26.25 * L + D' - β * K ^ 2 / Df + (β * Tf_min * K / Df + D') ^ 2 / Af
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let w := Tf • V.adjoint v + K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let W := corrMap u e T
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let w' := w + ((73.5 : ℝ) • W.adjoint v + KZ • Z)
    0 ≤ β * (‖w'‖ ^ 2 / (7 * Df))
      - (31.25 * β * c ^ 2 + 35 * L) * (∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂μ)
      - D' * loweredMass u 2 + (DF - 26.25 * L) * firstHarmonicMass (evenContraction u)
      + 11.7 * (‖Z‖ ^ 2 / 7)
      + 12.2 * √(‖Z‖ ^ 2 / 7) * √(firstHarmonicMass (evenContraction u)) := by
  intro β a b k c Df Tf K KZ L J D' Tf_min Af DF V v w W Z w'
  let m := fun i => (⟪V (e i), v⟫ : ℝ)
  let d := fun i => firstHarmonic (evenContraction u) (e i)
  let z := fun i => (⟪e i, Z⟫ : ℝ)
  let g := fun i => (Tf + 73.5 * T.p i) * m i + K * d i + KZ * z i
  have hw : ‖w'‖ ^ 2 = ∑ i, g i ^ 2 := by
    rw [← e.sum_sq_inner_right w']
    refine Finset.sum_congr rfl fun i _ => ?_
    have hW : W (e i) = T.p i • V (e i) := by
      unfold W V
      rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul]
    unfold w' w g m d z
    rw [inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hW, real_inner_smul_left, Real.inner_apply]
    simp only [mul_one]
    ring
  have hz : ‖Z‖ ^ 2 = ∑ i, z i ^ 2 := (e.sum_sq_inner_right Z).symm
  have hd : firstHarmonicMass (evenContraction u) = (∑ i, d i ^ 2) / 7 :=
    (firstHarmonicMass_evenContraction hu e).1
  obtain ⟨hm, hmd, -⟩ := slope_pairings hu e 0
  have hl : loweredMass u 2 = (∑ i, (d i - m i) ^ 2) / 7 := by
    rw [loweredMass_two_eq hu, hd, hm, hmd]
    have hsq (i : Fin 7) : (d i - m i) ^ 2 = d i ^ 2 - 2 * (m i * d i) + m i ^ 2 := by ring
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [m, d, V, v]
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    centered_coordinate (m i) (d i) (z i) (hp i)
  change (∑ i, (-(DF - 26.25 * L) * d i ^ 2 - 11.7 * z i ^ 2 - 12.2 * |z i| * |d i|)) ≤
    ∑ i, (β * g i ^ 2 / Df - β * 31.25 * c ^ 2 * m i ^ 2 - 35 * L * m i ^ 2 -
      D' * (d i - m i) ^ 2) at h
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, mul_assoc (12.2 : ℝ),
    ← Finset.mul_sum] at h
  change (∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂μ) = (∑ i, m i ^ 2) / 7 at hm
  rw [hw, hz, hd, hl, hm]
  linear_combination h / 7 + 12.2 * self_centered_first_mixed z d

end HarmonicMap
