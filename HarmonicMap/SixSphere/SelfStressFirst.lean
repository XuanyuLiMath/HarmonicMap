module

public import HarmonicMap.Defs.ComparisonCore
public import HarmonicMap.SixSphere.SelfFirstCost
import HarmonicMap.SixSphere.MatchedTest
import HarmonicMap.SixSphere.SelfStressZC

/-!
# The linear projection cost in the two stress rows

Sum (ZC) of `main.tex` III.1.16 over the seven source directions. The
mixed term uses Cauchy–Schwarz with the same normalization as the two
first harmonic masses.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem stress_first_mixed (z d : Fin 7 → ℝ) :
    (∑ i, |z i| * |d i|) / 7 ≤ √((∑ i, z i ^ 2) / 7) * √((∑ i, d i ^ 2) / 7) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |z i|) (fun i => |d i|)
  simp only [sq_abs] at h
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 7),
    div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- The analogue of (FC) with the adjusted slope in (ZC). The correction
is diagonal in the given basis, which may be the singular frame. -/
theorem self_stress_first_projection_cost {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : TestCoeffs)
    {β α ε DF E F : ℝ}
    (hr : (β = 0.425 ∧ α = 0.90 ∧ ε = 0.015 ∧ DF = 9.96 ∧ E = 11.4 ∧ F = 12.2) ∨
          (β = 0.48 ∧ α = 0.72 ∧ ε = 0.020 ∧ DF = 10.1 ∧ E = 13 ∧ F = 13))
    (hp : ∀ i, -ε ≤ T.p i) :
    let a : ℝ := 0.60
    let b : ℝ := 0.40
    let k : ℝ := 14 / 9
    let c : ℝ := 1.55
    let Df : ℝ := 61.5
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let KZ := 3.5 + 15.75 * k
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := α * ((110 * L + 5 * J) / 7)
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let w := Tf • V.adjoint v + K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let W := corrMap u e T
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let w' := w + ((73.5 : ℝ) • W.adjoint v + KZ • Z)
    0 ≤ β * (‖w'‖ ^ 2 / (7 * Df))
      - (31.25 * β * c ^ 2 + 35 * L) * (∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂μ)
      - D' * loweredMass u 2 + (DF - 26.25 * L) * firstHarmonicMass (evenContraction u)
      + E * (‖Z‖ ^ 2 / 7)
      + F * √(‖Z‖ ^ 2 / 7) * √(firstHarmonicMass (evenContraction u)) := by
  intro a b k c Df Tf K KZ L J D' V v w W Z w'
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
    self_stress_zc (m i) (d i) (z i) hr (hp i)
  change (∑ i, (-(DF - 26.25 * L) * d i ^ 2 - E * z i ^ 2 - F * |z i| * |d i|)) ≤
    ∑ i, (β * g i ^ 2 / Df - β * 31.25 * c ^ 2 * m i ^ 2 - 35 * L * m i ^ 2 -
      D' * (d i - m i) ^ 2) at h
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, mul_assoc (F : ℝ),
    ← Finset.mul_sum] at h
  change (∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂μ) = (∑ i, m i ^ 2) / 7 at hm
  rw [hw, hz, hd, hl, hm]
  have hF : 0 ≤ F := by rcases hr with ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ <;> norm_num
  linear_combination h / 7 + mul_le_mul_of_nonneg_left (stress_first_mixed z d) hF

end HarmonicMap
