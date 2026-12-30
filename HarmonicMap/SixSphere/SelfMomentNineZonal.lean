module

public import HarmonicMap.Defs.SelfMomentPair
public import HarmonicMap.SixSphere.SelfMomentSevenLift
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak zonal quadratic against the cubic

III.3E.5, `main.tex` lines 13411–13431. Project each coordinate
multiple of the weak zonal quadratic onto its cubic profile. The
profiles are orthonormal, so their combination has length |8t + 9d|.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The weak zonal term in (M.9) has coefficient at most 0.662 times the zonal amplitude. -/
theorem self_moment_nine_zonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (t d : Fin 6 → ℝ)
    {Z V : Fin 7 → 𝓛} (hZ : ∀ r : Fin 6, Z r.castSucc = 0) {b : ℝ}
    (hz : ⇑(Z (Fin.last 6)) =ᵐ[μ] fun ξ =>
      21 / 8 * b * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))
    (hv : V (Fin.last 6) ∈ sphericalHarmonic 6 3) (U : Fin 6 → 𝓛)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (hd : Real.sqrt (∑ i, (8 * t i + 9 * d i) ^ 2) / 2 < 2.48) :
    |selfMomentPair e (-10) 9 t d Z V| ≤ 0.662 * |b| * ‖V (Fin.last 6)‖ := by
  let w := fun i => 8 * t i + 9 * d i
  let A := ∑ i, w i • U i
  let C := 7 * Real.sqrt (32 / 2079) / 16 * Real.sqrt 6
  have hp : selfMomentPair e (-10) 9 t d Z V = C * b * ⟪A, V (Fin.last 6)⟫ := by
    simp only [selfMomentPair, Fin.sum_univ_castSucc (n := 6), hZ, map_zero, inner_zero_left,
      sub_self, mul_zero, sum_const_zero, zero_add, A, sum_inner, real_inner_smul_left, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨L, hL, hl, -⟩ := exists_linear_mem (d := 6) (e i.castSucc)
    have h₀ : ⟪L, V (Fin.last 6)⟫ = (0 : ℝ) :=
      sphericalHarmonic_orthogonalFamily 6 (by decide : 1 ≠ 3) ⟨_, hL⟩ ⟨_, hv⟩
    rw [self_moment_seven_lift e i hz hl (hu i), inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, h₀]
    unfold C w
    ring
  have hA : ‖A‖ ^ 2 = ∑ i, w i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [A, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ho, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, sq]
  have ha : ‖A‖ ≤ 4.96 := by
    change Real.sqrt (∑ i, w i ^ 2) / 2 < 2.48 at hd
    rw [← hA, Real.sqrt_sq (norm_nonneg _)] at hd
    linarith only [hd]
  have hC : 0 ≤ C := by unfold C; positivity
  have hc : C * 4.96 ≤ 0.662 := by
    apply le_of_sq_le_sq _ (by norm_num)
    simp only [C, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  rw [hp, abs_mul, abs_mul, abs_of_nonneg hC]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
    (mul_nonneg hC (abs_nonneg b))).trans ?_
  rw [← mul_assoc, mul_right_comm C |b| ‖A‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ha hC).trans hc) (abs_nonneg b)) (norm_nonneg _)

end HarmonicMap
