module

public import HarmonicMap.SixSphere.SelfRELinear
public import HarmonicMap.SixSphere.SelfRECubic
import HarmonicMap.Sphere.QuadraticEnergy
import HarmonicMap.Sphere.QuadraticMoment

/-!
# Centered angular cubics on the round six-sphere

III.3A.3, `main.tex` lines 12035–12061. For a centered strong row,
extend its angular cubic coefficients by zero in the weak direction.
The linear projection vanishes. The round energy identity gives
the squared norm directly in the normalized measure.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem re_third_scalar {Q : Fin 6 → ℝ} (hQ : ∑ j, Q j = 0) (i : Fin 6) :
    let w : Fin 7 → ℝ := Fin.lastCases 0 fun j => Q j - Q i / 4
    ((∑ j, w j) + 2 * w i.castSucc) / 9 = 0 ∧
    (∑ j, w j ^ 2) + 2 * w i.castSucc ^ 2 =
      (∑ j, Q j ^ 2) + 1.5 * Q i ^ 2 := by
  intro w
  have hm : ((∑ j, w j) + 2 * w i.castSucc) / 9 = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.lastCases_last, Fin.lastCases_castSucc, sum_sub_distrib,
      hQ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have he : (∑ j, w j ^ 2) + 2 * w i.castSucc ^ 2 =
      (∑ j, Q j ^ 2) + 1.5 * Q i ^ 2 := by
    have h (j : Fin 6) : w j.castSucc ^ 2 =
        Q j ^ 2 - (Q i / 2) * Q j + Q i ^ 2 / 16 := by
      simp only [w, Fin.lastCases_castSucc]
      ring
    rw [Fin.sum_univ_castSucc]
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hQ, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [w, Fin.lastCases_last]
    push_cast
    ring
  exact ⟨hm, he⟩

private theorem re_third_zero (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (i : Fin 7) {w : Fin 7 → ℝ} (hm : ((∑ j, w j) + 2 * w i) / 9 = 0) :
    ∃ R ∈ sphericalHarmonic 6 3,
      (⇑R =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫ * ∑ j, w j * ⟪(ξ : 𝔼), e j⟫ ^ 2) ∧
      ‖R‖ ^ 2 = 2 / 693 * ((∑ j, w j ^ 2) + 2 * w i ^ 2) := by
  obtain ⟨φ, hφ, hae, -⟩ := exists_linear_mem (d := 6) (e i)
  let A := quadraticOp (fun j => sphereMul 6 (e j)) w
  obtain ⟨he, hn⟩ := self_re_cubic e i hφ hae w
  have hc : (sphericalHarmonic 6 3).starProjection (A φ) = A φ :=
    he.trans (by rw [hm, zero_smul, sub_zero])
  refine ⟨A φ, Submodule.starProjection_eq_self_iff.mp hc, ?_, ?_⟩
  · filter_upwards [coeFn_quadraticOp e w φ, hae] with ξ hw hξ
    unfold A
    rw [hw, hξ, mul_comm]
  · refine (congrArg (fun z : 𝓛 => ‖z‖ ^ 2) hc.symm).trans (hn.trans ?_)
    rw [hm]
    ring

/-- The exact norm of the third angular part of a single strong row. -/
theorem self_re_third (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {Q : Fin 6 → ℝ} (hQ : ∑ j, Q j = 0) (i : Fin 6) :
    ∃ R ∈ sphericalHarmonic 6 3,
      (⇑R =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i.castSucc⟫ *
        (∑ j : Fin 6, (Q j - Q i / 4) * ⟪(ξ : 𝔼), e j.castSucc⟫ ^ 2)) ∧
      ‖R‖ ^ 2 = 2 / 693 * ((∑ j, Q j ^ 2) + 1.5 * Q i ^ 2) := by
  let w : Fin 7 → ℝ := Fin.lastCases 0 fun j => Q j - Q i / 4
  obtain ⟨hm, he⟩ := re_third_scalar hQ i
  change ((∑ j, w j) + 2 * w i.castSucc) / 9 = 0 at hm
  change (∑ j, w j ^ 2) + 2 * w i.castSucc ^ 2 = _ at he
  obtain ⟨R, hR, h, hn⟩ := re_third_zero e i.castSucc hm
  rw [he] at hn
  refine ⟨R, hR, h.trans ?_, hn⟩
  refine Filter.Eventually.of_forall fun ξ => ?_
  dsimp only
  rw [Fin.sum_univ_castSucc (n := 6)]
  simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]

end HarmonicMap
