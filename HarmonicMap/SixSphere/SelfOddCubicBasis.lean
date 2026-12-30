module

public import HarmonicMap.SixSphere.SelfRECubic
import HarmonicMap.SixSphere.SelfAxisFlip
import HarmonicMap.Sphere.QuadraticEnergy
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orthonormal angular-one cubics

III.3B.1 and III.3B.3, `main.tex` lines 12163–12193 and 12309–12345.
Project the last coordinate squared times each strong coordinate onto
round degree three. Reflection about a strong axis separates the rows.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem odd_cubic_basis_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6) :
    ∃ U ∈ sphericalHarmonic 6 3,
      (⇑U =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
        (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) ∧ ‖U‖ ^ 2 = 1 := by
  obtain ⟨φ, hm, hφ, -⟩ := exists_linear_mem (d := 6) (e i.castSucc)
  let w : Fin 7 → ℝ := Fin.lastCases 1 fun _ => 0
  let A := quadraticOp (fun j => sphereMul 6 (e j)) w
  let P := (sphericalHarmonic 6 3).starProjection (A φ)
  let c := Real.sqrt (6237 / 16)
  obtain ⟨he, hn⟩ := self_re_cubic e i.castSucc hm hφ w
  have hw : ((∑ j, w j) + 2 * w i.castSucc) / 9 = 1 / 9 := by
    rw [Fin.sum_univ_castSucc (n := 6)]
    simp only [w, Fin.lastCases_last, Fin.lastCases_castSucc, sum_const_zero, zero_add,
      mul_zero, add_zero]
  have hp : P = A φ - (1 / 9 : ℝ) • φ := he.trans (by rw [hw])
  have hP : ‖P‖ ^ 2 = 16 / 6237 := by
    refine hn.trans ?_
    rw [hw, Fin.sum_univ_castSucc (n := 6)]
    simp only [w, Fin.lastCases_last, Fin.lastCases_castSucc, zero_pow (by decide : 2 ≠ 0),
      sum_const_zero]
    norm_num
  refine ⟨c • P, Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _), ?_, ?_⟩
  · rw [hp]
    filter_upwards [Lp.coeFn_smul c (A φ - (1 / 9 : ℝ) • φ),
      Lp.coeFn_sub (A φ) ((1 / 9 : ℝ) • φ), Lp.coeFn_smul (1 / 9 : ℝ) φ, hφ,
      coeFn_quadraticOp e w φ] with ξ hc hs ht hξ ha
    rw [hc, Pi.smul_apply, smul_eq_mul, hs, Pi.sub_apply, ht, Pi.smul_apply, smul_eq_mul]
    unfold A c
    rw [ha, hξ, Fin.sum_univ_castSucc (n := 6)]
    simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, one_mul,
      sum_const_zero, zero_add]
    ring
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hP]
    unfold c
    rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- The six normalized degree-three rows with angular degree one. -/
theorem self_odd_cubic_basis (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    ∃ U : Fin 6 → 𝓛, (∀ i, U i ∈ sphericalHarmonic 6 3) ∧
      (∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
        (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) ∧
      ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0 := by
  choose U hm hu hn using odd_cubic_basis_row e
  refine ⟨U, hm, hu, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hn]
  rw [ite_eq_right hij]
  obtain ⟨R, hr, he⟩ := self_axis_flip e i.castSucc
  obtain ⟨T, -, ha, -⟩ := self_axis_pullback hr e
    (fun k => if i.castSucc = k then (-1 : ℝ) else 1) he
  have ht (k : Fin 6) : T (U k) = (if i = k then (-1 : ℝ) else 1) • U k := by
    let g := fun ξ : 𝔼 => Real.sqrt (6237 / 16) * ⟪ξ, e k.castSucc⟫ *
      (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 9)
    refine Lp.ext ((ha (U k) g (hu k)).trans ?_)
    filter_upwards [hu k, Lp.coeFn_smul (if i = k then (-1 : ℝ) else 1) (U k)]
      with ξ hξ hs
    simp only [g, he, Fin.castSucc_ne_last, Fin.castSucc_inj, ite_false, one_mul,
      hs, Pi.smul_apply, smul_eq_mul, hξ]
    ring
  have h := T.inner_map_map (U i) (U j)
  rw [ht i, ht j, ite_eq_left rfl, ite_eq_right hij, neg_one_smul, one_smul, inner_neg_left] at h
  linarith only [h]

end HarmonicMap
