module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.SixSphereHarmonics
import HarmonicMap.Analysis.BandOperator
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Link.ArrayCurrent
import HarmonicMap.SixSphere.SelfWHFourth
import HarmonicMap.SixSphere.SelfWHFourthNorm
import HarmonicMap.Sphere.OddTestFunction
import HarmonicMap.Sphere.ParityParts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Testing the fourth harmonic of the height product

III.4A.4, `main.tex` lines 13850–13864. The six transverse tests
belong to degree four. Their joint squared norm is d₄, so their
pairing with the height product uses only its degree-four mass.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem wh_test_component {q w : 𝕊 → ℝ} (hw : Continuous w)
    {Q : 𝓛} (hQ : Q ∈ sphericalHarmonic 6 4) (he : ⇑Q =ᵐ[μ] q) :
    (∫ ξ, q ξ * w ξ ∂μ) ^ 2 ≤ (∫ ξ, q ξ ^ 2 ∂μ) * ‖harmonicProj 6 4 w‖ ^ 2 := by
  have hm := memLp_of_continuous_sphere hw
  have hp : ⟪Q, harmonicProj 6 4 w⟫ = ∫ ξ, q ξ * w ξ ∂μ := by
    rw [harmonicProj_of_ae_eq hm.coeFn_toLp.symm, inner_starProjection_of_mem hQ,
      inner_eq_integral_of_aeeq _ _ he hm.coeFn_toLp]
  have hn : ‖Q‖ ^ 2 = ∫ ξ, q ξ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
    simp only [sq]
  rw [← hp, ← hn, ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- The transverse fourth-degree test gives the subtraction in (4A.3). -/
theorem self_wh_test {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let a := e (Fin.last 6)
    let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
    let L := fun ξ : 𝕊 => ∑ i : Fin 6, ⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪u ξ, f i.castSucc⟫
    let g := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ) • u ξ
    (∫ ξ, z ξ ^ 2 * (z ξ ^ 2 - 3 / 11) * L ξ ∂μ) ^ 2 ≤ 32 / 11011 * degreeMass g 4 := by
  intro a z L g
  let q := fun (i : Fin 6) (ξ : 𝕊) => ⟪(ξ : 𝔼), e i.castSucc⟫ * z ξ * (z ξ ^ 2 - 3 / 11)
  let w := fun (i : Fin 7) (ξ : 𝕊) => (⟪g ξ, f i⟫ : ℝ)
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := (contDiffOn_homExt_inner_left a).smul hu.contDiffOn
  have cz : Continuous z := continuous_subtype_val.inner continuous_const
  have cq (i) : Continuous (q i) :=
    ((continuous_subtype_val.inner continuous_const).mul cz).mul ((cz.pow 2).sub continuous_const)
  have cw (i) : Continuous (w i) :=
    (continuous_sphere_restrict hg.continuousOn).inner continuous_const
  have hq : (∑ i, ∫ ξ, q i ξ ^ 2 ∂μ) = 32 / 11011 := by
    rw [← integral_finsetSum univ (f := fun i ξ => q i ξ ^ 2)
      (fun i _ => integrable_sphere_of_continuous 6 _ ((cq i).pow 2))]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ξ => ?_)) (self_wh_fourth_norm a ha)
    have hn := e.sum_sq_inner_left (ξ : 𝔼)
    rw [Fin.sum_univ_castSucc, mem_sphere_zero_iff_norm.mp ξ.2, one_pow] at hn
    simp only [q, z, a, mul_pow, ← sum_mul, eq_sub_of_add_eq hn]
  have hL : (∫ ξ, z ξ ^ 2 * (z ξ ^ 2 - 3 / 11) * L ξ ∂μ) =
      ∑ i : Fin 6, ∫ ξ, q i ξ * w i.castSucc ξ ∂μ := by
    rw [← integral_finsetSum univ (f := fun (i : Fin 6) ξ => q i ξ * w i.castSucc ξ)
      (fun i _ => integrable_sphere_of_continuous 6 _ ((cq i).mul (cw i.castSucc)))]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [L, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [q, z, w, g]
    rw [real_inner_smul_left]
    ring
  have hw : (∑ i, ‖harmonicProj 6 4 (w i)‖ ^ 2) = degreeMass g 4 := by
    simpa only [harmonicComponentSq_eq_normSq, degreeMass, w] using
      sum_harmonicComponentSq_basis (d := 6) 4 hg f
  rw [hL, ← hw, Fin.sum_univ_castSucc (n := 6)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 32 / 11011))
  rw [← hq]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => integral_nonneg fun _ => sq_nonneg _) (fun i _ => sq_nonneg _) fun i _ => ?_
  obtain ⟨Q, hQ, he⟩ := self_wh_fourth ha (e.norm_eq_one i.castSucc)
    (e.orthonormal.2 (Fin.castSucc_ne_last i).symm)
  exact wh_test_component (cw i.castSucc) hQ he

end HarmonicMap
