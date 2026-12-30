module

public import HarmonicMap.SixSphere.SelfMomentElevenAxial
import HarmonicMap.SixSphere.SelfRELinear
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.Ring

/-!
# Axial lowering on the normalized cubic profile

III.3E.6, `main.tex` lines 13487–13507. Multiplying a
transverse linear coordinate by the last coordinate gives a
pure quadratic. The next product has linear part 1/9 times
the original linear coordinate.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem moment_eleven_mixed (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6)
    {L : 𝓛} (hL : L ∈ sphericalHarmonic 6 1)
    (hl : ⇑L =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i.castSucc⟫) :
    let z := e (Fin.last 6)
    sphereMul 6 z L = dirStep 6 2 z L ∧
      dirStep 6 1 z (sphereMul 6 z L) = (1 / 9 : ℝ) • L := by
  intro z
  constructor
  · have hd : dirStep 6 0 z L = 0 := by
      rw [dirStep, ContinuousLinearMap.comp_apply, Submodule.starProjection_apply_eq_zero_iff,
        Submodule.mem_orthogonal]
      intro φ hφ
      obtain ⟨P, hP, -, hp⟩ := exists_harmonicPoly_of_mem hφ
      obtain ⟨a, ha⟩ := evalPoly_homogeneous_zero_const 6 P hP
      have h : ⇑φ =ᵐ[μ] fun _ => a := hp.trans (Filter.Eventually.of_forall fun ξ => ha ξ)
      have he : ⇑(sphereMul 6 z L) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), z⟫ * ⟪(ξ : 𝔼), e i.castSucc⟫ := by
        filter_upwards [coeFn_sphereMul 6 z L, hl] with ξ hx hξ
        rw [hx, hξ]
      rw [inner_eq_integral_of_aeeq _ _ h he, integral_const_mul, sphere_inner_moment]
      simp only [z, e.inner_eq_ite, ite_eq_right (Fin.castSucc_ne_last i).symm, zero_div,
        mul_zero]
    rw [(sphereMul_eq_dirStep_add (l := 0) z hL).1, hd, add_zero]
  · let w : Fin 7 → ℝ := Fin.lastCases 1 fun _ => 0
    have he := self_re_linear e i.castSucc hL hl w
    simp only [quadraticOp_apply, Fin.sum_univ_castSucc (n := 6), w, Fin.lastCases_castSucc,
      Fin.lastCases_last, zero_smul, one_smul, sum_const_zero, zero_add, mul_zero, add_zero] at he
    exact he

private theorem moment_eleven_value (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6)
    {U : 𝓛} (hu : ⇑U =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    {L : 𝓛} (hl : ⇑L =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i.castSucc⟫) :
    let z := e (Fin.last 6)
    U = Real.sqrt (6237 / 16) •
      (sphereMul 6 z (sphereMul 6 z L) - (1 / 9 : ℝ) • L) := by
  intro z
  let c := Real.sqrt (6237 / 16)
  let Y := sphereMul 6 z L
  change U = c • (sphereMul 6 z Y - (1 / 9 : ℝ) • L)
  refine Lp.ext ?_
  filter_upwards [hu, Lp.coeFn_smul c (sphereMul 6 z Y - (1 / 9 : ℝ) • L),
    Lp.coeFn_sub (sphereMul 6 z Y) ((1 / 9 : ℝ) • L), Lp.coeFn_smul (1 / 9 : ℝ) L,
    coeFn_sphereMul 6 z Y, coeFn_sphereMul 6 z L, hl] with ξ h₃ hs ht hl' ha hb hξ
  rw [h₃, hs, Pi.smul_apply, smul_eq_mul, ht, Pi.sub_apply, hl', Pi.smul_apply,
    smul_eq_mul, ha, show Y ξ = _ from hb, hξ]
  unfold c z
  ring

/-- Returning to the cubic after lowering in the last direction. -/
theorem self_moment_eleven_mixed (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 6)
    {U : 𝓛} (hu : ⇑U =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) :
    let z := e (Fin.last 6)
    dirStep 6 3 z (dirStep 6 2 z U) = (16 / 99 : ℝ) • U := by
  intro z
  obtain ⟨L, hL, hl, -⟩ := exists_linear_mem (d := 6) (e i.castSucc)
  obtain ⟨h₂, h₁⟩ := moment_eleven_mixed e i hL hl
  let Y := sphereMul 6 z L
  have hy : Y ∈ sphericalHarmonic 6 2 := by
    rw [show Y = _ from h₂]
    exact dirStep_mem _ _ _
  have hd : dirStep 6 2 z (dirStep 6 1 z Y) = (1 / 9 : ℝ) • Y := by
    rw [show dirStep 6 1 z Y = _ from h₁, map_smul, ← show Y = _ from h₂]
  let c := Real.sqrt (6237 / 16)
  have hU : U = c • dirStep 6 3 z Y := by
    have h := (sphereMul_eq_dirStep_add (l := 1) z hy).1
    rw [show dirStep 6 1 z Y = _ from h₁] at h
    rw [eq_sub_of_add_eq h.symm]
    exact moment_eleven_value e i hu hl
  rw [hU, map_smul, self_moment_eleven_axial z (e.norm_eq_one _) hy hd, map_smul,
    map_smul, smul_comm c]

end HarmonicMap
