module

public import HarmonicMap.SixSphere.SelfMomentNineAction
import HarmonicMap.Sphere.SphereMul

/-!
# Almost everywhere formula for the adjacent-degree multiplier

III.3E.5, `main.tex` lines 13373–13394. Evaluate all seven
rows on the same full-measure set. The weak row is scalar.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem moment_nine_scalar (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (t : Fin 6 → ℝ) (u : 𝓛) :
    ⇑(∑ i : Fin 6, (8 * t i) • sphereMul 6 (e i.castSucc) u) =ᵐ[μ]
      fun ξ => 8 * (∑ i : Fin 6, ⟪(ξ : 𝔼), e i.castSucc⟫ * t i) * u ξ := by
  rw [← self_moment_lift_mul e (fun i => 8 * t i) u]
  filter_upwards [coeFn_sphereMul 6 (selfMomentLift e (fun i => 8 * t i)) u] with ξ h
  rw [h]
  congr 1
  simp only [selfMomentLift, inner_sum, real_inner_smul_right, mul_sum, mul_assoc,
    mul_comm (t _) _]

/-- Evaluate the strong and weak rows simultaneously. -/
theorem self_moment_nine_apply (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (g : ℝ) (t : Fin 6 → ℝ) (U : Fin 7 → 𝓛) :
    ∀ᵐ (ξ : sphere (0 : 𝔼) 1) ∂μ,
      let z := fun i : Fin 6 => ⟪(ξ : 𝔼), e i.castSucc⟫
      let y := fun i : Fin 6 => U i.castSucc ξ
      let T := ∑ i, t i * y i
      let Z := ∑ i, z i * y i
      let c := ∑ i, z i * t i
      (∀ i : Fin 6, selfMomentAction e g t U i.castSucc ξ =
        g * (z i * T - t i * Z) + 8 * c * y i) ∧
      selfMomentAction e g t U (Fin.last 6) ξ = 8 * c * U (Fin.last 6) ξ := by
  let p := ∑ i : Fin 6, t i • U i.castSucc
  let q := ∑ i : Fin 6, sphereMul 6 (e i.castSucc) (U i.castSucc)
  have hp : ⇑p =ᵐ[μ] fun ξ => ∑ i : Fin 6, t i * U i.castSucc ξ := by
    filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i : Fin 6 => t i • U i.castSucc),
      ae_all_iff.mpr fun i : Fin 6 => Lp.coeFn_smul (t i) (U i.castSucc)] with ξ h hs
    rw [show p ξ = _ from h]
    exact sum_congr rfl fun i _ => hs i
  have hq : ⇑q =ᵐ[μ] fun ξ => ∑ i : Fin 6, ⟪(ξ : 𝔼), e i.castSucc⟫ * U i.castSucc ξ := by
    filter_upwards [Lp.coeFn_fun_finsetSum univ
      (fun i : Fin 6 => sphereMul 6 (e i.castSucc) (U i.castSucc)),
      ae_all_iff.mpr fun i : Fin 6 => coeFn_sphereMul 6 (e i.castSucc) (U i.castSucc)]
        with ξ h hs
    rw [show q ξ = _ from h]
    exact sum_congr rfl fun i _ => hs i
  have hr (i : Fin 6) : ⇑(selfMomentAction e g t U i.castSucc) =ᵐ[μ] fun ξ =>
      g * (⟪(ξ : 𝔼), e i.castSucc⟫ * p ξ - t i * q ξ) +
      8 * (∑ j : Fin 6, ⟪(ξ : 𝔼), e j.castSucc⟫ * t j) * U i.castSucc ξ := by
    let A := ∑ j : Fin 6, (8 * t j) • sphereMul 6 (e j.castSucc) (U i.castSucc)
    let B := sphereMul 6 (e i.castSucc) p - t i • q
    simp only [selfMomentAction, Fin.lastCases_castSucc]
    filter_upwards [Lp.coeFn_add (g • B) A, Lp.coeFn_smul g B,
      Lp.coeFn_sub (sphereMul 6 (e i.castSucc) p) (t i • q),
      coeFn_sphereMul 6 (e i.castSucc) p, Lp.coeFn_smul (t i) q,
      moment_nine_scalar e t (U i.castSucc)] with ξ ha hb hc hd he hf
    change (g • B + A) ξ = _
    rw [ha, Pi.add_apply, hb, Pi.smul_apply, smul_eq_mul]
    unfold B A
    rw [hc, Pi.sub_apply, hd, he, Pi.smul_apply, smul_eq_mul, hf]
  filter_upwards [hp, hq, ae_all_iff.mpr hr, moment_nine_scalar e t (U (Fin.last 6))]
    with ξ h₁ h₂ h₃ h₄
  refine ⟨fun i => ?_, ?_⟩
  · rw [h₃ i, h₁, h₂]
  · simp only [selfMomentAction, Fin.lastCases_last]
    exact h₄

end HarmonicMap
