module

public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfCylExtend
import HarmonicMap.SixSphere.SelfCylInner
import HarmonicMap.SixSphere.SelfAngularPoles

/-!
# Low height moments of the first angular mode

III.4F.2, `main.tex` lines 15677–15763. Multiplication of an angular
linear harmonic by the radius and the nth power of height gives a
round test of degree at most n + 1. Higher round harmonics annihilate it.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The first angular profile has zero pairing with every lower radius-weighted monomial. -/
theorem self_wh_one_test {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛}
    {U : ℝ → 𝓗} {j n : ℕ} (hj : n + 1 < j) (hp : φ ∈ sphericalHarmonic 6 j)
    (hu : selfCylProfile e φ U) {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 1) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (t ^ n * Real.sqrt (1 - t ^ 2)) * ⟪U t, v⟫ ∂ν) = 0 := by
  intro a ν
  obtain ⟨ψ, hψ, hw⟩ := self_cyl_extend_atom e n hv
  have h : ⟪φ, ψ⟫ = (0 : ℝ) := by
    clear hw
    unfold selfCylRound at hψ
    induction hψ using Submodule.span_induction with
    | mem w h =>
      obtain ⟨i, hi, hi'⟩ := h
      exact sphericalHarmonic_orthogonalFamily 6 (hi.trans_lt hj).ne' ⟨φ, hp⟩ ⟨w, hi'⟩
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  refine Eq.trans ?_ ((self_cyl_profile_inner hu hw).symm.trans h)
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
  have ht' : t ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
  rw [selfCylAtom, ite_eq_left ht', pow_one, real_inner_smul_right]

end HarmonicMap
