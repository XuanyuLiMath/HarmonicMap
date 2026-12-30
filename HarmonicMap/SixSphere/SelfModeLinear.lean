module

public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.Sphere.Measure
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The first angular harmonic and its degree-two step

III.2C.1, `main.tex` lines 11249–11268. The representing vector here
includes the factor √6 in the isometric coordinates. The mean of its
product with a coordinate is the corresponding vector entry divided by six.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

/-- A first harmonic on the angular five-sphere is represented by a linear form. -/
theorem self_mode_linear {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 1) :
    ∃ a : 𝔽, (⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), a⟫) ∧ ‖a‖ ^ 2 = 6 * ‖φ‖ ^ 2 := by
  obtain ⟨P, hP, -, hq⟩ := exists_harmonicPoly_of_mem hφ
  obtain ⟨a, ha⟩ := evalPoly_homogeneous_one_linear 5 P hP
  have he : ⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), a⟫ :=
    hq.trans (Filter.Eventually.of_forall fun η => ha η)
  refine ⟨a, he, ?_⟩
  rw [← real_inner_self_eq_norm_sq φ, inner_eq_integral_of_aeeq _ _ he he,
    sphere_inner_moment, real_inner_self_eq_norm_sq, Nat.cast_ofNat]
  ring

/-- Pair the lower part of a linear form times a coordinate against the unit constant. -/
theorem self_mode_linear_constant {φ : 𝓛} {a : 𝔽}
    (h : ⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), a⟫) (k : Fin 6) :
    let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕋 => (1 : ℝ))
    ⟪degreeStep 5 0 k φ, one⟫ = a k / 6 := by
  intro one
  let e : 𝔽 := EuclideanSpace.single k 1
  have hone : ⇑one =ᵐ[σ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 5 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  have hm : ⇑(sphereMul 5 e φ) =ᵐ[σ] fun η =>
      ⟪(η : 𝔽), e⟫ * ⟪(η : 𝔽), a⟫ := by
    filter_upwards [coeFn_sphereMul 5 e φ, h] with η h₁ h₂
    rw [h₁, h₂]
  rw [inner_degreeStep_left k φ h₀, ← sphereMul_symm, inner_eq_integral_of_aeeq _ _ hm hone]
  simp only [mul_one, sphere_inner_moment, e, EuclideanSpace.inner_single_left, conj_trivial,
    one_mul, Nat.cast_ofNat, show (5 : ℝ) + 1 = 6 by norm_num]

/-- Raising a linear form to degree two subtracts exactly the constant mode. -/
theorem self_mode_linear_step {φ : 𝓛} {a : 𝔽}
    (h : ⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), a⟫) (k : Fin 6) :
    ⇑(degreeStep 5 2 k φ) =ᵐ[σ] fun η =>
      (η : 𝔽) k * ⟪(η : 𝔽), a⟫ - a k / 6 := by
  have hφ : φ ∈ sphericalHarmonic 5 1 := by
    rw [sphericalHarmonic_one_eq]
    exact Submodule.subset_span ⟨a, h⟩
  let e : 𝔽 := EuclideanSpace.single k 1
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕋 => (1 : ℝ))
  have hone : ⇑one =ᵐ[σ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have hm : ⇑(sphereMul 5 e φ) =ᵐ[σ] fun η =>
      ⟪(η : 𝔽), e⟫ * ⟪(η : 𝔽), a⟫ := by
    filter_upwards [coeFn_sphereMul 5 e φ, h] with η h₁ h₂
    rw [h₁, h₂]
  have hp : ⟪degreeStep 5 0 k φ, one⟫ = a k / 6 := self_mode_linear_constant h k
  have hd := degreeStep_mem (d := 5) 0 k φ
  rw [sphericalHarmonic_zero_eq] at hd
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • one = degreeStep 5 0 k φ := Submodule.mem_span_singleton.mp hd
  have hn : ⟪one, one⟫ = (1 : ℝ) := by
    rw [inner_eq_integral_of_aeeq _ _ hone hone]
    simp
  rw [← hc, real_inner_smul_left, hn, mul_one] at hp
  have hs : degreeStep 5 2 k φ = sphereMul 5 e φ - degreeStep 5 0 k φ :=
    eq_sub_of_add_eq (sphereMul_eq_dirStep_add (l := 0) e hφ).1.symm
  rw [hs, ← hc]
  filter_upwards [Lp.coeFn_sub (sphereMul 5 e φ) (c • one), hm,
    Lp.coeFn_smul c one, hone] with η hsub hmul hsmul hη
  rw [hsub, Pi.sub_apply, hmul, hsmul, Pi.smul_apply, hη, smul_eq_mul, mul_one, hp]
  simp only [e, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

end HarmonicMap
