module

public import HarmonicMap.Defs.SelfEven
import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.Sphere.DirStepSums
import HarmonicMap.Sphere.SphereMul
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized entries of a round quadratic

III.3A.1 and III.3C.2, `main.tex` lines 11811–11816 and 12495–12514.
Pairing two lowering steps with the unit constant recovers the second
moment. The zero trace follows by summing the two equal directions.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem even_entry_inner (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (i j : Fin 7) :
    let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
    selfEvenEntry e φ i j =
      Real.sqrt (63 / 2) * ⟪dirStep 6 0 (e j) (dirStep 6 1 (e i) φ), one⟫ := by
  intro one
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  have hae : ⇑(sphereMul 6 (e i) (sphereMul 6 (e j) one)) =ᵐ[μ] fun ξ =>
      ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ := by
    filter_upwards [coeFn_sphereMul 6 (e i) (sphereMul 6 (e j) one),
      coeFn_sphereMul 6 (e j) one, hone] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃, mul_one]
  unfold selfEvenEntry
  rw [real_inner_comm one (dirStep 6 0 (e j) (dirStep 6 1 (e i) φ)),
    ← self_rotation_lower_pair (j := 0) (e j) (e i) h₀ hφ,
    inner_eq_integral_of_aeeq _ _ hae Filter.EventuallyEq.rfl]

/-- Two downward steps recover the constant normalized matrix entry and its mass. -/
theorem self_even_entry (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (i j : Fin 7) :
    let z := dirStep 6 0 (e j) (dirStep 6 1 (e i) φ)
    (⇑z =ᵐ[μ] fun _ => selfEvenEntry e φ i j / Real.sqrt (63 / 2)) ∧
      ‖z‖ ^ 2 = 2 / 63 * selfEvenEntry e φ i j ^ 2 := by
  intro z
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have hz : z ∈ sphericalHarmonic 6 0 := dirStep_mem _ _ _
  rw [sphericalHarmonic_zero_eq] at hz
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • one = z := Submodule.mem_span_singleton.mp hz
  have he : ⇑z =ᵐ[μ] fun _ => c := by
    rw [← hc]
    filter_upwards [Lp.coeFn_smul c one, hone] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, mul_one]
  have ht : selfEvenEntry e φ i j = Real.sqrt (63 / 2) * c := by
    have h : selfEvenEntry e φ i j = Real.sqrt (63 / 2) * ⟪z, one⟫ :=
      even_entry_inner e hφ i j
    rw [h, inner_eq_integral_of_aeeq _ _ he hone]
    simp
  have hn : ‖z‖ ^ 2 = c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
    simp [sq]
  rw [ht, mul_div_cancel_left₀ _ (by positivity : Real.sqrt (63 / 2) ≠ 0)]
  refine ⟨he, ?_⟩
  rw [hn, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Symmetry of the second moments, independent of harmonic degree. -/
theorem self_even_entry_symm (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (φ : 𝓛) (i j : Fin 7) : selfEvenEntry e φ i j = selfEvenEntry e φ j i := by
  unfold selfEvenEntry
  refine congrArg (Real.sqrt (63 / 2) * ·) (integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun ξ =>
    congrArg (· * φ ξ) (mul_comm ⟪(ξ : 𝔼), e i⟫ ⟪(ξ : 𝔼), e j⟫)

/-- The normalized matrix of a degree-two harmonic is trace-free. -/
theorem self_even_entry_trace (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) : (∑ i, selfEvenEntry e φ i i) = 0 := by
  simp_rw [fun i => even_entry_inner e hφ i i]
  rw [← mul_sum, ← sum_inner, sum_dirStep_second (l := 0) e hφ, inner_zero_left, mul_zero]

end HarmonicMap
