module

public import HarmonicMap.Sphere.DirStepSums
public import Mathlib.Basic.Real.Basic
import HarmonicMap.SixSphere.SelfMultiplierRows
import HarmonicMap.SixSphere.SelfMultiplierSlices
import Mathlib.Tactic.LinearCombination

/-!
# Slice fractions of a quadratic harmonic

III.2C.2, `main.tex` lines 11309–11331. Two lowering steps give a symmetric
trace-free matrix of constants. Its squared row norms are proportional to
the squared norms of the first lowering steps in the same frame.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



private theorem constant_sq {x : 𝓛} (hx : x ∈ sphericalHarmonic 5 0) :
    let one : 𝓛 := (memLp_const (1 : ℝ)).toLp _
    ⟪x, one⟫ ^ 2 = ‖x‖ ^ 2 := by
  intro one
  have hone : ⇑one =ᵐ[sphereMeasure 𝔽] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have hn : ‖one‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hone hone]
    simp
  rw [sphericalHarmonic_zero_eq] at hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • one = x := Submodule.mem_span_singleton.mp hx
  simp only [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hn, mul_one]

/-- The degree-two slice fractions have squared sum at most seven tenths. -/
theorem self_multiplier_quadratic (e : OrthonormalBasis (Fin 6) ℝ 𝔽)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 2) (hne : φ ≠ 0) :
    let ρ := fun k => 8 * ‖dirStep 5 1 (e k) φ‖ ^ 2 / (2 * ‖φ‖ ^ 2)
    ∑ k, ρ k ^ 2 ≤ 0.7 := by
  intro ρ
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp _
  let W : Matrix (Fin 6) (Fin 6) ℝ :=
    fun i j => ⟪dirStep 5 0 (e j) (dirStep 5 1 (e i) φ), one⟫
  have hs : W.transpose = W := by
    ext i j
    exact congrArg (fun z : 𝓛 => ⟪z, one⟫) (dirStep_second_comm (l := 0) (e i) (e j) hφ)
  have ht : W.trace = 0 := by
    change ∑ i, ⟪dirStep 5 0 (e i) (dirStep 5 1 (e i) φ), one⟫ = 0
    rw [← sum_inner, sum_dirStep_second (l := 0) e hφ, inner_zero_left]
  let c := 24 / ‖φ‖ ^ 2
  have hr (k) : ρ k = c * ∑ j, W k j ^ 2 := by
    have he (j) : W k j ^ 2 = ‖dirStep 5 0 (e j) (dirStep 5 1 (e k) φ)‖ ^ 2 :=
      constant_sq (dirStep_mem 0 (e j) _)
    have ha := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e k) φ)).1
    norm_num at ha
    unfold ρ c
    simp_rw [he]
    rw [← ha]
    ring
  have hsum : (∑ k, ρ k) = 1 := by
    have h := (self_multiplier_fractions e 1 hφ hne).2.1
    norm_num at h
    exact h
  simp_rw [hr, ← mul_sum] at hsum
  simp_rw [hr, mul_pow, ← mul_sum]
  calc
    _ ≤ c ^ 2 * (0.7 * (∑ k, ∑ j, W k j ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (self_multiplier_rows W hs ht) (sq_nonneg _)
    _ = 0.7 * (c * ∑ k, ∑ j, W k j ^ 2) ^ 2 := by ring
    _ = 0.7 := by rw [hsum, one_pow, mul_one]

end HarmonicMap
