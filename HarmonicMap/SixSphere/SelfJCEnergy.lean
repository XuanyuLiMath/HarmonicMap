module

public import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.Link.ArrayCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Component energy after subtracting five times the variance

III.2B.2, `main.tex` lines 11034–11042. Keep the exact first harmonic
of the component. In higher degrees the weights are nonnegative, so
each component mass is bounded by the full mass in the same degree.
-/

open Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The energy remainder in (JC) in an arbitrary unit target direction. -/
theorem self_jc_energy {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (b : 𝔼) (hb : ‖b‖ = 1) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    (∫ ξ : 𝕊, gradNormSq (homExt y) ξ ∂μ) -
        5 * ((∫ ξ : 𝕊, y ξ ^ 2 ∂μ) - (∫ ξ : 𝕊, y ξ ∂μ) ^ 2) ≤
      linkEnergy u - 6 + 5 * ‖sphereAverage u‖ ^ 2 + (1 - firstHarmonicMass u) +
        ‖(firstHarmonic u).adjoint b‖ ^ 2 / 7 := by
  intro y
  have hv : Orthonormal ℝ (({0} : Set (Fin 7)).domRestrict fun _ => b) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain rfl : i = 0 := hi
    obtain rfl : j = 0 := hj
    simp [Set.domRestrict_apply, hb]
  obtain ⟨f, hf⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hf₀ : f 0 = b := hf 0 rfl
  have hm (j : ℕ) : harmonicComponentSq 6 j y ≤ degreeMass u j := by
    rw [degreeMass, ← sum_harmonicComponentSq_basis j hu.contDiffOn f]
    unfold y
    rw [← hf₀]
    exact Finset.single_le_sum (f := fun i => harmonicComponentSq 6 j (fun ξ => ⟪u ξ, f i⟫))
      (fun _ _ => harmonicComponentSq_nonneg _ _ _) (Finset.mem_univ 0)
  obtain ⟨hL, hE, h₀, h₁, -⟩ := degreeMass_sums hu
  have h : HasSum (fun j => (sphericalEigenvalue 6 j - 5) * degreeMass u j)
      (linkEnergy u - 5) := by
    have hs := hE.sub (hL.mul_left 5)
    rw [mul_one] at hs
    exact hs.congr_fun fun j => by ring
  have ht := (hasSum_nat_add_iff' 2).mpr h
  rw [Finset.sum_range_succ, Finset.sum_range_one, h₀, h₁,
    show sphericalEigenvalue 6 0 = 0 by norm_num [sphericalEigenvalue],
    show sphericalEigenvalue 6 1 = 6 by norm_num [sphericalEigenvalue]] at ht
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  obtain ⟨hl, he⟩ := hasSum_degree_tail hy
  have hle := hasSum_le (fun j => by
      have hj : 0 ≤ sphericalEigenvalue 6 (j + 2) - 5 := by
        simp only [sphericalEigenvalue]
        push_cast
        nlinarith only [Nat.cast_nonneg (α := ℝ) j]
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_left (hm _) hj)
    (he.sub (hl.mul_left 5)) ht
  have h₁y : harmonicComponentSq 6 1 y = ‖(firstHarmonic u).adjoint b‖ ^ 2 / 7 := by
    simpa only [Nat.cast_ofNat, show (6 + 1 : ℝ) = 7 by norm_num] using
      (harmonicComponentSq_inner hu.contDiffOn b).2
  rw [harmonicComponentSq_zero hy, h₁y] at hle
  push_cast at hle
  linarith only [hle]

end HarmonicMap
