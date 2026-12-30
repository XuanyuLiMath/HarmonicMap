module

public import HarmonicMap.Defs.SelfAK
public import HarmonicMap.SixSphere.SelfAKShift
public import HarmonicMap.SixSphere.SelfAKLower
public import HarmonicMap.SixSphere.SelfAKEvenExpand
public import HarmonicMap.SixSphere.SelfAxesCubic
public import HarmonicMap.SixSphere.SelfAxesCoordinate
public import HarmonicMap.SixSphere.SelfAxesIsometry
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# The lowering projection at degree three

III.5A.1 of `main.tex`. The lowering cubic preserves Frobenius pairings on the
symmetric trace-free matrices.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- A vector of harmonic projections represents an L² field. -/
theorem self_ak_degree_mem (F : 𝔽 → 𝔽) (j : ℕ) : MemLp (degreePart 5 j F) 2 σ :=
  memLp_piLp_iff.mpr fun k => Lp.memLp (harmonicProj 5 j (fun η : 𝕋 => F η k))

/-- Lowering cubics are continuous, including when the matrix vanishes. -/
theorem self_ak_lower_mem (T : 𝕄) : MemLp (fun η : 𝕋 => selfAKLower T η) 2 σ := by
  have : CompactSpace 𝕋 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have c : Continuous (selfAKLower T) := (self_axes_tests_continuous T).1
  exact (c.comp continuous_subtype_val).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Addition commutes with the lowering cubic. -/
theorem self_ak_lower_add (A B : 𝕄) (w : 𝔽) :
    selfAKLower (A + B) w = selfAKLower A w + selfAKLower B w := by
  simp only [selfAKLower, map_add, LinearMap.add_apply, inner_add_right]
  module

/-- Polarization of the lowering isometry. -/
theorem self_ak_lower_pair (A B : 𝕄) (ha : Aᵀ = A) (ha₀ : A.trace = 0)
    (hb : Bᵀ = B) (hb₀ : B.trace = 0) :
    (∫ η : 𝕋, ⟪selfAKLower A η, selfAKLower B η⟫ ∂σ) = (A * Bᵀ).trace := by
  let U := selfAKLower A
  let V := selfAKLower B
  have cu : Continuous U := (self_axes_tests_continuous A).1
  have cv : Continuous V := (self_axes_tests_continuous B).1
  have hu : degreePart 5 3 U =ᵐ[σ] fun η => U η := self_axes_cubic A ha ha₀
  have hv : degreePart 5 3 V =ᵐ[σ] fun η => V η := self_axes_cubic B hb hb₀
  have he := self_ak_lower_square U V cu cv hv 1
  have e₁ : (∫ η : 𝕋, ‖degreePart 5 3 U η‖ ^ 2 ∂σ) = ‖A‖ ^ 2 := by
    have h : (∫ η : 𝕋, ‖U η‖ ^ 2 ∂σ) = ‖A‖ ^ 2 := (self_axes_isometry A ha ha₀).2
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hu] with η hη
    rw [hη]
  have e₂ : (∫ η : 𝕋, ‖V η‖ ^ 2 ∂σ) = ‖B‖ ^ 2 := (self_axes_isometry B hb hb₀).2
  have h₁ : (A + B)ᵀ = A + B := by rw [transpose_add, ha, hb]
  have h₂ : (A + B).trace = 0 := by rw [trace_add, ha₀, hb₀, add_zero]
  have e₃ : (∫ η : 𝕋, ‖degreePart 5 3 U η + (1 : ℝ) • V η‖ ^ 2 ∂σ) = ‖A + B‖ ^ 2 := by
    have h : (∫ η : 𝕋, ‖selfAKLower (A + B) η‖ ^ 2 ∂σ) = ‖A + B‖ ^ 2 :=
      (self_axes_isometry _ h₁ h₂).2
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hu] with η hη
    simp only [hη, one_smul, self_ak_lower_add, U, V]
  rw [e₁, e₂, e₃, self_ak_restore] at he
  change (∫ η : 𝕋, ⟪U η, V η⟫ ∂σ) = _
  linarith only [he]

end HarmonicMap
