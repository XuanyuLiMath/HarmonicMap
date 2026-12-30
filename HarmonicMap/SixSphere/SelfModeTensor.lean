module

public import HarmonicMap.SixSphere.SelfModeLinear
public import Mathlib.LinearAlgebra.Matrix.Trace
import HarmonicMap.SixSphere.SelfModeRaising
import HarmonicMap.Sphere.DirStepSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Matrix representative of a quadratic angular harmonic

III.2C.1, `main.tex` lines 11249–11276. The six first derivatives determine
the rows. Commuting the next derivatives gives symmetry, their sum gives
the trace, and contracting the first derivatives recovers the polynomial.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem tensor_entries {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 2)
    {r : Fin 6 → 𝔽} (hr : ∀ k, ⇑(degreeStep 5 1 k φ) =ᵐ[σ] fun η => ⟪(η : 𝔽), r k⟫) :
    (∀ i j, r i j = r j i) ∧ (∑ i, r i i) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 6) ℝ
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp _
  let X := fun i j => dirStep 5 0 (e j) (dirStep 5 1 (e i) φ)
  have hx (i j : Fin 6) : r i j = 6 * ⟪X i j, one⟫ := by
    have ha : ⟪X i j, one⟫ = r i j / 6 := by
      simp only [X, e, EuclideanSpace.basisFun_apply, dirStep_single]
      exact self_mode_linear_constant (hr i) j
    rw [ha]
    ring
  constructor
  · intro i j
    have he : X i j = X j i := dirStep_second_comm (l := 0) (e j) (e i) hφ
    rw [hx i j, hx j i, he]
  · have h : ∑ i, X i i = 0 := sum_dirStep_second (l := 0) e hφ
    simp_rw [hx, ← mul_sum, ← sum_inner, h, inner_zero_left, mul_zero]

private theorem tensor_contraction {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 2)
    {r : Fin 6 → 𝔽} (hr : ∀ k, ⇑(degreeStep 5 1 k φ) =ᵐ[σ] fun η => ⟪(η : 𝔽), r k⟫) :
    ⇑φ =ᵐ[σ] fun η => 4 * ∑ k, ⟪(η : 𝔽), r k⟫ * (η : 𝔽) k := by
  let f := fun k : Fin 6 => sphereMul 5 (EuclideanSpace.single k 1) (degreeStep 5 1 k φ)
  have hs : ∑ k, f k = (1 / 4 : ℝ) • φ := by
    have h := self_mode_raising 1 hφ
    norm_num at h
    exact h
  have he (k : Fin 6) : ⇑(f k) =ᵐ[σ] fun η => ⟪(η : 𝔽), r k⟫ * (η : 𝔽) k := by
    filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single k 1) (degreeStep 5 1 k φ),
      hr k] with η h₁ h₂
    simp only [f, h₁, h₂, EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm]
  have ht := Lp.coeFn_fun_finsetSum univ f
  rw [hs] at ht
  filter_upwards [ht, Lp.coeFn_smul (1 / 4 : ℝ) φ, ae_all_iff.mpr he] with η h₁ h₂ h₃
  simp only [h₂, Pi.smul_apply, smul_eq_mul, h₃] at h₁
  linarith only [h₁]

/-- Every second angular harmonic has a normalized symmetric trace-free matrix. -/
theorem self_mode_tensor {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 2) :
    ∃ T : 𝕄, Tᵀ = T ∧ T.trace = 0 ∧
      ⇑φ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ := by
  choose r hr _ using fun k => self_mode_linear (degreeStep_mem 1 k φ)
  obtain ⟨hs, ht⟩ := tensor_entries hφ hr
  let W := Matrix.of fun i j => r i j
  have hw : Wᵀ = W := by
    ext i j
    exact hs j i
  have ht' : W.trace = 0 := ht
  refine ⟨(4 / Real.sqrt 24 : ℝ) • W, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_smul, hw]
  · rw [Matrix.trace_smul, ht', smul_zero]
  refine (tensor_contraction hφ hr).trans (Filter.Eventually.of_forall fun η => ?_)
  have he : ⟪(η : 𝔽), Matrix.toEuclideanLin W η⟫ =
      ∑ k, ⟪(η : 𝔽), r k⟫ * (η : 𝔽) k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  rw [map_smul]
  change 4 * (∑ k, ⟪(η : 𝔽), r k⟫ * (η : 𝔽) k) =
    Real.sqrt 24 * ⟪(η : 𝔽), (4 / Real.sqrt 24) • Matrix.toEuclideanLin W η⟫
  rw [real_inner_smul_right, he]
  field_simp

end HarmonicMap
