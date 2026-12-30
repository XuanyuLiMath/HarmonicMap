module

public import HarmonicMap.SixSphere.SelfHTModeRotation
public import HarmonicMap.SixSphere.SelfHTContraction
public import HarmonicMap.SixSphere.SelfHTContractionMean
public import HarmonicMap.SixSphere.SelfHTContractionSum
public import HarmonicMap.SixSphere.SelfModeNormalized
public import HarmonicMap.SixSphere.SelfModeZero
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.NormNum

/-!
# The retained angular squares of (W7)

III.5B.1 of `main.tex`. Use (2C.1) on the entire vector field. The constant
trace of degree one is removed once as the scalar mean.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem ht_parseval {B : 𝔽 → 𝔽} (hB : Continuous fun η : 𝕋 => B η) :
    HasSum (fun i => ∑ k, ‖harmonicProj 5 i (fun η => B η k)‖ ^ 2)
      (∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) := by
  have hm (k : Fin 6) : MemLp (fun η : 𝕋 => B η k) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hB)
  simp_rw [EuclideanSpace.real_norm_sq_eq (B _)]
  rw [integral_finsetSum _ fun k _ => (hm k).integrable_sq]
  refine hasSum_sum (s := univ) fun k _ => ?_
  have hs := hasSum_inner_starProjection ((hm k).toLp _) ((hm k).toLp _)
  simpa only [← harmonicProj_of_ae_eq (hm k).coeFn_toLp.symm, real_inner_self_eq_norm_sq,
    norm_sq_toLp_eq_integral (hm k), Real.norm_eq_abs, sq_abs] using hs

private theorem ht_constant_mass {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 0) :
    ‖(selfModeU 0)⁻¹ • ∑ k, degreeStep 5 1 k (b k)‖ ^ 2 ≤ ∑ k, ‖b k‖ ^ 2 := by
  have h : (selfModeU 0) ^ 2 = 1 / 6 := by
    unfold selfModeU
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, h, (self_mode_zero hb).2.2.2]
  norm_num

/-- The first three coupled squares and the tangential remainders at one and two. -/
theorem self_ht_contract {B : 𝔽 → 𝔽} (hB : Continuous fun η : 𝕋 => B η) :
    let b := fun i k => harmonicProj 5 i (fun η : 𝕋 => B η k)
    let M := fun i => ∑ k, ‖b i k‖ ^ 2
    let A := fun i => (selfModeU i)⁻¹ • ∑ k, degreeStep 5 (i + 1) k (b i k)
    let L : ℕ → 𝓛 := fun i => match i with
      | 0 => 0
      | j + 1 => (selfModeV (j + 1))⁻¹ • ∑ k, degreeStep 5 j k (b (j + 1) k)
    let N := fun i => M i - ‖A i‖ ^ 2 - ‖L i‖ ^ 2
    let S := fun i => ‖selfModeV (i + 2) • A i - selfModeU i • L (i + 2)‖ ^ 2
    N 1 + N 2 + S 0 + S 1 + S 2 ≤
      (∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) - ∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ ^ 2 ∂σ := by
  intro b M A L N S
  let C := fun i => ‖selfModeU i • A i + selfModeV (i + 2) • L (i + 2)‖ ^ 2
  have h₀ : L 0 = 0 := rfl
  have hb (i k) : b i k ∈ sphericalHarmonic 5 i := harmonicProj_mem _ _ _
  have hm (i) : ‖A i‖ ^ 2 + ‖L i‖ ^ 2 ≤ M i := by
    cases i with
    | zero =>
      rw [h₀, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact ht_constant_mass (hb 0)
    | succ i => exact self_ht_mode_mass i (hb _)
  have hg : HasSum C ((∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ ^ 2 ∂σ) - ‖L 1‖ ^ 2) := by
    have hv : selfModeV 1 = 1 := by norm_num [selfModeV]
    have h : ‖L 1‖ ^ 2 = (∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ ∂σ) ^ 2 := by
      change ‖(selfModeV 1)⁻¹ • ∑ k, degreeStep 5 0 k (b 1 k)‖ ^ 2 = _
      rw [hv, inv_one, one_smul]
      exact self_ht_contraction_mean hB
    rw [h]
    exact self_mode_normalized hB
  exact self_ht_contraction_sum (A := fun i => ‖A i‖ ^ 2) (L := fun i => ‖L i‖ ^ 2)
    (S := S) (ht_parseval hB) hg (by simp [h₀]) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hm
    (fun i => self_ht_contraction i (A i) (L (i + 2)))

end HarmonicMap
