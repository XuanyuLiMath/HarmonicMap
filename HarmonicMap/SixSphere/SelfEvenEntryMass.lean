module

public import HarmonicMap.SixSphere.SelfEvenEntry
import HarmonicMap.Sphere.DirStep
import HarmonicMap.SixSphere.SelfRotationZero
import HarmonicMap.Analysis.QuadraticLadder

/-!
# Quadratic row masses and diagonal multiplication

III.3C.2, `main.tex` lines 12469–12533. The row norms are given by
the first lowering. Polarization then gives the multiplier formula
also for two different quadratics.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The squared mass of a single lowered row of the quadratic matrix. -/
theorem self_even_entry_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (i : Fin 7) :
    ‖dirStep 6 1 (e i) φ‖ ^ 2 = 2 / 9 * ∑ j, selfEvenEntry e φ i j ^ 2 := by
  have h := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e i) φ)).1
  simp only [fun j => (self_even_entry e hφ i j).2, ← mul_sum] at h
  push_cast at h
  linarith only [h]

/-- The matrix normalization makes its squared Frobenius norm the round mass. -/
theorem self_even_entry_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    (∑ i, ∑ j, selfEvenEntry e φ i j ^ 2) = ‖φ‖ ^ 2 := by
  have h := (sum_normSq_dirStep e 1 hφ).1
  simp only [self_even_entry_row e hφ, ← mul_sum] at h
  push_cast at h
  linarith only [h]

private theorem even_scale_multiplier {x y z : ℝ}
    (h : (2 * 1 + 6 + 3) * x = y + (4 * 1 + 2 * 6 + 2) * (2 / 9 * z)) :
    11 * x = y + 4 * z := by linarith only [h]

/-- The quadratic expectation for arbitrary diagonal weights. -/
theorem self_even_expectation (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (c : Fin 7 → ℝ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    11 * ⟪quadraticOp (fun i => sphereMul 6 (e i)) c φ, φ⟫ =
      (∑ i, c i) * ‖φ‖ ^ 2 + 4 * ∑ i, c i * ∑ j, selfEvenEntry e φ i j ^ 2 := by
  have h := inner_quadraticOp_self (d := 6)
    (fun i => sphere_harmonicLadder (d := 6) (e := e i) (e.norm_eq_one i)) c 1 hφ
  have hstep (i) :
      c i * ‖(sphericalHarmonic 6 1).starProjection (sphereMul 6 (e i) φ)‖ ^ 2 =
        2 / 9 * (c i * ∑ j, selfEvenEntry e φ i j ^ 2) := by
    change c i * ‖dirStep 6 1 (e i) φ‖ ^ 2 = _
    rw [self_even_entry_row e hφ, mul_left_comm]
  rw [sum_congr rfl (fun i _ => hstep i), ← mul_sum] at h
  push_cast at h
  exact even_scale_multiplier h

/-- The trace-free multiplier on the diagonal in (3C.1). -/
theorem self_even_multiplier (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) c φ, φ⟫ =
      4 / 11 * ∑ i, c i * ∑ j, selfEvenEntry e φ i j ^ 2 := by
  have h := self_even_expectation e c hφ
  rw [hc, zero_mul, zero_add] at h
  linarith only [h]

end HarmonicMap
