module

public import HarmonicMap.SixSphere.SelfAWDiagonal
import Mathlib.Tactic.Ring

/-!
# Separating three degrees from the angular energy

III.4E.1 of `main.tex`. The first three terms of the positive-degree
series are explicit. The tail of the Dirichlet energy is summable.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The three low terms and the higher series equal the exact potential and gradient cost. -/
theorem self_wj_energy {y : 𝔽 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (A V : ℝ) :
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun n => V + L n * A
    let m := fun i => ‖harmonicProj 5 i (fun η : 𝕋 => y η)‖ ^ 2
    let M := (∫ η : 𝕋, y η ^ 2 ∂σ) - (∫ η : 𝕋, y η ∂σ) ^ 2
    let G := ∫ η : 𝕋, gradNormSq (homExt y) η ∂σ
    Summable (fun n : ℕ => ((n : ℝ) + 4) * (n + 8) * m (n + 4)) ∧
      W 1 * m 1 + W 2 * m 2 + W 3 * m 3 + (∑' n : ℕ, W (n + 4) * m (n + 4)) =
        A * G + V * M := by
  intro L W m M G
  have he (a v : ℝ) : HasSum (fun n : ℕ => (v + L (n + 1) * a) * m (n + 1))
      (a * G + v * M) := by
    have h := self_aw_diagonal hy (continuous_const (y := 0)) a 0 v
    simp only [zero_mul, zero_add] at h
    refine h.congr_fun fun n => ?_
    simp only [L, m, Nat.cast_add, Nat.cast_one]
    ring
  constructor
  · have h := (hasSum_nat_add_iff' 3).mpr (he 1 0)
    refine h.summable.congr fun n => ?_
    simp only [L, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.add_assoc]
    ring
  · have h := (hasSum_nat_add_iff' 3).mpr (he A V)
    change HasSum (fun n : ℕ => W (n + 4) * m (n + 4))
      (A * G + V * M - ∑ n ∈ Finset.range 3, W (n + 1) * m (n + 1)) at h
    rw [h.tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    change _ + (A * G + V * M - (W 1 * m 1 + W 2 * m 2 + W 3 * m 3)) = _
    ring

end HarmonicMap
