module

public import HarmonicMap.Sphere.DirStepSums

/-!
# Weighted slices of a mixed quadratic

III.1.26, `main.tex` lines 10158–10174. The two lowering steps commute,
so each mixed coefficient contributes the average of its two axis
weights. The constant weight recovers the full input mass.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- On the mixed subspace, both weighted lowering sums are computed by
the six masses of the ordered pairs ending on the seventh axis. -/
theorem self_g_eighteen_slice (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : Lp ℝ 2 (sphereMeasure 𝔼)} (hφ : φ ∈ sphericalHarmonic 6 2)
    (hm : ∀ c d, (c = Fin.last 6 ↔ d = Fin.last 6) →
      dirStep 6 0 (e d) (dirStep 6 1 (e c) φ) = 0) (w : Fin 7 → ℝ) :
    let F := fun c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) φ)
    let A := fun i : Fin 6 => 63 * ‖F i.castSucc (Fin.last 6)‖ ^ 2
    (∑ i, A i) = ‖φ‖ ^ 2 ∧
      (∑ c, w c * ∑ d, ‖F c d‖ ^ 2) =
        2 / 63 * ∑ i : Fin 6, (w i.castSucc + w (Fin.last 6)) / 2 * A i ∧
      (9 / 2 * ∑ c, w c * ‖dirStep 6 1 (e c) φ‖ ^ 2) =
        ∑ i : Fin 6, (w i.castSucc + w (Fin.last 6)) / 2 * A i := by
  intro F A
  have hrow (i : Fin 6) :
      (∑ d, ‖F i.castSucc d‖ ^ 2) = ‖F i.castSucc (Fin.last 6)‖ ^ 2 := by
    refine sum_eq_single_of_mem _ (mem_univ _) fun d _ hd => ?_
    have hz : F i.castSucc d = 0 := hm _ _ (iff_of_false (Fin.castSucc_lt_last i).ne hd)
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hlast : (∑ d, ‖F (Fin.last 6) d‖ ^ 2) =
      ∑ i : Fin 6, ‖F i.castSucc (Fin.last 6)‖ ^ 2 := by
    have hz : F (Fin.last 6) (Fin.last 6) = 0 := hm _ _ Iff.rfl
    rw [Fin.sum_univ_castSucc, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [show F (Fin.last 6) i.castSucc = F i.castSucc (Fin.last 6) from
      dirStep_second_comm (e i.castSucc) (e (Fin.last 6)) hφ]
  have htwo (v : Fin 7 → ℝ) : (∑ c, v c * ∑ d, ‖F c d‖ ^ 2) =
      2 / 63 * ∑ i : Fin 6, (v i.castSucc + v (Fin.last 6)) / 2 * A i := by
    rw [Fin.sum_univ_castSucc, hlast, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hrow]
    unfold A
    ring
  have hone (v : Fin 7 → ℝ) : (9 / 2 * ∑ c, v c * ‖dirStep 6 1 (e c) φ‖ ^ 2) =
      ∑ i : Fin 6, (v i.castSucc + v (Fin.last 6)) / 2 * A i := by
    have hr (c : Fin 7) : v c * ‖dirStep 6 1 (e c) φ‖ ^ 2 =
        7 * (v c * ∑ d, ‖F c d‖ ^ 2) := by
      have hc := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e c) φ)).1
      norm_num at hc
      rw [mul_left_comm]
      exact congrArg (v c * ·) hc.symm
    rw [sum_congr rfl fun c _ => hr c, ← mul_sum, htwo]
    ring
  refine ⟨?_, htwo w, hone w⟩
  have he := hone (fun _ => 1)
  simp only [one_mul, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at he
  have hsum := (sum_normSq_dirStep e 1 hφ).1
  norm_num at hsum
  linarith only [hsum, he]

end HarmonicMap
