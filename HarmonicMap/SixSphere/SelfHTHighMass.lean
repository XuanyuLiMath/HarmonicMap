module

public import HarmonicMap.SixSphere.SelfXYTwoEnergy
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Ring

/-!
# Mass and energy starting at angular degree four

III.5B.2 of `main.tex`. The low projections of the angular field vanish,
so the two Parseval sums can start at the same degree.
-/

open MeasureTheory Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The two high angular sums, with eigenvalues indexed from degree four. -/
theorem self_ht_high_mass {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb : ∀ n < 4, ∀ k : Fin 6, harmonicProj 5 n (fun η => B η k) = 0) :
    let M := fun n => ∑ k, ‖harmonicProj 5 (n + 4) (fun η => B η k)‖ ^ 2
    HasSum M (∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) ∧ HasSum (fun n : ℕ => ((n : ℝ) + 4) * (n + 8) * M n)
      (∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) := by
  intro M
  let m := fun n => ∑ k, ‖harmonicProj 5 n (fun η => B η k)‖ ^ 2
  have hz (i : ℕ) (hi : i < 4) : m i = 0 := by simp [m, hb i hi]
  constructor
  · have h (k : Fin 6) : ContDiffOn ℝ ∞ (homExt (fun η => B η k)) {0}ᶜ :=
      contDiffOn_homExt_CLM_comp (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ) hB
    have hi (k : Fin 6) : Integrable (fun η : 𝕋 => B η k ^ 2) σ :=
      (memLp_sphere_of_continuousOn_homExt 5 (fun η => B η k) (h k).continuousOn).integrable_sq
    have hm : HasSum m (∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) := by
      simp_rw [EuclideanSpace.real_norm_sq_eq (B _)]
      rw [integral_finsetSum _ fun k _ => hi k]
      unfold m
      refine hasSum_sum (s := Finset.univ) fun k _ => ?_
      simpa only [harmonicComponentSq_eq_normSq, Real.norm_eq_abs, sq_abs] using
        sphere_l2_parseval 5 (fun η => B η k) (h k)
    have h₀ : ∑ i ∈ Finset.range 4, m i = 0 :=
      Finset.sum_eq_zero fun i hi => hz i (Finset.mem_range.mp hi)
    have hs := (hasSum_nat_add_iff' 4).mpr hm
    rw [h₀, sub_zero] at hs
    exact hs
  · let E := fun i => sphericalEigenvalue 5 (i + 1) * m (i + 1)
    have he : HasSum E (∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) := self_xy_two_energy hB
    have h₀ : ∑ i ∈ Finset.range 3, E i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h := Finset.mem_range.mp hi
      unfold E
      rw [hz _ (Nat.succ_lt_succ h), mul_zero]
    have hs := (hasSum_nat_add_iff' 3).mpr he
    rw [h₀, sub_zero] at hs
    refine hs.congr_fun fun n => ?_
    change _ = sphericalEigenvalue 5 (n + 4) * M n
    unfold sphericalEigenvalue
    push_cast
    ring

end HarmonicMap
