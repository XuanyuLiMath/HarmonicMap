module

public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfCylSplit
import HarmonicMap.SixSphere.SelfCylLinear
import HarmonicMap.SixSphere.SelfCylInner
import HarmonicMap.SixSphere.SelfCylSpan
import HarmonicMap.Analysis.BandOperator

/-!
# Angular components in a finite round expansion

III.2A.1 and III.4E.3 of `main.tex`. The finite degree cutoff truncates
angular Parseval on each slice. The profile pairing transfers both
reconstruction and orthogonality to the round sphere.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem cyl_row_sum {j : ℕ} {U : ℝ → 𝓗} (hU : U ∈ selfCylSpan j) :
    (∑ i ∈ range (j + 1), fun t => (sphericalHarmonic 5 i).starProjection (U t)) = U := by
  funext t
  rw [Finset.sum_apply]
  refine ext_inner_right ℝ fun ψ => ?_
  rw [sum_inner]
  have hs : HasSum (fun i => ⟪(sphericalHarmonic 5 i).starProjection (U t), ψ⟫)
      ⟪U t, ψ⟫ := by
    refine (hasSum_inner_starProjection (d := 5) (U t) ψ).congr_fun fun i => ?_
    exact (inner_starProjection_of_mem ((sphericalHarmonic 5 i).starProjection_apply_mem (U t))
      ψ).symm
  symm
  apply hs.unique
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  have hji : j < i := lt_of_not_ge fun hij => hi (mem_range.mpr (Nat.lt_succ_of_le hij))
  have he : (sphericalHarmonic 5 i).starProjection (U t) = 0 :=
    congrFun ((self_cyl_project i hU).2 hji) t
  rw [he, inner_zero_left]

/-- The angular components reconstruct the round field as an orthogonal finite sum. -/
theorem self_cyl_row {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {j : ℕ} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (hU : U ∈ selfCylSpan j) (p : ℕ → 𝓛)
    (hp : ∀ i, selfCylProfile e (p i) (fun t => (sphericalHarmonic 5 i).starProjection (U t))) :
    (∑ i ∈ range (j + 1), p i) = φ ∧
    (∑ i ∈ range (j + 1), ‖p i‖ ^ 2) = ‖φ‖ ^ 2 ∧
    (∀ i k, i ≠ k → ⟪p i, p k⟫ = 0) := by
  have ho (i k : ℕ) (hik : i ≠ k) : ⟪p i, p k⟫ = 0 := by
    rw [self_cyl_profile_inner (hp i) (hp k)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    exact sphericalHarmonic_orthogonalFamily 5 hik
      ⟨_, (sphericalHarmonic 5 i).starProjection_apply_mem (U t)⟩
      ⟨_, (sphericalHarmonic 5 k).starProjection_apply_mem (U t)⟩
  have he : (∑ i ∈ range (j + 1), p i) = φ := by
    have hs := self_cyl_profile_sum (range (j + 1)) p
      (fun i t => (sphericalHarmonic 5 i).starProjection (U t)) (fun i _ => hp i)
    rw [cyl_row_sum hU] at hs
    have hd := self_cyl_profile_sub hs h
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [self_cyl_profile_inner hd hd, sub_self]
    simp
  refine ⟨he, ?_, ho⟩
  rw [← he, ← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum, sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq]
  exact fun k _ hki => ho i k hki.symm

end HarmonicMap
