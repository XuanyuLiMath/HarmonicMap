module

public import HarmonicMap.SixSphere.SelfModeAngular

/-!
# Projecting the angular rotation of a vector field

III.2C.1, `main.tex` lines 11214–11248. Each projected rotation is
determined by that same degree of the field together with its two
scalar contractions.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



variable {B : 𝔽 → 𝔽}

private theorem rotation_sum (j : ℕ) (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (a : Fin 6) :
    harmonicProj 5 j (fun η => currentOperator B η a) =
      ∑ k, harmonicProj 5 j (fun η => angularDeriv a k (fun w => B w k) η) := by
  have hm (k : Fin 6) := memLp_angularDeriv a k (g := fun w => B w k)
    (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ) hB)
  let X := fun k => (hm k).toLp _
  have he : (fun η : 𝕋 => currentOperator B η a) =ᵐ[σ] (∑ k, X k : 𝓛) := by
    filter_upwards [Lp.coeFn_fun_finsetSum univ X,
      ae_all_iff.mpr fun k => (hm k).coeFn_toLp] with η h₁ h₂
    rw [h₁]
    change (∑ k, angularDeriv a k (fun w => B w k) η) = ∑ k, X k η
    exact sum_congr rfl fun k _ => (h₂ k).symm
  rw [harmonicProj_of_ae_eq he, map_sum]
  exact sum_congr rfl fun k _ => (harmonicProj_of_ae_eq (hm k).coeFn_toLp.symm).symm

/-- Rotations have no degree-zero component. -/
theorem self_mode_rotation_zero (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (a : Fin 6) :
    harmonicProj 5 0 (fun η => currentOperator B η a) = 0 := by
  rw [rotation_sum 0 hB]
  exact sum_eq_zero fun k _ => harmonicProj_zero_angularDeriv _ _ (g := fun w => B w k)
    (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ) hB)

/-- The rotation itself at degree i + 1, before testing against the input field. -/
theorem self_mode_rotation (i : ℕ) (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (a : Fin 6) :
    let b := fun k => harmonicProj 5 (i + 1) fun η => B η k
    let p := ∑ k, degreeStep 5 (i + 2) k (b k)
    let q := ∑ k, degreeStep 5 i k (b k)
    harmonicProj 5 (i + 1) (fun η => currentOperator B η a) =
      b a + (2 * (i : ℝ) + 4) • degreeStep 5 (i + 1) a q -
        (2 * (i : ℝ) + 8) • degreeStep 5 (i + 1) a p := by
  intro b p q
  have hc (k : Fin 6) : ContDiffOn ℝ ∞ (homExt fun w => B w k) {0}ᶜ :=
    contDiffOn_homExt_CLM_comp (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ) hB
  rw [rotation_sum (i + 1) hB]
  simp only [self_mode_angular i a _ (hc _), sum_sub_distrib, sum_add_distrib,
    sum_ite_eq, mem_univ, ↓reduceIte, ← smul_sum, ← map_sum, p, q, b]

end HarmonicMap
