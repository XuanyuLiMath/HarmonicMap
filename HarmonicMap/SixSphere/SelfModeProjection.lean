module

public import HarmonicMap.SixSphere.SelfModeForm
import HarmonicMap.Sphere.DirStep

/-!
# Normalized contraction coordinates

III.2C.1, `main.tex` lines 11214–11248. For either scalar input
degree the normalized coordinate of the vector harmonic is the
corresponding contraction divided by the contraction factor.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Reinsert a normalized coordinate and recover the given contraction. -/
theorem self_mode_project {i j : ℕ} {c : ℝ} (hp : 0 < c)
    (hc : ∀ φ ∈ sphericalHarmonic 5 j,
      (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (degreeStep 5 i a φ)) = c • φ)
    (b : Fin 6 → 𝓛) :
    let p := ∑ a, degreeStep 5 j a (b a)
    let r := Real.sqrt c
    let φ := r⁻¹ • p
    let A := fun a => r⁻¹ • degreeStep 5 i a φ
    φ ∈ sphericalHarmonic 5 j ∧ r • φ = p ∧
      (∀ a, A a ∈ sphericalHarmonic 5 i) ∧
      (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (A a)) = p ∧
      ∑ a, ‖A a‖ ^ 2 = ‖φ‖ ^ 2 := by
  intro p r φ A
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hφ : φ ∈ sphericalHarmonic 5 j := Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun a _ => degreeStep_mem j a (b a))
  have he : r • φ = p := by
    unfold φ
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  obtain ⟨hA, hA', hA''⟩ := self_mode_isometry i φ hp (hc φ hφ)
  exact ⟨hφ, he, hA, hA'.trans he, hA''⟩

/-- The contraction has only the two neighboring degrees. -/
theorem self_mode_neighbours (i : ℕ) {b : Fin 6 → 𝓛}
    (hb : ∀ a, b a ∈ sphericalHarmonic 5 (i + 1)) :
    (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (b a)) =
      (∑ a, degreeStep 5 (i + 2) a (b a)) + (∑ a, degreeStep 5 i a (b a)) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simpa only [dirStep_single] using
    (sphereMul_eq_dirStep_add (l := i) (EuclideanSpace.single a 1) (hb a)).1

end HarmonicMap
