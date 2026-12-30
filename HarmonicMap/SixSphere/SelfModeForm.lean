module

public import HarmonicMap.SixSphere.SelfModeLowering

/-!
# Angular embeddings and their adjoints

III.2C.1, `main.tex` lines 11214–11248. Work in scalar L² on
the five-sphere, with one entry per ambient coordinate. Pairing
the array of projected products against a vector harmonic amounts
to pairing the scalar input against its contraction.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The adjoint of the unnormalized embedding is multiplication and contraction. -/
theorem self_mode_adjoint {i : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ a, b a ∈ sphericalHarmonic 5 i) (φ : 𝓛) :
    (∑ a, ⟪degreeStep 5 i a φ, b a⟫) =
      ⟪φ, ∑ a, sphereMul 5 (EuclideanSpace.single a 1) (b a)⟫ := by
  rw [inner_sum]
  exact sum_congr rfl fun a _ => inner_degreeStep_left a φ (hb a)

/-- The squared norm of an embedding can be read off from the contraction factor. -/
theorem self_mode_norm (i : ℕ) (φ : 𝓛) (c : ℝ)
    (hc : (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (degreeStep 5 i a φ)) = c • φ) :
    (∑ a, ‖degreeStep 5 i a φ‖ ^ 2) = c * ‖φ‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [self_mode_adjoint (b := fun a => degreeStep 5 i a φ)
    (fun a => degreeStep_mem i a φ), hc, real_inner_smul_right]

/-- Dividing by the positive square root makes the embedding isometric. -/
theorem self_mode_isometry (i : ℕ) (φ : 𝓛) {c : ℝ} (hp : 0 < c)
    (hc : (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (degreeStep 5 i a φ)) = c • φ) :
    let r := Real.sqrt c
    let b := fun a => r⁻¹ • degreeStep 5 i a φ
    (∀ a, b a ∈ sphericalHarmonic 5 i) ∧
      (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (b a)) = r • φ ∧
      ∑ a, ‖b a‖ ^ 2 = ‖φ‖ ^ 2 := by
  intro r b
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hr' : r ^ 2 = c := Real.sq_sqrt hp.le
  refine ⟨fun a => Submodule.smul_mem _ _ (degreeStep_mem i a φ), ?_, ?_⟩
  · simp only [b, map_smul, ← Finset.smul_sum, hc, smul_smul]
    rw [← hr', pow_two, inv_mul_cancel_left₀ hr]
  · simp only [b, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_sum,
      self_mode_norm i φ c hc, inv_pow, hr', inv_mul_cancel_left₀ hp.ne']

end HarmonicMap
