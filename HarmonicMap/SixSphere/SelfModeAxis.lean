module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.Defs.DirStep
import HarmonicMap.Sphere.DirStep

/-!
# Axial components of vector harmonics

III.2C.3, `main.tex` lines 11339–11415. A fixed direction contracts
the scalar embedding to a directional step. The position vector
contracts an axial field to multiplication by the same coordinate.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The axial component of an embedded scalar is its scaled directional step. -/
theorem self_mode_axis_embed (a : 𝔽) (i : ℕ) (r : ℝ) (φ : 𝓛) :
    selfModeAxis a (selfModeEmbed i r φ) = r⁻¹ • dirStep 5 i a φ := by
  rw [dirStep_eq_sum (EuclideanSpace.basisFun (Fin 6) ℝ), Finset.smul_sum]
  simp only [selfModeAxis, selfModeEmbed, EuclideanSpace.basisFun_apply, dirStep_single,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  exact Finset.sum_congr rfl fun k _ => smul_comm (a k) r⁻¹ _

/-- Contracting an axial field against position multiplies by the axial coordinate. -/
theorem self_mode_contract_axial (a : 𝔽) (φ : 𝓛) :
    selfModeContract (selfModeAxial a φ) = sphereMul 5 a φ := by
  let T : 𝔽 →ₗ[ℝ] 𝓛 :=
    { toFun := fun b => sphereMul 5 b φ
      map_add' := fun b c => sphereMul_add b c φ
      map_smul' := fun t b => by simpa using sphereMul_smul t b φ }
  change selfModeContract (selfModeAxial a φ) = T a
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 6) ℝ).sum_repr' a]
  simp only [selfModeContract, selfModeAxial, map_sum, map_smul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rfl

/-- A unit axis recovers the scalar in its own axial field. -/
theorem self_mode_axis_axial (a : 𝔽) (ha : ‖a‖ = 1) (φ : 𝓛) :
    selfModeAxis a (selfModeAxial a φ) = φ := by
  simp only [selfModeAxis, selfModeAxial, smul_smul, ← sq]
  rw [← Finset.sum_smul, ← EuclideanSpace.real_norm_sq_eq, ha, one_pow, one_smul]

end HarmonicMap
