module

public import HarmonicMap.Defs.ComparisonCore
import HarmonicMap.SixSphere.SelfOddWedge

/-!
# Parity of the exterior increment for diagonal variations

`main.tex` III.1.13, lines 7658–7681 and 7819–7847. Split the last term
of (DI) into the even increment and the corrected odd reserve used for
(ZE). The remaining uncorrected odd mass has coefficient five.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The even exterior increment and the full corrected odd reserve are
controlled by the initial exterior mass and the increment in (DI). -/
theorem self_z_parity {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hs : 0 < firstHarmonicMass u) (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (U : TestCoeffs) :
    let s := firstHarmonicMass u
    let V := normalizedHarmonic u
    let W := corrMap u e U
    let P := fun A : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖A ξ‖ ^ 2 - ⟪u ξ, A ξ⟫ ^ 2) ∂μ
    let Pe := fun A : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
    31.25 * U.a ^ 2 * evenWedgeMass u / s +
        26.25 * (Pe (U.a • V + W) - Pe (U.a • V) + oddReserve u e U) ≤
      31.25 * U.a ^ 2 * wedgeMass u / s + 26.25 * (P (U.a • V + W) - P (U.a • V)) := by
  intro s V W P Pe
  have hP (T : TestCoeffs) :
      P (rotMap u e T) = Pe (rotMap u e T) + oddReserve u e T :=
    integral_wedge_parity hu (rotMap u e T)
  have hrot : rotMap u e U = U.a • V + W := by
    ext1 ξ
    exact rotMap_eq_add u e U ξ
  let T : TestCoeffs := { U with p := 0 }
  have h₀ : rotMap u e T = U.a • V := by
    ext1 ξ
    simp only [rotMap, ContinuousLinearMap.comp_apply, T, Pi.zero_apply, add_zero,
      sourceDiag_const, map_smul, V, smul_apply]
  have hodd : oddReserve u e T = U.a ^ 2 * (wedgeMass u - evenWedgeMass u) / s :=
    self_odd_reserve_eq hu hs e T (fun _ => rfl)
  have hmass : 0 ≤ U.a ^ 2 * (wedgeMass u - evenWedgeMass u) / s :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (evenWedgeMass_le hu))) hs.le
  rw [← hrot, ← h₀, hP, hP, hodd]
  linear_combination 5 * hmass

end HarmonicMap
