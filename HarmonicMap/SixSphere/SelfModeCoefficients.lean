module

public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.SixSphere.SelfModeFields
import HarmonicMap.SixSphere.SelfModeSymmetric
import HarmonicMap.SixSphere.SelfModeProduct
import HarmonicMap.SixSphere.SelfModeCross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Adjacent raising and lowering coefficients

III.2C.3, `main.tex` lines 11357–11381. For the raising and lowering
images, both contractions are multiples of the same scalar pairing.
The signed commutator then determines their coefficients in (2C.4).
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem mode_coefficients_scalar {x X Y T J : ℝ} (hx : 0 ≤ x)
    (hX : X = (x + 1) / (2 * x + 6) * J) (hY : Y = (x + 4) / (2 * x + 4) * J)
    (hs : (x + 5 - -x) * T = Y - X) :
    X = (x + 1) * (x + 2) / 2 * T ∧ Y = (x + 3) * (x + 4) / 2 * T := by
  have ht : T = J / ((x + 2) * (x + 3)) := by
    apply mul_left_cancel₀ (show x + 5 - -x ≠ 0 by rw [sub_neg_eq_add]; positivity)
    rw [hs, hX, hY]
    field_simp
    ring
  rw [hX, hY, ht]
  constructor <;> field_simp <;> ring

/-- The two contractions of the raw degree-step images have the coefficients in (2C.4). -/
theorem self_mode_coefficients (i : ℕ) {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1))
    (hψ : ψ ∈ sphericalHarmonic 5 i) (k : Fin 6) :
    let b := fun a => degreeStep 5 i a φ
    let c := fun a => degreeStep 5 (i + 1) a ψ
    let T := ∑ a, ⟪sphereMul 5 (EuclideanSpace.single k 1) (b a), c a⟫
    let G := fun z : Fin 6 → 𝓛 => ∑ a, sphereMul 5 (EuclideanSpace.single a 1) (z a)
    ⟪G b, c k⟫ = (((i : ℝ) + 1) * (i + 2) / 2) * T ∧
      ⟪G c, b k⟫ = (((i : ℝ) + 3) * (i + 4) / 2) * T := by
  intro b c T G
  obtain ⟨B, hB, hb, hρ⟩ := self_mode_raise_field i hφ
  obtain ⟨C, hC, hc, hτ⟩ := self_mode_lower_field i hψ
  obtain ⟨hX, hY⟩ := self_mode_cross i hφ hψ hb hc k
  have hs := self_mode_signed hB hC _ _ hρ hτ (EuclideanSpace.single k 1)
  rw [self_mode_product hb hc] at hs
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at hs
  rw [self_mode_product_contract hb hc k] at hX
  rw [self_mode_product_contract hc hb k] at hY
  rw [self_mode_product_contract hb hc k, self_mode_product_contract hc hb k] at hs
  exact mode_coefficients_scalar (Nat.cast_nonneg i) hX hY hs

end HarmonicMap
