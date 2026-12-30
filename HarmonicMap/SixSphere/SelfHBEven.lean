module

public import HarmonicMap.Defs.SelfHBForm
public import HarmonicMap.SixSphere.SelfECThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The even quadratic after (EC2)

III.5H.1 and III.6A.1 of `main.tex`. The lowering mass has half the price of
the complementary mass. Keep the full derivative in the
spherical charge.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem hb_even_scalar (p r g δ c Y M D U N : ℝ) :
    let s := r ^ 2
    let B := 6.3536 + 1.14 * s
    let Z := M - Y
    let ZT := U - D
    let A := selfHBY p r * Y + selfHBZ p r * Z + (6.12 + 12.67 * s) * N +
      B * U - 5.5 * D
    A + (g + δ) * ((12 / s - 1.52 - c) * M + U / s) -
      (1.60 * g / s + 0.80) * (0.30 * U + 3.1 * (M - 0.5 * Y)) =
      (selfHBY p r - 1.24 + g * (9.52 / s - 1.52)) * Y +
      (selfHBZ p r - 2.48 + g * (7.04 / s - 1.52)) * Z +
      (B - 5.74 + 0.52 * g / s) * D + (B - 0.24 + 0.52 * g / s) * ZT +
      (δ * (12 / s - 1.52) - c * (g + δ)) * M + δ / s * U + (6.12 + 12.67 * s) * N := by
  intro s B Z ZT A
  have h := self_ec_three p r g δ c Y Z D ZT N
  dsimp only at h
  rw [show Y + Z = M by unfold Z; rw [add_comm, sub_add_cancel],
    show D + ZT = U by unfold ZT; rw [add_comm, sub_add_cancel]] at h
  unfold A Z ZT B s
  unfold Z ZT at h
  linarith only [h]

/-- The even form in (EC3), including all the additions below the table. -/
theorem self_hb_even (p r g δ c : ℝ) (b T : 𝓑) :
    let s := r ^ 2
    let Y := ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (b k)‖ ^ 2
    let M := ∑ k, ‖b k‖ ^ 2
    let U := ∑ k, ‖T k‖ ^ 2
    let A := 0.30 * U + 3.1 * (M - 0.5 * Y)
    selfHBForm false p r b T + (g + δ) * ((12 / s - 1.52 - c) * M + U / s) -
      (1.60 * g / s + 0.80) * A = selfECForm p r g δ c b T := by
  intro s Y M U A
  let P := (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (b k)
  let D := ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (T k)‖ ^ 2
  simp only [selfHBForm, Bool.false_eq_true, ↓reduceIte, add_zero]
  exact hb_even_scalar p r g δ c Y M D U (M - ‖P‖ ^ 2 - Y)

end HarmonicMap
