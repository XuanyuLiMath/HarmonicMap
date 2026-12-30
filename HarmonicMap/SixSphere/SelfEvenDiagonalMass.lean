module

public import HarmonicMap.SixSphere.SelfEvenEntryMass
public import HarmonicMap.SixSphere.SelfREPairing
import HarmonicMap.SixSphere.SelfREWeight
import HarmonicMap.Sphere.CurrentOperator

/-!
# The diagonal quadratic contribution to (3C.1)

III.3C.2, `main.tex` lines 12495–12503. Write the scalar multiplier
as a trace-free diagonal quadratic and evaluate it on the normalized
entries of the degree-two projection in each target row.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

/-- The integral against Ξ₀ before its subtraction in (3C.1). -/
theorem self_even_diagonal_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {δ : Fin 6 → ℝ} (hd : ∑ i, δ i = 0) :
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let V := fun r => harmonicProj 6 2 (fun ξ => ⟪u ξ, f r⟫)
    (∫ ξ, Ξ ξ * ‖harmonicPart u 2 ξ‖ ^ 2 ∂μ) =
      ∑ r, 4 / 11 * ∑ i, selfREWeight δ i * ∑ j, selfEvenEntry e (V r) i j ^ 2 := by
  intro Ξ V
  obtain ⟨hw, -, hΞ⟩ := self_re_weight e hd
  let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
  have hV (r) : V r ∈ sphericalHarmonic 6 2 := harmonicProj_mem _ _ _
  calc
    _ = ∑ r, ⟪Q (V r), V r⟫ := by
      refine Eq.trans ?_ (self_re_pairing hu e f (selfREWeight δ) 2 2)
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [real_inner_self_eq_norm_sq]
      exact congrArg (· * ‖harmonicPart u 2 ξ‖ ^ 2) (hΞ ξ)
    _ = _ := sum_congr rfl fun r _ => self_even_multiplier e hw (hV r)

end HarmonicMap
