module

public import HarmonicMap.Defs.SelfRadialPair
public import HarmonicMap.SixSphere.SelfPairCurrent
import HarmonicMap.SixSphere.SelfPairSymmetric
import HarmonicMap.SixSphere.SelfModeFields
import HarmonicMap.SixSphere.SelfModeTrace
import HarmonicMap.SixSphere.SelfModeFormIntegral
import HarmonicMap.SixSphere.SelfModeSelection

/-!
# Traces of adjacent degree fields in (HT2)

III.2C.4, `main.tex` lines 11465–11482. In a trace tested against
the next degree only the raising component survives. In the reverse
order only the lowering component survives. The input fields need
not be rotation eigenfields themselves.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


private theorem trace_pair {B C : 𝔽 → 𝔽} {b c : Fin 6 → 𝓛}
    (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => currentOperator B η k)
    (hc : ∀ k, ⇑(c k) =ᵐ[σ] fun η => C η k) (d : 𝔽) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    (∫ η : 𝕋, (∑ j, ⟪fderiv ℝ (homExt B) η (e j), e j⟫) * ⟪C η, d⟫ ∂σ) =
      ⟪selfModeContract b, selfModeAxis d c⟫ := by
  intro e
  rw [self_mode_axis_pair (B := currentOperator B) (C := C) hb hc]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η =>
    congrArg (· * ⟪C η, d⟫) (self_mode_trace hB η))

/-- The current term of (2B.2) contributes the two indicated trace factors
when its arguments have adjacent angular degrees. -/
theorem self_pair_traces {i : ℕ} {B C : 𝔽 → 𝔽} {x y : Fin 6 → 𝓛}
    (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (hC : ContDiffOn ℝ ∞ (homExt C) {0}ᶜ)
    (hx : ∀ k, x k ∈ sphericalHarmonic 5 i)
    (hy : ∀ k, y k ∈ sphericalHarmonic 5 (i + 1))
    (hX : ∀ k, ⇑(x k) =ᵐ[σ] fun η => B η k)
    (hY : ∀ k, ⇑(y k) =ᵐ[σ] fun η => C η k) (d : 𝔽) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let T := fun (V : 𝔽 → 𝔽) (η : 𝕋) => ∑ j, ⟪fderiv ℝ (homExt V) η (e j), e j⟫
    (∫ η : 𝕋, T B η * ⟪C η, d⟫ ∂σ) = -(i : ℝ) * selfPairI d x y ∧
      (∫ η : 𝕋, T C η * ⟪B η, d⟫ ∂σ) = ((i : ℝ) + 5) * selfPairI d y x := by
  intro e T
  obtain ⟨r, hr, hR⟩ := self_pair_current hB hx hX
  obtain ⟨s, hs, hS⟩ := self_pair_current hC hy hY
  constructor
  · exact (trace_pair (C := C) hB hR hY d).trans (self_pair_symmetric hB hx hr hX hR
      (self_mode_raise_field i (self_mode_axis_mem d hy)))
  · exact (trace_pair (C := B) hC hS hX d).trans (self_pair_symmetric hC hy hs hY hS
      (self_mode_lower_field i (self_mode_axis_mem d hx)))

end HarmonicMap
