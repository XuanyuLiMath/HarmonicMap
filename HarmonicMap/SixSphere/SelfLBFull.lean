module

public import HarmonicMap.Defs.SelfLBRadial
public import HarmonicMap.SixSphere.SelfLBECFive
public import HarmonicMap.SixSphere.SelfLBSkew
public import HarmonicMap.SixSphere.SelfLBFrame
import Mathlib.Tactic.Ring

/-!
# The full angular source in (6A.3)

III.6A.5 of `main.tex`. Combine the signed scalar, symmetric and skew
coordinates of the same raw matrix. Both derivative placements will
use this identity with different H and L.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two skew contributions in the notation U = J + M. -/
theorem self_lb_skew_source (N : 𝕄) (hn : Nᵀ = -N) (J M H : 𝔽) {y : 𝓑}
    (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    selfModeInteraction J (M - H) (M + H) (selfLBField N) y =
      selfLBB N (J + M - M) y + selfLBL N (J + M + (4 : ℝ) • M + (5 : ℝ) • H) y := by
  rw [self_lb_skew N hn _ _ _ hy, add_sub_cancel_right]
  obtain ⟨_, _, L, _, -, -, hl, -⟩ := self_lb_maps y
  simp only [← hl, map_add, map_smul, smul_eq_mul]
  ring

/-- The angular interaction with both matrix inputs, including the trace deficit. -/
theorem self_lb_full (O : 𝕄) {x : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => toEuclideanLin O (η : 𝔽) k)
    (J M H : 𝔽) (c : ℝ) (L : 𝔽) {y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    selfModeInteraction J (M - H) (M + H) x y -
      selfModeInteraction (c • J) (c • M - L) (c • M + L) y (selfLBCubic (selfAKSym O)) =
      selfLBFull (selfAKSym O) (selfAKSkew O) (-selfAKTrace O) (J + M) M H c L y := by
  obtain ⟨hs, ht, hn, -⟩ := self_ak_frame O
  rw [self_lb_frame O hx _ _ _ hy, self_lb_skew_source _ hn J M H hy, selfLBFull,
    ← self_lb_ec_five _ hs ht J M H c L hy, ← add_assoc J M H]
  ring

end HarmonicMap
