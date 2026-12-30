module

public import HarmonicMap.SixSphere.SelfDEEM
public import HarmonicMap.SixSphere.SelfDEOff
import HarmonicMap.SixSphere.SelfEvenMean
import HarmonicMap.SixSphere.CoreEven

/-!
# The full off-diagonal contribution in (DE)

III.3A.1, `main.tex` lines 11807–11875. In the unscaled quadratic
splitting a squared entry contributes 2/63 of its squared magnitude.
Remove the entire off-diagonal mass from the estimate of the weighted mean.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

/-- (EM2) retaining all off-diagonal contributions to the weighted quadratic mass. -/
theorem self_de_em_off (hu : IsSmoothLink 6 6 u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {T : Fin 7 → 𝔼 →L[ℝ] 𝔼} {h : Fin 7 → 𝔼 → ℝ}
    (hT : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (T α) (h α))
    (hd : spread x ≤ 0.40) :
    let D := sixHarmonics u x
    let W := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪T α (e i), e j⟫ ^ 2
    14 * ‖weightedEvenMean u‖ ^ 2 ≤
      1.2 * (D.θ * ((linkEnergy u - 6) * D.q 2) - W) +
        0.265 * spread x * ((linkEnergy u - 6) * D.U) := by
  intro D W
  have he := self_de_off hu hF hs ht hT
  have hz : D.θ * ((linkEnergy u - 6) * D.q 2) - W =
      2 / 63 * ∑ α, ∑ i, x i * ⟪T α (e i), e i⟫ ^ 2 :=
    (eq_sub_of_add_eq he).symm
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  have hv : 21 * lengthVariance x 1 ≤ 0.265 * spread x := by
    linarith only [self_lengthVariance_one_le_small hx hsum hd, spread_nonneg x]
  have hq := (summable_eigenvalue_mul_q (x := x) hu ht).1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  rw [hz]
  refine (self_de_em hu hF hs ht hT).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hv (mul_nonneg (sub_nonneg.mpr ht.le) hU))

end HarmonicMap
