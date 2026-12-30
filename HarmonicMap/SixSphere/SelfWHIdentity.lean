module

public import HarmonicMap.SixSphere.SelfWHProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

/-!
# Full conformal projection series

III.4A.4, `main.tex` lines 13839–13848, (4A.2).
Subtract fourteen times the product mass. The second
degree disappears and the full tail starts at three.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 → 𝔽 k}

/-- Exact identity (4A.2) with convergence of the entire high-degree penalty. -/
theorem self_wh_identity (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼} (hb : ‖b‖ = 1) :
    let g := fun ξ : 𝔼 => (⟪ξ, b⟫ : ℝ) • u ξ
    let G := ∫ ξ, ‖conformalField u b ξ‖ ^ 2 ∂(sphereMeasure 𝔼)
    let W := fun j => (sphericalEigenvalue 6 (j + 3) - 14) * degreeMass g (j + 3)
    Summable W ∧ G = 1 / 7 + (linkEnergy u - 6) / 2 + 5 * ‖firstHarmonic u b‖ ^ 2 / 7 +
      20 * degreeMass g 1 - 5 / 2 * ∑' j, W j := by
  intro g G W
  obtain ⟨hm, hd, h₀⟩ := self_wh_product hu hharm hb
  have h := hd.sub (hm.mul_left 14)
  have hs := (hasSum_nat_add_iff' 3).mpr h
  have hw : HasSum W _ := hs.congr_fun fun i => sub_mul _ _ _
  refine ⟨hw.summable, ?_⟩
  rw [hw.tsum_eq]
  have hc := conformalField_stress hu hharm b
  rw [hb, one_pow, one_mul] at hc
  norm_num at hc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₀]
  unfold G g linkEnergy
  norm_num [sphericalEigenvalue]
  linarith only [hc]

end HarmonicMap
