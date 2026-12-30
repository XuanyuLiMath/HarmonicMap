module

public import HarmonicMap.SixSphere.SelfWHDeviation
public import HarmonicMap.SixSphere.SelfWHFiveCost
import HarmonicMap.SixSphere.SelfWHMasses
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Linarith

/-!
# Summing the same-degree interaction in (4C.5)

III.4E.2, `main.tex` lines 15245–15256. Retain the sharper
height-dependent cost for angular degrees two and three. The
remaining absolute values are bounded by a summable mass series.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem wh_vector_tail {H G F : ℕ → ℝ} {K : ℝ}
    (hk : HasSum (fun n => H (n + 2)) K) (hf : Summable F)
    (h : ∀ n, |H n| ≤ G n ∧ |H n| ≤ F n) :
    |K| ≤ G 2 + G 3 + ∑' i, F (i + 4) := by
  have ht := (hasSum_nat_add_iff' 2).mpr hk
  rw [Finset.sum_range_succ, Finset.sum_range_one] at ht
  change HasSum (fun i => H (i + 4)) (K - (H 2 + H 3)) at ht
  have hs := ((summable_nat_add_iff 4).mpr hf).hasSum
  have hu := hasSum_le (fun i => (abs_le.mp (h (i + 4)).2).2) ht hs
  have hl := hasSum_le (fun i => (abs_le.mp (h (i + 4)).2).1) hs.neg ht
  obtain ⟨h₂, h₂'⟩ := abs_le.mp (h 2).1
  obtain ⟨h₃, h₃'⟩ := abs_le.mp (h 3).1
  exact abs_le.mpr ⟨by linarith only [hl, h₂, h₃], by linarith only [hu, h₂', h₃']⟩

/-- The centered vector pairing after removing degree one, with its first two costs explicit. -/
theorem self_wh_vector_series (y : 𝕋 → ℝ) (p : 𝕋 → 𝔽) (hy : Continuous y) (hp : Continuous p)
    (b m : 𝔽) (β Y α z : ℝ) (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) :
    let B := fun n i => harmonicProj 5 n (fun η => p η i - (η : 𝔽) i)
    let V := fun n => harmonicProj 5 n y
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • (m + (0.2 : ℝ) • b)
    let w := 0.69 * β - 3.5 * (Y / 10) + (z ^ 2 - 1 / 7) * (0.45 * β + 1.5 * (Y / 10))
    let Q := 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * z ^ 2) + 0.369 * Real.sqrt R)
    let c := 62.5 * (α * z - w)
    let J := ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η => p η i)
    let K := c * (∫ η, (y η - ∫ ξ, y ξ ∂σ) * ⟪p η, j⟫ ∂σ) - c * ⟪V 1, J⟫
    let M := fun n => ∑ i : Fin 6, ‖B n i‖ ^ 2
    let F := fun n => 3.2 * M n + 5 * ‖V n‖ ^ 2
    P + R ≤ 1 - 1.63 * α ^ 2 → Summable F ∧
      |K| ≤ (2 * M 2 + Q ^ 2 / 8 * ‖V 2‖ ^ 2) + (2 * M 3 + Q ^ 2 / 8 * ‖V 3‖ ^ 2) +
        ∑' i, F (i + 4) := by
  intro B V P R j w Q c J K M F hs
  let g := fun i (η : 𝕋) => p η i - (η : 𝔽) i
  have hg (i : Fin 6) : Continuous (g i) := by
    let π : 𝔽 →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (π.continuous.comp hp).sub (π.continuous.comp continuous_subtype_val)
  have hm : Summable M := (self_wh_masses g hg).1
  have hv : Summable (fun n => ‖V n‖ ^ 2) := by
    apply (summable_nat_add_iff 1).mp
    have h := memLp_of_continuous_sphere hy
    simpa only [V, real_inner_self_eq_norm_sq] using (self_delta_pair h h).summable
  have hf : Summable F := (hm.mul_left 3.2).add (hv.mul_left 5)
  let H := fun n => c * ⟪V n, ∑ i : Fin 6, j i • B n i⟫
  let G := fun n => 2 * M n + Q ^ 2 / 8 * ‖V n‖ ^ 2
  have hk : HasSum (fun n => H (n + 2)) K := self_wh_deviation y p hy hp j c
  refine ⟨hf, wh_vector_tail (G := G) hk hf fun n => ?_⟩
  exact (self_wh_five_cost (B n) (V n) b m β Y α z hl hz hs).2

end HarmonicMap
