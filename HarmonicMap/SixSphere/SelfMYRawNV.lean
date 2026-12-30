module

public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of NV

III.7B.2 of `main.tex`. Use the three monic coordinates
and integrate the full square before the projection.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem my_nv_zero (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYNV (r t) ∂ν) =
      7164450103231 / 38438400000 + 6210526817114421 / 167772160000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 27784 / 125
    | 1 => 25682377 / 200000
    | 2 => 302512589 / 5120000
    | 3 => 3525069 / 5120000
    | 4 => -2909228921 / 25600000
    | 5 => -1656479371 / 640000000
    | 6 => 1328091 / 25600000
    | 7 => -2696986539 / 3200000000
    | 8 => 162129 / 5120000
    | 9 => -67467917 / 3200000000
    | 11 => -104907 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYNV r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYNV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_nv_two (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (1 - (r t) ^ 2 - 1 / 7) * selfMYNV (r t) ∂ν) =
      129432282491 / 44844800000 - 370379221858473 / 587202560000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 166704 / 875
    | 1 => 11006733 / 100000
    | 2 => -3075576473 / 17920000
    | 3 => -11452828861 / 89600000
    | 4 => -28043314141 / 179200000
    | 5 => -13023311601 / 4480000000
    | 6 => 20372570993 / 179200000
    | 7 => 41794858751 / 22400000000
    | 8 => -4432767 / 179200000
    | 9 => 18474098271 / 22400000000
    | 10 => -162129 / 5120000
    | 11 => 94203307 / 4480000000
    | 13 => 104907 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    (1 - r ^ 2 - 1 / 7) * selfMYNV r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYNV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_nv_four (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, ((1 - (r t) ^ 2) ^ 2 - 6 / 11 * (1 - (r t) ^ 2) + 1 / 33) * selfMYNV (r t) ∂ν) =
      -2904283859 / 19819800000 - 245136071974481 / 14763950080000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 444544 / 4125
    | 1 => 25682377 / 412500
    | 2 => -3111585331 / 10560000
    | 3 => -3281469141 / 17600000
    | 4 => 1072260961 / 13200000
    | 5 => 83262653977 / 660000000
    | 6 => 63192938283 / 281600000
    | 7 => 142369270847 / 35200000000
    | 8 => -32018444147 / 281600000
    | 9 => -28988645803 / 21120000000
    | 10 => 148971 / 25600000
    | 11 => -519790623 / 640000000
    | 12 => 162129 / 5120000
    | 13 => -67162733 / 3200000000
    | 15 => -104907 / 1600000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    ((1 - r ^ 2) ^ 2 - 6 / 11 * (1 - r ^ 2) + 1 / 33) * selfMYNV r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYNV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_nv_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYNV (r t) ^ 2 ∂ν) =
      118365278147930298900821381 / 2428800000000000000000 +
        751473915902205965745037581 / 54975581388800000000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 771950656 / 15625
    | 1 => 89194895321 / 1562500
    | 2 => 1710210709967129 / 40000000000
    | 3 => 7925947185297653 / 512000000000
    | 4 => -6140849375484240947 / 131072000000000
    | 5 => -9914003057435520639 / 327680000000000
    | 6 => -230524810065843517577 / 16384000000000000
    | 7 => -337377240208091339 / 409600000000000
    | 8 => 1041583188624241508957 / 81920000000000000
    | 9 => 798726310441005243 / 1638400000000000
    | 10 => -3246293417658958929 / 409600000000000000
    | 11 => 3866847051088725437 / 20480000000000000
    | 12 => -5893125962952266637 / 2048000000000000000
    | 13 => 185666331346196803 / 40960000000000000
    | 14 => 8424048080433361841 / 10240000000000000000
    | 15 => -26023519209897 / 640000000000000
    | 16 => 377663549117099091 / 10240000000000000000
    | 17 => -54971181661539 / 40960000000000000
    | 18 => 5683650891706381 / 10240000000000000000
    | 19 => -17008467003 / 4096000000000000
    | 20 => 7077856768719 / 2560000000000000000
    | 22 => 11005478649 / 2560000000000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYNV r ^ 2) 23 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYNV]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- Three signed monic projections and full squared mass of NV. -/
theorem self_my_raw_nv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν selfMYNV
      (7164450103231 / 38438400000 + 6210526817114421 / 167772160000000 * Real.pi)
      (129432282491 / 44844800000 - 370379221858473 / 587202560000000 * Real.pi)
      (-2904283859 / 19819800000 - 245136071974481 / 14763950080000000 * Real.pi)
      (118365278147930298900821381 / 2428800000000000000000 +
        751473915902205965745037581 / 54975581388800000000000 * Real.pi) := by
  intro ν
  exact ⟨my_nv_zero a ha, my_nv_two a ha,
    my_nv_four a ha, my_nv_square a ha⟩

end HarmonicMap
