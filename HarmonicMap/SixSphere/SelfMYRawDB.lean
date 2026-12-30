module

public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw radial moments of DB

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

private theorem my_db_zero (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYDB (r t) ∂ν) =
      6788835023 / 21000000 + 406866429207081009 / 3355443200000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => -16706421 / 20000
    | 1 => 140133010779 / 64000000
    | 2 => 3258591849 / 2000000
    | 3 => -12707585904591 / 6400000000
    | 4 => -312067603 / 1000000
    | 5 => -7162840197 / 125000000
    | 6 => -504339 / 2000000
    | 7 => 1174612977 / 128000000
    | 9 => 2087722791 / 8000000000
    | 11 => -27380727 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYDB r) 12 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYDB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_db_two (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, (1 - (r t) ^ 2 - 1 / 7) * selfMYDB (r t) ∂ν) =
      -336037470199 / 10510500000 + 516891232657027701 / 46976204800000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => -50119263 / 70000
    | 1 => 420399032337 / 224000000
    | 2 => 15623022897 / 7000000
    | 3 => -87169311486423 / 22400000000
    | 4 => -26554954179 / 14000000
    | 5 => 433763384118093 / 224000000000
    | 6 => 545740051 / 1750000
    | 7 => 3649432274631 / 56000000000
    | 8 => 504339 / 2000000
    | 9 => -143247668769 / 16000000000
    | 11 => -5862052251 / 22400000000
    | 13 => 27380727 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    (1 - r ^ 2 - 1 / 7) * selfMYDB r) 14 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYDB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_db_four (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, ((1 - (r t) ^ 2) ^ 2 - 6 / 11 * (1 - (r t) ^ 2) + 1 / 33) * selfMYDB (r t) ∂ν) =
      -625143884 / 1548421875 - 17577893601117441 / 26843545600000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => -5568807 / 13750
    | 1 => 46711003593 / 44000000
    | 2 => 2756839383 / 1375000
    | 3 => -18249163046097 / 4400000000
    | 4 => -55382440337 / 16500000
    | 5 => 444389691792369 / 88000000000
    | 6 => 45827983827 / 22000000
    | 7 => -60728370969963 / 32000000000
    | 8 => -311700811 / 1000000
    | 9 => -775764744267 / 11000000000
    | 10 => -504339 / 2000000
    | 11 => 140746608981 / 16000000000
    | 13 => 2097679419 / 8000000000
    | 15 => -27380727 / 32000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    ((1 - r ^ 2) ^ 2 - 6 / 11 * (1 - r ^ 2) + 1 / 33) * selfMYDB r) 16 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYDB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

private theorem my_db_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMYDB (r t) ^ 2 ∂ν) =
      308108824056418713934511340021 / 920920000000000000000000 +
        2842795520785020877544144601 / 53687091200000000000000 * Real.pi := by
  intro ν r
  let c : ℕ → ℝ
    | 0 => 279104502629241 / 400000000
    | 1 => -2341121074071511959 / 640000000000
    | 2 => 8488070095651344727641 / 4096000000000000
    | 3 => 334467283358020809591 / 32000000000000
    | 4 => -1130315974772070927735189 / 204800000000000000
    | 5 => -49542343433862221548719 / 6400000000000000
    | 6 => 109569328834627617007096161 / 40960000000000000000
    | 7 => 16577547090608745799731 / 16000000000000000
    | 8 => 4663123676968400119556039 / 12800000000000000000
    | 9 => 2119458043558354264587 / 32000000000000000
    | 10 => -8155607309008454145703719 / 256000000000000000000
    | 11 => -38774159726222338029 / 8000000000000000
    | 12 => -26773810283271690471303 / 12800000000000000000
    | 13 => -5449408574300414757 / 32000000000000000
    | 14 => 29542907310658892376687 / 512000000000000000000
    | 15 => 6438797793907083 / 16000000000000000
    | 16 => 312809246039225213883 / 64000000000000000000
    | 17 => 13809168474453 / 32000000000000000
    | 18 => 13414126151506533849 / 256000000000000000000
    | 20 => -57163367792049057 / 128000000000000000000
    | 22 => 749704211048529 / 1024000000000000000000
    | _ => 0
  refine self_my_integral a ha (fun r =>
    selfMYDB r ^ 2) 23 c _ ?_ ?_
  · intro x
    norm_num [sum_range_succ, c, selfMYDB]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

/-- Three signed monic projections and full squared mass of DB. -/
theorem self_my_raw_db (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMYRaw ν selfMYDB
      (6788835023 / 21000000 + 406866429207081009 / 3355443200000000 * Real.pi)
      (-336037470199 / 10510500000 + 516891232657027701 / 46976204800000000 * Real.pi)
      (-625143884 / 1548421875 - 17577893601117441 / 26843545600000000 * Real.pi)
      (308108824056418713934511340021 / 920920000000000000000000 +
        2842795520785020877544144601 / 53687091200000000000000 * Real.pi) := by
  intro ν
  exact ⟨my_db_zero a ha, my_db_two a ha,
    my_db_four a ha, my_db_square a ha⟩

end HarmonicMap
