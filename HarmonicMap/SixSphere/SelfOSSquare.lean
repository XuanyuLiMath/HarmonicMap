module

public import HarmonicMap.SixSphere.SelfSCIntegral
public import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfOS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact square of the odd symmetric potential

III.5F.2 of `main.tex`. Use the signed height law with the
factor four times squared height over squared radius. The only
nonrational moment left in the comparison is the mean radius.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The centered second moment in (5F.4). -/
theorem self_os_square (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let w := fun t : ℝ => 4 * t ^ 2 / (1 - t ^ 2)
    let F := fun t => w t * (selfOSPotential (r t) + 0.60) ^ 2
    Integrable F ν ∧ (∫ t, F t ∂ν) < 0.252 := by
  intro ν r w F
  let P := fun x : ℝ => 4 * (1 - x ^ 2) * (selfOSPotential x + 0.60) ^ 2
  let V := fun M : ℝ =>
    717129246440447812382294151068958843533 / 335388897043200000000000000000000000 -
    685045320625533431739876101 / 294912000000000000000000 * M
  let c : ℕ → ℝ
    | 0 => 127759778687562708964811 / 15360000000000000000
    | 1 => -71996589488077481089 / 3000000000000000
    | 2 => 35924812042658031783079937 / 2048000000000000000000
    | 3 => 9650724024082641129781 / 225000000000000000
    | 4 => -198685192901780580292259545367 / 2764800000000000000000000
    | 5 => -98031990772216730102417 / 3600000000000000000
    | 6 => 328291541819106809059987770252769 / 3317760000000000000000000000
    | 7 => 5285483385315434142697 / 450000000000000000
    | 8 => -319309793470389311850755015020913 / 3317760000000000000000000000
    | 9 => -1505692849484362888751 / 720000000000000000
    | 10 => 29008783834922321385216367447639 / 414720000000000000000000000
    | 11 => -49286058920199206663 / 60000000000000000
    | 12 => -161476179101455293622560868427 / 4147200000000000000000000
    | 13 => 266004912981297965957 / 400000000000000000
    | 14 => 9136450367762718747590325240377 / 552960000000000000000000000
    | 15 => -2074873943379363171 / 100000000000000000
    | 16 => -327493335609248695260963786757 / 61440000000000000000000000
    | 17 => -7966776097590170553 / 400000000000000000
    | 18 => 6080568994418701859560838387 / 5120000000000000000000000
    | 19 => 109195283439 / 2000000000000000
    | 20 => -188426600520222514835070367 / 1280000000000000000000000
    | 22 => 6611314233747896112693 / 8192000000000000000000000
    | 24 => -45307805726827809 / 40960000000000000000000000
    | _ => 0
  have hp (x : ℝ) : P x = (21108186233941556689 / 409600000000000000) +
      (-5596629852563167 / 5000000000000) * x +
      x ^ 2 * ∑ j ∈ Finset.range 25, c j * x ^ j := by
    norm_num [Finset.sum_range_succ, c]
    unfold P selfOSPotential selfOSU selfOSU' selfOSPhi selfOSM selfOSCB selfOSCV selfOSB selfOSNu
    ring
  obtain ⟨i, h⟩ := self_sc_integral a ha P _ _ _ c V hp (by
    intro M
    norm_num [Finset.sum_range_succ, c, selfWRMoment, V]
    ring)
  have he : F =ᵐ[ν] fun t => P (r t) / (1 - t ^ 2) := by
    filter_upwards [(self_even_radius a ha).2.2.2.2.2.2] with t ht
    have hs : r t ^ 2 = 1 - t ^ 2 := ht.1
    unfold F w P
    rw [hs]
    ring
  refine ⟨i.congr he.symm, ?_⟩
  have h' : (∫ t, F t ∂ν) = V (75 * Real.pi / 256) := (integral_congr_ae he).trans h
  rw [h']
  unfold V
  linarith only [Real.pi_gt_d6]

end HarmonicMap
