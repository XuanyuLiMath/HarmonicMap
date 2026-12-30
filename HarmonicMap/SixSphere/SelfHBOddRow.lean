module

public import HarmonicMap.SixSphere.SelfHBProfiles
public import HarmonicMap.SixSphere.SelfHBRows
public import HarmonicMap.SixSphere.SelfHBGapLink
public import HarmonicMap.SixSphere.SelfHBAdjusted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd quadratic terms on the smooth link

III.5D.1 of `main.tex`. The height identity (2D.1) divides the
original kinetic term between the potential and the
adjusted derivative.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff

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

/-- The odd row of (HB) with all three charges on the original link. -/
theorem self_hb_odd_row {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 2 (fun η : 𝕋 => D t η k)
    let b := fun t k => harmonicProj 5 4 (fun η : 𝕋 => F t η k)
    let j := fun t k => harmonicProj 5 2 (fun η : 𝕋 => currentOperator (F t) η k)
    let C := fun t => ∑ k, ⟪j t k, x t k⟫
    let L := fun t => (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (b t k)
    let V := fun t => selfHBAngular p (r t) (C t) (x t) (L t)
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let Y := fun t => ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (x t k)‖ ^ 2
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => selfWRBc + 1.14 * s t
    let Q := fun t => W t * (∑ k, ‖X t k‖ ^ 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let R := fun t => X t - (1 / t) • x t
    let H := fun t => selfHBForm true p (r t) (x t) (R t)
    let N := fun t => t ^ 2 * M t
    Integrable V ν ∧ Integrable Q ν ∧ Integrable H ν ∧ Integrable N ν ∧ Integrable Y ν ∧
      (∫ t, H t ∂ν) + 10.81 * (∫ t, N t ∂ν) + 15 * (∫ t, Y t ∂ν) ≤
        (∫ t, V t ∂ν) + ∫ t, Q t ∂ν := by
  intro B a r Z q d F D x X b j C L V M Y s W Q ν R H N
  let G := fun t => (5 * selfWRBc + 7 * 1.14 * s t) * M t
  let P := fun t => W t * ∑ k, ‖R t k‖ ^ 2
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cv, cm, cy, -, -⟩ := self_hb_profiles hu e f (-1) p
  obtain ⟨cx, cX, dx⟩ := self_ec_profile hu e f (-1) 2
  obtain ⟨iq, ig, ip, hg⟩ := self_hb_gap_link hu e f 2
  have iP : Integrable P ν := ip
  have iG : Integrable G ν := ig
  have iv : Integrable V ν := self_pair_integrable a ha cv
  have ih : Integrable H ν := self_hb_adjusted a ha p cx cX (self_hb_equator q 2) dx
  have in' : Integrable N ν := self_pair_integrable a ha ((continuousOn_id.pow 2).mul cm)
  have iy : Integrable Y ν := self_pair_integrable a ha cy
  have ih' : Integrable (fun t => H t + 10.81 * N t) ν := ih.add (in'.const_mul _)
  have hv : Integrable (fun t => V t + P t) ν := iv.add ip
  have hq : (∫ t, Q t ∂ν) = (∫ t, G t ∂ν) + ∫ t, P t ∂ν := hg
  refine ⟨iv, iq, ih, in', iy, ?_⟩
  rw [hq, add_comm (∫ t, G t ∂ν), ← add_assoc (∫ t, V t ∂ν),
    ← integral_const_mul, ← integral_const_mul, ← integral_add ih (in'.const_mul _),
    ← integral_add ih' (iy.const_mul 15), ← integral_add iv iP, ← integral_add hv iG]
  refine integral_mono_ae (ih'.add (iy.const_mul 15)) (hv.add iG) ?_
  filter_upwards [(self_angular_poles a ha).1] with t hs
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hr : r t ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg t))
  have h := (self_hb_rows p (r := r t) (Real.sqrt_nonneg _) hr
    (self_hb_regular hu e f (-1) t ht) (R t)).2
  dsimp only at h
  rw [show r t ^ 2 = s t from Real.sq_sqrt hs.le, show 1 - s t = t ^ 2 by unfold s; ring] at h
  rw [mul_assoc 10.81] at h
  exact h

end HarmonicMap
