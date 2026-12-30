module

public import HarmonicMap.SixSphere.SelfHBProfiles
public import HarmonicMap.SixSphere.SelfHBRows
public import HarmonicMap.SixSphere.SelfHBGapLink
public import HarmonicMap.SixSphere.SelfHBAdjusted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Even quadratic terms on the smooth link

III.5D.1 of `main.tex`. The height derivative has the opposite
parity to the field. Its lowering component enters (SC3).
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

/-- The even row of (HB) with all three charges on the original link. -/
theorem self_hb_even_row {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (1 : ℝ) • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - (1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 2 (fun η : 𝕋 => D t η k)
    let b := fun t k => harmonicProj 5 4 (fun η : 𝕋 => F t η k)
    let j := fun t k => harmonicProj 5 2 (fun η : 𝕋 => currentOperator (F t) η k)
    let C := fun t => ∑ k, ⟪j t k, x t k⟫
    let L := fun t => (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (b t k)
    let V := fun t => selfHBAngular p (r t) (C t) (x t) (L t)
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let Y := fun t => ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (x t k)‖ ^ 2
    let U := fun t => ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (X t k)‖ ^ 2
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => selfWRBc + 1.14 * s t
    let Q := fun t => W t * (∑ k, ‖X t k‖ ^ 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun t => selfHBForm false p (r t) (x t) (X t)
    let K := fun t => (26 + 5.28 * s t) * Y t + 5.5 * U t
    Integrable V ν ∧ Integrable Q ν ∧ Integrable H ν ∧ Integrable M ν ∧ Integrable K ν ∧
      (∫ t, H t ∂ν) + 0.42 * (∫ t, M t ∂ν) + (∫ t, K t ∂ν) ≤
        (∫ t, V t ∂ν) + ∫ t, Q t ∂ν := by
  intro B a r Z q d F D x X b j C L V M Y U s W Q ν H K
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cv, cm, cy, cu, cq⟩ := self_hb_profiles hu e f 1 p
  obtain ⟨cx, cX, -⟩ := self_ec_profile hu e f 1 2
  have iv : Integrable V ν := self_pair_integrable a ha cv
  have iq : Integrable Q ν := self_pair_integrable a ha cq
  have ih : Integrable H ν := self_pair_integrable a ha (self_hb_continuous false p cx cX)
  have im : Integrable M ν := self_pair_integrable a ha cm
  have ck : ContinuousOn (fun t => 26 + 5.28 * s t) (Icc (-1) 1) := by unfold s; fun_prop
  have ik : Integrable K ν := self_pair_integrable a ha
    ((ck.mul cy).add (continuousOn_const.mul cu))
  have ih' : Integrable (fun t => H t + 0.42 * M t) ν := ih.add (im.const_mul _)
  refine ⟨iv, iq, ih, im, ik, ?_⟩
  rw [← integral_const_mul, ← integral_add ih (im.const_mul _), ← integral_add ih' ik,
    ← integral_add iv iq]
  refine integral_mono_ae (ih'.add ik) (iv.add iq) ?_
  filter_upwards [(self_angular_poles a ha).1] with t hs
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hr : r t ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg t))
  have h := (self_hb_rows p (r := r t) (Real.sqrt_nonneg _) hr
    (self_hb_regular hu e f 1 t ht) (X t)).1
  dsimp only at h
  rw [show r t ^ 2 = s t from Real.sq_sqrt hs.le] at h
  exact h

end HarmonicMap
