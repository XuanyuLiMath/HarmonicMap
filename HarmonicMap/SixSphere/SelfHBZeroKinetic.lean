module

public import HarmonicMap.SixSphere.SelfFEProfiles
public import HarmonicMap.SixSphere.SelfCylParity
public import HarmonicMap.SixSphere.SelfCylField
public import HarmonicMap.SixSphere.SelfCylSlices
public import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.Link.DegreeMass
import HarmonicMap.Sphere.ParityParts
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Angular zero in the even round spectrum

III.5C.1 and III.5H.1 of `main.tex`. Differentiate the projected profile on interior
latitudes to identify its ordinary kinetic term with that of (SC3).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem hb_zero_value {v w : 𝔽 → ℝ} {φ : 𝓗} {x y : ℝ}
    (cv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (cw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (hv : harmonicProj 5 0 (fun η : 𝕋 => v η) = x • φ)
    (hw : harmonicProj 5 0 (fun η : 𝕋 => w η) = y • φ) :
    harmonicProj 5 0 (fun η : 𝕋 => (v η + w (-(η : 𝔽))) / 2) = ((x + y) / 2) • φ := by
  have hm := memLp_sphere_of_continuousOn_homExt 5 v cv.continuousOn
  have hn := memLp_sphere_of_continuousOn_homExt 5 (fun ξ => w (-ξ))
    (contDiffOn_homExt_comp_neg cw).continuousOn
  have hf : (fun η : 𝕋 => (v η + w (-(η : 𝔽))) / 2) =
      fun η : 𝕋 => 1 / 2 * v η + 1 / 2 * w (-(η : 𝔽)) := by
    funext η
    ring
  rw [hf, harmonicProj_linear_combo _ _ hm.coeFn_toLp.symm hn.coeFn_toLp.symm,
    harmonicProj_neg cw 0, pow_zero, one_smul, hv, hw,
    ← smul_add, ← add_smul, smul_smul]
  exact congrArg (· • φ) (show 1 / 2 * (x + y) = (x + y) / 2 by ring)

/-- The even round zero column has the scaled derivative of the even mean. -/
theorem self_hb_zero_kinetic {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 6) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let H := fun t (i : Fin 6) => ∫ η, (⟪conformalField u a (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let D := fun t => WithLp.toLp 2 (fun i => (H t i - H (-t) i) / 2)
    let y := fun ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let U := fun ξ => (y ξ + y (-ξ)) / 2
    let W := fun t => harmonicProj 5 0 (fun η : 𝕋 => fderiv ℝ (homExt U) (X t η) a)
    ∀ t ∈ Ioo (-1 : ℝ) 1, ‖W t‖ ^ 2 = D t k ^ 2 := by
  intro B a s X H D y U W
  let Y := fun t (i : Fin 6) => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ
  let F := fun t => WithLp.toLp 2 (fun i => (Y t i + Y (-t) i) / 2)
  let v := fun t (w : 𝔽) => y (B (Real.sqrt (s t) • w) + t • a)
  let V := fun t => harmonicProj 5 0 (fun η : 𝕋 => U (X t η))
  have cv (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ContDiffOn ℝ ∞ (homExt (v t)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 t
      ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))).inner ℝ contDiffOn_const
  obtain ⟨φ, hφ, hp⟩ := exists_harmonicProj_zero 5
  have ht (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      harmonicProj 5 0 (fun η : 𝕋 => v t η) = Y t k • φ := hp _ (cv t ht)
  have hv (t : ℝ) (h : t ∈ Icc (-1 : ℝ) 1) : V t = F t k • φ := by
    have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg h.2, neg_le.mp h.1⟩
    have he : V t = harmonicProj 5 0 (fun η : 𝕋 => (v t η + v (-t) (-(η : 𝔽))) / 2) :=
      congrFun (congrFun (self_cyl_slices y e).1 0) t
    exact he.trans (hb_zero_value (cv t h) (cv (-t) hn) (ht t h) (ht (-t) hn))
  intro t h
  have hu' : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ := (self_cyl_parity hu (f k.castSucc) a).1
  obtain ⟨_, _, _, _, hc⟩ := self_cyl_field hu' e
  have hv' : HasDerivAt V ((s t)⁻¹ • W t) t := (hc 0).2.2.2 t h
  have hd : HasDerivAt (fun z => F z k) (D t k / s t) t :=
    (self_fe_profiles hu e f k).2.2.1 t h
  have hs : 0 < s t := by unfold s; nlinarith [h.1, h.2]
  have he : W t = D t k • φ := by
    apply smul_right_injective _ (inv_ne_zero hs.ne')
    change (s t)⁻¹ • W t = (s t)⁻¹ • (D t k • φ)
    rw [smul_smul, mul_comm (s t)⁻¹, ← div_eq_mul_inv]
    refine hv'.unique ((hd.smul_const φ).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds h] with z hz
    exact hv z (Ioo_subset_Icc_self hz)
  rw [he, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hφ,
    mul_one, sq]

end HarmonicMap
