module

public import HarmonicMap.SixSphere.SelfECProfile
public import HarmonicMap.SixSphere.SelfCylParity
import HarmonicMap.SixSphere.SelfCylField
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular projections in the two round parity sectors

III.5B.2 and III.5H.1 of `main.tex`. Angular reversal multiplies the
projection of degree `i` by `(-1)^i`. The subtracted coordinate vanishes
under projection except in degree one, where the even round sector
cancels it between opposite latitudes.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem hb_round_flip {v w : 𝔽 → ℝ}
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (k : Fin 6) (d : ℝ) (i : ℕ) (hi : i ≠ 1 ∨ d = 1) :
    let c := d * (-1 : ℝ) ^ i
    harmonicProj 5 i (fun η : 𝕋 => (v η + d * w (-(η : 𝔽))) / 2) =
      harmonicProj 5 i (fun η : 𝕋 =>
        1 / 2 * ((v η - (η : 𝔽) k) + c * (w η - (η : 𝔽) k))) := by
  intro c
  have mv := memLp_sphere_of_continuousOn_homExt 5 v hv.continuousOn
  have mw := memLp_sphere_of_continuousOn_homExt 5 w hw.continuousOn
  have mn := memLp_sphere_of_continuousOn_homExt 5 (fun ξ => w (-ξ))
    (contDiffOn_homExt_comp_neg hw).continuousOn
  have ms : MemLp (fun η : 𝕋 => 1 / 2 * v η + c / 2 * w η) 2 σ :=
    (mv.const_mul (1 / 2)).add (mw.const_mul (c / 2))
  let P : 𝔽 →L[ℝ] ℝ := EuclideanSpace.proj k
  have mk : MemLp (fun η : 𝕋 => (η : 𝔽) k) 2 σ :=
    memLp_of_continuous_sphere (P.continuous.comp continuous_subtype_val)
  have hz : (-(1 + c) / 2) • harmonicProj 5 i (fun η : 𝕋 => (η : 𝔽) k) = 0 := by
    by_cases h : i = 1
    · have hd : d = 1 := hi.resolve_left (not_not.mpr h)
      simp [c, hd, h]
    · have hlin : harmonicProj 5 i (fun η : 𝕋 => (η : 𝔽) k) = 0 := by
        simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using
          harmonicProj_inner_linear (d := 5) (EuclideanSpace.single k 1) h
      rw [hlin, smul_zero]
  have h₁ : (fun η : 𝕋 => (v η + d * w (-(η : 𝔽))) / 2) =
      fun η : 𝕋 => 1 / 2 * v η + d / 2 * w (-(η : 𝔽)) := by
    funext η
    ring
  have h₂ : (fun η : 𝕋 => 1 / 2 * ((v η - (η : 𝔽) k) + c * (w η - (η : 𝔽) k))) =
      fun η : 𝕋 => 1 * (1 / 2 * v η + c / 2 * w η) + (-(1 + c) / 2) * (η : 𝔽) k := by
    funext η
    ring
  rw [h₁, h₂, harmonicProj_linear_combo 1 (-(1 + c) / 2) ms.coeFn_toLp.symm mk.coeFn_toLp.symm,
    hz, add_zero, one_smul,
    harmonicProj_linear_combo _ _ mv.coeFn_toLp.symm mn.coeFn_toLp.symm,
    harmonicProj_linear_combo _ _ mv.coeFn_toLp.symm mw.coeFn_toLp.symm,
    harmonicProj_neg hw i, smul_smul, show d / 2 * (-1 : ℝ) ^ i = c / 2 by unfold c; ring]

/-- Identify the projected strong displacement and weighted velocity with
the corresponding scalar round sector in each admissible angular degree. -/
theorem self_hb_round_profile {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 6) (odd : Bool)
    (i : ℕ) (hi : i ≠ 1 ∨ odd = false) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let c : ℝ := (if odd then -1 else 1) * (-1 : ℝ) ^ i
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t l => harmonicProj 5 i (fun η : 𝕋 => F t η l)
    let X := fun t l => harmonicProj 5 i (fun η : 𝕋 => D t η l)
    let y := fun ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := if odd then (fun ξ => (y ξ - y (-ξ)) / 2) else (fun ξ => (y ξ + y (-ξ)) / 2)
    let V := fun t => harmonicProj 5 i (fun η : 𝕋 => H (Z t η))
    let W := fun t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt H) (Z t η) a)
    (∀ t ∈ Icc (-1 : ℝ) 1, V t = x t k) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, W t = X t k := by
  intro B a r Z q d c F D x X y H V W
  obtain ⟨he, ho, -⟩ := self_cyl_parity hu (f k.castSucc) a
  have hH : ContDiffOn ℝ ∞ (homExt H) {0}ᶜ := by
    unfold H
    split
    · exact ho
    · exact he
  let δ : ℝ := if odd then -1 else 1
  have hδ : i ≠ 1 ∨ δ = 1 := hi.imp_right fun h => by simp [δ, h]
  have hform (ξ : 𝔼) : H ξ = (y ξ + δ * y (-ξ)) / 2 := by
    unfold H δ
    split
    · rw [neg_one_mul, ← sub_eq_add_neg]
    · rw [one_mul]
  obtain ⟨L, hL, -⟩ := self_angular_frame e
  have hZ (t : ℝ) (w : 𝔽) : Z (-t) (-w) = -Z t w := by
    unfold Z r
    rw [← show ⇑L = B from funext hL, neg_sq, smul_neg, map_neg, neg_smul, neg_add]
  let g := fun t w => y (Z t w)
  have hg (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ContDiffOn ℝ ∞ (homExt (g t)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 t
      ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))).inner ℝ contDiffOn_const
  have hV (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : V t = x t k := by
    have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
    have h : (fun η : 𝕋 => H (Z t η)) =
        fun η : 𝕋 => (g t η + δ * g (-t) (-(η : 𝔽))) / 2 := by
      funext η
      unfold g
      rw [hform, hZ]
    unfold V
    rw [h]
    exact hb_round_flip (hg t ht) (hg (-t) hn) k δ i hδ
  refine ⟨hV, ?_⟩
  obtain ⟨_, _, _, _, hfield⟩ := self_cyl_field hH e
  have dv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt V ((1 - t ^ 2)⁻¹ • W t) t :=
    (hfield i).2.2.2
  intro t ht
  have dx : HasDerivAt (fun z => x z k) ((1 - t ^ 2)⁻¹ • X t k) t :=
    hasDerivAt_pi.mp ((self_ec_profile hu e f c i).2.2 t ht) k
  have hs : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  apply smul_right_injective _ (inv_ne_zero hs.ne')
  refine (dv t ht).unique (dx.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  exact hV z (Ioo_subset_Icc_self hz)

end HarmonicMap
