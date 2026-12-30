module

public import HarmonicMap.SixSphere.SelfOCFiveLinear
public import HarmonicMap.Defs.SelfAKFrame
import HarmonicMap.SixSphere.SelfAKLinkProfiles
import HarmonicMap.SixSphere.SelfOCFourMass
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfWDParityContinuous
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular mass of the symmetric profile

III.5F.3 of `main.tex`. Reversal of the angular variable changes the sign
of degree one, so the even antipodal projection gives the odd difference
of the raw angular matrices. Its symmetric part costs at most the total
mass in this angular degree.
-/

open MeasureTheory Metric Set Finset
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓗" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_angular_flip {v w : 𝔽 → ℝ}
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (k : Fin 6) :
    harmonicProj 5 1 (fun η : 𝕋 => (v η + w (-(η : 𝔽))) / 2) =
      harmonicProj 5 1 (fun η : 𝕋 =>
        1 / 2 * ((v η - (η : 𝔽) k) + (-1) * (w η - (η : 𝔽) k))) := by
  have mv := memLp_sphere_of_continuousOn_homExt 5 v hv.continuousOn
  have mw := memLp_sphere_of_continuousOn_homExt 5 w hw.continuousOn
  have mn := memLp_sphere_of_continuousOn_homExt 5 (fun ξ => w (-ξ))
    (contDiffOn_homExt_comp_neg hw).continuousOn
  have h₁ (η : 𝕋) : (v η + w (-(η : 𝔽))) / 2 =
      1 / 2 * v η + 1 / 2 * w (-(η : 𝔽)) := by ring
  have h₂ (η : 𝕋) : 1 / 2 * ((v η - (η : 𝔽) k) + (-1) * (w η - (η : 𝔽) k)) =
      1 / 2 * v η + -(1 / 2) * w η := by ring
  simp_rw [h₁, h₂]
  rw [harmonicProj_linear_combo _ _ mv.coeFn_toLp.symm mn.coeFn_toLp.symm,
    harmonicProj_linear_combo _ _ mv.coeFn_toLp.symm mw.coeFn_toLp.symm,
    harmonicProj_neg hw, pow_one, neg_one_smul, smul_neg, neg_smul]

private theorem os_angular_rows (M : 𝕄) (V : Fin 7 → 𝓗)
    (hv : ∀ i : Fin 6, ⇑(V i.castSucc) =ᵐ[σ]
      fun η => Matrix.toEuclideanLin M (η : 𝔽) i) :
    ‖selfAKSym M‖ ^ 2 ≤ ∑ k, ‖V k‖ ^ 2 := by
  have h := self_oc_four_mass M (V := fun i : Fin 6 => V i.castSucc) hv
  rw [Fin.sum_univ_castSucc, ← h, (self_ak_frame M).2.2.2.2]
  linarith only [sq_nonneg (selfAKTrace M), sq_nonneg ‖selfAKSkew M‖,
    sq_nonneg ‖V (Fin.last 6)‖]

/-- The symmetric first angular profile is covered by the full even antipodal sector. -/
theorem self_os_angular {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let A := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A t - A (-t))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 7) (t : ℝ) (w : 𝔽) => (⟪u (Z t w), f k⟫ : ℝ)
    let Y := fun k t => harmonicProj 5 1 (fun η : 𝕋 => (y k t η + y k (-t) (-(η : 𝔽))) / 2)
    let S := fun t => selfAKSym (O t)
    Integrable (fun t => ‖S t‖ ^ 2) ν ∧
      (∫ t, ‖S t‖ ^ 2 ∂ν) ≤ ∑ k, ∫ t, ‖Y k t‖ ^ 2 ∂ν := by
  intro ι a r Z A O ν y Y S
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cs : ContinuousOn S (Icc (-1) 1) := by
    have h := (self_ak_link_profiles hu e f (-1)).1
    simp only [neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  have iS : Integrable (fun t => ‖S t‖ ^ 2) ν := self_pair_integrable a ha (cs.norm.pow 2)
  have iY (k : Fin 7) : Integrable (fun t => ‖Y k t‖ ^ 2) ν := by
    let w := Equiv.swap (Fin.last 6) k
    have hw : f.reindex w (Fin.last 6) = f k := by
      rw [OrthonormalBasis.reindex_apply]
      simp [w]
    have h := (self_wd_parity_continuous hu e (f.reindex w) 1).1
    rw [hw] at h
    exact self_pair_integrable a ha (h.norm.pow 2)
  have hy (k : Fin 7) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ContDiffOn ℝ ∞ (homExt (y k t)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 t
      ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))).inner ℝ contDiffOn_const
  refine ⟨iS, ?_⟩
  rw [← integral_finsetSum _ (fun k _ => iY k)]
  refine integral_mono_ae iS (integrable_finsetSum _ (fun k _ => iY k)) ?_
  filter_upwards [(self_angular_poles a ha).1] with t h
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  refine os_angular_rows (O t) (fun k => Y k t) fun i => ?_
  dsimp only [Y]
  rw [os_angular_flip (hy i.castSucc t ht) (hy i.castSucc (-t) hn) i]
  exact (self_oc_five_linear hu e f t ht).1 i

end HarmonicMap
