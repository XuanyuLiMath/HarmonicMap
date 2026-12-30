module

public import HarmonicMap.SixSphere.SelfWRRegular
import HarmonicMap.SixSphere.SelfStrongBasis
import HarmonicMap.SixSphere.SelfJCMeridian
import HarmonicMap.SixSphere.SelfWHSixLift
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.Sphere.ParityParts
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The first moment of the angular contraction

III.5C.3 of `main.tex`. The angular coordinate tests recover the vector
moment from the degree-one projection. This fixed linear map commutes
with the weighted meridian derivative.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓗" => Lp ℝ 2 σ
local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

private theorem sc_first_linear :
    ∃ K : 𝓗 →L[ℝ] 𝔽, ∀ g : 𝕋 → ℝ, Continuous g →
      (∫ η, g η • (η : 𝔽) ∂σ) = K (harmonicProj 5 1 g) := by
  let v := fun i : Fin 6 => (EuclideanSpace.single i 1 : 𝔽)
  let w := fun i => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), v i⟫ : ℝ))
  let K : 𝓗 →L[ℝ] 𝔽 :=
    { toFun := fun x => WithLp.toLp 2 (fun i => ⟪x, w i⟫)
      map_add' := by
        intro x y
        ext i
        exact inner_add_left _ _ _
      map_smul' := by
        intro t x
        ext i
        exact real_inner_smul_left _ _ _
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp
        (continuous_pi fun i => continuous_id.inner (𝕜 := ℝ) (continuous_const (y := w i))) }
  refine ⟨K, fun g hg => ?_⟩
  have hm : MemLp g 2 σ := memLp_of_continuous_sphere hg
  have hi : Integrable (fun η => g η • (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ (hg.smul continuous_subtype_val)
  ext i
  let P : 𝔽 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hw : w i ∈ sphericalHarmonic 5 1 := (self_wh_six_lift (v i)).1
  have he : ⇑(w i) =ᵐ[σ] fun η => (η : 𝔽) i := by
    refine (self_wh_six_lift (v i)).2.1.trans (ae_of_all _ fun η => ?_)
    simp only [v, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  change P (∫ η, g η • (η : 𝔽) ∂σ) = ⟪harmonicProj 5 1 g, w i⟫
  rw [← P.integral_comp_comm hi, harmonicProj_of_ae_eq hm.coeFn_toLp.symm,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw,
    inner_eq_integral_of_aeeq _ _ hm.coeFn_toLp he]
  rfl

private theorem sc_first_regular {g h : ℝ → 𝕋 → ℝ}
    (cg : ContinuousOn g.uncurry 𝕂) (ch : ContinuousOn h.uncurry 𝕂)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ η, HasDerivAt (fun z => g z η) (h t η / (1 - t ^ 2)) t) :
    let G := fun t => ∫ η, g t η • (η : 𝔽) ∂σ
    let H := fun t => ∫ η, h t η • (η : 𝔽) ∂σ
    ContinuousOn G (Icc (-1) 1) ∧ ContinuousOn H (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G ((1 - t ^ 2)⁻¹ • H t) t := by
  intro G H
  obtain ⟨K, hK⟩ := sc_first_linear
  obtain ⟨cx, cy, dx⟩ := self_pair_projection 1 cg ch hd
  have hg (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : G t = K (harmonicProj 5 1 (g t)) :=
    hK _ (self_aw_slice cg ht)
  have hh (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : H t = K (harmonicProj 5 1 (h t)) :=
    hK _ (self_aw_slice ch ht)
  refine ⟨(K.continuous.comp_continuousOn cx).congr hg,
    (K.continuous.comp_continuousOn cy).congr hh, fun t ht => ?_⟩
  rw [hh t (Ioo_subset_Icc_self ht), ← map_smul]
  refine (K.hasFDerivAt.comp_hasDerivAt t (dx t ht)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  exact hg z (Ioo_subset_Icc_self hz)

/-- The first angular moment and its weighted derivative extend continuously to the poles. -/
theorem self_sc_first {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (X t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let H := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (conformalField u a (X t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    ContinuousOn G (Icc (-1) 1) ∧ ContinuousOn H (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G ((s t)⁻¹ • H t) t := by
  intro B a s X J G H
  obtain ⟨B', hb, h, -⟩ := self_angular_frame e
  obtain ⟨C, -, -, hC⟩ := self_strong_basis f
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have he : ⇑B' = B := funext hb
  have hj : Continuous J := by
    rw [← show ⇑C.toContinuousLinearMap.adjoint = J from hC]
    exact C.toContinuousLinearMap.adjoint.continuous
  have hJ (η : 𝕋) (v : 𝔼) : ⟪(η : 𝔽), J v⟫ = ⟪v, C η⟫ := by
    rw [real_inner_comm, ← show ⇑C.toContinuousLinearMap.adjoint = J from hC]
    exact ContinuousLinearMap.adjoint_inner_left C.toContinuousLinearMap η v
  obtain ⟨cu, cd, -⟩ := self_adjacent_continuous hu B' a h ha
  rw [he] at cu cd
  have cη : Continuous (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) := continuous_subtype_val.comp continuous_snd
  let g := fun t (η : 𝕋) => (⟪(η : 𝔽), J (u (X t η))⟫ : ℝ)
  let d := fun t (η : 𝕋) => (⟪(η : 𝔽), J (conformalField u a (X t η))⟫ : ℝ)
  refine sc_first_regular (g := g) (h := d)
    (cη.continuousOn.inner (𝕜 := ℝ) (hj.comp_continuousOn cu))
    (cη.continuousOn.inner (𝕜 := ℝ) (hj.comp_continuousOn cd)) (fun t ht η => ?_)
  have hd := (self_jc_meridian hu B' a h ha (C η) η).2.2 t ht
  rw [he] at hd
  simp only [g, d, hJ]
  exact hd

end HarmonicMap
