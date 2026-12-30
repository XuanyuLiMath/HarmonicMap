module

public import HarmonicMap.SixSphere.SelfHDContinuous
public import HarmonicMap.SixSphere.SelfAWFourTangent
public import HarmonicMap.SixSphere.SelfStrongBasis

/-!
# Regularity of the original meridian profiles

III.4G.4 of `main.tex`. Project the angular map and the
conformal derivative in the same target frame.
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
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The unreflected profiles in (W7) and the conformal derivative in (2B.2). -/
theorem self_hd_original {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let p := fun t w => P (u (Z t w))
    let q := fun t w => p t w - w
    let d := fun t w => P (conformalField u a (Z t w))
    let C := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • f i.castSucc
    ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffOn ℝ ∞ (homExt (q t)) {0}ᶜ ∧
      Continuous (fun η : 𝕋 => d t η) ∧
      ∀ w, ⟪w, d t w⟫ = (⟪conformalField u a (Z t w), C w⟫ : ℝ) := by
  intro B a r Z P p q d C t ht
  obtain ⟨C', hC, -, hL⟩ := self_strong_basis f
  let L := C'.toContinuousLinearMap
  have he : ⇑L.adjoint = P := hL
  have hs : ContDiffOn ℝ ∞ (homExt (fun w => u (Z t w))) {0}ᶜ :=
    (self_aw_four_profiles hu e f).2.2.2 t ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
  refine ⟨?_, ?_, fun w => ?_⟩
  · change ContDiffOn ℝ ∞ (homExt (fun w => P (u (Z t w)) - w)) {0}ᶜ
    rw [← he]
    exact (self_aw_four_smooth hs 0 L.adjoint).2
  · obtain ⟨B', hB, h, -⟩ := self_angular_frame e
    obtain ⟨-, cD, -⟩ := self_adjacent_continuous hu B' a h (e.norm_eq_one _)
    rw [show ⇑B' = B from funext hB] at cD
    unfold d
    rw [← he]
    exact L.adjoint.continuous.comp
      (self_aw_slice (g := fun t (η : 𝕋) => conformalField u a (Z t η)) cD ht)
  · have hc : L w = C w := hC w
    unfold d
    rw [← he, ← hc, real_inner_comm _ w, ContinuousLinearMap.adjoint_inner_left]

end HarmonicMap
