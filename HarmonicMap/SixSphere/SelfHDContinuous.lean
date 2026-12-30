module

public import HarmonicMap.SixSphere.SelfHDProfile
public import HarmonicMap.SixSphere.SelfHBRegular
public import HarmonicMap.SixSphere.SelfAWMean
public import HarmonicMap.SixSphere.SelfAdjacentContinuous
public import HarmonicMap.SixSphere.SelfAngularFrame
public import HarmonicMap.SixSphere.SelfStrongBasis

/-!
# Continuity of the reflected meridian derivative

III.5B.2 of `main.tex`. The angular field stays smooth
at either pole. The projected derivative is continuous on each slice.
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

/-- Each reflected displacement is smooth and each weighted derivative is continuous. -/
theorem self_hd_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffOn ℝ ∞ (homExt (F t)) {0}ᶜ ∧
      Continuous (fun η : 𝕋 => D t η) := by
  intro B a r Z q d F D t ht
  refine ⟨self_hb_regular hu e f c t ht, ?_⟩
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  obtain ⟨-, cD, -⟩ := self_adjacent_continuous hu B' a h (e.norm_eq_one _)
  rw [show ⇑B' = B from funext hB] at cD
  obtain ⟨C, -, -, hC⟩ := self_strong_basis f
  let L := C.toContinuousLinearMap.adjoint
  let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
  have hL : ⇑L = P := hC
  have hd (z) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => d z η := by
    change Continuous fun η : 𝕋 => P (conformalField u a (Z z η))
    rw [← hL]
    exact L.continuous.comp
      (self_aw_slice (g := fun t (η : 𝕋) => conformalField u a (Z t η)) cD hz)
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  exact ((hd t ht).sub ((hd (-t) hn).const_smul c)).const_smul (1 / 2 : ℝ)

end HarmonicMap
