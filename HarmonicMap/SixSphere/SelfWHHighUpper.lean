module

public import HarmonicMap.SixSphere.SelfWJUpper
public import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAWProjection
import HarmonicMap.SixSphere.SelfAWDiagonalProfiles

/-!
# The angular gradient tail on the link

III.4E.2 of `main.tex`. The upper energy series in the
estimate integrated over the height is the one already used in
III.4E.1.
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

/-- The energy series beginning at angular degree four. -/
theorem self_wh_high_upper {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let V := fun n z => harmonicProj 5 n (fun η : 𝕋 => y z η)
    let W := fun i z => 3 * L (i + 4) * ‖V (i + 4) z‖ ^ 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun z => ∑' i, W i z) ν ∧
      (∑' i, ∫ z, W i z ∂ν) = ∫ z, ∑' i, W i z ∂ν := by
  intro I a b r F w y L V W ν
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hs (z : ℝ) (hz : 0 < 1 - z ^ 2) : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z (sub_pos.mp hz).le).inner ℝ contDiffOn_const
  have hj (n) : ContinuousOn (fun z => harmonicProj 5 n (fun η : 𝕋 => y z η)) (Icc (-1) 1) :=
    (self_aw_projection hu e b n).1
  obtain ⟨-, -, hg, -⟩ := self_aw_diagonal_profiles hu e f
  obtain ⟨hi, -, h⟩ := self_wj_upper a ha (y := y) hg hs hj
  exact ⟨hi, h.tsum_eq⟩

end HarmonicMap
