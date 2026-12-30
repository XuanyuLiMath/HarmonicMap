module

public import HarmonicMap.SixSphere.SelfAWDiagonalLink
import HarmonicMap.SixSphere.SelfWZMass
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Retaining the first two derivative modes

III.4G.4 of `main.tex`. In the diagonal term of (4C.2), discard the
nonnegative angular tail of the axial derivative after removing its mean.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The centered diagonal controls the first two axial modes at a nonpolar height. -/
theorem self_wz_kinetic {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (z : ℝ) (hz : 0 < 1 - z ^ 2) (A B S V : ℝ)
    (hb : 0 ≤ B + S / (1 - z ^ 2)) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let D := fun t (η : 𝕋) => (⟪conformalField u a (F t η), b⟫ : ℝ)
    let G := fun t (η : 𝕋) => gradNormSq (homExt (y t)) η
    let H := fun t (η : 𝕋) => gradNormSq (homExt w) (F t η)
    let M := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - (∫ η : 𝕋, y t η ∂σ) ^ 2
    let X := fun n t => harmonicProj 5 (n + 1) (D t)
    let s := 1 - z ^ 2
    let L := (B + S / s) * (∫ η, D z η ∂σ) ^ 2 + V * (∫ η : 𝕋, y z η ∂σ) ^ 2
    let R := ∫ η, B * D z η ^ 2 + A * G z η + S * H z η + V * y z η ^ 2 ∂σ
    (B + S / s) * ‖X 0 z‖ ^ 2 + (B + S / s) * ‖X 1 z‖ ^ 2 +
      ((A + S / s) * (∫ η, G z η ∂σ) + V * M z) ≤ R - L := by
  intro I
  obtain ⟨J, hI, h, -⟩ := self_angular_frame e
  rw [← show ⇑J = I from funext hI]
  intro a b r F w y D G H M X s L R
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hr : r z ^ 2 + z ^ 2 = 1 := by
    unfold r
    rw [Real.sq_sqrt hz.le, sub_add_cancel]
  have hy : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    (self_angular_smooth hu J a h ha _ z hr).1.inner ℝ contDiffOn_const
  have cD : ContinuousOn D.uncurry 𝕂 :=
    (self_adjacent_continuous hu J a h ha).2.1.inner (𝕜 := ℝ) (continuousOn_const (c := b))
  have h₁ : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  have hd : Continuous (D z) := self_aw_slice cD h₁
  have hg : Integrable (G z) σ :=
    integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq hy)
  have hj (η) : G z η = s * H z η - D z η ^ 2 :=
    self_jc_angular_energy hu e J hI h _ z hr b η
  have he := self_aw_diagonal_raw hd hg (continuous_sphere_restrict hy.continuousOn) hz hj A B S V
  have hm : ‖X 0 z‖ ^ 2 + ‖X 1 z‖ ^ 2 ≤ (∫ η, D z η ^ 2 ∂σ) - (∫ η, D z η ∂σ) ^ 2 := by
    rw [self_wz_mass hd]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _)
  rw [← mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left hm hb) le_rfl).trans_eq ?_
  unfold R L M s
  rw [he]
  ring

end HarmonicMap
