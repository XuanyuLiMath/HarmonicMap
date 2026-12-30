module

public import HarmonicMap.SixSphere.SelfAWDiagonalSlice
public import HarmonicMap.SixSphere.SelfJCAngular
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfDeltaWeak
import Mathlib.Tactic.Linarith

/-!
# Diagonal and rotation pairing on a smooth link

III.4C.2 of `main.tex`. Combine the two Parseval sums with the
parity identity at opposite heights, at every nonpolar slice.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The positive-degree series with the product of antipodal parities. -/
theorem self_aw_diagonal_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (z : ℝ) (hz : 0 < 1 - z ^ 2) (A B S V W k : ℝ) :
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
    let Y := fun n t => harmonicProj 5 (n + 1) (fun η : 𝕋 => y t η)
    let X := fun n t => harmonicProj 5 (n + 1) (D t)
    let E := fun t (η : 𝕋) => (y t η + y (-t) (-(η : 𝔽))) / 2
    let O := fun t (η : 𝕋) => (y t η - y (-t) (-(η : 𝔽))) / 2
    let s := 1 - z ^ 2
    let L := (B + S / s) * (∫ η, D z η ∂σ) ^ 2 + V * (∫ η : 𝕋, y z η ∂σ) ^ 2
    let R := ∫ η, B * D z η ^ 2 + A * G z η + S * H z η + V * y z η ^ 2 ∂σ
    HasSum (fun n : ℕ => (B + S / s) * ‖X n z‖ ^ 2 +
      (V + ((n : ℝ) + 1) * ((n : ℝ) + 5) * (A + S / s) - W - 2.625 - 2.15) * ‖Y n z‖ ^ 2 +
      k * ⟪harmonicProj 5 (n + 1) (E z), harmonicProj 5 (n + 1) (O z)⟫)
      (R - L - (W + 2.625 + 2.15) * M z + k * ((M z - M (-z)) / 4)) := by
  intro I
  obtain ⟨J, hI, h, -⟩ := self_angular_frame e
  rw [← show ⇑J = I from funext hI]
  intro a b r F w y D G H M Y X E O s L R
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hr : r z ^ 2 + z ^ 2 = 1 := by
    unfold r
    rw [Real.sq_sqrt hz.le, sub_add_cancel]
  have hy : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    (self_angular_smooth hu J a h ha _ z hr).1.inner ℝ contDiffOn_const
  obtain ⟨cu, cd, -⟩ := self_adjacent_continuous hu J a h ha
  have cy : ContinuousOn (fun q : ℝ × 𝕋 => y q.1 q.2) 𝕂 :=
    cu.inner (𝕜 := ℝ) (continuousOn_const (c := b))
  have cD : ContinuousOn D.uncurry 𝕂 := cd.inner (𝕜 := ℝ) (continuousOn_const (c := b))
  have h₁ : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  have h₂ : -z ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg h₁.2, neg_le.mp h₁.1⟩
  have hj (η) : G z η = s * H z η - D z η ^ 2 :=
    self_jc_angular_energy hu e J hI h _ z hr b η
  have hm := self_delta_weak (y z) (y (-z)) (continuous_sphere_restrict hy.continuousOn)
    (self_aw_slice (g := fun t (η : 𝕋) => y t η) cy h₂)
  exact (self_aw_diagonal_slice hy (self_aw_slice cD h₁) hz hj A B S V W).add (hm.mul_left k)

end HarmonicMap
