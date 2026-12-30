module

public import HarmonicMap.SixSphere.SelfAWDiagonal
public import HarmonicMap.SixSphere.SelfAWDiagonalRaw
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Ring

/-!
# Removing the weak angular average

III.4C.2 of `main.tex`. Formula (4C.2) contains the diagonal
in (W7), the angular part of the cost in (AE), and the two
losses from (GP2) and (XY1).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The full diagonal at a nonpolar height, before adding the parity pairing. -/
theorem self_aw_diagonal_slice {y : 𝔽 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    {D H : 𝕋 → ℝ} (hd : Continuous D) {s : ℝ} (hs : 0 < s)
    (he : ∀ η : 𝕋, gradNormSq (homExt y) η = s * H η - D η ^ 2) (A B S V W : ℝ) :
    let G := fun η : 𝕋 => gradNormSq (homExt y) η
    let Y := fun n => harmonicProj 5 (n + 1) (fun η : 𝕋 => y η)
    let X := fun n => harmonicProj 5 (n + 1) D
    let M := (∫ η : 𝕋, y η ^ 2 ∂σ) - (∫ η : 𝕋, y η ∂σ) ^ 2
    let L := (B + S / s) * (∫ η, D η ∂σ) ^ 2 + V * (∫ η : 𝕋, y η ∂σ) ^ 2
    let R := ∫ η, B * D η ^ 2 + A * G η + S * H η + V * y η ^ 2 ∂σ
    HasSum (fun n : ℕ => (B + S / s) * ‖X n‖ ^ 2 +
      (V + ((n : ℝ) + 1) * ((n : ℝ) + 5) * (A + S / s) - W - 2.625 - 2.15) * ‖Y n‖ ^ 2)
      (R - L - (W + 2.625 + 2.15) * M) := by
  intro G Y X M L R
  have ig : Integrable G σ := integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq hy)
  have hr := self_aw_diagonal_raw hd ig (continuous_sphere_restrict hy.continuousOn) hs he A B S V
  have hh : R - L - (W + 2.625 + 2.15) * M =
      (B + S / s) * ((∫ η, D η ^ 2 ∂σ) - (∫ η, D η ∂σ) ^ 2) +
      (A + S / s) * (∫ η, G η ∂σ) + (V - W - 2.625 - 2.15) * M := by
    unfold R M L
    rw [hr]
    ring
  rw [hh]
  refine (self_aw_diagonal hy hd (A + S / s) (B + S / s)
    (V - W - 2.625 - 2.15)).congr_fun fun n => ?_
  change _ = (B + S / s) * ‖X n‖ ^ 2 +
    (V - W - 2.625 - 2.15 + ((n : ℝ) + 1) * ((n : ℝ) + 5) * (A + S / s)) * ‖Y n‖ ^ 2
  ring

end HarmonicMap
