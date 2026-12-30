module

public import HarmonicMap.SixSphere.SelfWHCross
public import HarmonicMap.SixSphere.SelfWHSmall
public import HarmonicMap.Defs.SelfWDPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two low adjacent pairings

III.4E.4 of `main.tex`. At a reflected pair of heights the
degree-one even input is coupled to odd degree two, then even
degree three. The second chain starts on the odd input.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

private theorem wh_low_charge {a b c d k l p q : ℝ}
    (he : |a| + |d| ≤ k) (ho : |b| + |c| ≤ l) (h₁ : p = a + b) (h₂ : q = c + d) :
    |p + q| ≤ k + l := by
  rw [h₁, h₂]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
    (by linarith only [he, ho]))

/-- Combine (WH2) and (4E.1) after reflecting the two adjacent pairs. -/
theorem self_wh_low_pairs {f g : 𝔽 → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (J : 𝔽) {r τ D F hO hE : ℝ} (hs : 0 ≤ τ) (ho : 0 < hO) (he : 0 < hE)
    (hp : selfWDPair r (‖J‖ ^ 2) τ D F hO hE) :
    let E := fun i => harmonicProj 5 i (fun η : 𝕋 => (f η + g (-(η : 𝔽))) / 2)
    let O := fun i => harmonicProj 5 i (fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2)
    let V := fun n (w : 𝔽 → ℝ) => harmonicProj 5 n (fun η : 𝕋 => w η)
    let T := fun n w => ⟪sphereMul 5 J (V n w), V (n + 1) w⟫
    |(T 1 f + T 1 g) / 2 + (T 2 f + T 2 g) / 2| ≤
      hO * ‖E 1‖ ^ 2 + hE * ‖O 1‖ ^ 2 +
      (D + 2.35 + (12 / r ^ 2 - 11.26) * τ) * ‖E 2‖ ^ 2 +
      (F + 2.35 + (8 / r ^ 2 - 2) * τ) * ‖O 2‖ ^ 2 +
      (12.35 + 29.5 * τ) * ‖E 3‖ ^ 2 + (12.35 + 7.5 * τ) * ‖O 3‖ ^ 2 := by
  intro E O V T
  have hE' (n) : E n ∈ sphericalHarmonic 5 n := harmonicProj_mem 5 n _
  have hO' (n) : O n ∈ sphericalHarmonic 5 n := harmonicProj_mem 5 n _
  have ha := self_wh_small J (hE' 1) (hO' 2) (hE' 3) ho (by norm_num : (0 : ℝ) ≤ 29.5) hs
  have hb := self_wh_small J (hO' 1) (hE' 2) (hO' 3) he (by norm_num : (0 : ℝ) ≤ 7.5) hs
  refine (wh_low_charge ha hb (self_wh_cross hf hg J 1) (self_wh_cross hf hg J 2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hp.1 (sq_nonneg ‖E 2‖),
    mul_le_mul_of_nonneg_right hp.2 (sq_nonneg ‖O 2‖)]

end HarmonicMap
