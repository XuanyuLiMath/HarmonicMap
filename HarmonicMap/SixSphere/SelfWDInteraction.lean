module

public import HarmonicMap.SixSphere.SelfWHAllPairs
public import HarmonicMap.SixSphere.SelfWDDiagonal
public import HarmonicMap.SixSphere.SelfWDFeeBounds
import Mathlib.Tactic.Linarith

/-!
# Adjacent pairings and the entire degree-two diagonal

III.4E.2–4 of `main.tex`. At two opposite heights we include
the weak costs of (4C.7), the rotation, and the mixed term
charged at degree two. The remaining diagonal terms are the
angular comparison, the radial gain of 36, and the (RE11) costs.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem wd_collect {a h₁ h₂ D F τ u v G K m n B L P H W Z : ℝ}
    (ha : a ≤ h₁ + h₂ + (D + 2.35 + G * τ) * u + (F + 2.35 + K * τ) * v + m + n + B)
    (hd : (D + 2.35) * u + (F + 2.35) * v + H + W - P + Z ≤ L + 36 * v) :
    a + H + W - P + Z ≤ h₁ + h₂ + L + 36 * v + τ * (G * u + K * v) + m + n + B := by
  linarith only [ha, hd]

/-- The low and high adjacent pairings with the matched weak costs at degree two. -/
theorem self_wd_interaction {f g : 𝔽 → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (J : 𝔽) (β Y α z p Z τ : ℝ) (hz : z ^ 2 ≤ 1) (hs : 0 ≤ τ)
    (hj : ‖J‖ ^ 2 ≤ 84.2 ^ 2 * τ) :
    let x := z ^ 2
    let r := Real.sqrt (1 - x)
    let R := selfWRSixR β Y
    let l := α ^ 2
    let D := selfWRSixD β Y x
    let C := selfWRFourC β Y x
    let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * R + (395 - 76.5 * x) * l * x
    let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * R + (417 - 134.5 * x) * l * x
    let E := fun i => harmonicProj 5 i (fun η : 𝕋 => (f η + g (-(η : 𝔽))) / 2)
    let O := fun i => harmonicProj 5 i (fun η : 𝕋 => (f η - g (-(η : 𝔽))) / 2)
    let V := fun n (w : 𝔽 → ℝ) => harmonicProj 5 n (fun η : 𝕋 => w η)
    let T := fun (w : 𝔽 → ℝ) => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J⟫ * w η ^ 2 ∂σ) -
      ⟪sphereMul 5 J (V 0 w), V 1 w⟫
    let H := fun w => (27.5 + 34 * τ) * ‖V 4 w‖ ^ 2 +
      (45 + 34 * τ) * (∑' i, ‖V (i + 5) w‖ ^ 2)
    let A := r * ((qE + 37 * p ^ 2) * ‖E 2‖ ^ 2 + (qO + 52 * p ^ 2) * ‖O 2‖ ^ 2)
    let M := ‖E 2‖ ^ 2 + ‖O 2‖ ^ 2
    let hO := selfWDHO x τ
    let hE := selfWDHE x
    selfWDPair r (‖J‖ ^ 2) τ (selfWDD false r R l (p ^ 2) Z)
        (selfWDD true r R l (p ^ 2) Z) hO hE →
    |(T f + T g) / 2| + A + (D + 2.625 + 2.15) * M - 2 * α * z * C * ⟪E 2, O 2⟫ + Z * M ≤
      hO * ‖E 1‖ ^ 2 + hE * ‖O 1‖ ^ 2 +
      (22.49 + 53.31 * (1 - x) + 9.34 / (1 - x) - 14 * r) * M + 36 * ‖O 2‖ ^ 2 +
      τ * ((12 / r ^ 2 - 11.26) * ‖E 2‖ ^ 2 + (8 / r ^ 2 - 2) * ‖O 2‖ ^ 2) +
      (16.85 + 36 * τ) * ‖E 3‖ ^ 2 + (16.85 + 14 * τ) * ‖O 3‖ ^ 2 + (H f + H g) / 2 := by
  intro x r R l D C qE qO E O V T H A M hO hE hp
  obtain ⟨ho, -, he, -⟩ := self_wd_fee_bounds hs x
  exact wd_collect (self_wh_all_pairs hf hg J hs ho he hj hp)
    (self_wd_diagonal β Y α z p Z hz (E 2) (O 2))

end HarmonicMap
