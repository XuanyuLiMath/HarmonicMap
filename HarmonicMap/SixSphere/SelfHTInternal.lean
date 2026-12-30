module

public import HarmonicMap.SixSphere.SelfHTGap
public import HarmonicMap.SixSphere.SelfHTTrace
public import HarmonicMap.SixSphere.SelfHTVectors
public import HarmonicMap.SixSphere.SelfHTSymmetricMode
public import HarmonicMap.SixSphere.SelfHTSkewPay
public import HarmonicMap.SixSphere.SelfHTCombined
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal lower bound for the high angular tail

III.5B.2 of `main.tex`. This is the angular inequality after the radial
integration by parts. The array C represents the radial derivative.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The signed high-degree bound (HT) on each interior latitude. -/
theorem self_ht_internal (b v : 𝔽) {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hz : z ^ 2 = 1 - r ^ 2) {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hb : ∀ n < 4, ∀ k : Fin 6, harmonicProj 5 n (fun η => B η k) = 0)
    {Y : Fin 6 → 𝓛} (hy : ∀ k, ⇑(Y k) =ᵐ[σ] fun η => B η k) (C : Fin 6 → 𝓛) :
    let t := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let s := r ^ 2
    let x := 1 - s
    let d₁ := (8 + 1.5 * x) • b + (8 : ℝ) • v
    let Dd := (13 + 6 * x) • b + (16 : ℝ) • v
    let M := (63.75 * r * (1 + 0.10 * x)) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let K := 114.3 - 171.5 * r + 143 * s
    let A := ∑ k, ‖Y k‖ ^ 2
    let D := ∑ k, ‖C k‖ ^ 2
    let E := ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let I := ∫ η : 𝕋, (∑ i, (⟪fderiv ℝ (homExt B) η (e i), e i⟫ : ℝ)) * ⟪B η, d₁⟫ ∂σ
    let P := 1 / 2 * selfModeProduct J Y Y +
      ⟪selfModeContract Y, selfModeAxis (M - (5 : ℝ) • d₁) Y⟫
    let R := z * selfModeInteraction 0 (-Dd) Dd Y C
    (K + 7.68 * t / s) * A + (2.35 + t / s) * D ≤
      (K + 72.4 * s) * A + t / s * E + (6.35 + t / s) * D + (P + 2 * I - R) := by
  intro t s x d₁ Dd M J K A D E e I P R
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := pow_le_one₀ hr.le hr'
  have hz' : z ^ 2 ≤ 1 := by rw [hz]; exact sub_le_self _ (sq_nonneg _)
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have he := self_ht_gap hB hb
  rw [self_ht_mass hy] at he
  have hi := self_ht_trace hB hb d₁
  rw [self_ht_mass hy] at hi
  obtain ⟨hd, hD, hJ⟩ := self_ht_vectors b v hr.le hr'
  refine self_ht_combined ha he hs hs' ht (norm_nonneg d₁) hd ?_ hi
    (self_ht_skew_pay Y C hz' hD)
  refine (self_ht_symmetric_mode J (M - (5 : ℝ) • d₁) Y).trans ?_
  rw [← add_sub_assoc]
  exact mul_le_mul_of_nonneg_right hJ ha

end HarmonicMap
