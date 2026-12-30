module

public import HarmonicMap.SixSphere.SelfWJEnergy
public import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAWDiagonalExchange
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the high angular energy

III.4E.1, `main.tex` lines 15108–15135. The series starting in
degree four is nonnegative. Its sum agrees almost everywhere
with a continuous function obtained by removing three terms
from the angular Dirichlet energy.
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

/-- The energy retained in degrees at least four can be integrated termwise. -/
theorem self_wj_upper (a : 𝔼) (ha : ‖a‖ = 1) {y : ℝ → 𝔽 → ℝ}
    (hg : ContinuousOn (fun q : ℝ × 𝕋 => gradNormSq (homExt (y q.1)) q.2) 𝕂)
    (hs : ∀ z, 0 < 1 - z ^ 2 → ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ)
    (hp : ∀ n, ContinuousOn (fun z => harmonicProj 5 n (fun η : 𝕋 => y z η)) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let m := fun n z => ‖harmonicProj 5 n (fun η : 𝕋 => y z η)‖ ^ 2
    let T := fun (n : ℕ) z => 3 * L (n + 4) * m (n + 4) z
    Integrable (fun z => ∑' n, T n z) ν ∧ (∀ n, Integrable (T n) ν) ∧
      HasSum (fun n => ∫ z, T n z ∂ν) (∫ z, ∑' n, T n z ∂ν) := by
  intro ν L m T
  let G := fun z => ∫ η : 𝕋, gradNormSq (homExt (y z)) η ∂σ
  let W := fun n => 0 + L n * 3
  let E := fun z => 3 * G z - (W 1 * m 1 z + W 2 * m 2 z + W 3 * m 3 z)
  have cG : ContinuousOn G (Icc (-1) 1) :=
    self_aw_mean (g := fun z (η : 𝕋) => gradNormSq (homExt (y z)) η) hg
  have cm (n : ℕ) : ContinuousOn (m n) (Icc (-1) 1) := (hp n).norm.pow 2
  have cW (n : ℕ) : ContinuousOn (fun z => W n * m n z) (Icc (-1) 1) :=
    continuousOn_const.mul (cm n)
  have iE : Integrable E ν := self_pair_integrable a ha
    ((continuousOn_const.mul cG).sub (((cW 1).add (cW 2)).add (cW 3)))
  have h : ∀ᵐ z ∂ν, HasSum (fun n => T n z) (E z) := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    obtain ⟨h₁, h₂⟩ := self_wj_energy (hs z hz) 3 0
    have hsum : Summable (fun n : ℕ => W (n + 4) * m (n + 4) z) := by
      refine (h₁.mul_left 3).congr fun n => ?_
      simp only [W, L, m, Nat.cast_add, Nat.cast_ofNat]
      ring
    have he : W 1 * m 1 z + W 2 * m 2 z + W 3 * m 3 z +
        (∑' n : ℕ, W (n + 4) * m (n + 4) z) = 3 * G z := by
      simpa only [zero_mul, add_zero] using h₂
    have ht : (∑' n : ℕ, W (n + 4) * m (n + 4) z) = E z :=
      eq_sub_of_add_eq ((add_comm _ _).trans he)
    rw [← ht]
    refine hsum.hasSum.congr_fun fun n => ?_
    unfold W T
    ring
  have hi : Integrable (fun z => ∑' n, T n z) ν :=
    iE.congr (h.mono fun _ hz => hz.tsum_eq.symm)
  refine ⟨hi, self_aw_diagonal_exchange (T := T) (N := fun _ _ => 0) hi
    (integrable_zero ℝ ℝ ν) ?_ ?_⟩
  · intro n
    have it : Integrable (T n) ν :=
      self_pair_integrable a ha (continuousOn_const.mul (cm (n + 4)))
    exact it.aestronglyMeasurable
  · filter_upwards [h] with z hz
    refine ⟨hz.summable, hasSum_zero, fun n => ⟨le_rfl, ?_⟩⟩
    rw [add_zero]
    unfold T L m
    positivity

end HarmonicMap
