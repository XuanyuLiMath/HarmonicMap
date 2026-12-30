module

public import HarmonicMap.SixSphere.SelfAWDiagonal
public import HarmonicMap.SixSphere.SelfAWDiagonalMass
public import HarmonicMap.SixSphere.SelfWJIntegrable
import HarmonicMap.SixSphere.SelfAWDiagonalExchange
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the angular series with a singular radial coefficient

III.4E.1 of `main.tex`. Use this once for the original
potential and once for the remaining Dirichlet energy. The only
possible negative term is the continuous scalar potential.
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

private theorem wj_exchange_lower (v l u w : ℝ) (hl : 0 ≤ l) :
    0 ≤ (v + l) * u ^ 2 + |v| * (u ^ 2 + w ^ 2) := by
  linarith only [mul_nonneg hl (sq_nonneg u), mul_nonneg (abs_nonneg v) (sq_nonneg w),
    mul_le_mul_of_nonneg_right (neg_le_abs v) (sq_nonneg u)]

/-- The area integral of the positive angular degrees equals their termwise sum. -/
theorem self_wj_exchange (a : 𝔼) (ha : ‖a‖ = 1) {y : ℝ → 𝔽 → ℝ}
    (hy : ContinuousOn (fun q : ℝ × 𝕋 => y q.1 q.2) 𝕂)
    (hg : ContinuousOn (fun q : ℝ × 𝕋 => gradNormSq (homExt (y q.1)) q.2) 𝕂)
    (hs : ∀ z, 0 < 1 - z ^ 2 → ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ)
    (hp : ∀ n, ContinuousOn (fun z => harmonicProj 5 n (fun η : 𝕋 => y z η)) (Icc (-1) 1))
    {A V : ℝ → ℝ} (hA : Continuous A) (hV : Continuous V) {c : ℝ} (hc : 0 ≤ c)
    (ha' : ∀ z, 0 < 1 - z ^ 2 → 0 ≤ A z) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let B := fun z : ℝ => A z + c / (1 - z ^ 2)
    let m := fun n z => ‖harmonicProj 5 n (fun η : 𝕋 => y z η)‖ ^ 2
    let M := fun z => (∫ η : 𝕋, y z η ^ 2 ∂σ) - (∫ η : 𝕋, y z η ∂σ) ^ 2
    let G := fun z => ∫ η : 𝕋, gradNormSq (homExt (y z)) η ∂σ
    let T := fun (n : ℕ) z => (V z + L (n + 1) * B z) * m (n + 1) z
    let E := fun z => B z * G z + V z * M z
    Integrable E ν ∧ (∀ n, Integrable (T n) ν) ∧
      HasSum (fun n => ∫ z, T n z ∂ν) (∫ z, E z ∂ν) := by
  intro ν L B m M G T E
  have ig : Integrable (fun z => B z * G z) ν :=
    self_wj_integrable a ha hA (self_aw_mean (g := fun z (η : 𝕋) =>
      gradNormSq (homExt (y z)) η) hg) c
  have cm : ContinuousOn M (Icc (-1) 1) := by
    let f := fun z (η : 𝕋) => y z η
    exact (self_aw_mean (g := fun z η => f z η ^ 2) (by
      simp only [sq]
      exact hy.mul hy)).sub
      ((self_aw_mean (g := f) hy).pow 2)
  have iE : Integrable E ν := ig.add (self_pair_integrable a ha (hV.continuousOn.mul cm))
  have iT (n : ℕ) : Integrable (T n) ν := by
    have cv : Continuous (fun z => V z + L (n + 1) * A z) := by fun_prop
    have hi := self_wj_integrable a ha cv ((hp (n + 1)).norm.pow 2) (L (n + 1) * c)
    refine hi.congr (Filter.Eventually.of_forall fun z => ?_)
    unfold T B m
    simp only [Pi.pow_apply]
    ring
  have h : ∀ᵐ z ∂ν, HasSum (fun n => T n z) (E z) := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have hu := self_aw_diagonal (hs z hz) (continuous_const (y := 0)) (B z) 0 (V z)
    simp only [zero_mul, zero_add] at hu
    refine hu.congr_fun fun n => ?_
    simp only [T, L, m, Nat.cast_add, Nat.cast_one]
    ring
  have he : (fun z => ∑' n, T n z) =ᵐ[ν] E := h.mono fun _ hz => hz.tsum_eq
  obtain ⟨im, hm⟩ := self_aw_diagonal_mass a ha (y := fun z (η : 𝕋) => y z η) hy hV.abs
  let N := fun n z => |V z| * (m (n + 1) z + m (n + 1) (-z))
  refine ⟨iE, iT, ?_⟩
  rw [← integral_congr_ae he]
  refine (self_aw_diagonal_exchange (T := T) (N := N) (iE.congr he.symm) im
    (fun n => (iT n).aestronglyMeasurable) ?_).2
  filter_upwards [h, (self_angular_poles a ha).1] with z ht hz
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  have hb : 0 ≤ B z := add_nonneg (ha' z hz) (div_nonneg hc hz.le)
  refine ⟨ht.summable, hm z hz', fun n => ?_⟩
  constructor
  · unfold N m
    positivity
  · exact wj_exchange_lower (V z) (L (n + 1) * B z) _ _ (by unfold L; positivity)

end HarmonicMap
