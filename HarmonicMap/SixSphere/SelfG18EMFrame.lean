module

public import HarmonicMap.SixSphere.SelfG18EMTwo
import HarmonicMap.SixSphere.SelfG18Target
import HarmonicMap.SixSphere.SelfEvenMean
import HarmonicMap.SixSphere.CoreEven

/-!
# The reflected weighted mean in a target frame

III.1.26, `main.tex` lines 10158–10175. For each source axis apply
target-frame invariance to the composition of averaging and lowering.
The small-spread bound controls the remaining length variance.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {S : 𝓛 →ₗᵢ[ℝ] 𝓛}

/-- The quadratic contribution to (EM2) in any target basis uses only the
part even under the seventh-axis reflection. -/
theorem self_g_eighteen_em_frame (hu : IsSmoothLink 6 6 u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : 𝓛, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(S φ) =ᵐ[μ] fun ξ => g (R ξ))
    (hS : ∀ φ ∈ sphericalHarmonic 6 2, S φ ∈ sphericalHarmonic 6 2)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hd : spread x ≤ 0.40) :
    let P := fun a => harmonicProj 6 2 (fun ξ => ⟪u ξ, f a⟫)
    let p := fun a => (2 : ℝ)⁻¹ • (P a + S (P a))
    let D := sixHarmonics u x
    14 * ‖weightedEvenMean u‖ ^ 2 ≤
      1.2 * (9 / 2 * ∑ a, ∑ i, x i * ‖dirStep 6 1 (e i) (p a)‖ ^ 2) +
        0.265 * spread x * ((linkEnergy u - 6) * D.U) := by
  intro P p D
  let A : 𝓛 →L[ℝ] 𝓛 := (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ 𝓛 + S.toContinuousLinearMap)
  have hmass : (∑ a, ∑ i, x i * ‖dirStep 6 1 (e i) (p a)‖ ^ 2) =
      ∑ a, ∑ i, x i * ‖dirStep 6 1 (e i) (A (componentClass 2 u a))‖ ^ 2 := by
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, ← mul_sum]
    exact congrArg (x i * ·) (self_g_eighteen_target_mass hu f 2 (dirStep 6 1 (e i) ∘L A))
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  have hv : 21 * lengthVariance x 1 ≤ 0.265 * spread x := by
    linarith only [self_lengthVariance_one_le_small hx hsum hd, spread_nonneg x]
  have hq := (summable_eigenvalue_mul_q (x := x) hu ht).1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  rw [hmass]
  refine (self_g_eighteen_em_two hu hF hs ht he ha hS).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hv (mul_nonneg (sub_nonneg.mpr ht.le) hU))

end HarmonicMap
