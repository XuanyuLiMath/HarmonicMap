module

public import HarmonicMap.SixSphere.SelfG18EMFrame
import HarmonicMap.SixSphere.SelfG18Parity
import HarmonicMap.SixSphere.SelfG18Target
import HarmonicMap.SixSphere.SelfProjection

/-!
# Removing the mixed slice from the weighted even mean

III.1.26, `main.tex` lines 10158–10175. Express the full weighted sum
in the chosen target frame by the quadratic slice moment. Subtracting
the reflection-odd part leaves precisely the sum used in (EM2).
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

/-- The full quadratic slice moment in any orthonormal target frame. -/
theorem self_g_eighteen_weight (hu : IsSmoothLink 6 6 u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let P := fun a => harmonicProj 6 2 (fun ξ => ⟪u ξ, f a⟫)
    let D := sixHarmonics u x
    9 / 2 * (∑ a, ∑ i, x i * ‖dirStep 6 1 (e i) (P a)‖ ^ 2) =
      D.θ * ((linkEnergy u - 6) * D.q 2) := by
  intro P D
  obtain ⟨ω, -, -, -, hθ, -, -, hw, -⟩ := self_quadratic_projection hF hs ht
  have hmass : (linkEnergy u - 6) * D.q 2 = degreeMass u 2 := by
    rw [show D.q 2 = degreeMass u 2 / (linkEnergy u - 6) from rfl,
      mul_div_cancel₀ _ (sub_pos.mpr ht).ne']
  rw [hmass, show D.θ = ∑ i, x i * ω i from hθ, sum_comm, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  unfold P
  rw [self_g_eighteen_target_mass hu f 2 (dirStep 6 1 (e i))]
  have hi : 9 * (∑ a, ‖dirStep 6 1 (e i) (componentClass 2 u a)‖ ^ 2) =
      2 * degreeMass u 2 * ω i := hw i
  linear_combination x i / 2 * hi

/-- The mixed quadratic slice is excluded from the first term of (EM2). -/
theorem self_g_eighteen_em_odd (hu : IsSmoothLink 6 6 u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : 𝓛, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(S φ) =ᵐ[μ] fun ξ => g (R ξ))
    (hS : ∀ φ ∈ sphericalHarmonic 6 2, S φ ∈ sphericalHarmonic 6 2)
    (hdStep : ∀ i φ, S (dirStep 6 1 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 1 (e i) (S φ))
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hd : spread x ≤ 0.40) :
    let P := fun a => harmonicProj 6 2 (fun ξ => ⟪u ξ, f a⟫)
    let O := fun a => (2 : ℝ)⁻¹ • (P a - S (P a))
    let D := sixHarmonics u x
    14 * ‖weightedEvenMean u‖ ^ 2 ≤
      1.2 * (D.θ * ((linkEnergy u - 6) * D.q 2) -
        9 / 2 * ∑ a, ∑ i, x i * ‖dirStep 6 1 (e i) (O a)‖ ^ 2) +
        0.265 * spread x * ((linkEnergy u - 6) * D.U) := by
  intro P O D
  let W := fun r : Fin 7 → 𝓛 => 9 / 2 * ∑ a, ∑ i, x i * ‖dirStep 6 1 (e i) (r a)‖ ^ 2
  have hw : W P = D.θ * ((linkEnergy u - 6) * D.q 2) := self_g_eighteen_weight hu hF hs ht f
  have hp : W P = W (fun a => (2 : ℝ)⁻¹ • (P a + S (P a))) + W O :=
    self_g_eighteen_parity_weight e S hdStep P x
  change _ ≤ 1.2 * (D.θ * ((linkEnergy u - 6) * D.q 2) - W O) + _
  rw [← hw, hp, add_sub_cancel_right]
  exact self_g_eighteen_em_frame hu hF hs ht he ha hS f hd

end HarmonicMap
