module

public import P2.Work_D10d

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- **D10, fact 1.** `G e_i α = Γ_i⁻¹ A e_i α - 7 ∫ h_i (w - G ξ)_α`. -/
theorem firstHarmonic_weightedOdd_identity (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) (i : Fin 7) (α : Fin (k + 1)) :
    (firstHarmonic (weightedOdd u) (e i)) α
      = (lengthGamma x i)⁻¹ * (firstHarmonic u (e i)) α
        - 7 * ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫
            * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
          * ((weightedOdd u (ξ : 𝔼 6)) α - (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
          ∂(sphereMeasure (𝔼 6)) := by
  have hΓ0 : lengthGamma x i ≠ 0 := by
    obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
    obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
    exact ne_of_gt (lengthGamma_pos_and_tangent hxnn hp0 hp1 hp2 hsum7 i).1
  have hP3 := integrable_ci_w (e := e) hu i α
  have hP4 := integrable_ci_G (e := e) hu i α
  have hΓP1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (lengthGamma x i)⁻¹
      * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α))
      (sphereMeasure (𝔼 6)) := (integrable_ci_inv_w hu hF hs hd i α).const_mul _
  have hΓP2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (lengthGamma x i)⁻¹
      * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)) (sphereMeasure (𝔼 6)) :=
    (integrable_ci_inv_G hu hF hs hd i α).const_mul _
  have hAB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (lengthGamma x i)⁻¹
        * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α)
      - (lengthGamma x i)⁻¹ * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
        * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)) (sphereMeasure (𝔼 6)) := hΓP1.sub hΓP2
  have hABC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (lengthGamma x i)⁻¹
          * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α)
        - (lengthGamma x i)⁻¹ * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
          * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
        - ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) := hAB.sub hP3
  have hkey : ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫
          * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
        * ((weightedOdd u (ξ : 𝔼 6)) α - (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
        ∂(sphereMeasure (𝔼 6))
      = (lengthGamma x i)⁻¹ * (firstHarmonic u (e i)) α / 7
        - (firstHarmonic (weightedOdd u) (e i)) α / 7 := by
    rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫
            * (‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ / lengthGamma x i - 1))
          * ((weightedOdd u (ξ : 𝔼 6)) α - (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α))
        = fun ξ : sphere (0 : 𝔼 6) 1 => (lengthGamma x i)⁻¹
              * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹ * (weightedOdd u (ξ : 𝔼 6)) α)
            - (lengthGamma x i)⁻¹ * (⟪e i, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
              * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α)
            - ⟪e i, (ξ : 𝔼 6)⟫ * (weightedOdd u (ξ : 𝔼 6)) α
            + ⟪e i, (ξ : 𝔼 6)⟫ * (firstHarmonic (weightedOdd u) (ξ : 𝔼 6)) α from
      funext fun ξ => by ring]
    rw [integral_add hABC hP4, integral_sub hAB hP3, integral_sub hΓP1 hΓP2,
      integral_const_mul, integral_const_mul, integral_ci_inv_w hu hF hs hd i α,
      integral_ci_inv_G hu hF hs hd i α, integral_ci_w (e := e) hu i α,
      integral_ci_G (e := e) hu i α]
    field_simp
    ring
  rw [hkey]
  field_simp
  ring

end HarmonicMap
