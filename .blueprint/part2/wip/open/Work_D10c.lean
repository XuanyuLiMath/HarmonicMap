module

public import P2.Work_D10b

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- Component of the sum `u = p + z`. -/
theorem u_comp (ξ : 𝔼 6) (α : Fin (k + 1)) :
    (u ξ) α = (evenPart u ξ) α + (oddPart u ξ) α := by
  rw [← even_add_odd u ξ]
  exact map_add (EuclideanSpace.proj α) (evenPart u ξ) (oddPart u ξ)

/-- Component of `weightedOdd u = ‖V‖ • z`. -/
theorem weightedOdd_comp (ξ : 𝔼 6) (α : Fin (k + 1)) :
    (weightedOdd u ξ) α = ‖normalizedHarmonic u ξ‖ * (oddPart u ξ) α := rfl

/-- Continuity of the `α`-component of `p`. -/
theorem continuous_evenPart_comp (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (evenPart u (ξ : 𝔼 6)) α) :=
  (EuclideanSpace.proj α).continuous.comp (continuous_evenPart hu)

/-- Continuity of the `α`-component of `z`. -/
theorem continuous_oddPart_comp (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (oddPart u (ξ : 𝔼 6)) α) :=
  (EuclideanSpace.proj α).continuous.comp (continuous_oddPart hu)

/-- `∫ ⟨e_i, ξ⟩ p_α = 0` by parity. -/
theorem evenPart_comp_moment_zero (i : Fin 7) (α : Fin (k + 1)) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (evenPart u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) = 0 := by
  refine sphere_integral_eq_zero_of_odd' (f := fun ξ => ⟪e i, ξ⟫ * (evenPart u ξ) α) fun y => ?_
  show ⟪e i, -y⟫ * (evenPart u (-y)) α = -(⟪e i, y⟫ * (evenPart u y) α)
  rw [inner_neg_right, evenPart_neg]; ring

/-- `∫ ⟨e_i, ξ⟩ ⟨e_j, ξ⟩ = δ_ij / 7`. -/
theorem moment_cc (i j : Fin 7) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6))
      = if i = j then 1 / 7 else 0 := by
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      show ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ = ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫
      rw [real_inner_comm (e i) (ξ : 𝔼 6), real_inner_comm (e j) (ξ : 𝔼 6)]),
    sphere_inner_moment 6 (e i) (e j)]
  split_ifs with hij
  · subst hij; rw [inner_self_basis]; norm_num
  · rw [e.orthonormal.2 hij]; norm_num

/-- `∫ ⟨e_i, ξ⟩ ⟨e_j, ξ⟩ / |V ξ| = δ_ij Γ_i / 7`. -/
theorem moment_cc_div (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (i j : Fin 7) :
    ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
      ∂(sphereMeasure (𝔼 6)) = if i = j then lengthGamma x i / 7 else 0 := by
  obtain ⟨-, hΓform, -, -, hmixed⟩ := length_moments hF hs
  split_ifs with hij
  · subst hij
    rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e i, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
          ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ∂(sphereMeasure (𝔼 6)) from
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        show ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e i, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
          = ⟪e i, (ξ : 𝔼 6)⟫ ^ 2 / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
        rw [← pow_two])]
    linarith [hΓform i]
  · have hz := hmixed i j hij (fun t => t⁻¹)
    rw [← hz]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    show ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ / ‖normalizedHarmonic u (ξ : 𝔼 6)‖
      = ⟪e i, (ξ : 𝔼 6)⟫ * ⟪e j, (ξ : 𝔼 6)⟫ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖⁻¹
    rw [div_eq_mul_inv]

/-- `A e_i = 7 ∫ ⟨e_i, ξ⟩ z` component-wise: the first harmonic sees only the odd part. -/
theorem firstHarmonic_u_odd_comp (hu : IsSmoothLink 6 k u) (i : Fin 7) (α : Fin (k + 1)) :
    (firstHarmonic u (e i)) α
      = 7 * ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) := by
  rw [firstHarmonic_comp (continuous_link hu) i α]
  congr 1
  have step1 : (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      show ⟪(ξ : 𝔼 6), e i⟫ * (u (ξ : 𝔼 6)) α = ⟪e i, (ξ : 𝔼 6)⟫ * (u (ξ : 𝔼 6)) α
      rw [real_inner_comm (ξ : 𝔼 6) (e i)])
  rw [step1]
  have hcf : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪e i, (ξ : 𝔼 6)⟫ : ℝ)) :=
    continuous_const.inner continuous_subtype_val
  have hint_p : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (evenPart u (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hcf.mul (continuous_evenPart_comp hu α))
  have hint_z : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hcf.mul (continuous_oddPart_comp hu α))
  rw [show (∫ ξ, ⟪e i, (ξ : 𝔼 6)⟫ * (u (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, (⟪e i, (ξ : 𝔼 6)⟫ * (evenPart u (ξ : 𝔼 6)) α
          + ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α) ∂(sphereMeasure (𝔼 6)) from
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      show ⟪e i, (ξ : 𝔼 6)⟫ * (u (ξ : 𝔼 6)) α
        = ⟪e i, (ξ : 𝔼 6)⟫ * (evenPart u (ξ : 𝔼 6)) α + ⟪e i, (ξ : 𝔼 6)⟫ * (oddPart u (ξ : 𝔼 6)) α
      rw [u_comp]; ring), integral_add hint_p hint_z, evenPart_comp_moment_zero i α, zero_add]

end HarmonicMap
