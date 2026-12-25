module

public import P2.Work_dd2
public import P2.DegreeCoupling

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- `A ξ = ∑_i ξ_i A e_i` on the sphere. -/
private theorem firstHarmonic_repr (ξ : 𝔼 6) :
    firstHarmonic u ξ = ∑ i, ⟪ξ, e i⟫ • firstHarmonic u (e i) := by
  conv_lhs => rw [← e.sum_repr' ξ]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, real_inner_comm]

/-- The double cubic integral. -/
private theorem integral_double_cubic (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (c : Fin 7 → Fin 7 → ℝ) :
    (∫ ξ, (∑ i, ∑ j, c i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
          * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫)) ∂(sphereMeasure (𝔼 6)))
      = ∑ i, ∑ j, c i j * cubicEntry u e i j := by
  have hintj : ∀ i j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      c i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
        * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫)) (sphereMeasure (𝔼 6)) := fun i j =>
    ((eta_integrable 3 (firstHarmonic u (e i))
      (c := fun ξ => c i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2)) (by fun_prop)).congr
      (by filter_upwards with ξ; ring))
  have hinti : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ j, c i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
        * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫)) (sphereMeasure (𝔼 6)) := fun i =>
    integrable_finsetSum _ (fun j _ => hintj i j)
  rw [integral_finsetSum _ (fun i _ => hinti i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hintj i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, cubicEntry]

/-- D4(b). `N_1 = ∑_{ij} (x_i - x_j) Y_{ij}`. -/
theorem weightedPair_one (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    weightedPair u 1 = ∑ i, ∑ j, (x i - x j) * cubicEntry u e i j := by
  obtain ⟨hx0, hxX, h7⟩ := frame_weights hF hs
  have hceq : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        lengthDefect u (ξ : 𝔼 6) * ⟪harmonicPart u 1 ξ, harmonicPart u (1 + 2) ξ⟫)
      =ᵐ[sphereMeasure (𝔼 6)]
        fun ξ => ∑ i, ∑ j, (1 - x j) * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
          * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫) := by
    filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ h
    rw [show harmonicPart u (1 + 2) ξ = harmonicPart u 3 ξ from rfl, h,
      lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2), firstHarmonic_repr (ξ : 𝔼 6),
      sum_inner]
    simp only [real_inner_smul_left]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm (firstHarmonic u (e i))]; ring
  rw [weightedPair, integral_congr_ae hceq, integral_double_cubic hu.contDiffOn]
  rw [show (∑ i, ∑ j, (1 - x j) * cubicEntry u e i j)
      = (∑ i, ∑ j, (x i - x j) * cubicEntry u e i j)
        + ∑ i, (1 - x i) * ∑ j, cubicEntry u e i j from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring,
    show (∑ i, (1 - x i) * ∑ j, cubicEntry u e i j) = 0 from
      Finset.sum_eq_zero fun i _ => by rw [cubic_entry_sum_zero hu.contDiffOn i, mul_zero], add_zero]

end HarmonicMap
