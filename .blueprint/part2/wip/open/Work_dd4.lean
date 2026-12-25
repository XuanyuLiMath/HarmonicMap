module

public import P2.Work_dd2
public import P2.DegreeCoupling
public import HarmonicMap.Sphere.QuadraticMoment

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- `‖A ξ‖² = s ∑ x_i ξ_i²` on the sphere. -/
private theorem normSq_firstHarmonic (hF : IsSingularFrame u e x) {ξ : 𝔼 6} :
    ‖firstHarmonic u ξ‖ ^ 2 = firstHarmonicMass u * ∑ i, x i * ⟪ξ, e i⟫ ^ 2 := by
  have hrepr : firstHarmonic u ξ = ∑ i, ⟪e i, ξ⟫ • firstHarmonic u (e i) := by
    conv_lhs => rw [← e.sum_repr' ξ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [← real_inner_self_eq_norm_sq, hrepr, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, hF.inner_firstHarmonic i i, ite_eq_left rfl,
      real_inner_comm (e i) ξ]; ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, hF.inner_firstHarmonic i j,
      ite_eq_right (fun h => hji h.symm), mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The fourth moment `∫ ξ_i² ξ_j² = (1 + 2 δ_{ij}) / 63`. -/
private theorem moment4 (i j : Fin 7) :
    (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = (1 + 2 * (if i = j then (1 : ℝ) else 0)) / 63 := by
  have h := sphere_inner_sq_mul_inner_sq (e.norm_eq_one i) (e j)
  have hnorm : ‖e j‖ ^ 2 = 1 := by rw [e.norm_eq_one j]; norm_num
  have hinner : ⟪e j, e i⟫ ^ 2 = (if i = j then (1 : ℝ) else 0) := by
    rw [e.inner_eq_ite j i]
    split_ifs with h1 h2 h2
    · norm_num
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · norm_num
  rw [hnorm, hinner] at h
  push_cast at h
  linarith [h]

/-- The double fourth-moment integral. -/
private theorem integral_double_moment (c : Fin 7 → Fin 7 → ℝ) :
    (∫ ξ, (∑ i, ∑ j, c i j * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2))
      ∂(sphereMeasure (𝔼 6)))
      = ∑ i, ∑ j, c i j * ((1 + 2 * (if i = j then (1 : ℝ) else 0)) / 63) := by
  have hintj : ∀ i j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      c i j * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2)) (sphereMeasure (𝔼 6)) := fun i j =>
    integrable_sphere_of_continuous 6 _ (by fun_prop)
  have hinti : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ j, c i j * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2)) (sphereMeasure (𝔼 6)) := fun i =>
    integrable_sphere_of_continuous 6 _ (by fun_prop)
  rw [integral_finsetSum _ (fun i _ => hinti i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hintj i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, moment4]

/-- D4(a). `M_1 = -(2/9) s d`. -/
theorem weightedMass_one (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    weightedMass u 1 = -(2 / 9 * (firstHarmonicMass u * spread x)) := by
  obtain ⟨hx0, hxX, h7⟩ := frame_weights hF hs
  have hsum1 : (∑ _j : Fin 7, (1 : ℝ)) = 7 := by simp
  have h1x : (∑ j, (1 - x j)) = 0 := by rw [Finset.sum_sub_distrib, h7, hsum1]; ring
  have hsx2 : (∑ i, x i ^ 2) = 7 * spread x + 7 := by
    have hsp : spread x = (∑ i, (x i - 1) ^ 2) / 7 := rfl
    have he : (∑ i, (x i - 1) ^ 2) = (∑ i, x i ^ 2) - 2 * (∑ i, x i) + ∑ _i : Fin 7, (1 : ℝ) := by
      rw [show (∑ i, (x i - 1) ^ 2) = ∑ i, (x i ^ 2 - 2 * x i + 1) from
        Finset.sum_congr rfl fun i _ => by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    rw [hsum1, h7] at he
    rw [hsp, he]; ring
  have hceq : (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u (ξ : 𝔼 6) * ‖harmonicPart u 1 ξ‖ ^ 2)
      =ᵐ[sphereMeasure (𝔼 6)]
        fun ξ => ∑ i, ∑ j, (firstHarmonicMass u * ((1 - x j) * x i))
          * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) := by
    filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ h
    rw [h, normSq_firstHarmonic hF, lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2),
      Finset.mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [weightedMass, integral_congr_ae hceq, integral_double_moment]
  have hinner : ∀ i, (∑ j, firstHarmonicMass u * ((1 - x j) * x i)
        * ((1 + 2 * (if i = j then (1 : ℝ) else 0)) / 63))
      = 2 * firstHarmonicMass u / 63 * (x i * (1 - x i)) := fun i => by
    rw [show (fun j => firstHarmonicMass u * ((1 - x j) * x i)
          * ((1 + 2 * (if i = j then (1 : ℝ) else 0)) / 63))
        = fun j => firstHarmonicMass u / 63 * ((1 - x j) * x i)
          + (if i = j then 2 * firstHarmonicMass u / 63 * ((1 - x i) * x i) else 0) from
      funext fun j => by split_ifs with hj <;> first | (rw [hj]; ring) | ring]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i),
      show (∑ j, firstHarmonicMass u / 63 * ((1 - x j) * x i))
        = firstHarmonicMass u / 63 * x i * ∑ j, (1 - x j) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, h1x]
    ring
  rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum,
    show (∑ i, x i * (1 - x i)) = (∑ i, x i) - ∑ i, x i ^ 2 from by
      rw [show (∑ i, x i * (1 - x i)) = ∑ i, (x i - x i ^ 2) from
        Finset.sum_congr rfl fun i _ => by ring, Finset.sum_sub_distrib], h7, hsx2]
  ring

end HarmonicMap
