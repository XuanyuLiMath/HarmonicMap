module

public import HarmonicMap.SixSphere.CubicMoments
public import HarmonicMap.SixSphere.SpectralInputs
public import HarmonicMap.SixSphere.ThirdHarmonicScalar
public import HarmonicMap.Sphere.QuadraticClasses
public import HarmonicMap.Analysis.QuadraticLadder
public import HarmonicMap.Analysis.BandOperator
public import HarmonicMap.Sphere.QuadraticEnergy
public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.CurrentOperator

/-!
# The cubic coupling of the third harmonic

The degree-one masses, the degree-three ladder identity and the square completion behind the
third-harmonic estimate (E.TC) (`main.tex` lines 3060–3094). Here `M_1 = -(2/9) s d` and
`N_1 = ∑_{ij} (x_i - x_j) Y_{ij}`; the degree-three ladder gives
`13 M_3 = 6 n_3 - 22 ∑_i x_i ∑_α ‖P_2(ξ_i u_{3,α})‖²`; the fourth-moment test and the explicit row
choice yield the square-completion bound; and the full cubic moment
`∫ ξ_i ξ_j² ⟨u, A e_i⟩ = Y_{ij} + s x_i / 63` separates the degree-three and degree-one parts.
-/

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
theorem self_moment4 (i j : Fin 7) :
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
theorem self_integral_double_moment (c : Fin 7 → Fin 7 → ℝ) :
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
  rw [integral_const_mul, self_moment4]

/-- `M_1 = -(2/9) s d`. -/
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
  rw [weightedMass, integral_congr_ae hceq, self_integral_double_moment]
  have hinner : ∀ i, (∑ j, firstHarmonicMass u * ((1 - x j) * x i)
        * ((1 + 2 * (if i = j then (1 : ℝ) else 0)) / 63))
      = 2 * firstHarmonicMass u / 63 * (x i * (1 - x i)) := fun i => by
    rw [show (fun j => firstHarmonicMass u * ((1 - x j) * x i)
          * ((1 + 2 * (if i = j then (1 : ℝ) else 0)) / 63))
        = fun j => firstHarmonicMass u / 63 * ((1 - x j) * x i)
          + (if i = j then 2 * firstHarmonicMass u / 63 * ((1 - x i) * x i) else 0) from
      funext fun j => by split_ifs with hj <;> first | (rw [hj]; ring) | ring]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
      show (∑ j, firstHarmonicMass u / 63 * ((1 - x j) * x i))
        = firstHarmonicMass u / 63 * x i * ∑ j, (1 - x j) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, h1x]
    ring
  rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum,
    show (∑ i, x i * (1 - x i)) = (∑ i, x i) - ∑ i, x i ^ 2 from by
      rw [show (∑ i, x i * (1 - x i)) = ∑ i, (x i - x i ^ 2) from
        Finset.sum_congr rfl fun i _ => by ring, Finset.sum_sub_distrib], h7, hsx2]
  ring

/-- `A ξ = ∑_i ξ_i A e_i` on the sphere. -/
private theorem firstHarmonic_repr (ξ : 𝔼 6) :
    firstHarmonic u ξ = ∑ i, ⟪ξ, e i⟫ • firstHarmonic u (e i) := by
  conv_lhs => rw [← e.sum_repr' ξ]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, real_inner_comm]

/-- The double cubic integral. -/
private theorem integral_double_cubic (c : Fin 7 → Fin 7 → ℝ) :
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

/-- `N_1 = ∑_{ij} (x_i - x_j) Y_{ij}`. -/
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
      sum_inner Finset.univ (fun i => ⟪(ξ : 𝔼 6), e i⟫ • firstHarmonic u (e i))
        (harmonicPart u 3 ξ)]
    simp only [real_inner_smul_left]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm (firstHarmonic u (e i))]; ring
  rw [weightedPair, integral_congr_ae hceq, integral_double_cubic]
  rw [show (∑ i, ∑ j, (1 - x j) * cubicEntry u e i j)
      = (∑ i, ∑ j, (x i - x j) * cubicEntry u e i j)
        + ∑ i, (1 - x i) * ∑ j, cubicEntry u e i j from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring,
    show (∑ i, (1 - x i) * ∑ j, cubicEntry u e i j) = 0 from
      Finset.sum_eq_zero fun i _ => by rw [cubic_entry_sum_zero i, mul_zero], add_zero]

/-- The per-coordinate degree-three ladder identity, for an abstract degree-three harmonic `φ`. -/
private theorem cubicMass_key {φ : Lp ℝ 2 (sphereMeasure (𝔼 6))}
    (hφ : φ ∈ sphericalHarmonic 6 3) (hc0 : (∑ i, (1 - x i)) = 0) :
    13 * ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i) φ, φ⟫
      = 6 * ‖φ‖ ^ 2 - 22 * ∑ i, x i * ‖(sphericalHarmonic 6 2).starProjection
          (sphereMul 6 (e i) φ)‖ ^ 2 := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have hcard : Fintype.card (Fin 7) = 6 + 1 := by simp
  have h1 := inner_quadraticOp_self (d := 6) hm (fun i => 1 - x i) 2 hφ
  have h2 := sum_normSq_step (d := 6) hm (sum_sphereMul_basis e) hcard 2 hφ
  have hzero : (∑ i, (1 - x i)) * ‖φ‖ ^ 2 = 0 := by rw [hc0]; ring
  have hs1 : (∑ i, (1 - x i)
        * ‖(sphericalHarmonic 6 2).starProjection (sphereMul 6 (e i) φ)‖ ^ 2)
      = (∑ i, ‖(sphericalHarmonic 6 2).starProjection (sphereMul 6 (e i) φ)‖ ^ 2)
        - ∑ i, x i * ‖(sphericalHarmonic 6 2).starProjection (sphereMul 6 (e i) φ)‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  push_cast at h1 h2
  nlinarith [h1, h2, hzero, hs1]

/-- The summation step, stated for an abstract family `P` and abstract weights `G`, so that the
rewrites run on rigid variables rather than on the concrete `Lp` projections. -/
private lemma sum_cubic_combine {ι : Type*} [Fintype ι]
    {m : Fin 7 → (Lp ℝ 2 (sphereMeasure (𝔼 6))) →L[ℝ] Lp ℝ 2 (sphereMeasure (𝔼 6))}
    {c : Fin 7 → ℝ} {P : ι → Lp ℝ 2 (sphereMeasure (𝔼 6))} {G : Fin 7 → ι → ℝ} {W D : ℝ}
    (hW : W = ∑ α, ⟪quadraticOp m c (P α), P α⟫) (hD : D = ∑ α, ‖P α‖ ^ 2)
    (hkey : ∀ α, 13 * ⟪quadraticOp m c (P α), P α⟫ = 6 * ‖P α‖ ^ 2 - 22 * ∑ i, x i * G i α) :
    13 * W = 6 * D - 22 * ∑ i, x i * ∑ α, G i α := by
  rw [hW, hD, Finset.mul_sum, Finset.sum_congr rfl fun α _ => hkey α, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- The degree-three ladder identity (lead term of E.TC):
`13 M₃ = 6 n₃ - 22 ∑ᵢ xᵢ ∑_α ‖P₂(ξᵢ u₃,α)‖²`. -/
theorem cubicMass_eq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    13 * weightedMass u 3 = 6 * degreeMass u 3
      - 22 * ∑ i, x i * ∑ α, ‖(sphericalHarmonic 6 2).starProjection
          (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2 := by
  have h7 : ∑ i, x i = 7 := (frame_weights hF hs).2.2
  have hc0 : (∑ i, (1 - x i)) = (0 : ℝ) := by rw [Finset.sum_sub_distrib, h7]; simp
  exact sum_cubic_combine (m := fun i => sphereMul 6 (e i)) (c := fun i => 1 - x i)
    (P := fun α => harmonicProj 6 3 fun ξ => u ξ α)
    (G := fun i α => ‖(sphericalHarmonic 6 2).starProjection
      (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2)
    (by rw [weightedMass]; simp_rw [← real_inner_self_eq_norm_sq]
        exact integral_lengthDefect_inner hF hs 3 3)
    (degreeMass_eq u 3)
    (fun α => cubicMass_key (φ := harmonicProj 6 3 fun ξ => u ξ α) (harmonicProj_mem 6 3 _) hc0)

/-- The fourth-moment cubic test, specialised to the link. -/
theorem cubic_test_le (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {B : Fin 7 → Fin 7 → ℝ} (hB : ∀ i, B i i = 0) (δ : Fin 7 → ℝ) :
    2 * ((∑ i, ∑ j, (x i + 2 * x j) * B i j * cubicEntry u e i j)
          + ∑ i, x i * δ i * cubicEntry u e i i)
        - 2 / 63 * firstHarmonicMass u * ((∑ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2)
          + ∑ i, x i ^ 2 * δ i ^ 2)
      ≤ ∑ i, x i * ∑ α, ‖(sphericalHarmonic 6 2).starProjection
          (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2 := by
  obtain ⟨β, hβmem, hβae, hβnorm, hβgram⟩ := exists_quadratic_classes e
  exact cubic_test_abstract (sphericalHarmonic 6 2) (fun i => sphereMul 6 (e i))
    (fun α => harmonicProj 6 3 (fun ξ => u ξ α)) hs.le (frame_weights hF hs).1
    hF.inner_firstHarmonic hβmem
    (fun i j => cubic_entry_eq1 i j
      (by filter_upwards [hβae j j] with ξ h; simpa using h))
    (fun i a => cubic_entry_eq2 i a (hβae i a)) hβnorm hβgram hB δ

/-- The square-completion bound (E.TC in general row form). The smoothness hypothesis is part of
the shared interface used by chapter II.D, though the algebraic bound here does not need it. -/
theorem cubic_square_completion (_hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (F : Fin 7 → Fin 7 → ℝ) (l : ℝ) :
    3.96 * ∑ i, ∑ j, (x i - x j) * F i j * cubicEntry u e i j
        - 0.396 / 63 * firstHarmonicMass u * rowCost x F l
      ≤ 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) := by
  have hY : ∀ i, (∑ j, cubicEntry u e i j) = 0 := fun i => cubic_entry_sum_zero i
  obtain ⟨B, δ, hB, h1, h2⟩ := exists_row_choice (frame_weights hF hs).1 hY F l
  have hD5 := cubic_test_le hF hs hB δ
  have hC9 := cubicMass_eq hF hs
  obtain ⟨S, hS⟩ : ∃ S : ℝ, (∑ i, x i * ∑ α, ‖(sphericalHarmonic 6 2).starProjection
      (sphereMul 6 (e i) (harmonicProj 6 3 fun ξ => u ξ α))‖ ^ 2) = S := ⟨_, rfl⟩
  rw [hS] at hD5 hC9
  rw [h1, h2] at hD5
  nlinarith [hD5, hC9]

/-- The two-degree pairing split, proved abstractly so the rewrites run on rigid variables. -/
private lemma inner_two_degree_split {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {K1 K3 : Submodule ℝ 𝓗} [K1.HasOrthogonalProjection] [K3.HasOrthogonalProjection]
    {p q ρ w p3 p1 : 𝓗} (hρ : ρ = p + q) (hp : p ∈ K3) (hq : q ∈ K1)
    (hp3 : p3 = K3.starProjection w) (hp1 : p1 = K1.starProjection w)
    (horth3 : ⟪q, p3⟫ = 0) (horth1 : ⟪p, p1⟫ = 0) :
    ⟪ρ, w⟫ = ⟪ρ, p3⟫ + ⟪ρ, p1⟫ := by
  subst hρ hp3 hp1
  rw [inner_add_left, inner_add_left, inner_add_left, inner_starProjection_of_mem hp,
    inner_starProjection_of_mem hq, horth3, horth1]
  ring

/-- A termwise pairing split transported through a finite weighted sum, proved abstractly so that
the sum manipulation does not run over the concrete `Lp` space. -/
private lemma inner_sum_smul_split {𝓗 ι : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    [Fintype ι] (ρ : 𝓗) (c : ι → ℝ) (v a b : ι → 𝓗)
    (hdec : ∀ α, ⟪ρ, v α⟫ = ⟪ρ, a α⟫ + ⟪ρ, b α⟫) :
    ⟪ρ, ∑ α, c α • v α⟫ = ⟪ρ, ∑ α, c α • a α⟫ + ⟪ρ, ∑ α, c α • b α⟫ := by
  rw [inner_sum, inner_sum, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hdec α]
  ring

/-- The full cubic moment: `∫ ξ_i ξ_j² ⟨u, A e_i⟩ = Y_{ij} + s x_i / 63` for `i ≠ j`. -/
theorem integral_cubic_link (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (_hs : 0 < firstHarmonicMass u) {i j : Fin 7} (hij : i ≠ j) :
    ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪u ξ, firstHarmonic u (e i)⟫
        ∂(sphereMeasure (𝔼 6))
      = cubicEntry u e i j + firstHarmonicMass u * x i / 63 := by
  obtain ⟨β, hβmem, hβae, -, -⟩ := exists_quadratic_classes e
  obtain ⟨p, hpmem, q, hqmem, hpq, -⟩ := sphereMul_mem_of_succ (e.norm_eq_one j) 1 (hβmem i j)
  have hρae : (⇑(sphereMul 6 (e j) (β i j)) : sphere (0 : 𝔼 6) 1 → ℝ)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 := by
    filter_upwards [coeFn_sphereMul 6 (e j) (β i j), hβae i j] with ξ h1 h2
    rw [h1, h2, ite_eq_right hij]; ring
  have hUmem : ∀ α, MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α) 2 (sphereMeasure (𝔼 6)) :=
    fun α => (memLp_link_components hu α).2.1
  -- the degree split `⟨ρ, u_α⟩ = ⟨ρ, Π₃ u_α⟩ + ⟨ρ, Π₁ u_α⟩`
  have hdecomp : ∀ α, ⟪sphereMul 6 (e j) (β i j),
          (hUmem α).toLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α)⟫
      = ⟪sphereMul 6 (e j) (β i j), harmonicProj 6 3 (fun ξ => u ξ α)⟫
        + ⟪sphereMul 6 (e j) (β i j), harmonicProj 6 1 (fun ξ => u ξ α)⟫ := fun α =>
    inner_two_degree_split hpq hpmem hqmem
      (harmonicProj_of_ae_eq (hUmem α).coeFn_toLp.symm)
      (harmonicProj_of_ae_eq (hUmem α).coeFn_toLp.symm)
      (sphericalHarmonic_orthogonalFamily 6 (show (1 : ℕ) ≠ 3 by norm_num) ⟨q, hqmem⟩
        ⟨_, harmonicProj_mem 6 3 _⟩)
      (sphericalHarmonic_orthogonalFamily 6 (show (3 : ℕ) ≠ 1 by norm_num) ⟨p, hpmem⟩
        ⟨_, harmonicProj_mem 6 1 _⟩)
  -- the degree-three pairing is the cubic entry
  have hρη3 : ⟪sphereMul 6 (e j) (β i j),
        ∑ α, firstHarmonic u (e i) α • harmonicProj 6 3 (fun ξ => u ξ α)⟫ = cubicEntry u e i j := by
    rw [inner_eq_integral_of_aeeq _ _ hρae (eta_ae 3 (firstHarmonic u (e i))), cubicEntry]
  -- the degree-one pairing is the mass contribution
  have hρη1 : ⟪sphereMul 6 (e j) (β i j),
        ∑ α, firstHarmonic u (e i) α • harmonicProj 6 1 (fun ξ => u ξ α)⟫
      = firstHarmonicMass u * x i / 63 := by
    rw [inner_eq_integral_of_aeeq _ _ hρae (eta_ae 1 (firstHarmonic u (e i))),
      integral_congr_ae (g := fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonicMass u * x i
        * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2)) ?_,
      integral_const_mul, self_moment4, ite_eq_right hij]
    · push_cast; ring
    · filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ h
      rw [h, show ⟪firstHarmonic u (ξ : 𝔼 6), firstHarmonic u (e i)⟫
          = firstHarmonicMass u * x i * ⟪(ξ : 𝔼 6), e i⟫ from by
        rw [firstHarmonic_repr (ξ : 𝔼 6), sum_inner, Finset.sum_eq_single i]
        · rw [real_inner_smul_left, hF.inner_firstHarmonic i i, ite_eq_left rfl]; ring
        · intro m _ hmi
          rw [real_inner_smul_left, hF.inner_firstHarmonic m i, ite_eq_right hmi, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ i) hc]
      ring
  -- the combined class `U = ∑_α (A e_i)_α · (u_α class)` is a.e. `⟨u, A e_i⟩`
  have hU_ae : (⇑(∑ α, firstHarmonic u (e i) α
          • (hUmem α).toLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α))
          : sphere (0 : 𝔼 6) 1 → ℝ)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪u (ξ : 𝔼 6), firstHarmonic u (e i)⟫ := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun α => firstHarmonic u (e i) α
          • (hUmem α).toLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α)),
      MeasureTheory.ae_all_iff.mpr (fun α => Lp.coeFn_smul (firstHarmonic u (e i) α)
        ((hUmem α).toLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α))),
      MeasureTheory.ae_all_iff.mpr (fun α => (hUmem α).coeFn_toLp)] with ξ h1 h2 h3
    rw [h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [h2 α, Pi.smul_apply, h3 α, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  -- `LHS = ⟨ρ, U⟩`
  have hLHS : (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪u ξ, firstHarmonic u (e i)⟫
        ∂(sphereMeasure (𝔼 6)))
      = ⟪sphereMul 6 (e j) (β i j), ∑ α, firstHarmonic u (e i) α
          • (hUmem α).toLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α)⟫ := by
    rw [inner_eq_integral_of_aeeq _ _ hρae hU_ae]
  -- `⟨ρ, U⟩ = ⟨ρ, η₃⟩ + ⟨ρ, η₁⟩`, through the abstract split
  have hUsplit := inner_sum_smul_split (sphereMul 6 (e j) (β i j)) (firstHarmonic u (e i))
    (fun α => (hUmem α).toLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α))
    (fun α => harmonicProj 6 3 (fun ξ => u ξ α))
    (fun α => harmonicProj 6 1 (fun ξ => u ξ α)) hdecomp
  rw [hLHS, hUsplit, hρη3, hρη1]

end HarmonicMap
