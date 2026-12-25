module

public import P2.Work_dd4b
public import P2.Work_dd4
public import P2.QuadraticClasses
public import P2.Work_C35
public import P2.QuadraticLadder
public import HarmonicMap.Sphere.Ladder

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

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

/-- D8. The full cubic moment: `∫ ξ_i ξ_j² ⟨u, A e_i⟩ = Y_{ij} + s x_i / 63` for `i ≠ j`. -/
theorem integral_cubic_link (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {i j : Fin 7} (hij : i ≠ j) :
    ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪u ξ, firstHarmonic u (e i)⟫
        ∂(sphereMeasure (𝔼 6))
      = cubicEntry u e i j + firstHarmonicMass u * x i / 63 := by
  obtain ⟨β, hβmem, hβae, -, -⟩ := exists_quadratic_classes e
  obtain ⟨p, hpmem, q, hqmem, hpq, -⟩ := sphereMul_mem_of_succ (e.norm_eq_one j) 1 (hβmem i j)
  have hρae : (⇑(sphereMul 6 (e j) (β i j)) : sphere (0 : 𝔼 6) 1 → ℝ)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 := by
    filter_upwards [coeFn_sphereMul 6 (e j) (β i j), hβae i j] with ξ h1 h2
    rw [h1, h2, if_neg hij]; ring
  -- membership of the coordinates
  have hUmem : ∀ α, MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) α) 2 (sphereMeasure (𝔼 6)) :=
    fun α => (memLp_link_components hu α).2.1
  -- the degree split `⟨ρ, u_α⟩ = ⟨ρ, Π₃ u_α⟩ + ⟨ρ, Π₁ u_α⟩`
  have hdecomp : ∀ α, ⟪sphereMul 6 (e j) (β i j), (hUmem α).toLp _⟫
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
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  -- the degree-one pairing is the mass contribution
  have hρη1 : ⟪sphereMul 6 (e j) (β i j),
        ∑ α, firstHarmonic u (e i) α • harmonicProj 6 1 (fun ξ => u ξ α)⟫
      = firstHarmonicMass u * x i / 63 := by
    rw [inner_eq_integral_of_aeeq _ _ hρae (eta_ae 1 (firstHarmonic u (e i))),
      integral_congr_ae (g := fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonicMass u * x i
        * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2)) ?_,
      integral_const_mul, moment4, if_neg hij]
    · push_cast; ring
    · filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ h
      rw [h, show ⟪firstHarmonic u (ξ : 𝔼 6), firstHarmonic u (e i)⟫
          = firstHarmonicMass u * x i * ⟪(ξ : 𝔼 6), e i⟫ from by
        rw [firstHarmonic_repr (ξ : 𝔼 6), sum_inner, Finset.sum_eq_single i]
        · rw [real_inner_smul_left, hF.inner_firstHarmonic i i, if_pos rfl]; ring
        · intro m _ hmi
          rw [real_inner_smul_left, hF.inner_firstHarmonic m i, if_neg hmi, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ i) hc]
      ring
  -- assemble: `LHS = ∑_α (A e_i)_α ⟨ρ, u_α⟩`
  have hint : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u (e i) α
      * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * u (ξ : 𝔼 6) α)) (sphereMeasure (𝔼 6)) := fun α =>
    (eta_integrable 3 (firstHarmonic u (e i))
      (c := fun ξ => firstHarmonic u (e i) α * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2))
      (by fun_prop)).congr (by filter_upwards with ξ; ring)
  have hinv : ∀ α, ⟪sphereMul 6 (e j) (β i j), (hUmem α).toLp _⟫
      = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * u (ξ : 𝔼 6) α ∂(sphereMeasure (𝔼 6)) :=
    fun α => by
      rw [inner_eq_integral_of_aeeq _ _ hρae (hUmem α).coeFn_toLp]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  have hLHS : (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪u ξ, firstHarmonic u (e i)⟫
        ∂(sphereMeasure (𝔼 6)))
      = ∑ α, firstHarmonic u (e i) α
        * ⟪sphereMul 6 (e j) (β i j), (hUmem α).toLp _⟫ := by
    simp only [hinv]
    rw [Finset.sum_congr rfl fun α _ => (integral_const_mul (firstHarmonic u (e i) α) _).symm,
      ← integral_finsetSum _ (fun α _ => hint α)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by
      simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hLHS]
  have hsplit : (∑ α, firstHarmonic u (e i) α
        * ⟪sphereMul 6 (e j) (β i j), (hUmem α).toLp _⟫)
      = ⟪sphereMul 6 (e j) (β i j),
          ∑ α, firstHarmonic u (e i) α • harmonicProj 6 3 (fun ξ => u ξ α)⟫
        + ⟪sphereMul 6 (e j) (β i j),
          ∑ α, firstHarmonic u (e i) α • harmonicProj 6 1 (fun ξ => u ξ α)⟫ := by
    rw [inner_sum, inner_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [real_inner_smul_right, real_inner_smul_right, hdecomp α]; ring
  rw [hsplit, hρη3, hρη1]

end HarmonicMap
