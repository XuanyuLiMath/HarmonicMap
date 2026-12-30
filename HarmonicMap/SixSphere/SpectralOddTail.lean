module

public import HarmonicMap.SixSphere.SpectralIdentities
public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.Sphere.Parseval

/-!
# The odd tail of the stress identities

The nonnegativity of the far-odd part of the recombined stress identity (`main.tex` lines
3035–3047). The operator `R = ∑_i (x_0 - x_i) m_i²` is positive semidefinite and connects a degree
`2i+5` only to its neighbours; a tridiagonal partial-summation then bounds the odd tail from below:
`-13 (x_0 - 1) ∑ (λ_j - 24) n_j ≤ ∑ [13 (λ_j - 24) M_j + 18 (c_j - 22) N_j]` over `j = 2 i + 5`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- Shifting the multipliers by a constant `c₀`: `∑ (c₀ - c_i) m_i² = (c₀ - 1) I + ∑ (1 - c_i) m_i²`
when the operators `m_i` resolve the identity. -/
private theorem quadraticOp_shift {𝓗 ι : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    [Fintype ι] {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection] {d : ℕ}
    {m : ι → 𝓗 →L[ℝ] 𝓗} (hm : ∀ i, HarmonicLadder d H (m i))
    (hres : ∀ φ ψ : 𝓗, (∑ i, ⟪m i φ, m i ψ⟫) = ⟪φ, ψ⟫) (c0 : ℝ) (c : ι → ℝ) (φ ψ : 𝓗) :
    ⟪quadraticOp m (fun i => c0 - c i) φ, ψ⟫
      = (c0 - 1) * ⟪φ, ψ⟫ + ⟪quadraticOp m (fun i => 1 - c i) φ, ψ⟫ := by
  rw [inner_quadraticOp hm, inner_quadraticOp hm, ← hres φ ψ, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Swap a coordinate sum past a weighted finite sum (real-valued, so cheap). -/
theorem self_sum_comm_mul {ι : Type*} [Fintype ι] (s : Finset ℕ) (c : ℕ → ℝ) (f : ι → ℕ → ℝ) :
    (∑ a : ι, ∑ i ∈ s, c i * f a i) = ∑ i ∈ s, c i * ∑ a : ι, f a i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- Sum a family of tridiagonal partial-sum inequalities over the coordinates (real-valued). -/
theorem self_odd_sum_over_coords {ι : Type*} [Fintype ι] (n : ℕ) (p κ : ℕ → ℝ)
    (D O : ι → ℕ → ℝ) (Dcl Ocl : ℕ → ℝ)
    (hA : ∀ a, 0 ≤ (∑ i ∈ Finset.range (n + 1), p i * D a i)
      + 2 * ∑ i ∈ Finset.range n, κ i * O a i)
    (hD : ∀ i, (∑ a, D a i) = Dcl i) (hO : ∀ i, (∑ a, O a i) = Ocl i) :
    0 ≤ (∑ i ∈ Finset.range (n + 1), p i * Dcl i)
      + 2 * ∑ i ∈ Finset.range n, κ i * Ocl i := by
  have h := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => hA a)
  rw [Finset.sum_add_distrib, self_sum_comm_mul, ← Finset.mul_sum, self_sum_comm_mul] at h
  simp_rw [hD, hO] at h
  exact h

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The band operators resolve the identity: `∑ ⟨m_i φ, m_i ψ⟩ = ⟨φ, ψ⟩`. -/
theorem self_odd_hmap (φ ψ : 𝓛 6) :
    (∑ i, ⟪sphereMul 6 (e i) φ, sphereMul 6 (e i) ψ⟫) = ⟪φ, ψ⟫ := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  conv_rhs => rw [← sum_sphereMul_basis e φ]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun i _ => ((hm i).symm _ _).symm

/-- `R = ∑ (x_0 - x_i) m_i²` equals `(x_0 - 1) I + T`. -/
private theorem odd_Rrel (φ ψ : 𝓛 6) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => x 0 - x i) φ, ψ⟫
      = (x 0 - 1) * ⟪φ, ψ⟫
        + ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i) φ, ψ⟫ :=
  quadraticOp_shift (fun i => sphere_harmonicLadder (e.norm_eq_one i)) self_odd_hmap (x 0) x φ ψ

/-- `R = ∑ (x_0 - x_i) m_i²` is symmetric. -/
private theorem odd_Rsymm (φ ψ : 𝓛 6) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => x 0 - x i) φ, ψ⟫
      = ⟪φ, quadraticOp (fun i => sphereMul 6 (e i)) (fun i => x 0 - x i) ψ⟫ :=
  quadraticOp_symm (fun i => sphere_harmonicLadder (e.norm_eq_one i)) _ φ ψ

/-- Different-degree harmonic projections of a coordinate are orthogonal. -/
private theorem odd_horth (α : Fin (k + 1)) {a b : ℕ} (hab : a ≠ b) :
    ⟪harmonicProj 6 a (fun ξ => u ξ α), harmonicProj 6 b (fun ξ => u ξ α)⟫ = 0 :=
  sphericalHarmonic_orthogonalFamily 6 hab ⟨_, harmonicProj_mem 6 a _⟩
    ⟨_, harmonicProj_mem 6 b _⟩

/-- `R` is positive semidefinite (`x_i ≤ x_0`). -/
private theorem odd_Rpos (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (φ : 𝓛 6) :
    0 ≤ ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => x 0 - x i) φ, φ⟫ := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  rw [inner_quadraticOp hm]
  exact Finset.sum_nonneg fun i _ => by
    rw [real_inner_self_eq_norm_sq]
    exact mul_nonneg (by linarith [(frame_weights hF hs).2.1 i]) (sq_nonneg _)

/-- `T` pairs degree-`b` harmonics with degree-`a` harmonics to zero when `|a - b| > 2`. -/
private theorem odd_Tzero (α : Fin (k + 1)) {a b : ℕ} (h0 : a ≠ b) (h1 : a ≠ b + 2)
    (h2 : b ≠ a + 2) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
        (harmonicProj 6 b (fun ξ => u ξ α)), harmonicProj 6 a (fun ξ => u ξ α)⟫ = 0 := by
  have hm : ∀ i, HarmonicLadder 6 (sphericalHarmonic 6) (sphereMul 6 (e i)) :=
    fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have h := starProjection_quadraticOp_eq_zero hm (fun i => 1 - x i)
    (harmonicProj_mem 6 b (fun ξ => u ξ α)) h0 h1 h2
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal] at h
  rw [real_inner_comm]
  exact h _ (harmonicProj_mem 6 a _)

/-- The off-diagonal of the odd tridiagonal form vanishes beyond the first band. -/
private theorem odd_hv (α : Fin (k + 1)) {i j : ℕ} (hij : i + 2 ≤ j) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => x 0 - x i)
        (harmonicProj 6 (2 * i + 5) (fun ξ => u ξ α)),
        harmonicProj 6 (2 * j + 5) (fun ξ => u ξ α)⟫ = 0 := by
  rw [odd_Rrel, odd_horth α (show 2 * i + 5 ≠ 2 * j + 5 by omega),
    odd_Tzero α (by omega) (by omega) (by omega)]
  ring

/-- `0 < λ_{2i+5} - 24`. -/
theorem self_odd_hp (i : ℕ) : (0 : ℝ) < sphericalEigenvalue 6 (2 * i + 5) - 24 := by
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  simp only [sphericalEigenvalue]; push_cast; nlinarith [hi]

/-- The Cauchy bound `κ_i² ≤ p_i p_{i+1}`. -/
private theorem odd_hκ (i : ℕ) : (9 / 13 * (cDegree (2 * i + 5) - 22)) ^ 2
    ≤ (sphericalEigenvalue 6 (2 * i + 5) - 24)
      * (sphericalEigenvalue 6 (2 * (i + 1) + 5) - 24) := by
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have key : (sphericalEigenvalue 6 (2 * i + 5) - 24)
        * (sphericalEigenvalue 6 (2 * (i + 1) + 5) - 24)
        - (9 / 13 * (cDegree (2 * i + 5) - 22)) ^ 2
      = (2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 15)
        * (352 * (i : ℝ) ^ 2 + 2992 * (i : ℝ) + 6358) / 169 := by
    simp only [sphericalEigenvalue, cDegree]; push_cast; ring
  nlinarith [key, div_nonneg (show (0 : ℝ) ≤ (2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 15)
    * (352 * (i : ℝ) ^ 2 + 2992 * (i : ℝ) + 6358) by positivity) (by norm_num : (0 : ℝ) ≤ 169)]

/-- The diagonal of the odd tridiagonal form, summed over coordinates. -/
private theorem odd_hDiag (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (i : ℕ) :
    (∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => x 0 - x i)
        (harmonicProj 6 (2 * i + 5) (fun ξ => u ξ α)),
        harmonicProj 6 (2 * i + 5) (fun ξ => u ξ α)⟫)
      = (x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5) := by
  simp_rw [odd_Rrel]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · rw [degreeMass_eq]; congr 1
    exact Finset.sum_congr rfl fun α _ => real_inner_self_eq_norm_sq _
  · rw [weightedMass]; simp_rw [← real_inner_self_eq_norm_sq]
    exact (integral_lengthDefect_inner hF hs (2 * i + 5) (2 * i + 5)).symm

/-- The off-diagonal of the odd tridiagonal form, summed over coordinates. -/
private theorem odd_hOff (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (i : ℕ) :
    (∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => x 0 - x i)
        (harmonicProj 6 (2 * i + 5) (fun ξ => u ξ α)),
        harmonicProj 6 (2 * (i + 1) + 5) (fun ξ => u ξ α)⟫)
      = weightedPair u (2 * i + 5) := by
  simp_rw [odd_Rrel]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    show (∑ α, ⟪harmonicProj 6 (2 * i + 5) (fun ξ => u ξ α),
        harmonicProj 6 (2 * (i + 1) + 5) (fun ξ => u ξ α)⟫) = 0 from
      Finset.sum_eq_zero fun α _ => sphericalHarmonic_orthogonalFamily 6
        (show 2 * i + 5 ≠ 2 * (i + 1) + 5 by omega) ⟨_, harmonicProj_mem 6 _ _⟩
        ⟨_, harmonicProj_mem 6 _ _⟩, mul_zero, zero_add, weightedPair]
  rw [show 2 * (i + 1) + 5 = 2 * i + 5 + 2 from by omega]
  exact (integral_lengthDefect_inner hF hs (2 * i + 5) (2 * i + 5 + 2)).symm

/-- The odd-tail tridiagonal form, summed over coordinates, is a nonnegative partial sum. -/
private theorem odd_hsummed (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (n : ℕ) :
    0 ≤ (∑ i ∈ Finset.range (n + 1), (sphericalEigenvalue 6 (2 * i + 5) - 24)
        * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5)))
      + 2 * ∑ i ∈ Finset.range n, (9 / 13 * (cDegree (2 * i + 5) - 22))
        * weightedPair u (2 * i + 5) := by
  refine self_odd_sum_over_coords n (fun i => sphericalEigenvalue 6 (2 * i + 5) - 24)
    (fun i => 9 / 13 * (cDegree (2 * i + 5) - 22))
    (fun α i => ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => x 0 - x i)
        (harmonicProj 6 (2 * i + 5) (fun ξ => u ξ α)), harmonicProj 6 (2 * i + 5) (fun ξ => u ξ α)⟫)
    (fun α i => ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => x 0 - x i)
        (harmonicProj 6 (2 * i + 5) (fun ξ => u ξ α)),
        harmonicProj 6 (2 * (i + 1) + 5) (fun ξ => u ξ α)⟫)
    (fun i => (x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5))
    (fun i => weightedPair u (2 * i + 5)) (fun α => ?_)
    (fun i => odd_hDiag hF hs i) (fun i => odd_hOff hF hs i)
  exact tridiagonal_nonneg (v := fun i => harmonicProj 6 (2 * i + 5) (fun ξ => u ξ α))
    (p := fun i => sphericalEigenvalue 6 (2 * i + 5) - 24)
    (κ := fun i => 9 / 13 * (cDegree (2 * i + 5) - 22)) odd_Rsymm (odd_Rpos hF hs)
    (fun i j hij => odd_hv α hij) self_odd_hp odd_hκ n

/-- The partial sums of the odd-tail tridiagonal form are nonnegative. -/
theorem odd_tail_pointwise (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (n : ℕ) :
    0 ≤ (∑ i ∈ Finset.range (n + 1), 13 * (sphericalEigenvalue 6 (2 * i + 5) - 24)
          * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5)))
        + ∑ i ∈ Finset.range n, 18 * (cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5) := by
  calc (0 : ℝ) ≤ 13 * ((∑ i ∈ Finset.range (n + 1), (sphericalEigenvalue 6 (2 * i + 5) - 24)
          * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5)))
        + 2 * ∑ i ∈ Finset.range n, (9 / 13 * (cDegree (2 * i + 5) - 22))
          * weightedPair u (2 * i + 5)) := mul_nonneg (by norm_num) (odd_hsummed hF hs n)
    _ = (∑ i ∈ Finset.range (n + 1), 13 * (sphericalEigenvalue 6 (2 * i + 5) - 24)
          * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5)))
        + ∑ i ∈ Finset.range n, 18 * (cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5) := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring

/-- The odd-tail reserve: `-13(X-1) ∑ (λ_j-24) q_j ≤ ∑ [13(λ_j-24) M_j + 18(c_j-22) N_j]` over
`j = 2i+5`. -/
theorem odd_tail_ge (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    -(13 * (x 0 - 1)
        * ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * degreeMass u (2 * i + 5))
      ≤ ∑' i : ℕ, (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * weightedMass u (2 * i + 5))
        + 18 * ((cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5))) := by
  have hinj5 : Function.Injective (fun i : ℕ => 2 * i + 5) := fun a b h => by simpa using h
  obtain ⟨hsumWM, hsumLWM, -, -, -⟩ := weighted_spectral_identities hu hharm hF hs
  obtain ⟨hsumDM, hsumLDM, -, -, -⟩ := degreeMass_sums hu
  have sDM := hsumDM.summable.comp_injective hinj5
  have sLDM := hsumLDM.summable.comp_injective hinj5
  have sWM := hsumWM.comp_injective hinj5
  have sLWM := hsumLWM.comp_injective hinj5
  have sRb := (weighted_spectral_Rb hu hharm hF hs).summable.comp_injective hinj5
  have sdm1 : Summable (fun i => (sphericalEigenvalue 6 (2 * i + 5) - 24)
      * degreeMass u (2 * i + 5)) :=
    (sLDM.sub (sDM.mul_left 24)).congr fun i => by simp only [Function.comp_apply]; ring
  have swm1 : Summable (fun i => (sphericalEigenvalue 6 (2 * i + 5) - 24)
      * weightedMass u (2 * i + 5)) :=
    (sLWM.sub (sWM.mul_left 24)).congr fun i => by simp only [Function.comp_apply]; ring
  have sRb' : Summable (fun i => 13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24)
        * weightedMass u (2 * i + 5))
      + 18 * ((cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5))) :=
    sRb.congr fun i => by simp only [Function.comp_apply]
  have hf : Summable (fun i => 13 * (sphericalEigenvalue 6 (2 * i + 5) - 24)
      * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5))) :=
    ((sdm1.mul_left (13 * (x 0 - 1))).add (swm1.mul_left 13)).congr fun i => by ring
  have hfg : Summable (fun i => (13 * (sphericalEigenvalue 6 (2 * i + 5) - 24)
        * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5)))
      + 18 * (cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5)) :=
    ((sdm1.mul_left (13 * (x 0 - 1))).add sRb').congr fun i => by ring
  have hmain := tsum_nonneg_of_shifted_sums (odd_tail_pointwise hF hs) hf hfg
  rw [show (fun i => (13 * (sphericalEigenvalue 6 (2 * i + 5) - 24)
        * ((x 0 - 1) * degreeMass u (2 * i + 5) + weightedMass u (2 * i + 5)))
      + 18 * (cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5))
      = fun i => 13 * (x 0 - 1) * ((sphericalEigenvalue 6 (2 * i + 5) - 24)
          * degreeMass u (2 * i + 5))
        + (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * weightedMass u (2 * i + 5))
          + 18 * ((cDegree (2 * i + 5) - 22) * weightedPair u (2 * i + 5))) from
    funext fun i => by ring,
    (sdm1.mul_left (13 * (x 0 - 1))).tsum_add sRb', tsum_mul_left] at hmain
  linarith [hmain]

end HarmonicMap
