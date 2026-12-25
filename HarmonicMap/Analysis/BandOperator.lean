module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Band operators on a graded inner-product space

Abstract machinery for the degree bookkeeping of the third-harmonic estimate (`main.tex`
2998–3125). A symmetric operator `T` is a *band* operator relative to a grading `H : ℕ →
Submodule` when `⟪T φ, ψ⟫ = 0` whenever the degrees of `φ`, `ψ` differ by more than two. For such
operators the spectral sums `∑ (λ_j M_j + ...)` converge to inner products of `T` with the ladder
images `W = L Φ`, `W' = L² Φ`, giving five spectral identities. The file also proves the recursive
Cauchy bound for a tridiagonal nonnegative form, the elementary projection inequality, and the
abstract fourth-moment test used for the cubic coupling.

Everything is stated in an abstract real inner-product space `𝓗` and instantiated elsewhere with
`𝓗 = L²(S⁶)`, `H = sphericalHarmonic 6`.
-/

open scoped RealInnerProductSpace BigOperators

@[expose] public section

namespace HarmonicMap

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection]

/-- `⟪r, P w⟫ = ⟪r, w⟫` when `r` lies in the subspace. -/
private theorem inner_starProjection_of_mem {K : Submodule ℝ 𝓗} [K.HasOrthogonalProjection]
    {r : 𝓗} (hr : r ∈ K) (w : 𝓗) : ⟪r, K.starProjection w⟫ = ⟪r, w⟫ := by
  have h := K.starProjection_inner_eq_zero w r hr
  rw [inner_sub_left, sub_eq_zero] at h
  rw [real_inner_comm, ← h, real_inner_comm]

/-- A band term `⟪T P_jΦ, P_{j+m}Ψ⟫` is summable in `j`. -/
theorem summable_inner_band
    (hP : ∀ Φ Ψ : 𝓗, HasSum (fun j => ⟪(H j).starProjection Φ, (H j).starProjection Ψ⟫) ⟪Φ, Ψ⟫)
    (T : 𝓗 →L[ℝ] 𝓗) (m : ℕ) (Φ Ψ : 𝓗) :
    Summable fun j => ⟪T ((H j).starProjection Φ), (H (j + m)).starProjection Ψ⟫ := by
  have hΦ : Summable fun j => ‖(H j).starProjection Φ‖ ^ 2 := by
    have := (hP Φ Φ).summable
    simpa only [real_inner_self_eq_norm_sq] using this
  have hΨ0 : Summable fun j => ‖(H j).starProjection Ψ‖ ^ 2 := by
    have := (hP Ψ Ψ).summable
    simpa only [real_inner_self_eq_norm_sq] using this
  have hΨ : Summable fun j => ‖(H (j + m)).starProjection Ψ‖ ^ 2 :=
    (summable_nat_add_iff m).mpr hΨ0
  refine Summable.of_norm_bounded
    ((hΦ.add hΨ).mul_left (‖T‖ / 2)) (fun j => ?_)
  set a := (H j).starProjection Φ
  set b := (H (j + m)).starProjection Ψ
  rw [Real.norm_eq_abs]
  calc |⟪T a, b⟫| ≤ ‖T a‖ * ‖b‖ := abs_real_inner_le_norm (T a) b
    _ ≤ ‖T‖ * ‖a‖ * ‖b‖ := by nlinarith [T.le_opNorm a, norm_nonneg b, norm_nonneg (T a)]
    _ ≤ ‖T‖ / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg T, norm_nonneg a, norm_nonneg b]

/-- For a symmetric band operator the three-band sum
`⟪T P_jΦ, P_jΨ⟫ + ⟪T P_jΦ, P_{j+2}Ψ⟫ + ⟪T P_{j+2}Φ, P_jΨ⟫` converges to `⟪T Φ, Ψ⟫`. -/
theorem hasSum_inner_band
    (hP : ∀ Φ Ψ : 𝓗, HasSum (fun j => ⟪(H j).starProjection Φ, (H j).starProjection Ψ⟫) ⟪Φ, Ψ⟫)
    {T : 𝓗 →L[ℝ] 𝓗} (hT : ∀ φ ψ, ⟪T φ, ψ⟫ = ⟪φ, T ψ⟫)
    (hband : ∀ i j, i ≠ j → i ≠ j + 2 → j ≠ i + 2 → ∀ φ ∈ H i, ∀ ψ ∈ H j, ⟪T φ, ψ⟫ = 0)
    (Φ Ψ : 𝓗) :
    HasSum (fun j => ⟪T ((H j).starProjection Φ), (H j).starProjection Ψ⟫
        + ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Ψ⟫
        + ⟪T ((H (j + 2)).starProjection Φ), (H j).starProjection Ψ⟫) ⟪T Φ, Ψ⟫ := by
  classical
  set β : ℕ → ℕ → ℝ :=
    fun i j => ⟪T ((H i).starProjection Φ), (H j).starProjection Ψ⟫ with hβ
  -- `key j`: the row sum `∑_i β i j` converges to `⟪T Φ, P_j Ψ⟫`.
  have key : ∀ j, HasSum (fun i => β i j) ⟪T Φ, (H j).starProjection Ψ⟫ := by
    intro j
    have h := hP Φ (T ((H j).starProjection Ψ))
    rw [(hT Φ ((H j).starProjection Ψ)).symm] at h
    have hfun : (fun i => ⟪(H i).starProjection Φ,
        (H i).starProjection (T ((H j).starProjection Ψ))⟫) = fun i => β i j := by
      funext i
      rw [inner_starProjection_of_mem (Submodule.starProjection_apply_mem (H i) Φ)
        (T ((H j).starProjection Ψ)), hβ]
      exact (hT ((H i).starProjection Φ) ((H j).starProjection Ψ)).symm
    rwa [hfun] at h
  -- The three diagonal/band summables.
  have s_diag : Summable (fun j => β j j) := by
    have := summable_inner_band hP T 0 Φ Ψ
    simpa only [Nat.add_zero] using this
  have s_super : Summable (fun j => β j (j + 2)) :=
    summable_inner_band hP T 2 Φ Ψ
  have s_sub : Summable (fun j => β (j + 2) j) := by
    have hA := summable_inner_band hP T 2 Ψ Φ
    refine hA.congr (fun j => ?_)
    rw [hβ]
    change ⟪T ((H j).starProjection Ψ), (H (j + 2)).starProjection Φ⟫
        = ⟪T ((H (j + 2)).starProjection Φ), (H j).starProjection Ψ⟫
    rw [hT ((H j).starProjection Ψ) ((H (j + 2)).starProjection Φ), real_inner_comm]
  -- `grem j` is the sub-diagonal remainder; `grem (j+2) = β j (j+2)`, `grem 0 = grem 1 = 0`.
  set grem : ℕ → ℝ := fun j => if 2 ≤ j then β (j - 2) j else 0 with hgrem
  -- Per-row value of `⟪T Φ, P_j Ψ⟫`.
  have val : ∀ j, ⟪T Φ, (H j).starProjection Ψ⟫ = β j j + β (j + 2) j + grem j := by
    intro j
    have hzero : ∀ i, i ≠ j → i ≠ j + 2 → j ≠ i + 2 → β i j = 0 := by
      intro i h1 h2 h3
      exact hband i j h1 h2 h3 _ (Submodule.starProjection_apply_mem (H i) Φ) _
        (Submodule.starProjection_apply_mem (H j) Ψ)
    rcases lt_or_ge j 2 with hj | hj
    · interval_cases j
      · have hsupp : ∀ b ∉ ({0, 2} : Finset ℕ), β b 0 = 0 := by
          intro b hb
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          exact hzero b hb.1 hb.2 (by omega)
        rw [HasSum.unique (key 0) (hasSum_sum_of_ne_finset_zero hsupp),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simp [hgrem]
      · have hsupp : ∀ b ∉ ({1, 3} : Finset ℕ), β b 1 = 0 := by
          intro b hb
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          exact hzero b hb.1 (by omega) (by omega)
        rw [HasSum.unique (key 1) (hasSum_sum_of_ne_finset_zero hsupp),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simp [hgrem]
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
      have hsupp : ∀ b ∉ ({n, n + 2, n + 4} : Finset ℕ), β b (n + 2) = 0 := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        exact hzero b (by omega) (by omega) (by omega)
      rw [HasSum.unique (key (n + 2)) (hasSum_sum_of_ne_finset_zero hsupp),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
      simp only [hgrem]
      rw [show n + 2 + 2 = n + 4 from by omega]
      split_ifs with hc
      · rw [show n + 2 - 2 = n from by omega]; ring
      · exact absurd (show 2 ≤ n + 2 by omega) hc
  -- step3: the diagonal projection sum converges to `⟪T Φ, Ψ⟫`.
  have step3 : HasSum (fun j => ⟪T Φ, (H j).starProjection Ψ⟫) ⟪T Φ, Ψ⟫ := by
    have h := hP (T Φ) Ψ
    have hfun : (fun j => ⟪(H j).starProjection (T Φ), (H j).starProjection Ψ⟫)
        = fun j => ⟪T Φ, (H j).starProjection Ψ⟫ := by
      funext j
      rw [real_inner_comm,
        inner_starProjection_of_mem (Submodule.starProjection_apply_mem (H j) Ψ) (T Φ),
        real_inner_comm]
    rwa [hfun] at h
  -- step3 rewritten by `val`.
  have step3' : HasSum (fun j => β j j + β (j + 2) j + grem j) ⟪T Φ, Ψ⟫ := by
    have hv : (fun j => ⟪T Φ, (H j).starProjection Ψ⟫)
        = fun j => β j j + β (j + 2) j + grem j := funext val
    rwa [hv] at step3
  -- `grem` sums to `∑' j, β j (j+2)`.
  have hgsum : HasSum grem (∑' j, β j (j + 2)) := by
    have hshift : (fun n => grem (n + 2)) = fun n => β n (n + 2) := by
      funext n
      simp only [hgrem]
      split_ifs with hc
      · rw [show n + 2 - 2 = n from by omega]
      · exact absurd (show 2 ≤ n + 2 by omega) hc
    have h1 : HasSum (fun n => grem (n + 2)) (∑' j, β j (j + 2)) := by
      rw [hshift]; exact s_super.hasSum
    have h2 := (hasSum_nat_add_iff 2 (f := grem)).mp h1
    have hz : (∑ i ∈ Finset.range 2, grem i) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [hgrem]
    rwa [hz, add_zero] at h2
  -- Diagonal + subdiagonal has sum `Sdiag + Ssub`.
  have hdsub : HasSum (fun j => β j j + β (j + 2) j)
      ((∑' j, β j j) + (∑' j, β (j + 2) j)) :=
    (s_diag.hasSum).add (s_sub.hasSum)
  -- `grem` has sum `⟪T Φ, Ψ⟫ - (Sdiag + Ssub)`.
  have hgrem2 : HasSum grem (⟪T Φ, Ψ⟫ - ((∑' j, β j j) + (∑' j, β (j + 2) j))) := by
    have hfeq : (fun j => (β j j + β (j + 2) j + grem j) - (β j j + β (j + 2) j)) = grem := by
      funext j; ring
    rw [← hfeq]; exact step3'.sub hdsub
  -- Identify the total sum.
  have htot : ⟪T Φ, Ψ⟫
      = (∑' j, β j j) + (∑' j, β j (j + 2)) + (∑' j, β (j + 2) j) := by
    have := HasSum.unique hgrem2 hgsum
    linarith [this]
  -- Assemble the three-band sum.
  have htarget : HasSum (fun j => β j j + β j (j + 2) + β (j + 2) j)
      ((∑' j, β j j) + (∑' j, β j (j + 2)) + (∑' j, β (j + 2) j)) :=
    ((s_diag.hasSum).add (s_super.hasSum)).add (s_sub.hasSum)
  rw [← htot] at htarget
  exact htarget

/-- The five spectral identities of a symmetric band operator, with respect to a
weight sequence `l` encoding `W = L Φ`, `W' = L² Φ`. -/
theorem band_spectral_identities
    (hP : ∀ Φ Ψ : 𝓗, HasSum (fun j => ⟪(H j).starProjection Φ, (H j).starProjection Ψ⟫) ⟪Φ, Ψ⟫)
    {T : 𝓗 →L[ℝ] 𝓗} (hT : ∀ φ ψ, ⟪T φ, ψ⟫ = ⟪φ, T ψ⟫)
    (hband : ∀ i j, i ≠ j → i ≠ j + 2 → j ≠ i + 2 → ∀ φ ∈ H i, ∀ ψ ∈ H j, ⟪T φ, ψ⟫ = 0)
    {l : ℕ → ℝ} {Φ W W' : 𝓗}
    (hW : ∀ j, (H j).starProjection W = l j • (H j).starProjection Φ)
    (hW' : ∀ j, (H j).starProjection W' = l j ^ 2 • (H j).starProjection Φ) :
    Summable (fun j => ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫) ∧
    Summable (fun j => l j * ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫) ∧
    HasSum (fun j => ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫
        + 2 * ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫) ⟪T Φ, Φ⟫ ∧
    HasSum (fun j => l j * ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫
        + (l j + l (j + 2)) * ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫)
      ⟪T Φ, W⟫ ∧
    HasSum (fun j => (l (j + 2) - l j) ^ 2
        * ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫)
      (⟪T Φ, W'⟫ - ⟪T W, W⟫) := by
  have symmoff : ∀ j, ⟪T ((H (j + 2)).starProjection Φ), (H j).starProjection Φ⟫
      = ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫ := by
    intro j; rw [hT, real_inner_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero] using summable_inner_band hP T 0 Φ Φ
  · have hs := summable_inner_band hP T 0 Φ W
    simp only [Nat.add_zero] at hs
    refine hs.congr (fun j => ?_)
    rw [hW j, real_inner_smul_right]
  · have hA := hasSum_inner_band hP hT hband Φ Φ
    have hfun : (fun j => ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫
        + ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫
        + ⟪T ((H (j + 2)).starProjection Φ), (H j).starProjection Φ⟫)
        = fun j => ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫
        + 2 * ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫ := by
      funext j; rw [symmoff j]; ring
    rwa [hfun] at hA
  · have hA := hasSum_inner_band hP hT hband Φ W
    have hfun : (fun j => ⟪T ((H j).starProjection Φ), (H j).starProjection W⟫
        + ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection W⟫
        + ⟪T ((H (j + 2)).starProjection Φ), (H j).starProjection W⟫)
        = fun j => l j * ⟪T ((H j).starProjection Φ), (H j).starProjection Φ⟫
        + (l j + l (j + 2)) * ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫ := by
      funext j
      rw [hW j, hW (j + 2)]
      simp only [real_inner_smul_right]
      rw [symmoff j]; ring
    rwa [hfun] at hA
  · have hA := hasSum_inner_band hP hT hband Φ W'
    have hB := hasSum_inner_band hP hT hband W W
    have hfun : (fun j => (⟪T ((H j).starProjection Φ), (H j).starProjection W'⟫
          + ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection W'⟫
          + ⟪T ((H (j + 2)).starProjection Φ), (H j).starProjection W'⟫)
        - (⟪T ((H j).starProjection W), (H j).starProjection W⟫
          + ⟪T ((H j).starProjection W), (H (j + 2)).starProjection W⟫
          + ⟪T ((H (j + 2)).starProjection W), (H j).starProjection W⟫))
        = fun j => (l (j + 2) - l j) ^ 2
          * ⟪T ((H j).starProjection Φ), (H (j + 2)).starProjection Φ⟫ := by
      funext j
      rw [hW' j, hW' (j + 2), hW j, hW (j + 2)]
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      rw [symmoff j]; ring
    rw [← hfun]
    exact hA.sub hB

/-- A tridiagonal nonnegativity: a Cauchy-controlled off-diagonal family is dominated by the
diagonal, via the recursive partial sums `S_n`. -/
theorem tridiagonal_nonneg {R : 𝓗 →L[ℝ] 𝓗} (hR : ∀ φ ψ, ⟪R φ, ψ⟫ = ⟪φ, R ψ⟫)
    (h0 : ∀ φ, 0 ≤ ⟪R φ, φ⟫) {v : ℕ → 𝓗}
    (hv : ∀ i j, i + 2 ≤ j → ⟪R (v i), v j⟫ = 0) {p κ : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hκ : ∀ i, κ i ^ 2 ≤ p i * p (i + 1)) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), p i * ⟪R (v i), v i⟫
        + 2 * ∑ i ∈ Finset.range n, κ i * ⟪R (v i), v (i + 1)⟫ := by
  suffices H : ∀ m, ∃ S : 𝓗, (∀ j, m + 1 ≤ j → ⟪R S, v j⟫ = ⟪R (v m), v j⟫) ∧
      p m * ⟪R S, S⟫ ≤ ∑ i ∈ Finset.range (m + 1), p i * ⟪R (v i), v i⟫
        + 2 * ∑ i ∈ Finset.range m, κ i * ⟪R (v i), v (i + 1)⟫ by
    obtain ⟨S, _, hS⟩ := H n
    exact le_trans (mul_nonneg (hp n).le (h0 S)) hS
  intro m
  induction m with
  | zero => exact ⟨v 0, fun j _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨S, hSprop, hSle⟩ := ih
    set ρ : ℝ := κ n / p (n + 1) with hρ
    refine ⟨v (n + 1) + ρ • S, ?_, ?_⟩
    · intro j hj
      rw [map_add, map_smul, inner_add_left, real_inner_smul_left, hSprop j (by omega),
        hv n j (by omega), mul_zero, add_zero]
    · have hpne : p (n + 1) ≠ 0 := (hp (n + 1)).ne'
      have e1 : ⟪R (v (n + 1)), S⟫ = ⟪R (v n), v (n + 1)⟫ := by
        rw [hR, real_inner_comm]; exact hSprop (n + 1) (by omega)
      have e2 : ⟪R S, v (n + 1)⟫ = ⟪R (v n), v (n + 1)⟫ := hSprop (n + 1) (by omega)
      have hexp : ⟪R (v (n + 1) + ρ • S), v (n + 1) + ρ • S⟫
          = ⟪R (v (n + 1)), v (n + 1)⟫ + 2 * ρ * ⟪R (v n), v (n + 1)⟫
            + ρ ^ 2 * ⟪R S, S⟫ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right]
        rw [e1, e2]; ring
      have hpρ : p (n + 1) * ρ = κ n := by rw [hρ]; field_simp
      have hle : p (n + 1) * ρ ^ 2 ≤ p n := by
        have hid : p (n + 1) * ρ ^ 2 = κ n ^ 2 / p (n + 1) := by rw [hρ]; field_simp
        rw [hid, div_le_iff₀ (hp (n + 1))]; exact hκ n
      have hbound : p (n + 1) * ρ ^ 2 * ⟪R S, S⟫ ≤ p n * ⟪R S, S⟫ :=
        mul_le_mul_of_nonneg_right hle (h0 S)
      have hmul : p (n + 1) * ⟪R (v (n + 1) + ρ • S), v (n + 1) + ρ • S⟫
          = p (n + 1) * ⟪R (v (n + 1)), v (n + 1)⟫
            + 2 * κ n * ⟪R (v n), v (n + 1)⟫ + p (n + 1) * ρ ^ 2 * ⟪R S, S⟫ := by
        rw [hexp, ← hpρ]; ring
      rw [Finset.sum_range_succ (f := fun i => p i * ⟪R (v i), v i⟫),
        Finset.sum_range_succ (f := fun i => κ i * ⟪R (v i), v (i + 1)⟫), hmul]
      linarith [hSle, hbound]

/-- If every shifted partial sum `∑_{i≤n} f + ∑_{i<n} g` is nonnegative and `f`, `f + g` are
summable, then `∑' (f + g) ≥ 0`. -/
theorem tsum_nonneg_of_shifted_sums {f g : ℕ → ℝ}
    (h : ∀ n, 0 ≤ ∑ i ∈ Finset.range (n + 1), f i + ∑ i ∈ Finset.range n, g i)
    (hf : Summable f) (hfg : Summable fun i => f i + g i) : 0 ≤ ∑' i, (f i + g i) := by
  have htend : Filter.Tendsto (fun n => (∑ i ∈ Finset.range n, (f i + g i)) + f n)
      Filter.atTop (nhds ((∑' i, (f i + g i)) + 0)) :=
    (hfg.hasSum.tendsto_sum_nat).add hf.tendsto_atTop_zero
  rw [add_zero] at htend
  refine ge_of_tendsto' htend (fun n => ?_)
  have heq : (∑ i ∈ Finset.range n, (f i + g i)) + f n
      = (∑ i ∈ Finset.range (n + 1), f i) + ∑ i ∈ Finset.range n, g i := by
    rw [Finset.sum_add_distrib, Finset.sum_range_succ]; ring
  rw [heq]; exact h n

/-- The elementary projection inequality `2⟪z, g⟫ - ‖g‖² ≤ ‖P z‖²` for `g` in the subspace. -/
theorem two_inner_sub_normSq_le {K : Submodule ℝ 𝓗} [K.HasOrthogonalProjection] {g : 𝓗}
    (hg : g ∈ K) (z : 𝓗) : 2 * ⟪z, g⟫ - ‖g‖ ^ 2 ≤ ‖K.starProjection z‖ ^ 2 := by
  have hzg : ⟪K.starProjection z, g⟫ = ⟪z, g⟫ := by
    have h := K.starProjection_inner_eq_zero z g hg
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  have hnn : (0 : ℝ) ≤ ‖K.starProjection z - g‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, hzg] at hnn
  linarith

/-- Testing the orthogonal projections of a family `z` against the vectors `w a ∈ K`, weighted
by the Gram-diagonal family `v`. -/
theorem sum_normSq_starProjection_ge {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection] (z : ι → 𝓗)
    {v : κ → EuclideanSpace ℝ ι} {c : κ → ℝ} (hv : ∀ a b, ⟪v a, v b⟫ = if a = b then c a else 0)
    {w : κ → 𝓗} (hw : ∀ a, w a ∈ K) :
    2 * ∑ a, ⟪∑ α, v a α • z α, w a⟫ - ∑ a, c a * ‖w a‖ ^ 2
      ≤ ∑ α, ‖K.starProjection (z α)‖ ^ 2 := by
  have hinner : ∀ a b, (∑ α, v a α * v b α) = ⟪v a, v b⟫ := fun a b => by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hgmem : ∀ α, (∑ a, v a α • w a) ∈ K := fun α =>
    Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (hw a))
  -- cross term
  have hcross : ∑ a, ⟪(∑ α, v a α • z α), w a⟫ = ∑ α, ⟪z α, ∑ a, v a α • w a⟫ := by
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
  -- gram term
  have hgnorm : ∑ α, ‖∑ a, v a α • w a‖ ^ 2 = ∑ a, c a * ‖w a‖ ^ 2 := by
    have hstep : ∀ α, ‖∑ a, v a α • w a‖ ^ 2
        = ∑ a, ∑ b, (v a α * v b α) * ⟪w a, w b⟫ := by
      intro α
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    calc ∑ α, ‖∑ a, v a α • w a‖ ^ 2
        = ∑ α, ∑ a, ∑ b, (v a α * v b α) * ⟪w a, w b⟫ :=
          Finset.sum_congr rfl (fun α _ => hstep α)
      _ = ∑ a, ∑ b, (∑ α, v a α * v b α) * ⟪w a, w b⟫ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [← Finset.sum_mul]
      _ = ∑ a, ∑ b, (if a = b then c a else 0) * ⟪w a, w b⟫ := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [hinner, hv]
      _ = ∑ a, c a * ‖w a‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← real_inner_self_eq_norm_sq]
          simp_rw [ite_mul, zero_mul]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ite_true]
  have hsum := Finset.sum_le_sum
    (fun α (_ : α ∈ Finset.univ) =>
      two_inner_sub_normSq_le (hgmem α) (z α))
  calc 2 * ∑ a, ⟪∑ α, v a α • z α, w a⟫ - ∑ a, c a * ‖w a‖ ^ 2
      = ∑ α, (2 * ⟪z α, ∑ a, v a α • w a⟫ - ‖∑ a, v a α • w a‖ ^ 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hcross, ← hgnorm]
    _ ≤ ∑ α, ‖K.starProjection (z α)‖ ^ 2 := hsum

/-- The Gram bound for a family whose Gram matrix is `2/63 I - (2/441) J`. -/
theorem normSq_sum_gram_le {β : Fin 7 → 𝓗}
    (h : ∀ i j, ⟪β i, β j⟫ = (if i = j then 2 / 63 else 0) - 2 / 441) (c : Fin 7 → ℝ) :
    ‖∑ j, c j • β j‖ ^ 2 ≤ 2 / 63 * ∑ j, c j ^ 2 := by
  have hgram : ‖∑ j, c j • β j‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪β i, β j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [real_inner_smul_right, mul_assoc]
  have hdiag : (∑ i, ∑ j, c i * c j * (if i = j then (2 : ℝ) / 63 else 0))
      = 2 / 63 * ∑ i, c i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hoff : (∑ i, ∑ j, c i * c j * ((2 : ℝ) / 441)) = 2 / 441 * (∑ i, c i) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hnorm : ‖∑ j, c j • β j‖ ^ 2 = 2 / 63 * ∑ j, c j ^ 2 - 2 / 441 * (∑ j, c j) ^ 2 := by
    rw [hgram]
    simp_rw [h, mul_sub, Finset.sum_sub_distrib]
    rw [hdiag, hoff]
  rw [hnorm]
  nlinarith [sq_nonneg (∑ j, c j)]

/-- The abstract cubic test: the quadratic form in `B`, `δ` built from the fourth-moment data
`Y` is dominated by the weighted sum of the squared projections `‖P (m i (y α))‖²`. -/
theorem cubic_test_abstract {ι : Type*} [Fintype ι] (K : Submodule ℝ 𝓗)
    [K.HasOrthogonalProjection] (m : Fin 7 → 𝓗 →L[ℝ] 𝓗) (y : ι → 𝓗)
    {v : Fin 7 → EuclideanSpace ℝ ι} {x : Fin 7 → ℝ} {s : ℝ} (hs : 0 ≤ s) (hx : ∀ i, 0 ≤ x i)
    (hv : ∀ i j, ⟪v i, v j⟫ = if i = j then s * x i else 0)
    {β : Fin 7 → Fin 7 → 𝓗} (hβ : ∀ i j, β i j ∈ K) {Y : Fin 7 → Fin 7 → ℝ}
    (h1 : ∀ i j, ⟪m i (∑ α, v i α • y α), β j j⟫ = Y i j)
    (h2 : ∀ i a, ⟪m i (∑ α, v a α • y α), β i a⟫ = Y a i)
    (hn : ∀ i a, i ≠ a → ‖β i a‖ ^ 2 = 1 / 63)
    (hd : ∀ c : Fin 7 → ℝ, ‖∑ j, c j • β j j‖ ^ 2 ≤ 2 / 63 * ∑ j, c j ^ 2)
    {B : Fin 7 → Fin 7 → ℝ} (hB : ∀ i, B i i = 0) (δ : Fin 7 → ℝ) :
    2 * ((∑ i, ∑ j, (x i + 2 * x j) * B i j * Y i j) + ∑ i, x i * δ i * Y i i)
        - 2 / 63 * s * ((∑ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2) + ∑ i, x i ^ 2 * δ i ^ 2)
      ≤ ∑ i, x i * ∑ α, ‖K.starProjection (m i (y α))‖ ^ 2 := by
  classical
  -- The per-row bound.
  have hrow : ∀ i : Fin 7,
      2 * (2 * (∑ a, B a i * Y a i) + (∑ j, B i j * Y i j + δ i * Y i i))
        - 2 / 63 * s * (2 * (∑ a, x a * B a i ^ 2) + x i * (∑ j, B i j ^ 2) + x i * δ i ^ 2)
      ≤ ∑ α, ‖K.starProjection (m i (y α))‖ ^ 2 := by
    intro i
    set z : ι → 𝓗 := fun α => m i (y α) with hz
    set w : Fin 7 → 𝓗 := fun a => (2 * B a i) • β i a
      + (if a = i then (∑ j, (B i j + if j = i then δ i else 0) • β j j) else 0) with hw
    have hwmem : ∀ a, w a ∈ K := by
      intro a
      rw [hw]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hβ i a)) ?_
      split_ifs with ha
      · exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hβ j j))
      · exact Submodule.zero_mem _
    have hZ : ∀ a, (∑ α, v a α • z α) = m i (∑ α, v a α • y α) := by
      intro a
      simp only [hz, map_sum, map_smul]
    have hA7 := sum_normSq_starProjection_ge K z hv hwmem
    -- Cross term value.
    have hterm : ∀ a, ⟪∑ α, v a α • z α, w a⟫
        = 2 * B a i * Y a i + (if a = i then (∑ j, B i j * Y i j + δ i * Y i i) else 0) := by
      intro a
      rw [hZ a]
      simp only [hw]
      rw [inner_add_right, real_inner_smul_right, h2 i a]
      congr 1
      split_ifs with ha
      · rw [ha, inner_sum]
        simp_rw [real_inner_smul_right, h1 i, add_mul]
        rw [Finset.sum_add_distrib]
        congr 1
        simp_rw [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
      · exact inner_zero_right _
    have hLval : ∑ a, ⟪∑ α, v a α • z α, w a⟫
        = 2 * (∑ a, B a i * Y a i) + (∑ j, B i j * Y i j + δ i * Y i i) := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    -- Norm term bound.
    have hsq : (∑ j, (B i j + if j = i then δ i else 0) ^ 2) = (∑ j, B i j ^ 2) + δ i ^ 2 := by
      have hpt : ∀ j, (B i j + if j = i then δ i else 0) ^ 2
          = B i j ^ 2 + (if j = i then δ i ^ 2 else 0) := by
        intro j
        split_ifs with hj
        · rw [hj, hB i]; ring
        · ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hwi : w i = ∑ j, (B i j + if j = i then δ i else 0) • β j j := by
      simp only [hw]
      rw [hB i]; simp
    have hwinorm : ‖w i‖ ^ 2 ≤ 2 / 63 * ((∑ j, B i j ^ 2) + δ i ^ 2) := by
      rw [hwi]
      calc ‖∑ j, (B i j + if j = i then δ i else 0) • β j j‖ ^ 2
          ≤ 2 / 63 * ∑ j, (B i j + if j = i then δ i else 0) ^ 2 := hd _
        _ = 2 / 63 * ((∑ j, B i j ^ 2) + δ i ^ 2) := by rw [hsq]
    have hwa : ∀ a ∈ Finset.univ.erase i, s * x a * ‖w a‖ ^ 2 = s * x a * (4 * B a i ^ 2 / 63) := by
      intro a ha
      have hai : a ≠ i := Finset.ne_of_mem_erase ha
      have hwaeq : w a = (2 * B a i) • β i a := by
        simp only [hw, hai, add_zero, ite_false]
      rw [hwaeq, norm_smul, mul_pow, hn i a hai.symm, Real.norm_eq_abs, sq_abs]
      ring
    have hfi : s * x i * (4 * B i i ^ 2 / 63) = 0 := by rw [hB i]; ring
    have hAsum : ∑ a ∈ Finset.univ.erase i, s * x a * (4 * B a i ^ 2 / 63)
        = 2 / 63 * s * (2 * (∑ a, x a * B a i ^ 2)) := by
      rw [Finset.sum_erase Finset.univ (f := fun a => s * x a * (4 * B a i ^ 2 / 63)) hfi]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    have hNle : ∑ a, s * x a * ‖w a‖ ^ 2
        ≤ 2 / 63 * s * (2 * (∑ a, x a * B a i ^ 2) + x i * (∑ j, B i j ^ 2) + x i * δ i ^ 2) := by
      rw [← Finset.add_sum_erase _ (fun a => s * x a * ‖w a‖ ^ 2) (Finset.mem_univ i),
        Finset.sum_congr rfl hwa, hAsum]
      have hi : s * x i * ‖w i‖ ^ 2 ≤ 2 / 63 * s * (x i * (∑ j, B i j ^ 2) + x i * δ i ^ 2) := by
        have hle := mul_le_mul_of_nonneg_left hwinorm (mul_nonneg hs (hx i))
        nlinarith [hle]
      nlinarith [hi]
    -- Assemble the row bound.
    rw [hLval] at hA7
    linarith [hA7, hNle]
  -- Weighted sum over `i`.
  have hmain := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hrow i) (hx i))
  refine le_trans (le_of_eq ?_) hmain
  -- The reorganisation identity, via `Finset.sum_comm`.
  have S1 : ∑ i, x i * (∑ a, B a i * Y a i) = ∑ i, ∑ j, x j * B i j * Y i j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have S2 : ∑ i, x i * (∑ j, B i j * Y i j) = ∑ i, ∑ j, x i * B i j * Y i j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have S3 : ∑ i, x i * (∑ a, x a * B a i ^ 2) = ∑ i, ∑ j, x j * x i * B i j ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have S4 : ∑ i, x i * (x i * ∑ j, B i j ^ 2) = ∑ i, ∑ j, x i * x i * B i j ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have S5 : ∑ i, x i * (x i * δ i ^ 2) = ∑ i, x i ^ 2 * δ i ^ 2 :=
    Finset.sum_congr rfl (fun i _ => by ring)
  have S6 : ∑ i, x i * (δ i * Y i i) = ∑ i, x i * δ i * Y i i :=
    Finset.sum_congr rfl (fun i _ => by ring)
  have hT1 : (∑ i, ∑ j, (x i + 2 * x j) * B i j * Y i j)
      = (∑ i, ∑ j, x i * B i j * Y i j) + 2 * ∑ i, ∑ j, x j * B i j * Y i j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hT4 : (∑ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2)
      = (∑ i, ∑ j, x i * x i * B i j ^ 2) + 2 * ∑ i, ∑ j, x i * x j * B i j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hVV : (∑ i, ∑ j, x j * x i * B i j ^ 2) = ∑ i, ∑ j, x i * x j * B i j ^ 2 :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hdist : ∀ i : Fin 7, x i *
      (2 * (2 * (∑ a, B a i * Y a i) + (∑ j, B i j * Y i j + δ i * Y i i))
        - 2 / 63 * s * (2 * (∑ a, x a * B a i ^ 2) + x i * (∑ j, B i j ^ 2) + x i * δ i ^ 2))
      = 2 * (2 * (x i * (∑ a, B a i * Y a i))
          + ((x i * (∑ j, B i j * Y i j)) + x i * (δ i * Y i i)))
        - 2 / 63 * s * (2 * (x i * (∑ a, x a * B a i ^ 2))
          + (x i * (x i * (∑ j, B i j ^ 2)) + x i * (x i * δ i ^ 2))) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hdist i)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [S1, S2, S3, S4, S5, S6, hT1, hT4, hVV]
  ring

end HarmonicMap
