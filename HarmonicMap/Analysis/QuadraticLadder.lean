module

public import HarmonicMap.Defs.QuadraticOp
public import HarmonicMap.LinearAlgebra.SymmTraceFree
public import HarmonicMap.Analysis.HarmonicLadder
public import HarmonicMap.Analysis.LadderSplit

/-!
# The quadratic operator on a harmonic ladder

`main.tex` lines 2883–2996, in an abstract Hilbert space with a harmonic ladder: norms and energies
of `∑ c_i m_i²` on one degree, the coupling between the degrees `j` and `j + 2`, and the bounds
(E.PL), (E.Q) and (E.27) for the pairings `N_j` and `M_j`.
-/

@[expose] public section

namespace HarmonicMap

open scoped RealInnerProductSpace

variable {𝓗 ι : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [Fintype ι]
  {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection] {d : ℕ} {m : ι → 𝓗 →L[ℝ] 𝓗}

/-- `⟨r, P_K w⟩ = ⟨r, w⟩` when `r ∈ K`. -/
theorem inner_starProjection_of_mem {K : Submodule ℝ 𝓗} [K.HasOrthogonalProjection] {r : 𝓗}
    (hr : r ∈ K) (w : 𝓗) : ⟪r, K.starProjection w⟫ = ⟪r, w⟫ := by
  rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hr]

/-- `quadraticOp m c φ = ∑ i, c i • m i (m i φ)`. -/
theorem quadraticOp_apply (m : ι → 𝓗 →L[ℝ] 𝓗) (c : ι → ℝ) (φ : 𝓗) :
    quadraticOp m c φ = ∑ i, c i • m i (m i φ) := by
  simp only [quadraticOp, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]

omit [∀ j, (H j).HasOrthogonalProjection] in
/-- `⟨quadraticOp m c φ, ψ⟩ = ∑ i, c i ⟨m i φ, m i ψ⟩`. -/
theorem inner_quadraticOp (hm : ∀ i, HarmonicLadder d H (m i)) (c : ι → ℝ) (φ ψ : 𝓗) :
    ⟪quadraticOp m c φ, ψ⟫ = ∑ i, c i * ⟪m i φ, m i ψ⟫ := by
  rw [quadraticOp_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, (hm i).symm]

omit [∀ j, (H j).HasOrthogonalProjection] in
/-- `quadraticOp m c` is symmetric. -/
theorem quadraticOp_symm (hm : ∀ i, HarmonicLadder d H (m i)) (c : ι → ℝ) (φ ψ : 𝓗) :
    ⟪quadraticOp m c φ, ψ⟫ = ⟪φ, quadraticOp m c ψ⟫ := by
  rw [inner_quadraticOp hm, ← real_inner_comm φ (quadraticOp m c ψ), inner_quadraticOp hm]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (m i φ) (m i ψ)]

/-- The energy identity on degree `l + 1` written with the downward projection. -/
theorem HarmonicLadder.normSq_map {n : 𝓗 →L[ℝ] 𝓗} (hn : HarmonicLadder d H n) (l : ℕ) {φ : 𝓗}
    (hφ : φ ∈ H (l + 1)) :
    (2 * (l : ℝ) + d + 3) * ‖n φ‖ ^ 2
      = ‖φ‖ ^ 2 + (4 * (l : ℝ) + 2 * d + 2) * ‖(H l).starProjection (n φ)‖ ^ 2 := by
  obtain ⟨p, hp, q, hq, hpq, h⟩ := hn.succ l φ hφ
  have h2 : (H l).starProjection (n φ) = q := by
    rw [hpq, add_comm]
    exact starProjection_add_of_orthogonal (hn.orthogonal l (l + 2) (by omega)) hq hp
  have h3 : ‖n φ‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by rw [hpq]; exact hn.norm_sq_add (by omega) hp hq
  rw [h2, h3]; linear_combination h

omit [∀ j, (H j).HasOrthogonalProjection] in
/-- `∑ i, ‖m i φ‖² = ‖φ‖²`. -/
theorem sum_normSq_map (hm : ∀ i, HarmonicLadder d H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) (φ : 𝓗) : ∑ i, ‖m i φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have hpt : ∀ i, ‖m i φ‖ ^ 2 = ⟪φ, m i (m i φ)⟫ := fun i => by
    rw [← real_inner_self_eq_norm_sq, (hm i).symm]
  simp only [hpt]
  rw [← inner_sum, hsum, real_inner_self_eq_norm_sq]

/-- The ladder identity summed over the family: `(2l+d+1) ∑ ‖P_l m_i φ‖² = (l+1) ‖φ‖²`. -/
theorem sum_normSq_step (hm : ∀ i, HarmonicLadder d H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) (hcard : Fintype.card ι = d + 1) (l : ℕ) {φ : 𝓗}
    (hφ : φ ∈ H (l + 1)) :
    (2 * (l : ℝ) + d + 1) * ∑ i, ‖(H l).starProjection (m i φ)‖ ^ 2
      = ((l : ℝ) + 1) * ‖φ‖ ^ 2 := by
  have key : ∀ i, (2 * (l : ℝ) + d + 3) * ‖m i φ‖ ^ 2
      = ‖φ‖ ^ 2 + (4 * (l : ℝ) + 2 * d + 2) * ‖(H l).starProjection (m i φ)‖ ^ 2 :=
    fun i => (hm i).normSq_map l hφ
  have hsumN := sum_normSq_map hm hsum φ
  have hcard' : (Fintype.card ι : ℝ) = (d : ℝ) + 1 := by rw [hcard]; push_cast; ring
  have e : (2 * (l : ℝ) + d + 3) * ∑ i, ‖m i φ‖ ^ 2
      = (Fintype.card ι : ℝ) * ‖φ‖ ^ 2
        + (4 * (l : ℝ) + 2 * d + 2) * ∑ i, ‖(H l).starProjection (m i φ)‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [show (Fintype.card ι : ℝ) * ‖φ‖ ^ 2 = ∑ _i : ι, ‖φ‖ ^ 2 from by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => key i
  rw [hsumN, hcard'] at e
  linear_combination (-(1 / 2) : ℝ) * e

/-- `(2l+d+3) ⟨Tφ, φ⟩ = (∑ c) ‖φ‖² + (4l+2d+2) ∑ c_i ‖P_l m_i φ‖²`. -/
theorem inner_quadraticOp_self (hm : ∀ i, HarmonicLadder d H (m i)) (c : ι → ℝ) (l : ℕ) {φ : 𝓗}
    (hφ : φ ∈ H (l + 1)) :
    (2 * (l : ℝ) + d + 3) * ⟪quadraticOp m c φ, φ⟫
      = (∑ i, c i) * ‖φ‖ ^ 2
        + (4 * (l : ℝ) + 2 * d + 2) * ∑ i, c i * ‖(H l).starProjection (m i φ)‖ ^ 2 := by
  have key : ∀ i, (2 * (l : ℝ) + d + 3) * (c i * ⟪m i φ, m i φ⟫)
      = c i * ‖φ‖ ^ 2
        + (4 * (l : ℝ) + 2 * d + 2) * (c i * ‖(H l).starProjection (m i φ)‖ ^ 2) := fun i => by
    rw [real_inner_self_eq_norm_sq]
    linear_combination c i * (hm i).normSq_map l hφ
  rw [inner_quadraticOp hm, Finset.mul_sum, Finset.sum_congr rfl (fun i _ => key i),
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

omit [∀ j, (H j).HasOrthogonalProjection] in
/-- `⟨n φ, n ψ⟩ = 0` when `φ, ψ` have degrees that cannot be joined by `n`. -/
theorem HarmonicLadder.inner_map_map_eq_zero {n : 𝓗 →L[ℝ] 𝓗} (hn : HarmonicLadder d H n)
    {i j : ℕ} (h0 : i ≠ j) (h1 : i ≠ j + 2) (h2 : j ≠ i + 2) {φ ψ : 𝓗} (hφ : φ ∈ H i)
    (hψ : ψ ∈ H j) : ⟪n φ, n ψ⟫ = 0 := by
  rcases i with _ | i
  · rcases j with _ | j
    · exact absurd rfl h0
    · have hnφ : n φ ∈ H 1 := (hn.zero φ hφ).1
      obtain ⟨p, hp, q, hq, hpq, -⟩ := hn.succ j ψ hψ
      rw [hpq, inner_add_right, hn.inner_eq_zero hnφ hp (by omega),
        hn.inner_eq_zero hnφ hq (by omega), add_zero]
  · rcases j with _ | j
    · rw [real_inner_comm]
      have hnψ : n ψ ∈ H 1 := (hn.zero ψ hψ).1
      obtain ⟨p, hp, q, hq, hpq, -⟩ := hn.succ i φ hφ
      rw [hpq, inner_add_right, hn.inner_eq_zero hnψ hp (by omega),
        hn.inner_eq_zero hnψ hq (by omega), add_zero]
    · obtain ⟨p, hp, q, hq, hpq, -⟩ := hn.succ i φ hφ
      obtain ⟨p', hp', q', hq', hpq', -⟩ := hn.succ j ψ hψ
      rw [hpq, hpq', inner_add_left, inner_add_right, inner_add_right,
        hn.inner_eq_zero hp hp' (by omega), hn.inner_eq_zero hp hq' (by omega),
        hn.inner_eq_zero hq hp' (by omega), hn.inner_eq_zero hq hq' (by omega)]
      ring

/-- `P_i (quadraticOp m c φ) = 0` when degree `i` is not reachable from `φ`'s degree `j`. -/
theorem starProjection_quadraticOp_eq_zero (hm : ∀ i, HarmonicLadder d H (m i)) (c : ι → ℝ)
    {i j : ℕ} {φ : 𝓗} (hφ : φ ∈ H j) (h0 : i ≠ j) (h1 : i ≠ j + 2) (h2 : j ≠ i + 2) :
    (H i).starProjection (quadraticOp m c φ) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro χ hχ
  rw [real_inner_comm, inner_quadraticOp hm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [(hm k).inner_map_map_eq_zero (Ne.symm h0) h2 h1 hφ hχ, mul_zero]

/-- Identity (**) for `φ ∈ H (l+2)`: the three-degree relation from the Dirichlet-Parseval sum. -/
theorem quadraticOp_energy_succ (hm : ∀ i, HarmonicLadder d H (m i)) {c : ι → ℝ} (l : ℕ) {φ : 𝓗}
    (hφ : φ ∈ H (l + 2))
    (hE : HasSum (fun i => (sphericalEigenvalue d i - sphericalEigenvalue d (l + 2) + 4)
      * ‖(H i).starProjection (quadraticOp m c φ)‖ ^ 2) (4 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2)) :
    (2 * (l : ℝ) + d + 7) * ‖(H (l + 2 + 2)).starProjection (quadraticOp m c φ)‖ ^ 2
        + 2 * ‖(H (l + 2)).starProjection (quadraticOp m c φ)‖ ^ 2
      = (2 * (l : ℝ) + d - 1) * ‖(H l).starProjection (quadraticOp m c φ)‖ ^ 2
        + 2 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2 := by
  have hsupp : ∀ i ∉ ({l, l + 2, l + 2 + 2} : Finset ℕ),
      (sphericalEigenvalue d i - sphericalEigenvalue d (l + 2) + 4)
        * ‖(H i).starProjection (quadraticOp m c φ)‖ ^ 2 = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    obtain ⟨hi1, hi2, hi3⟩ := hi
    rw [starProjection_quadraticOp_eq_zero hm c hφ (by omega) (by omega) (by omega), norm_zero]
    simp
  have hfin := (hasSum_sum_of_ne_finset_zero hsupp).unique hE
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton] at hfin
  simp only [sphericalEigenvalue] at hfin
  push_cast at hfin
  linear_combination (1 / 2 : ℝ) * hfin

/-- Identity (**) for `φ ∈ H j` with `j < 2`: only degrees `j` and `j + 2` occur. -/
theorem quadraticOp_energy_low (hm : ∀ i, HarmonicLadder d H (m i)) {c : ι → ℝ} {j : ℕ} (hj : j < 2)
    {φ : 𝓗} (hφ : φ ∈ H j)
    (hE : HasSum (fun i => (sphericalEigenvalue d i - sphericalEigenvalue d j + 4)
      * ‖(H i).starProjection (quadraticOp m c φ)‖ ^ 2) (4 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2)) :
    (2 * (j : ℝ) + d + 3) * ‖(H (j + 2)).starProjection (quadraticOp m c φ)‖ ^ 2
        + 2 * ‖(H j).starProjection (quadraticOp m c φ)‖ ^ 2
      = 2 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2 := by
  have hsupp : ∀ i ∉ ({j, j + 2} : Finset ℕ),
      (sphericalEigenvalue d i - sphericalEigenvalue d j + 4)
        * ‖(H i).starProjection (quadraticOp m c φ)‖ ^ 2 = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    obtain ⟨hi1, hi2⟩ := hi
    rw [starProjection_quadraticOp_eq_zero hm c hφ (by omega) (by omega) (by omega), norm_zero]
    simp
  have hfin := (hasSum_sum_of_ne_finset_zero hsupp).unique hE
  rw [Finset.sum_pair (by omega)] at hfin
  simp only [sphericalEigenvalue] at hfin
  push_cast at hfin
  linear_combination (1 / 2 : ℝ) * hfin

/-- (E.PL) upper bound auxiliary: `2 ∑ c² ‖m_k φ‖² ≤ 2 ‖P_j Tφ‖² + ½ (b-a)² ‖φ‖²`. -/
theorem two_mul_sum_sq_le (hm : ∀ i, HarmonicLadder d H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) {c : ι → ℝ} {a b : ℝ} (ha : ∀ i, a ≤ c i)
    (hb : ∀ i, c i ≤ b) {j : ℕ} {φ : 𝓗} (hφ : φ ∈ H j) :
    2 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2
      ≤ 2 * ‖(H j).starProjection (quadraticOp m c φ)‖ ^ 2 + (b - a) ^ 2 / 2 * ‖φ‖ ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P, P = (H j).starProjection (quadraticOp m c φ) := ⟨_, rfl⟩
  have hM : ⟪P, φ⟫ = ∑ k, c k * ‖m k φ‖ ^ 2 := by
    rw [hP, real_inner_comm, inner_starProjection_of_mem hφ, real_inner_comm, inner_quadraticOp hm]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_self_eq_norm_sq]
  have hN := sum_normSq_map hm hsum φ
  have h1 : ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2 ≤ (a + b) * ⟪P, φ⟫ - a * b * ‖φ‖ ^ 2 := by
    rw [hM, ← hN, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (ha k)) (sub_nonneg.2 (hb k)))
      (sq_nonneg ‖m k φ‖)]
  have h3 := sq_nonneg (‖P - ((a + b) / 2) • φ‖)
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h3
  rw [← hP]
  nlinarith [h1, h3]

/-- **(E.PL)** for every `d ≥ 5` and arbitrary weights `a ≤ c_i ≤ b`: the upward projection of
`Tφ` to degree `j + 2` satisfies `‖P_{j+2} Tφ‖² ≤ (b-a)²/16 ‖φ‖²`. -/
theorem normSq_quadraticOp_up_le (hd : 5 ≤ d) (hm : ∀ i, HarmonicLadder d H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) {c : ι → ℝ} {a b : ℝ} (ha : ∀ i, a ≤ c i) (hb : ∀ i, c i ≤ b)
    (hE : ∀ j, ∀ φ ∈ H j, HasSum (fun i => (sphericalEigenvalue d i - sphericalEigenvalue d j + 4)
      * ‖(H i).starProjection (quadraticOp m c φ)‖ ^ 2) (4 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2)) (j : ℕ) :
    ∀ φ ∈ H j, ‖(H (j + 2)).starProjection (quadraticOp m c φ)‖ ^ 2
      ≤ (b - a) ^ 2 / 16 * ‖φ‖ ^ 2 := by
  have hld : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  induction j using Nat.twoStepInduction with
  | zero =>
    intro φ hφ
    have hq10 := quadraticOp_energy_low hm (by norm_num : (0 : ℕ) < 2) hφ (hE 0 φ hφ)
    have hq11 := two_mul_sum_sq_le hm hsum ha hb (j := 0) hφ
    push_cast at hq10
    nlinarith [hq10, hq11, mul_nonneg (show (0 : ℝ) ≤ (d : ℝ) - 5 by linarith)
      (sq_nonneg ‖(H (0 + 2)).starProjection (quadraticOp m c φ)‖), sq_nonneg ‖φ‖,
      sq_nonneg (b - a)]
  | one =>
    intro φ hφ
    have hq10 := quadraticOp_energy_low hm (by norm_num : (1 : ℕ) < 2) hφ (hE 1 φ hφ)
    have hq11 := two_mul_sum_sq_le hm hsum ha hb (j := 1) hφ
    push_cast at hq10
    nlinarith [hq10, hq11, mul_nonneg (show (0 : ℝ) ≤ (d : ℝ) - 3 by linarith)
      (sq_nonneg ‖(H (1 + 2)).starProjection (quadraticOp m c φ)‖), sq_nonneg ‖φ‖,
      sq_nonneg (b - a)]
  | more l ih _ =>
    intro φ hφ
    obtain ⟨r, hr_def⟩ : ∃ r, r = (H l).starProjection (quadraticOp m c φ) := ⟨_, rfl⟩
    have hr : r ∈ H l := hr_def ▸ Submodule.starProjection_apply_mem _ _
    have hC16 : (0 : ℝ) ≤ (b - a) ^ 2 / 16 := by positivity
    have hadj : ‖r‖ ^ 2 ≤ ‖φ‖ * ‖(H (l + 2)).starProjection (quadraticOp m c r)‖ := by
      have e1 : ‖r‖ ^ 2 = ⟪φ, (H (l + 2)).starProjection (quadraticOp m c r)⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rewrite 2 [hr_def]
        rw [inner_starProjection_of_mem hr, ← quadraticOp_symm hm, real_inner_comm,
          inner_starProjection_of_mem hφ]
      rw [e1]
      exact real_inner_le_norm _ _
    have hCbound : ‖r‖ ^ 2 ≤ (b - a) ^ 2 / 16 * ‖φ‖ ^ 2 :=
      HarmonicLadder.sq_le_of_adjoint hC16 hadj (ih r hr)
    have hq9 := quadraticOp_energy_succ hm l hφ (hE (l + 2) φ hφ)
    have hq11 := two_mul_sum_sq_le hm hsum ha hb (j := l + 2) hφ
    rw [← hr_def] at hq9
    have hpos : (0 : ℝ) < 2 * (l : ℝ) + d + 7 := by positivity
    have hnn : (0 : ℝ) ≤ 2 * (l : ℝ) + d - 1 := by
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      linarith
    refine le_of_mul_le_mul_left ?_ hpos
    calc (2 * (l : ℝ) + d + 7) * ‖(H (l + 2 + 2)).starProjection (quadraticOp m c φ)‖ ^ 2
        ≤ (2 * (l : ℝ) + d - 1) * ‖r‖ ^ 2 + (b - a) ^ 2 / 2 * ‖φ‖ ^ 2 := by
          linarith [hq9, hq11]
      _ ≤ (2 * (l : ℝ) + d - 1) * ((b - a) ^ 2 / 16 * ‖φ‖ ^ 2) + (b - a) ^ 2 / 2 * ‖φ‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hCbound hnn]
      _ = (2 * (l : ℝ) + d + 7) * ((b - a) ^ 2 / 16 * ‖φ‖ ^ 2) := by ring

/-- The downward projection of `Tφ` to degree `0`, for `φ ∈ H 2`, is bounded by the weighted
degree-one energy. -/
theorem normSq_quadraticOp_zero_le (hm : ∀ i, HarmonicLadder d H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) (hcard : Fintype.card ι = d + 1) {c : ι → ℝ}
    (hc : ∑ i, c i = 0) (h1 : ∀ i, c i ≤ 1) {φ : 𝓗} (hφ : φ ∈ H 2) :
    ‖(H 0).starProjection (quadraticOp m c φ)‖ ^ 2
      ≤ ∑ i, (1 - c i) * ‖(H 1).starProjection (m i φ)‖ ^ 2 := by
  obtain ⟨r, hr_def⟩ : ∃ r, r = (H 0).starProjection (quadraticOp m c φ) := ⟨_, rfl⟩
  have hr : r ∈ H 0 := hr_def ▸ Submodule.starProjection_apply_mem _ _
  have hmir : ∀ i, m i r ∈ H 1 := fun i => ((hm i).zero r hr).1
  have hmir2 : ∀ i, ((d : ℝ) + 1) * ‖m i r‖ ^ 2 = ‖r‖ ^ 2 := fun i => ((hm i).zero r hr).2
  have e1 : ‖r‖ ^ 2 = ∑ i, c i * ⟪m i φ, m i r⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hr_def]
    rw [inner_starProjection_of_mem hr, real_inner_comm, inner_quadraticOp hm]
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  have e2 : ∑ i, ⟪m i φ, m i r⟫ = 0 := by
    have h : ∑ i, ⟪m i φ, m i r⟫ = ⟪φ, r⟫ := by
      calc ∑ i, ⟪m i φ, m i r⟫ = ∑ i, ⟪φ, m i (m i r)⟫ :=
            Finset.sum_congr rfl fun i _ => (hm i).symm φ (m i r)
        _ = ⟪φ, ∑ i, m i (m i r)⟫ := (inner_sum _ _ _).symm
        _ = ⟪φ, r⟫ := by rw [hsum r]
    rw [h]; exact (hm i₀).inner_eq_zero hφ hr (by norm_num)
  have e3 : ∀ i, ⟪m i φ, m i r⟫ = ⟪(H 1).starProjection (m i φ), m i r⟫ := fun i => by
    rw [real_inner_comm, ← inner_starProjection_of_mem (hmir i), real_inner_comm]
  have key : ∑ i, (c i - 1) * ⟪(H 1).starProjection (m i φ), m i r⟫ = ‖r‖ ^ 2 := by
    have expand : ∑ i, (c i - 1) * ⟪(H 1).starProjection (m i φ), m i r⟫
        = (∑ i, c i * ⟪m i φ, m i r⟫) - ∑ i, ⟪m i φ, m i r⟫ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e3 i]; ring
    rw [expand, e2, sub_zero, ← e1]
  have hpq_sum : ∑ i, (1 - c i) * ⟪(H 1).starProjection (m i φ), m i r⟫ = -‖r‖ ^ 2 := by
    have hzero : ∑ i, (1 - c i) * ⟪(H 1).starProjection (m i φ), m i r⟫
        + ∑ i, (c i - 1) * ⟪(H 1).starProjection (m i φ), m i r⟫ = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by ring
    rw [key] at hzero; linarith
  have hsumc : ∑ i, (1 - c i) = (d : ℝ) + 1 := by
    rw [Finset.sum_sub_distrib, hc, sub_zero, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hmirsum : ∑ i, (1 - c i) * ‖m i r‖ ^ 2 = ‖r‖ ^ 2 := by
    have hcancel : ((d : ℝ) + 1) * ∑ i, (1 - c i) * ‖m i r‖ ^ 2 = ((d : ℝ) + 1) * ‖r‖ ^ 2 := by
      rw [Finset.mul_sum]
      rw [show ∑ i, ((d : ℝ) + 1) * ((1 - c i) * ‖m i r‖ ^ 2)
          = ∑ i, (1 - c i) * (((d : ℝ) + 1) * ‖m i r‖ ^ 2) from
          Finset.sum_congr rfl fun i _ => by ring]
      simp only [hmir2]
      rw [← Finset.sum_mul, hsumc]
    exact mul_left_cancel₀ (ne_of_gt hdpos) hcancel
  have hbound : (0 : ℝ) ≤ ∑ i, (1 - c i) * ‖(H 1).starProjection (m i φ) + m i r‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [h1 i]) (sq_nonneg _)
  have hre : ∑ i, (1 - c i) * ‖(H 1).starProjection (m i φ) + m i r‖ ^ 2
      = ∑ i, (1 - c i) * ‖(H 1).starProjection (m i φ)‖ ^ 2
        + ∑ i, (1 - c i) * ‖m i r‖ ^ 2
        + 2 * ∑ i, (1 - c i) * ⟪(H 1).starProjection (m i φ), m i r⟫ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_add_sq_real]; ring
  rw [hre] at hbound
  rw [← hr_def]
  linarith [hbound, hmirsum, hpq_sum]

/-- The weighted degree-one energy inequality `∑ c_i ‖P_1 m_i φ‖² ≤ κ ∑ ‖P_1 m_i φ‖²` for `φ ∈ H 2`
in the frame `m i`, via the symmetric trace-free matrix `G_{ik} = ⟨m_i φ, m_k o⟩`. -/
theorem sum_weight_normSq_step_le {m : Fin 7 → 𝓗 →L[ℝ] 𝓗} (hm : ∀ i, HarmonicLadder d H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) (hcomm : ∀ i k φ, m i (m k φ) = m k (m i φ)) {o : 𝓗}
    (ho : o ∈ H 0) (h1 : ∀ χ, ‖(H 1).starProjection χ‖ ^ 2 = 7 * ∑ k, ⟪χ, m k o⟫ ^ 2) {φ : 𝓗}
    (hφ : φ ∈ H 2) {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : 25 * ∑ i, c i ^ 2 ≤ 42 * κ ^ 2) :
    ∑ i, c i * ‖(H 1).starProjection (m i φ)‖ ^ 2
      ≤ κ * ∑ i, ‖(H 1).starProjection (m i φ)‖ ^ 2 := by
  have hGsymm : ∀ i k, ⟪m i φ, m k o⟫ = ⟪m k φ, m i o⟫ := fun i k => by
    rw [(hm i).symm, hcomm i k o, ← (hm k).symm]
  have hGtr : ∑ i, ⟪m i φ, m i o⟫ = 0 := by
    calc ∑ i, ⟪m i φ, m i o⟫ = ∑ i, ⟪φ, m i (m i o)⟫ :=
          Finset.sum_congr rfl fun i _ => (hm i).symm φ (m i o)
      _ = ⟪φ, ∑ i, m i (m i o)⟫ := (inner_sum _ _ _).symm
      _ = ⟪φ, o⟫ := by rw [hsum o]
      _ = 0 := (hm 0).inner_eq_zero hφ ho (by norm_num)
  have hM2 := sum_weight_mul_sq_le (G := fun i k => ⟪m i φ, m k o⟫) hc hGsymm hGtr hκ h
  simp only [h1]
  have hL : ∑ i, c i * (7 * ∑ k, ⟪m i φ, m k o⟫ ^ 2)
      = 7 * ∑ i, c i * ∑ k, ⟪m i φ, m k o⟫ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hR : κ * ∑ i, (7 : ℝ) * ∑ k, ⟪m i φ, m k o⟫ ^ 2
      = 7 * (κ * ∑ i, ∑ k, ⟪m i φ, m k o⟫ ^ 2) := by
    rw [← Finset.mul_sum]; ring
  rw [hL, hR]; nlinarith [hM2]

/-- Cauchy–Schwarz for the pairing `∑_α ⟨Tφ_α, ψ_α⟩`. -/
theorem sq_sum_inner_quadraticOp_le {κ : Type*} [Fintype κ] (m : ι → 𝓗 →L[ℝ] 𝓗) (c : ι → ℝ)
    {j : ℕ} (φ : κ → 𝓗) {ψ : κ → 𝓗} (hψ : ∀ α, ψ α ∈ H j) :
    (∑ α, ⟪quadraticOp m c (φ α), ψ α⟫) ^ 2
      ≤ (∑ α, ‖(H j).starProjection (quadraticOp m c (φ α))‖ ^ 2) * ∑ α, ‖ψ α‖ ^ 2 := by
  have hrw : ∀ α, ⟪quadraticOp m c (φ α), ψ α⟫
      = ⟪(H j).starProjection (quadraticOp m c (φ α)), ψ α⟫ := fun α => by
    rw [real_inner_comm, ← inner_starProjection_of_mem (hψ α), real_inner_comm]
  simp only [hrw]
  calc (∑ α, ⟪(H j).starProjection (quadraticOp m c (φ α)), ψ α⟫) ^ 2
      ≤ (∑ α, ‖(H j).starProjection (quadraticOp m c (φ α))‖ * ‖ψ α‖) ^ 2 := by
        rw [← sq_abs (∑ α, ⟪(H j).starProjection (quadraticOp m c (φ α)), ψ α⟫)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact abs_real_inner_le_norm _ _
    _ ≤ (∑ α, ‖(H j).starProjection (quadraticOp m c (φ α))‖ ^ 2) * ∑ α, ‖ψ α‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The scalar inequality behind (E.27): `A ≤ n (.098 D + .036 + (.146 + .056 (X-2)) θ)`. -/
theorem degree_four_scalar {n A B C M T S₀ S₁ S₂ D X θ : ℝ} (hn : 0 ≤ n) (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hθ : 0 ≤ θ) (h1 : 13 * A + 2 * B = 5 * C + 2 * T) (hT : 11 * T = 7 * D * n + 18 * S₂)
    (hC : C ≤ S₁) (hB : ∀ μ : ℝ, 2 * μ * M - μ ^ 2 * n ≤ B) (hM : 11 * M = 18 * (S₀ - S₁))
    (h0 : 9 * S₀ = 2 * n) (hS1 : θ * n = 9 / 2 * S₁) (h2 : S₂ ≤ S₀ + (X - 2) * S₁) :
    A ≤ n * (0.098 * D + 0.036 + (0.146 + 0.056 * (X - 2)) * θ) := by
  have hBm := hB (4 / 11 * (1 - θ))
  nlinarith [hBm, h1, hT, hC, hM, h0, hS1, h2, hn, hD, hX, hθ,
    mul_nonneg hn hθ, mul_nonneg (mul_nonneg hn hθ) hX, mul_nonneg hn hD,
    mul_nonneg hn (sq_nonneg θ), mul_nonneg hX hθ, mul_nonneg hθ hθ]

/-- (E.27) in the abstract frame: the summed degree-four upward energy is bounded by the
`q_2 q_4` factor. -/
theorem sum_normSq_degree_four_le {m : Fin 7 → 𝓗 →L[ℝ] 𝓗} (hm : ∀ i, HarmonicLadder 6 H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) {x : Fin 7 → ℝ} {X : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hxX : ∀ i, x i ≤ X) (hx7 : ∑ i, x i = 7)
    (hE : ∀ φ ∈ H 2, HasSum (fun i => (sphericalEigenvalue 6 i - sphericalEigenvalue 6 2 + 4)
      * ‖(H i).starProjection (quadraticOp m (fun i => 1 - x i) φ)‖ ^ 2)
      (4 * ∑ k, (1 - x k) ^ 2 * ‖m k φ‖ ^ 2))
    {κ : Type*} [Fintype κ] {φ : κ → 𝓗} (hφ : ∀ α, φ α ∈ H 2) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ * ∑ α, ‖φ α‖ ^ 2
      = 9 / 2 * ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2) :
    ∑ α, ‖(H 4).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2
      ≤ (∑ α, ‖φ α‖ ^ 2) * (0.098 * ((∑ i, (x i - 1) ^ 2) / 7) + 0.036
        + (0.146 + 0.056 * (X - 2)) * θ) := by
  have hX0 : 0 ≤ X := (hx0 0).trans (hxX 0)
  have hD0 : 0 ≤ (∑ i, (x i - 1) ^ 2) / 7 :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hn0 : 0 ≤ ∑ α, ‖φ α‖ ^ 2 := Finset.sum_nonneg fun α _ => sq_nonneg _
  have hcsum : ∑ i, (1 - x i) = 0 := by
    rw [Finset.sum_sub_distrib, hx7, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hc1le : ∀ i, 1 - x i ≤ 1 := fun i => by linarith [hx0 i]
  -- (I) identity (**) with l = 0
  have h1 : 13 * (∑ α, ‖(H 4).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
      + 2 * (∑ α, ‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
      = 5 * (∑ α, ‖(H 0).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
        + 2 * ∑ α, ∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hq := quadraticOp_energy_succ hm 0 (hφ α) (hE (φ α) (hφ α))
    norm_num at hq
    linarith [hq]
  -- (II) the ladder identity at degree 3, summed
  have hT : 11 * (∑ α, ∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2)
      = 7 * ((∑ i, (x i - 1) ^ 2) / 7) * (∑ α, ‖φ α‖ ^ 2)
        + 18 * ∑ i, (1 - x i) ^ 2 * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
    have per : ∀ α, 11 * (∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2)
        = (∑ k, (1 - x k) ^ 2) * ‖φ α‖ ^ 2
          + 18 * ∑ k, (1 - x k) ^ 2 * ‖(H 1).starProjection (m k (φ α))‖ ^ 2 := fun α => by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hq := (hm k).normSq_map 1 (hφ α)
      norm_num at hq
      linear_combination (1 - x k) ^ 2 * hq
    have h18 : ∑ α, ∑ k, (1 - x k) ^ 2 * ‖(H 1).starProjection (m k (φ α))‖ ^ 2
        = ∑ i, (1 - x i) ^ 2 * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    calc 11 * (∑ α, ∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2)
        = ∑ α, (11 * ∑ k, (1 - x k) ^ 2 * ‖m k (φ α)‖ ^ 2) := by rw [Finset.mul_sum]
      _ = ∑ α, ((∑ k, (1 - x k) ^ 2) * ‖φ α‖ ^ 2
          + 18 * ∑ k, (1 - x k) ^ 2 * ‖(H 1).starProjection (m k (φ α))‖ ^ 2) :=
          Finset.sum_congr rfl fun α _ => per α
      _ = (∑ k, (1 - x k) ^ 2) * (∑ α, ‖φ α‖ ^ 2)
          + 18 * ∑ α, ∑ k, (1 - x k) ^ 2 * ‖(H 1).starProjection (m k (φ α))‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 7 * ((∑ i, (x i - 1) ^ 2) / 7) * (∑ α, ‖φ α‖ ^ 2)
          + 18 * ∑ i, (1 - x i) ^ 2 * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
          rw [h18, show (∑ k, (1 - x k) ^ 2) = ∑ i, (x i - 1) ^ 2 from
            Finset.sum_congr rfl fun i _ => by ring]
          ring
  -- (hC) the degree-zero projection bound, summed
  have hC : (∑ α, ‖(H 0).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2)
      ≤ ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
    have perC : ∀ α, ‖(H 0).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2
        ≤ ∑ i, x i * ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := fun α =>
      (normSq_quadraticOp_zero_le hm hsum (by rw [Fintype.card_fin]) hcsum hc1le (hφ α)).trans_eq
        (Finset.sum_congr rfl fun i _ => by ring)
    refine (Finset.sum_le_sum fun α _ => perC α).trans_eq ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  -- (hB) the completion of a square at degree two, summed
  have hB : ∀ μ : ℝ, 2 * μ * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫)
      - μ ^ 2 * (∑ α, ‖φ α‖ ^ 2)
      ≤ ∑ α, ‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2 := fun μ => by
    have per : ∀ α, 2 * μ * ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫ - μ ^ 2 * ‖φ α‖ ^ 2
        ≤ ‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2 := fun α => by
      have h0 := sq_nonneg (‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))
        - μ • φ α‖)
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at h0
      have hip : ⟪(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α)), φ α⟫
          = ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫ := by
        rw [real_inner_comm, inner_starProjection_of_mem (hφ α), real_inner_comm]
      rw [hip] at h0
      nlinarith [h0]
    calc 2 * μ * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫)
          - μ ^ 2 * (∑ α, ‖φ α‖ ^ 2)
        = ∑ α, (2 * μ * ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫ - μ ^ 2 * ‖φ α‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ α, ‖(H 2).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2 :=
          Finset.sum_le_sum fun α _ => per α
  -- (hM) the energy identity (E.Q) at degree two, summed
  have hM : 11 * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫)
      = 18 * ((∑ i, ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2)
        - ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2) := by
    have perM : ∀ α, 11 * ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫
        = 18 * ∑ i, (1 - x i) * ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := fun α => by
      have hq := inner_quadraticOp_self hm (fun i => 1 - x i) 1 (hφ α)
      norm_num at hq
      rw [hx7] at hq
      linarith [hq]
    have hagg : 11 * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ α), φ α⟫)
        = 18 * ∑ α, ∑ i, (1 - x i) * ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => perM α
    rw [hagg]; congr 1
    calc ∑ α, ∑ i, (1 - x i) * ‖(H 1).starProjection (m i (φ α))‖ ^ 2
        = ∑ i, ∑ α, (1 - x i) * ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := Finset.sum_comm
      _ = ∑ i, (1 - x i) * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i, ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2)
          - ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  -- (h0) the ladder identity at degree one, summed
  have h0 : 9 * (∑ i, ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2)
      = 2 * ∑ α, ‖φ α‖ ^ 2 := by
    have perH0 : ∀ α, 9 * ∑ i, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 = 2 * ‖φ α‖ ^ 2 := fun α => by
      have hq := sum_normSq_step hm hsum (by rw [Fintype.card_fin]) 1 (hφ α)
      norm_num at hq
      linarith [hq]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => perH0 α
  -- (h2) the pointwise bound `(1-x_i)² ≤ 1 + (X-2) x_i`, summed
  have h2 : (∑ i, (1 - x i) ^ 2 * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2)
      ≤ (∑ i, ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2)
        + (X - 2) * ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 := by
    rw [show (∑ i, ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2)
          + (X - 2) * ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2
        = ∑ i, ((∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2)
          + (X - 2) * (x i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2)) from by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]]
    refine Finset.sum_le_sum fun i _ => ?_
    have hW : 0 ≤ ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2 :=
      Finset.sum_nonneg fun α _ => sq_nonneg _
    nlinarith [mul_nonneg hW (mul_nonneg (hx0 i) (sub_nonneg.2 (hxX i)))]
  exact degree_four_scalar hn0 hD0 hX0 hθ0 h1 hT hC hB hM h0 hθ h2

/-- **The abstract degree coupling.** For a link-like family `φ j α ∈ H j` with its pairings
`a j, M j, N j`, the four estimates (E.27), (E.Q), (E.27-θ) and the lower bound for `θ` hold. -/
theorem ladder_coupling {m : Fin 7 → 𝓗 →L[ℝ] 𝓗} (hm : ∀ i, HarmonicLadder 6 H (m i))
    (hsum : ∀ φ, ∑ i, m i (m i φ) = φ) (hcomm : ∀ i k φ, m i (m k φ) = m k (m i φ)) {o : 𝓗}
    (ho : o ∈ H 0) (h1 : ∀ χ, ‖(H 1).starProjection χ‖ ^ 2 = 7 * ∑ k, ⟪χ, m k o⟫ ^ 2)
    {x : Fin 7 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxX : ∀ i, x i ≤ x 0) (hx7 : ∑ i, x i = 7)
    (hE : ∀ j, ∀ φ ∈ H j, HasSum (fun i => (sphericalEigenvalue 6 i - sphericalEigenvalue 6 j + 4)
      * ‖(H i).starProjection (quadraticOp m (fun i => 1 - x i) φ)‖ ^ 2)
      (4 * ∑ k, (1 - x k) ^ 2 * ‖m k φ‖ ^ 2))
    {κ : Type*} [Fintype κ] {φ : ℕ → κ → 𝓗} (hφ : ∀ j α, φ j α ∈ H j) {a M N : ℕ → ℝ}
    (ha : ∀ j, a j = ∑ α, ‖φ j α‖ ^ 2)
    (hM : ∀ j, M j = ∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ j α), φ j α⟫)
    (hN : ∀ j, N j = ∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ j α), φ (j + 2) α⟫) :
    (∀ j, N j ^ 2 ≤ (x 0 / 4) ^ 2 * (a j * a (j + 2))) ∧
    (∀ l : ℕ, (2 * (l : ℝ) + 9) * M (l + 1) ≤ 2 * ((l : ℝ) + 1) * a (l + 1)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ * a 2 = a 2 - 11 / 4 * M 2 → N 2 ^ 2 ≤ a 2 * a 4 *
      (0.098 * ((∑ i, (x i - 1) ^ 2) / 7) + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * θ)) ∧
    (1 - 5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6)) * a 2 ≤ a 2 - 11 / 4 * M 2 := by
  have h5d : (5 : ℕ) ≤ 6 := by norm_num
  have hcard7 : Fintype.card (Fin 7) = 6 + 1 := by rw [Fintype.card_fin]
  have hcsum : ∑ i, (1 - x i) = 0 := by
    rw [Finset.sum_sub_distrib, hx7, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  -- shared degree-two relations (for parts 3 and 4)
  have h0val : 9 * (∑ i, ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2) = 2 * ∑ α, ‖φ 2 α‖ ^ 2 := by
    have perH0 : ∀ α, 9 * ∑ i, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 = 2 * ‖φ 2 α‖ ^ 2 :=
      fun α => by
        have hq := sum_normSq_step hm hsum hcard7 1 (hφ 2 α)
        norm_num at hq
        linarith [hq]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => perH0 α
  have hMval : 11 * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ 2 α), φ 2 α⟫)
      = 18 * ((∑ i, ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2)
        - ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2) := by
    have perM : ∀ α, 11 * ⟪quadraticOp m (fun i => 1 - x i) (φ 2 α), φ 2 α⟫
        = 18 * ∑ i, (1 - x i) * ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := fun α => by
      have hq := inner_quadraticOp_self hm (fun i => 1 - x i) 1 (hφ 2 α)
      norm_num at hq; rw [hx7] at hq; linarith [hq]
    have hagg : 11 * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ 2 α), φ 2 α⟫)
        = 18 * ∑ α, ∑ i, (1 - x i) * ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => perM α
    rw [hagg]; congr 1
    calc ∑ α, ∑ i, (1 - x i) * ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2
        = ∑ i, ∑ α, (1 - x i) * ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := Finset.sum_comm
      _ = ∑ i, (1 - x i) * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i, ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2)
          - ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hSsplit : ∑ i, (1 - x i) * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2
      = (∑ i, ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2)
        - ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  -- the κ of the lower bound and its Cauchy–Schwarz input
  have hκ : 0 ≤ 5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6) := by positivity
  have hsqD : Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6) ^ 2 = (∑ i, (x i - 1) ^ 2) / 7 / 6 :=
    Real.sq_sqrt (div_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (by norm_num)) (by norm_num))
  have hle25 : 25 * ∑ i, (1 - x i) ^ 2
      ≤ 42 * (5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6)) ^ 2 := by
    rw [show (∑ i, (1 - x i) ^ 2) = ∑ i, (x i - 1) ^ 2 from
      Finset.sum_congr rfl fun i _ => by ring]
    nlinarith [hsqD]
  have hQ14sum : ∑ i, (1 - x i) * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2
      ≤ (5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6))
        * ∑ i, ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := by
    have per : ∀ α, ∑ i, (1 - x i) * ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2
        ≤ (5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6))
          * ∑ i, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := fun α =>
      sum_weight_normSq_step_le hm hsum hcomm ho h1 (hφ 2 α) hcsum hκ hle25
    have e1 : ∑ i, (1 - x i) * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2
        = ∑ α, ∑ i, (1 - x i) * ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    have e2 : (5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6))
          * ∑ i, ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2
        = ∑ α, (5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6))
          * ∑ i, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [e1, e2]; exact Finset.sum_le_sum fun α _ => per α
  refine ⟨fun j => ?_, fun l => ?_, fun θ hθ0 hθrel => ?_, ?_⟩
  · -- Part 1: (E.27), `|N_j| ≤ (X/4) √(q_j q_{j+2})`
    rw [hN j, ha j, ha (j + 2)]
    have hup : ∑ α, ‖(H (j + 2)).starProjection (quadraticOp m (fun i => 1 - x i) (φ j α))‖ ^ 2
        ≤ (x 0 / 4) ^ 2 * ∑ α, ‖φ j α‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun α _ => ?_
      have hb := normSq_quadraticOp_up_le (d := 6) h5d hm hsum (a := 1 - x 0) (b := 1)
        (fun i => by linarith [hxX i]) (fun i => by linarith [hx0 i]) hE j (φ j α) (hφ j α)
      calc ‖(H (j + 2)).starProjection (quadraticOp m (fun i => 1 - x i) (φ j α))‖ ^ 2
          ≤ (1 - (1 - x 0)) ^ 2 / 16 * ‖φ j α‖ ^ 2 := hb
        _ = (x 0 / 4) ^ 2 * ‖φ j α‖ ^ 2 := by ring
    calc (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ j α), φ (j + 2) α⟫) ^ 2
        ≤ (∑ α, ‖(H (j + 2)).starProjection (quadraticOp m (fun i => 1 - x i) (φ j α))‖ ^ 2)
          * ∑ α, ‖φ (j + 2) α‖ ^ 2 :=
          sq_sum_inner_quadraticOp_le m (fun i => 1 - x i) (φ j) (hφ (j + 2))
      _ ≤ (x 0 / 4) ^ 2 * (∑ α, ‖φ j α‖ ^ 2) * ∑ α, ‖φ (j + 2) α‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hup (Finset.sum_nonneg fun α _ => sq_nonneg _)
      _ = (x 0 / 4) ^ 2 * ((∑ α, ‖φ j α‖ ^ 2) * ∑ α, ‖φ (j + 2) α‖ ^ 2) := by ring
  · -- Part 2: (E.Q), `M_j ≤ 2 j q_j / (2 j + 7)`
    rw [hM (l + 1), ha (l + 1), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    have hq6 := inner_quadraticOp_self hm (fun i => 1 - x i) l (hφ (l + 1) α)
    have hq5 := sum_normSq_step hm hsum hcard7 l (hφ (l + 1) α)
    norm_num at hq6 hq5
    rw [hx7] at hq6
    have hle : ∑ i, (1 - x i) * ‖(H l).starProjection (m i (φ (l + 1) α))‖ ^ 2
        ≤ ∑ i, ‖(H l).starProjection (m i (φ (l + 1) α))‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        nlinarith [hx0 i, sq_nonneg ‖(H l).starProjection (m i (φ (l + 1) α))‖]
    nlinarith [hq6, hq5,
      mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 4 * (l : ℝ) + 14 by positivity)]
  · -- Part 3: (E.27) with the `θ` term
    have hrel : ∑ α, ‖φ 2 α‖ ^ 2
          - 11 / 4 * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ 2 α), φ 2 α⟫)
        = 9 / 2 * ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := by
      linarith [h0val, hMval]
    have hθQ17 : θ * ∑ α, ‖φ 2 α‖ ^ 2
        = 9 / 2 * ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := by
      rw [ha 2, hM 2] at hθrel; rw [hθrel]; exact hrel
    rw [hN 2, ha 2, ha 4]
    calc (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ 2 α), φ 4 α⟫) ^ 2
        ≤ (∑ α, ‖(H 4).starProjection (quadraticOp m (fun i => 1 - x i) (φ 2 α))‖ ^ 2)
          * ∑ α, ‖φ 4 α‖ ^ 2 :=
          sq_sum_inner_quadraticOp_le m (fun i => 1 - x i) (φ 2) (hφ 4)
      _ ≤ ((∑ α, ‖φ 2 α‖ ^ 2) * (0.098 * ((∑ i, (x i - 1) ^ 2) / 7) + 0.036
          + (0.146 + 0.056 * (x 0 - 2)) * θ)) * ∑ α, ‖φ 4 α‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (sum_normSq_degree_four_le hm hsum hx0 hxX hx7 (hE 2) (hφ 2) hθ0 hθQ17)
            (Finset.sum_nonneg fun α _ => sq_nonneg _)
      _ = (∑ α, ‖φ 2 α‖ ^ 2) * (∑ α, ‖φ 4 α‖ ^ 2) * (0.098 * ((∑ i, (x i - 1) ^ 2) / 7) + 0.036
          + (0.146 + 0.056 * (x 0 - 2)) * θ) := by ring
  · -- Part 4: `θ ≥ 1 - 5 √(d/6)`
    rw [ha 2, hM 2]
    have hrel2 : 11 / 4 * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ 2 α), φ 2 α⟫)
        = 9 / 2 * ∑ i, (1 - x i) * ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2 := by
      rw [hSsplit]; linarith [hMval]
    have hwa : 9 / 2 * (∑ i, ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2) = ∑ α, ‖φ 2 α‖ ^ 2 := by
      linarith [h0val]
    have hbound : 11 / 4 * (∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ 2 α), φ 2 α⟫)
        ≤ (5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6)) * ∑ α, ‖φ 2 α‖ ^ 2 := by
      rw [hrel2]
      have hh := mul_le_mul_of_nonneg_left hQ14sum (show (0 : ℝ) ≤ 9 / 2 by norm_num)
      rw [show (9 : ℝ) / 2 * ((5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6))
            * ∑ i, ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2)
          = (5 * Real.sqrt ((∑ i, (x i - 1) ^ 2) / 7 / 6))
            * (9 / 2 * ∑ i, ∑ α, ‖(H 1).starProjection (m i (φ 2 α))‖ ^ 2) from by ring,
        hwa] at hh
      exact hh
    linarith [hbound]

end HarmonicMap
