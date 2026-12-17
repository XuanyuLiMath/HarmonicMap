module

public import HarmonicMap.Defs.HarmonicLadder
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith

/-!
# Estimates for multiplication by a coordinate in low degrees

`main.tex` lines 602–647 for `d = 5`, derived from the structure `HarmonicLadder` instead of the
matrix elements `b_l` of an explicit basis. The constants are those of the paper:
`3 / 200 + 9 / 50` (line 612), `11 / 24` (line 628), `3 / 64` and `7 / 320` (line 639).
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap.HarmonicLadder

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {H : ℕ → Submodule ℝ 𝓗}
  {m : 𝓗 →L[ℝ] 𝓗}

/-- Orthogonality of different degrees, with the degrees inferred. -/
theorem inner_eq_zero {d : ℕ} (hm : HarmonicLadder d H m) {i j : ℕ} {φ ψ : 𝓗} (hφ : φ ∈ H i)
    (hψ : ψ ∈ H j) (hij : i ≠ j) : ⟪φ, ψ⟫ = 0 := hm.orthogonal i j hij φ hφ ψ hψ

/-- The two parts of `m φ` are unique. -/
theorem parts_unique {d : ℕ} (hm : HarmonicLadder d H m) {i j : ℕ} (hij : i ≠ j) {p q p' q' : 𝓗}
    (hp : p ∈ H i) (hq : q ∈ H j) (hp' : p' ∈ H i) (hq' : q' ∈ H j) (h : p + q = p' + q') :
    p = p' ∧ q = q' := by
  have h1 : p - p' = q' - q := by
    rw [sub_eq_sub_iff_add_eq_add, h]
    abel
  have h2 : ⟪p - p', p - p'⟫ = 0 := by
    nth_rewrite 2 [h1]
    exact hm.inner_eq_zero (sub_mem hp hp') (sub_mem hq' hq) hij
  have h3 : p - p' = 0 := inner_self_eq_zero.mp h2
  exact ⟨sub_eq_zero.mp h3, (sub_eq_zero.mp (h1 ▸ h3)).symm⟩

/-- `‖p + q‖² = ‖p‖² + ‖q‖²` for parts of different degree. -/
theorem norm_sq_add {d : ℕ} (hm : HarmonicLadder d H m) {i j : ℕ} (hij : i ≠ j) {p q : 𝓗}
    (hp : p ∈ H i) (hq : q ∈ H j) : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  rw [norm_add_sq_real, hm.inner_eq_zero hp hq hij]
  ring

/-- The energy identity for given parts, `d = 5`. -/
theorem identity (hm : HarmonicLadder 5 H m) {l : ℕ} {φ p q : 𝓗} (hφ : φ ∈ H (l + 1))
    (hp : p ∈ H (l + 2)) (hq : q ∈ H l) (hpq : m φ = p + q) :
    (2 * (l : ℝ) + 8) * ‖p‖ ^ 2 = ‖φ‖ ^ 2 + (2 * (l : ℝ) + 4) * ‖q‖ ^ 2 := by
  obtain ⟨p', hp', q', hq', h1, h2⟩ := hm.succ l φ hφ
  obtain ⟨rfl, rfl⟩ := hm.parts_unique (by omega) hp hq hp' hq' (hpq ▸ h1)
  push_cast at h2
  linarith

omit [InnerProductSpace ℝ 𝓗] in
/-- A bound for the upward part gives the same bound for the downward part, its adjoint. -/
theorem sq_le_of_adjoint {φ q : 𝓗} {n C : ℝ} (hC : 0 ≤ C) (h1 : ‖q‖ ^ 2 ≤ ‖φ‖ * n)
    (h2 : n ^ 2 ≤ C * ‖q‖ ^ 2) : ‖q‖ ^ 2 ≤ C * ‖φ‖ ^ 2 := by
  rcases (norm_nonneg q).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]
    positivity
  · have h3 : (‖q‖ ^ 2) ^ 2 ≤ (‖φ‖ * n) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 : ‖q‖ ^ 2 * ‖q‖ ^ 2 ≤ C * ‖φ‖ ^ 2 * ‖q‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖φ‖)
      nlinarith
    exact le_of_mul_le_mul_right h4 (by positivity)

/-- `‖down φ‖² ≤ (1 / 6) ‖φ‖²` on degree one (`x` against constants). -/
theorem down_one_le (hm : HarmonicLadder 5 H m) {φ p q : 𝓗} (hp : p ∈ H 2)
    (hq : q ∈ H 0) (hpq : m φ = p + q) : ‖q‖ ^ 2 ≤ 1 / 6 * ‖φ‖ ^ 2 := by
  refine sq_le_of_adjoint (n := ‖m q‖) (by norm_num) ?_ ?_
  · have h1 : ⟪m φ, q⟫ = ‖q‖ ^ 2 := by
      rw [hpq, inner_add_left, hm.inner_eq_zero hp hq (by norm_num), zero_add,
        real_inner_self_eq_norm_sq]
    rw [← h1, hm.symm]
    exact real_inner_le_norm _ _
  · have := (hm.zero q hq).2
    push_cast at this
    linarith

/-- `‖up φ‖² ≤ (5 / 24) ‖φ‖²` on degree one (`b_1² ≤ 5 / 24`, `main.tex` line 607). -/
theorem up_one_le (hm : HarmonicLadder 5 H m) {φ p q : 𝓗} (hφ : φ ∈ H 1) (hp : p ∈ H 2)
    (hq : q ∈ H 0) (hpq : m φ = p + q) : ‖p‖ ^ 2 ≤ 5 / 24 * ‖φ‖ ^ 2 := by
  have h1 := hm.identity (l := 0) hφ hp hq hpq
  have h2 := hm.down_one_le hp hq hpq
  push_cast at h1
  linarith

/-- `‖down φ‖² ≤ (5 / 24) ‖φ‖²` on degree two, the adjoint of `up_one_le`. -/
theorem down_two_le (hm : HarmonicLadder 5 H m) {φ p q : 𝓗} (hφ : φ ∈ H 2) (hp : p ∈ H 3)
    (hq : q ∈ H 1) (hpq : m φ = p + q) : ‖q‖ ^ 2 ≤ 5 / 24 * ‖φ‖ ^ 2 := by
  obtain ⟨p', hp', q', hq', h1, -⟩ := hm.succ 0 q hq
  refine sq_le_of_adjoint (n := ‖p'‖) (by norm_num) ?_ (hm.up_one_le hq hp' hq' h1)
  have h2 : ⟪m φ, q⟫ = ‖q‖ ^ 2 := by
    rw [hpq, inner_add_left, hm.inner_eq_zero hp hq (by norm_num), zero_add,
      real_inner_self_eq_norm_sq]
  rw [← h2, hm.symm, h1, inner_add_right, hm.inner_eq_zero hφ hq' (by norm_num), add_zero]
  exact real_inner_le_norm _ _

/-- `‖up φ‖² ≤ (9 / 40) ‖φ‖²` on degree two (`b_2² ≤ 9 / 40`, `main.tex` line 607). -/
theorem up_two_le (hm : HarmonicLadder 5 H m) {φ p q : 𝓗} (hφ : φ ∈ H 2) (hp : p ∈ H 3)
    (hq : q ∈ H 1) (hpq : m φ = p + q) : ‖p‖ ^ 2 ≤ 9 / 40 * ‖φ‖ ^ 2 := by
  have h1 := hm.identity (l := 1) hφ hp hq hpq
  have h2 := hm.down_two_le hφ hp hq hpq
  push_cast at h1
  linarith

/-- `‖down φ‖² ≤ (9 / 40) ‖φ‖²` on degree three, the adjoint of `up_two_le`. -/
theorem down_three_le (hm : HarmonicLadder 5 H m) {φ p q : 𝓗} (hφ : φ ∈ H 3) (hp : p ∈ H 4)
    (hq : q ∈ H 2) (hpq : m φ = p + q) : ‖q‖ ^ 2 ≤ 9 / 40 * ‖φ‖ ^ 2 := by
  obtain ⟨p', hp', q', hq', h1, -⟩ := hm.succ 1 q hq
  refine sq_le_of_adjoint (n := ‖p'‖) (by norm_num) ?_ (hm.up_two_le hq hp' hq' h1)
  have h2 : ⟪m φ, q⟫ = ‖q‖ ^ 2 := by
    rw [hpq, inner_add_left, hm.inner_eq_zero hp hq (by norm_num), zero_add,
      real_inner_self_eq_norm_sq]
  rw [← h2, hm.symm, h1, inner_add_right, hm.inner_eq_zero hφ hq' (by norm_num), add_zero]
  exact real_inner_le_norm _ _

/-- `‖x φ‖² ≤ (11 / 24) ‖φ‖²` on degree three (`main.tex` line 628). -/
theorem norm_sq_three_le (hm : HarmonicLadder 5 H m) {φ : 𝓗} (hφ : φ ∈ H 3) :
    ‖m φ‖ ^ 2 ≤ 11 / 24 * ‖φ‖ ^ 2 := by
  obtain ⟨p, hp, q, hq, hpq, -⟩ := hm.succ 2 φ hφ
  have h1 := hm.identity (l := 2) hφ hp hq hpq
  have h2 := hm.down_three_le hφ hp hq hpq
  rw [hpq, hm.norm_sq_add (by norm_num) hp hq]
  push_cast at h1
  linarith

/-- Polarization of the energy identity on degree one. -/
theorem identity_polar (hm : HarmonicLadder 5 H m) {φ ψ p q p' q' : 𝓗} (hφ : φ ∈ H 1)
    (hψ : ψ ∈ H 1) (hp : p ∈ H 2) (hq : q ∈ H 0) (hpq : m φ = p + q) (hp' : p' ∈ H 2)
    (hq' : q' ∈ H 0) (hpq' : m ψ = p' + q') :
    8 * ⟪p, p'⟫ = ⟪φ, ψ⟫ + 4 * ⟪q, q'⟫ := by
  have h1 := hm.identity (l := 0) hφ hp hq hpq
  have h2 := hm.identity (l := 0) hψ hp' hq' hpq'
  have h3 := hm.identity (l := 0) (add_mem hφ hψ) (add_mem hp hp') (add_mem hq hq')
    (by rw [map_add, hpq, hpq']; abel)
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h3
  push_cast at h1 h2 h3
  linarith

/-- The degree-two facts of `main.tex` lines 611–612: with `x φ = p + q`, `q` of degree one,
`‖x φ‖² = ‖φ‖² / 10 + 8 ‖q‖² / 5`, and the degree-four part `p'` of `x² φ` satisfies
`‖p'‖² ≤ (3 / 200) ‖φ‖² + (9 / 50) ‖q‖²`. -/
theorem up_up_two_le (hm : HarmonicLadder 5 H m) {φ p q p' q' : 𝓗} (hφ : φ ∈ H 2)
    (hp : p ∈ H 3) (hq : q ∈ H 1) (hpq : m φ = p + q) (hp' : p' ∈ H 4) (hq' : q' ∈ H 2)
    (hpq' : m p = p' + q') :
    ‖m φ‖ ^ 2 = 1 / 10 * ‖φ‖ ^ 2 + 8 / 5 * ‖q‖ ^ 2 ∧
      ‖p'‖ ^ 2 ≤ 3 / 200 * ‖φ‖ ^ 2 + 9 / 50 * ‖q‖ ^ 2 := by
  have h1 := hm.identity (l := 1) hφ hp hq hpq
  have h2 := hm.identity (l := 2) hp hp' hq' hpq'
  push_cast at h1 h2
  refine ⟨by rw [hpq, hm.norm_sq_add (by norm_num) hp hq]; linarith, ?_⟩
  -- the upward part `g` of `q` satisfies `‖g‖² ≤ 5 ‖q‖² / 24`, `⟨g, φ⟩ = ‖q‖²`
  obtain ⟨g, hg, g0, hg0, hq1, -⟩ := hm.succ 0 q hq
  have h3 := hm.up_one_le hq hg hg0 hq1
  have h4 : ⟪g, φ⟫ = ‖q‖ ^ 2 := by
    have h5 : ⟪m q, φ⟫ = ⟪g, φ⟫ := by
      rw [hq1, inner_add_left, hm.inner_eq_zero hg0 hφ (by norm_num), add_zero]
    rw [← h5, hm.symm, hpq, inner_add_right, hm.inner_eq_zero hq hp (by norm_num), zero_add,
      real_inner_self_eq_norm_sq]
  -- polarized identity on degree two: `10 q' = φ + 6 g`
  have h6 : (10 : ℝ) • q' = φ + (6 : ℝ) • g := by
    have h7 : ∀ ψ ∈ H 2, ⟪(10 : ℝ) • q' - (φ + (6 : ℝ) • g), ψ⟫ = 0 := by
      intro ψ hψ
      obtain ⟨P, hP, R, hR, hPR, -⟩ := hm.succ 1 ψ hψ
      have e1 := hm.identity (l := 1) hψ hP hR hPR
      have e2 := hm.identity (l := 1) (add_mem hφ hψ) (add_mem hp hP) (add_mem hq hR)
        (by rw [map_add, hpq, hPR]; abel)
      rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at e2
      push_cast at e1 e2
      have e3 : 10 * ⟪p, P⟫ = ⟪φ, ψ⟫ + 6 * ⟪q, R⟫ := by linarith
      have e4 : ⟪q', ψ⟫ = ⟪p, P⟫ := by
        have : ⟪m p, ψ⟫ = ⟪q', ψ⟫ := by
          rw [hpq', inner_add_left, hm.inner_eq_zero hp' hψ (by norm_num), zero_add]
        rw [← this, hm.symm, hPR, inner_add_right, hm.inner_eq_zero hp hR (by norm_num), add_zero]
      have e5 : ⟪g, ψ⟫ = ⟪q, R⟫ := by
        have : ⟪m q, ψ⟫ = ⟪g, ψ⟫ := by
          rw [hq1, inner_add_left, hm.inner_eq_zero hg0 hψ (by norm_num), add_zero]
        rw [← this, hm.symm, hPR, inner_add_right, hm.inner_eq_zero hq hP (by norm_num), zero_add]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, e4, e5]
      linarith
    have h8 := h7 _ (sub_mem ((H 2).smul_mem 10 hq') (add_mem hφ ((H 2).smul_mem 6 hg)))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h8)
  have h9 : 100 * ‖q'‖ ^ 2 = ‖φ‖ ^ 2 + 12 * ‖q‖ ^ 2 + 36 * ‖g‖ ^ 2 := by
    have e1 : ‖(10 : ℝ) • q'‖ ^ 2 = ‖φ + (6 : ℝ) • g‖ ^ 2 := by rw [h6]
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_right, real_inner_comm, h4] at e1
    norm_num [mul_pow] at e1
    linarith
  linarith

/-- The core of `quadratic_le`: `g = g₂ + g₃ + k` with `k` orthogonal to degrees `≤ 3` and pairing
with degrees four and five through `n₄`, `n₅`. -/
theorem quadratic_core (hm : HarmonicLadder 5 H m) {g2 g3 k : 𝓗} {n4 n5 : ℝ} (hg2 : g2 ∈ H 2)
    (hg3 : g3 ∈ H 3) (k0 : ∀ φ ∈ H 0, ⟪φ, k⟫ = 0) (k1 : ∀ φ ∈ H 1, ⟪φ, k⟫ = 0)
    (k2 : ∀ φ ∈ H 2, ⟪φ, k⟫ = 0) (k3 : ∀ φ ∈ H 3, ⟪φ, k⟫ = 0)
    (k4 : ∀ φ ∈ H 4, ⟪φ, k⟫ ≤ ‖φ‖ * n4) (k5 : ∀ φ ∈ H 5, ⟪φ, k⟫ ≤ ‖φ‖ * n5) :
    ∃ q ∈ H 1, ⟪q, m (g2 + g3 + k)⟫ = ‖q‖ ^ 2 ∧
      ‖m (g2 + g3 + k)‖ ^ 2 ≤ 23 / 200 * ‖g2‖ ^ 2 + 89 / 50 * ‖q‖ ^ 2 + 77 / 96 * ‖g3‖ ^ 2
        + ‖k‖ ^ 2 + n4 ^ 2 + 4 / 3 * n5 ^ 2 := by
  -- the parts of `m g2`, `m g3` and of the next step
  obtain ⟨p3, hp3, q1, hq1, hm2, -⟩ := hm.succ 1 g2 hg2
  obtain ⟨p4, hp4, q2, hq2, hm3, -⟩ := hm.succ 2 g3 hg3
  obtain ⟨a4, ha4, a2, ha2, hp3', -⟩ := hm.succ 2 p3 hp3
  obtain ⟨b2, hb2, b0, hb0, hq1', -⟩ := hm.succ 0 q1 hq1
  obtain ⟨c5, hc5, c3, hc3, hp4', -⟩ := hm.succ 3 p4 hp4
  obtain ⟨d3, hd3, d1, hd1, hq2', -⟩ := hm.succ 1 q2 hq2
  obtain ⟨u1, u2⟩ := hm.up_up_two_le hg2 hp3 hq1 hm2 ha4 ha2 hp3'
  have u3 := hm.norm_sq_three_le hg3
  have hc5n : ‖c5‖ ^ 2 ≤ 11 / 24 * ‖g3‖ ^ 2 := by
    have e1 := hm.norm_sq_add (by norm_num) hc5 hc3
    have e2 := hm.norm_sq_add (by norm_num) hp4 hq2
    have e3 := pow_le_pow_left₀ (norm_nonneg _) (hm.norm_le p4) 2
    rw [hp4', e1] at e3
    rw [hm3, e2] at u3
    linarith [sq_nonneg ‖c3‖, sq_nonneg ‖q2‖]
  refine ⟨q1, hq1, ?_, ?_⟩
  · rw [map_add, map_add, inner_add_right, inner_add_right, hm2, hm3, inner_add_right,
      inner_add_right, hm.inner_eq_zero hq1 hp3 (by norm_num),
      hm.inner_eq_zero hq1 hp4 (by norm_num), hm.inner_eq_zero hq1 hq2 (by norm_num),
      ← hm.symm, hq1', inner_add_left, k2 _ hb2, k0 _ hb0, real_inner_self_eq_norm_sq]
    ring
  -- the cross terms
  have x23 : ⟪m g2, m g3⟫ = 0 := by
    rw [hm2, hm3, inner_add_left, inner_add_right, inner_add_right,
      hm.inner_eq_zero hp3 hp4 (by norm_num), hm.inner_eq_zero hp3 hq2 (by norm_num),
      hm.inner_eq_zero hq1 hp4 (by norm_num), hm.inner_eq_zero hq1 hq2 (by norm_num)]
    ring
  have x2k : ⟪m g2, m k⟫ ≤ ‖a4‖ * n4 := by
    have e1 : ⟪m g2, m k⟫ = ⟪a4, k⟫ := by
      rw [← hm.symm, hm2, map_add, hp3', hq1', inner_add_left, inner_add_left, inner_add_left,
        k2 _ ha2, k2 _ hb2, k0 _ hb0]
      ring
    rw [e1]
    exact k4 _ ha4
  have x3k : ⟪m g3, m k⟫ ≤ ‖c5‖ * n5 := by
    have e1 : ⟪m g3, m k⟫ = ⟪c5, k⟫ := by
      rw [← hm.symm, hm3, map_add, hp4', hq2', inner_add_left, inner_add_left, inner_add_left,
        k3 _ hc3, k3 _ hd3, k1 _ hd1]
      ring
    rw [e1]
    exact k5 _ hc5
  have hmk := pow_le_pow_left₀ (norm_nonneg _) (hm.norm_le k) 2
  have hexp : ‖m (g2 + g3 + k)‖ ^ 2 = ‖m g2‖ ^ 2 + ‖m g3‖ ^ 2 + ‖m k‖ ^ 2 + 2 * ⟪m g2, m k⟫
      + 2 * ⟪m g3, m k⟫ := by
    rw [map_add, map_add, norm_add_sq_real, norm_add_sq_real, inner_add_left, x23]
    ring
  -- `2 |a4| n4 ≤ |a4|² + n4²`, `2 |c5| n5 ≤ (3 / 4) |c5|² + (4 / 3) n5²`
  have y4 : 2 * (‖a4‖ * n4) ≤ ‖a4‖ ^ 2 + n4 ^ 2 := by linarith [sq_nonneg (‖a4‖ - n4)]
  have y5 : 2 * (‖c5‖ * n5) ≤ 3 / 4 * ‖c5‖ ^ 2 + 4 / 3 * n5 ^ 2 := by
    linarith [sq_nonneg (3 * ‖c5‖ - 4 * n5)]
  rw [hexp]
  linarith

variable [∀ j, (H j).HasOrthogonalProjection]

/-- For `φ` of degree `j`, `⟨φ, g⟩ = ⟨φ, Π_j g⟩`. -/
theorem inner_eq_inner_proj {j : ℕ} {φ : 𝓗} (hφ : φ ∈ H j) (g : 𝓗) :
    ⟪φ, g⟫ = ⟪φ, ((H j).orthogonalProjectionOnto g : 𝓗)⟫ := by
  rw [real_inner_comm, real_inner_comm _ φ]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := H j) ⟨φ, hφ⟩ g).symm

/-- Cauchy–Schwarz against the component of the same degree. -/
theorem abs_inner_le_proj {j : ℕ} {φ : 𝓗} (hφ : φ ∈ H j) (g : 𝓗) :
    |⟪φ, g⟫| ≤ ‖φ‖ * ‖(H j).orthogonalProjectionOnto g‖ := by
  rw [inner_eq_inner_proj hφ g]
  exact abs_real_inner_le_norm _ _

/-- **The quadratic moment** (`main.tex` lines 614–634, even and odd parts together). For `g`
orthogonal to degrees zero and one, with the weighted tail `9 W₃ + 20 W₄ + 33 W₅ + 48 W_{≥ 6} ≤ F`,
`W_j = ‖Π_j g‖²`:
`‖x g‖² ≤ (23 / 200) ‖g‖² + (89 / 50) ‖Π₁(x g)‖² + F / 10`. -/
theorem quadratic_le (hm : HarmonicLadder 5 H m) {g : 𝓗} (h0 : ∀ φ ∈ H 0, ⟪φ, g⟫ = 0)
    (h1 : ∀ φ ∈ H 1, ⟪φ, g⟫ = 0) {F : ℝ}
    (hF : 9 * ‖(H 3).orthogonalProjectionOnto g‖ ^ 2 + 20 * ‖(H 4).orthogonalProjectionOnto g‖ ^ 2
      + 33 * ‖(H 5).orthogonalProjectionOnto g‖ ^ 2
      + 48 * (‖g‖ ^ 2 - ‖(H 2).orthogonalProjectionOnto g‖ ^ 2
        - ‖(H 3).orthogonalProjectionOnto g‖ ^ 2 - ‖(H 4).orthogonalProjectionOnto g‖ ^ 2
        - ‖(H 5).orthogonalProjectionOnto g‖ ^ 2) ≤ F) :
    ‖m g‖ ^ 2 ≤ 23 / 200 * ‖g‖ ^ 2 + 89 / 50 * ‖(H 1).orthogonalProjectionOnto (m g)‖ ^ 2
      + 1 / 10 * F := by
  -- the components of degree two, three, four, five and the rest
  obtain ⟨g2, hg2d⟩ : ∃ x, x = ((H 2).orthogonalProjectionOnto g : 𝓗) := ⟨_, rfl⟩
  obtain ⟨g3, hg3d⟩ : ∃ x, x = ((H 3).orthogonalProjectionOnto g : 𝓗) := ⟨_, rfl⟩
  obtain ⟨g4, hg4d⟩ : ∃ x, x = ((H 4).orthogonalProjectionOnto g : 𝓗) := ⟨_, rfl⟩
  obtain ⟨g5, hg5d⟩ : ∃ x, x = ((H 5).orthogonalProjectionOnto g : 𝓗) := ⟨_, rfl⟩
  have hg2 : g2 ∈ H 2 := hg2d ▸ Subtype.property _
  have hg3 : g3 ∈ H 3 := hg3d ▸ Subtype.property _
  have hg4 : g4 ∈ H 4 := hg4d ▸ Subtype.property _
  have hg5 : g5 ∈ H 5 := hg5d ▸ Subtype.property _
  have n2 : ‖(H 2).orthogonalProjectionOnto g‖ = ‖g2‖ := by rw [hg2d]; rfl
  have n3 : ‖(H 3).orthogonalProjectionOnto g‖ = ‖g3‖ := by rw [hg3d]; rfl
  have n4 : ‖(H 4).orthogonalProjectionOnto g‖ = ‖g4‖ := by rw [hg4d]; rfl
  have n5 : ‖(H 5).orthogonalProjectionOnto g‖ = ‖g5‖ := by rw [hg5d]; rfl
  rw [n2, n3, n4, n5] at hF
  have i2 : ∀ φ ∈ H 2, ⟪φ, g⟫ = ⟪φ, g2⟫ := fun φ hφ => hg2d ▸ inner_eq_inner_proj hφ g
  have i3 : ∀ φ ∈ H 3, ⟪φ, g⟫ = ⟪φ, g3⟫ := fun φ hφ => hg3d ▸ inner_eq_inner_proj hφ g
  have i4 : ∀ φ ∈ H 4, ⟪φ, g⟫ = ⟪φ, g4⟫ := fun φ hφ => hg4d ▸ inner_eq_inner_proj hφ g
  have i5 : ∀ φ ∈ H 5, ⟪φ, g⟫ = ⟪φ, g5⟫ := fun φ hφ => hg5d ▸ inner_eq_inner_proj hφ g
  obtain ⟨k, hk⟩ : ∃ k, k = g - g2 - g3 := ⟨_, rfl⟩
  have hgk : g = g2 + g3 + k := by rw [hk]; abel
  -- pairings of `k`
  have k0 : ∀ φ ∈ H 0, ⟪φ, k⟫ = 0 := fun φ hφ => by
    rw [hk, inner_sub_right, inner_sub_right, h0 φ hφ, hm.inner_eq_zero hφ hg2 (by norm_num),
      hm.inner_eq_zero hφ hg3 (by norm_num)]
    ring
  have k1 : ∀ φ ∈ H 1, ⟪φ, k⟫ = 0 := fun φ hφ => by
    rw [hk, inner_sub_right, inner_sub_right, h1 φ hφ, hm.inner_eq_zero hφ hg2 (by norm_num),
      hm.inner_eq_zero hφ hg3 (by norm_num)]
    ring
  have k2 : ∀ φ ∈ H 2, ⟪φ, k⟫ = 0 := fun φ hφ => by
    rw [hk, inner_sub_right, inner_sub_right, i2 φ hφ, hm.inner_eq_zero hφ hg3 (by norm_num)]
    ring
  have k3 : ∀ φ ∈ H 3, ⟪φ, k⟫ = 0 := fun φ hφ => by
    rw [hk, inner_sub_right, inner_sub_right, i3 φ hφ, hm.inner_eq_zero hφ hg2 (by norm_num)]
    ring
  have k4 : ∀ φ ∈ H 4, ⟪φ, k⟫ ≤ ‖φ‖ * ‖g4‖ := fun φ hφ => by
    rw [hk, inner_sub_right, inner_sub_right, i4 φ hφ, hm.inner_eq_zero hφ hg2 (by norm_num),
      hm.inner_eq_zero hφ hg3 (by norm_num), sub_zero, sub_zero]
    exact real_inner_le_norm _ _
  have k5 : ∀ φ ∈ H 5, ⟪φ, k⟫ ≤ ‖φ‖ * ‖g5‖ := fun φ hφ => by
    rw [hk, inner_sub_right, inner_sub_right, i5 φ hφ, hm.inner_eq_zero hφ hg2 (by norm_num),
      hm.inner_eq_zero hφ hg3 (by norm_num), sub_zero, sub_zero]
    exact real_inner_le_norm _ _
  -- norms
  have hng : ‖g‖ ^ 2 = ‖g2‖ ^ 2 + ‖g3‖ ^ 2 + ‖k‖ ^ 2 := by
    conv_lhs => rw [hgk]
    rw [norm_add_sq_real, hm.norm_sq_add (by norm_num) hg2 hg3, inner_add_left, k2 _ hg2,
      k3 _ hg3]
    ring
  have hnk : ‖g4‖ ^ 2 + ‖g5‖ ^ 2 ≤ ‖k‖ ^ 2 := by
    have e4 : ⟪g4, k⟫ = ‖g4‖ ^ 2 := by
      rw [hk, inner_sub_right, inner_sub_right, i4 _ hg4, hm.inner_eq_zero hg4 hg2 (by norm_num),
        hm.inner_eq_zero hg4 hg3 (by norm_num), real_inner_self_eq_norm_sq]
      ring
    have e5 : ⟪g5, k⟫ = ‖g5‖ ^ 2 := by
      rw [hk, inner_sub_right, inner_sub_right, i5 _ hg5, hm.inner_eq_zero hg5 hg2 (by norm_num),
        hm.inner_eq_zero hg5 hg3 (by norm_num), real_inner_self_eq_norm_sq]
      ring
    have e6 : 0 ≤ ‖k - (g4 + g5)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, hm.norm_sq_add (by norm_num) hg4 hg5, inner_add_right,
      real_inner_comm, e4, real_inner_comm, e5] at e6
    linarith
  obtain ⟨q, hq, hq1, hmain⟩ := hm.quadratic_core hg2 hg3 k0 k1 k2 k3 k4 k5
  rw [← hgk] at hq1 hmain
  -- `|q| ≤ |Π₁ (m g)|`
  have hproj : ‖q‖ ≤ ‖(H 1).orthogonalProjectionOnto (m g)‖ := by
    have e2 := (abs_le.mp (abs_inner_le_proj hq (m g))).2
    rw [hq1] at e2
    rcases (norm_nonneg q).eq_or_lt with h | h
    · rw [← h]
      exact norm_nonneg _
    · rw [sq] at e2
      exact le_of_mul_le_mul_left e2 h
  have hq2 := pow_le_pow_left₀ (norm_nonneg _) hproj 2
  rw [hng] at hF ⊢
  linarith [sq_nonneg ‖g3‖, sq_nonneg ‖g5‖, sq_nonneg ‖k‖]

/-- Only the degree-three part of `x² v` pairs with `g` (`main.tex` line 637). -/
theorem cubic_aux (hm : HarmonicLadder 5 H m) {v g p q p' q' : 𝓗} (h1 : ∀ φ ∈ H 1, ⟪φ, g⟫ = 0)
    (hq : q ∈ H 0) (hpq : m v = p + q) (hp' : p' ∈ H 3) (hq' : q' ∈ H 1)
    (hpq' : m p = p' + q') :
    ⟪m (m v), g⟫ ^ 2 ≤ ‖p'‖ ^ 2 * ‖(H 3).orthogonalProjectionOnto g‖ ^ 2 := by
  have e1 : ⟪m (m v), g⟫ = ⟪p', g⟫ := by
    rw [hpq, map_add, hpq', inner_add_left, inner_add_left, h1 _ hq', h1 _ (hm.zero q hq).1]
    ring
  rw [e1, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_proj hp' g) 2

/-- **The cubic coupling** (`main.tex` lines 636–647): `⟨x² v, g⟩² ≤ (3 / 64) ‖v‖² ‖Π₃ g‖²` for
`v` of degree one and `g` orthogonal to degree one. -/
theorem cubic_le (hm : HarmonicLadder 5 H m) {v g : 𝓗} (hv : v ∈ H 1)
    (h1 : ∀ φ ∈ H 1, ⟪φ, g⟫ = 0) :
    ⟪m (m v), g⟫ ^ 2 ≤ 3 / 64 * ‖v‖ ^ 2 * ‖(H 3).orthogonalProjectionOnto g‖ ^ 2 := by
  obtain ⟨p, hp, q, hq, hpq, -⟩ := hm.succ 0 v hv
  obtain ⟨p', hp', q', hq', hpq', -⟩ := hm.succ 1 p hp
  refine (hm.cubic_aux h1 hq hpq hp' hq' hpq').trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith [hm.up_one_le hv hp hq hpq, hm.up_two_le hp hp' hq' hpq']

/-- **The cubic coupling, transverse case** (`main.tex` lines 637–640): if `x v` has no constant
part, the constant improves to `7 / 320`. -/
theorem cubic_le_of_orthogonal (hm : HarmonicLadder 5 H m) {v g : 𝓗} (hv : v ∈ H 1)
    (hv0 : ∀ φ ∈ H 0, ⟪φ, m v⟫ = 0) (h1 : ∀ φ ∈ H 1, ⟪φ, g⟫ = 0) :
    ⟪m (m v), g⟫ ^ 2 ≤ 7 / 320 * ‖v‖ ^ 2 * ‖(H 3).orthogonalProjectionOnto g‖ ^ 2 := by
  obtain ⟨p, hp, q, hq, hpq, -⟩ := hm.succ 0 v hv
  obtain ⟨p', hp', q', hq', hpq', -⟩ := hm.succ 1 p hp
  refine (hm.cubic_aux h1 hq hpq hp' hq' hpq').trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  -- the constant part of `m v` vanishes
  have hq0 : q = 0 := by
    have := hv0 q hq
    rw [hpq, inner_add_right, hm.inner_eq_zero hq hp (by norm_num), zero_add] at this
    exact inner_self_eq_zero.mp this
  have e1 := hm.identity (l := 0) hv hp hq hpq
  have e2 := hm.identity (l := 1) hp hp' hq' hpq'
  rw [hq0, norm_zero] at e1
  push_cast at e1 e2
  -- `q' = v / 8` in norm
  obtain ⟨P, hP, R, hR, hPR, -⟩ := hm.succ 0 q' hq'
  have e3 := hm.identity_polar hv hq' hp hq hpq hP hR hPR
  have e4 : ⟪p, P⟫ = ‖q'‖ ^ 2 := by
    have : ⟪m p, q'⟫ = ‖q'‖ ^ 2 := by
      rw [hpq', inner_add_left, hm.inner_eq_zero hp' hq' (by norm_num), zero_add,
        real_inner_self_eq_norm_sq]
    rw [← this, hm.symm, hPR, inner_add_right, hm.inner_eq_zero hp hR (by norm_num), add_zero]
  rw [e4, hq0, inner_zero_left] at e3
  have e5 : ‖q'‖ ^ 2 ≤ 1 / 64 * ‖v‖ ^ 2 := by
    have e6 := real_inner_le_norm v q'
    refine sq_le_of_adjoint (n := ‖q'‖ / 8) (by norm_num) (by linarith) ?_
    rw [div_pow]
    linarith
  linarith

/-- `quadratic_le` with names for all the numbers, for use with concrete projections. -/
theorem quadratic_le_of_eq (hm : HarmonicLadder 5 H m) {g : 𝓗}
    (h0 : ∀ φ ∈ H 0, ⟪φ, g⟫ = 0) (h1 : ∀ φ ∈ H 1, ⟪φ, g⟫ = 0) {W : ℕ → ℝ} {N X Y F : ℝ}
    (hW : ∀ j, ‖(H j).orthogonalProjectionOnto g‖ ^ 2 = W j) (hN : ‖g‖ ^ 2 = N)
    (hX : ‖m g‖ ^ 2 = X) (hY : ‖(H 1).orthogonalProjectionOnto (m g)‖ ^ 2 = Y)
    (hF : 9 * W 3 + 20 * W 4 + 33 * W 5 + 48 * (N - W 2 - W 3 - W 4 - W 5) ≤ F) :
    X ≤ 23 / 200 * N + 89 / 50 * Y + 1 / 10 * F := by
  rw [← hN, ← hX, ← hY]
  refine hm.quadratic_le h0 h1 ?_
  rw [hW, hW, hW, hW, hN]
  exact hF

end HarmonicMap.HarmonicLadder
