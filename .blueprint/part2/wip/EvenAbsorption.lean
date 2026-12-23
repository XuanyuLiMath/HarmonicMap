module

public import HarmonicMap.Defs.Harmonics

/-!
# Telescoping absorption for the even degrees

`main.tex` lines 1782–1833, (E.26). The lower bound for the sum over the even degrees `j ≥ 4` is
obtained by absorbing each off-diagonal term `A_j N_j` into the two neighbouring diagonal terms. The
elementary inequality `pairing_ge` bounds a single pairing, and `tsum_absorb` chains them into a
lower bound for the whole series by a telescoping partial-sum argument. `summable_even_mul` and
`summable_even_pair` provide the summability needed to pass to the infinite sums.

These are pure real-analysis facts; the quadratic-weight shift `h = 25/4` plays no role here.
-/

open Filter
open scoped Topology

@[expose] public section

namespace HarmonicMap

/-- A single pairing bound: if `N² ≤ L q q'` and `A² L ≤ 4 u v` with all weights nonnegative, then
`A N ≥ -(u q + v q')`. This is the `(2i)`-th step of the absorption (E.26). -/
theorem pairing_ge {A N q q' u v L : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hN : N ^ 2 ≤ L * (q * q')) (h : A ^ 2 * L ≤ 4 * u * v) : -(u * q + v * q') ≤ A * N := by
  have h1 : A ^ 2 * N ^ 2 ≤ A ^ 2 * (L * (q * q')) := mul_le_mul_of_nonneg_left hN (sq_nonneg A)
  have h2 : A ^ 2 * L * (q * q') ≤ 4 * u * v * (q * q') :=
    mul_le_mul_of_nonneg_right h (mul_nonneg hq hq')
  have key : (A * N) ^ 2 ≤ (u * q + v * q') ^ 2 := by
    nlinarith [sq_nonneg (u * q - v * q'), h1, h2]
  have hpos : 0 ≤ u * q + v * q' := add_nonneg (mul_nonneg hu hq) (mul_nonneg hv hq')
  exact (abs_le_of_sq_le_sq' key hpos).1

/-- Telescoping absorption (E.26). If each diagonal lower bound `f i` dominates the upper pairing
`(u_{i+1} + v_i) q_{i+1}`, each `g i` dominates the lower pairing `-(u_i q_i + v_i q_{i+1})`, the
head term `u_0 q_0` is at most `c`, and all `u_i q_i ≥ 0`, then the whole series is bounded below:
`0 ≤ c + ∑ f + ∑ g`. No summability of the weights `u`, `v` is needed; the partial sums telescope.
-/
theorem tsum_absorb {c : ℝ} {f g q u v : ℕ → ℝ} (h0 : u 0 * q 0 ≤ c)
    (hf : ∀ i, (u (i + 1) + v i) * q (i + 1) ≤ f i)
    (hg : ∀ i, -(u i * q i + v i * q (i + 1)) ≤ g i) (hu : ∀ i, 0 ≤ u i * q i)
    (sf : Summable f) (sg : Summable g) : 0 ≤ c + ∑' i, f i + ∑' i, g i := by
  have hstep : ∀ n, u n * q n ≤ c + ∑ i ∈ Finset.range n, (f i + g i) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hf' := hf n
      rw [add_mul] at hf'
      linarith [hg n, ih]
  have hpart : ∀ n, -c ≤ ∑ i ∈ Finset.range n, (f i + g i) := fun n => by
    have h1 := hu n
    have h2 := hstep n
    linarith
  have lim : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i + g i)) atTop
      (𝓝 (∑' i, (f i + g i))) := (sf.add sg).hasSum.tendsto_sum_nat
  have hge : -c ≤ ∑' i, (f i + g i) := ge_of_tendsto' lim hpart
  rw [sf.tsum_add sg] at hge
  linarith

/-- Summability of `∑ c_{2i+n} q_{2i+n}` when the coefficients `c` are controlled by the eigenvalues
and `∑ λ_j q_j` is summable (`main.tex` line 1832). -/
theorem summable_even_mul {q c : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j)
    (hs : Summable fun j => sphericalEigenvalue 6 j * q j) {M : ℝ} {n : ℕ}
    (hc : ∀ i : ℕ, |c (2 * i + n)| ≤ M * sphericalEigenvalue 6 (2 * i + n)) :
    Summable fun i : ℕ => c (2 * i + n) * q (2 * i + n) := by
  have hinj : Function.Injective (fun i : ℕ => 2 * i + n) := fun a b h => by dsimp only at h; omega
  have hsumg : Summable fun i : ℕ => sphericalEigenvalue 6 (2 * i + n) * q (2 * i + n) :=
    hs.comp_injective hinj
  refine Summable.of_norm_bounded (hsumg.mul_left M) (fun i => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq _)]
  calc |c (2 * i + n)| * q (2 * i + n)
      ≤ M * sphericalEigenvalue 6 (2 * i + n) * q (2 * i + n) :=
        mul_le_mul_of_nonneg_right (hc i) (hq _)
    _ = M * (sphericalEigenvalue 6 (2 * i + n) * q (2 * i + n)) := by ring

/-- Summability of the off-diagonal series `∑ A_{2i+2} N_{2i+2}` from the eigenvalue bound on `A`
and the geometric-mean bound `|N_j| ≤ (X/4) √(q_j q_{j+2})` of (E.PL). -/
theorem summable_even_pair {q N A : ℕ → ℝ} {X M : ℝ} (hX : 0 ≤ X) (hq : ∀ j, 0 ≤ q j)
    (hs : Summable fun j => sphericalEigenvalue 6 j * q j)
    (hN : ∀ j, 2 ≤ j → |N j| ≤ X / 4 * √(q j * q (j + 2)))
    (hA : ∀ j, 2 ≤ j → |A j| ≤ M * sphericalEigenvalue 6 j) (hM : 0 ≤ M) :
    Summable fun i : ℕ => A (2 * i + 2) * N (2 * i + 2) := by
  have hinj2 : Function.Injective (fun i : ℕ => 2 * i + 2) := fun a b h => by dsimp only at h; omega
  have hinj4 : Function.Injective (fun i : ℕ => 2 * i + 4) := fun a b h => by dsimp only at h; omega
  have hsum2 : Summable fun i : ℕ => sphericalEigenvalue 6 (2 * i + 2) * q (2 * i + 2) :=
    hs.comp_injective hinj2
  have hsum4 : Summable fun i : ℕ => sphericalEigenvalue 6 (2 * i + 4) * q (2 * i + 4) :=
    hs.comp_injective hinj4
  refine Summable.of_norm_bounded ((hsum2.add hsum4).mul_left (M * X / 8)) (fun i => ?_)
  have hj : 2 ≤ 2 * i + 2 := by omega
  have ha := hq (2 * i + 2)
  have hb := hq (2 * i + 4)
  have hAj := hA (2 * i + 2) hj
  have hNj : |N (2 * i + 2)| ≤ X / 4 * √(q (2 * i + 2) * q (2 * i + 4)) := hN (2 * i + 2) hj
  have hev1 : (0 : ℝ) ≤ sphericalEigenvalue 6 (2 * i + 2) := by
    simp only [sphericalEigenvalue]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hMev1 : (0 : ℝ) ≤ M * sphericalEigenvalue 6 (2 * i + 2) := mul_nonneg hM hev1
  have hlam : sphericalEigenvalue 6 (2 * i + 2) ≤ sphericalEigenvalue 6 (2 * i + 4) := by
    simp only [sphericalEigenvalue]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hsqrt : √(q (2 * i + 2) * q (2 * i + 4)) ≤ (q (2 * i + 2) + q (2 * i + 4)) / 2 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (q (2 * i + 2) + q (2 * i + 4)) / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q (2 * i + 2) - q (2 * i + 4))])
  rw [Real.norm_eq_abs, abs_mul]
  calc |A (2 * i + 2)| * |N (2 * i + 2)|
      ≤ M * sphericalEigenvalue 6 (2 * i + 2) * (X / 4 * √(q (2 * i + 2) * q (2 * i + 4))) :=
        mul_le_mul hAj hNj (abs_nonneg _) hMev1
    _ ≤ M * sphericalEigenvalue 6 (2 * i + 2)
          * (X / 4 * ((q (2 * i + 2) + q (2 * i + 4)) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by linarith)) hMev1
    _ = M * X / 8 * (sphericalEigenvalue 6 (2 * i + 2) * q (2 * i + 2)
          + sphericalEigenvalue 6 (2 * i + 2) * q (2 * i + 4)) := by ring
    _ ≤ M * X / 8 * (sphericalEigenvalue 6 (2 * i + 2) * q (2 * i + 2)
          + sphericalEigenvalue 6 (2 * i + 4) * q (2 * i + 4)) := by
        have hstep : sphericalEigenvalue 6 (2 * i + 2) * q (2 * i + 4)
            ≤ sphericalEigenvalue 6 (2 * i + 4) * q (2 * i + 4) :=
          mul_le_mul_of_nonneg_right hlam hb
        have h8 : (0 : ℝ) ≤ M * X / 8 := div_nonneg (mul_nonneg hM hX) (by norm_num)
        apply mul_le_mul_of_nonneg_left _ h8
        linarith

end HarmonicMap
