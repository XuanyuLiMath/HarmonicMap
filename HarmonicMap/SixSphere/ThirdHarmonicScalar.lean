module

public import HarmonicMap.Defs.CubicCoupling
public import HarmonicMap.Defs.SixSphereComparison

/-!
# Scalar lemmas for the third-harmonic estimate

Real-number algebra behind the square completion (E.TC) and the collection step of the
third-harmonic inequality (`main.tex` lines 2998–3125). `sum_sum_eq_pairAverage` rewrites a
symmetric double sum over all axis pairs through the pair average; `rowCost_pair` and `rowCost_one`
evaluate the row cost of the trivial multiplier through the pair average; `rowCost_one_sub` and
`exists_row_choice` describe the perturbed completion used in chapter II.D; `third_harmonic_scalar`
assembles the spectral identities, the degree-coupling bound and the odd-tail inequality into the
core scalar inequality.
-/

open scoped BigOperators

@[expose] public section

namespace HarmonicMap

/-- The two-axis contribution to the row cost, as a function of the pair ratio. -/
theorem rowCost_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℝ) :
    a * ((a - b) * 1 - l * a) ^ 2 / (a + 2 * b) + b * ((b - a) * 1 - l * b) ^ 2 / (b + 2 * a)
      = (a - b) ^ 2 * ((1 - 2 * l + 2 / 3 * l ^ 2)
          - (3 - 4 * l + 4 / 3 * l ^ 2) * (a * b / ((a + 2 * b) * (b + 2 * a))))
        + l ^ 2 * (a ^ 2 + b ^ 2) / 3 := by
  rcases eq_or_ne (a + 2 * b) 0 with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp
  · have h2 : b + 2 * a ≠ 0 := fun hh => h (by linarith)
    rw [div_add_div _ _ h h2, div_eq_iff (mul_ne_zero h h2)]
    have hab : a * b / ((a + 2 * b) * (b + 2 * a)) * ((a + 2 * b) * (b + 2 * a)) = a * b :=
      div_mul_cancel₀ _ (mul_ne_zero h h2)
    ring_nf
    ring_nf at hab
    linear_combination (3 - 4 * l + 4 / 3 * l ^ 2) * (a - b) ^ 2 * hab

/-- The row cost with a perturbed multiplier matrix `1 - φ`, expanded to first and second order
in `φ`. No sign hypothesis. -/
theorem rowCost_one_sub (x : Fin 7 → ℝ) (φ : Fin 7 → Fin 7 → ℝ) (l : ℝ) :
    rowCost x (fun i j => 1 - φ i j) l = rowCost x (fun _ _ => 1) l
      - 2 * ∑ i, ∑ j, φ i j * (x i * (x i - x j) * ((1 - l) * x i - x j) / (x i + 2 * x j))
      + ∑ i, ∑ j, φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j)) := by
  unfold rowCost
  have hS : ∑ i, ∑ j, x i * ((x i - x j) * (1 - φ i j) - l * x i) ^ 2 / (x i + 2 * x j)
      = ∑ i, ∑ j, x i * ((x i - x j) * 1 - l * x i) ^ 2 / (x i + 2 * x j)
        - 2 * ∑ i, ∑ j, φ i j * (x i * (x i - x j) * ((1 - l) * x i - x j) / (x i + 2 * x j))
        + ∑ i, ∑ j, φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hS]; ring

/-- A symmetric double sum over all axis pairs weighted by `(x_i - x_j)²` equals twice the sum over
unordered pairs, written through the pair average: `∑_{i,j} (x_i - x_j)² f(x_i, x_j)
= 98 d ⟨f⟩`. For `d = 0` every `x_i = 1` and both sides vanish. -/
theorem sum_sum_eq_pairAverage {x : Fin 7 → ℝ} (f : ℝ → ℝ → ℝ) (hf : ∀ a b, f a b = f b a) :
    ∑ i, ∑ j, (x i - x j) ^ 2 * f (x i) (x j) = 98 * (spread x * pairAverage x f) := by
  classical
  set g : Fin 7 → Fin 7 → ℝ := fun i j => (x i - x j) ^ 2 * f (x i) (x j) with hgdef
  have hgsymm : ∀ i j, g i j = g j i := fun i j => by
    simp only [hgdef]; rw [hf (x i) (x j)]; ring
  have hgdiag : ∀ i, g i i = 0 := fun i => by simp only [hgdef, sub_self]; ring
  have hfull : (∑ i, ∑ j, (x i - x j) ^ 2 * f (x i) (x j)) = ∑ i, ∑ j, g i j := rfl
  rw [hfull]
  have hoff := Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag g
  have hLHS : ∑ i, ∑ j ∈ Finset.Ioi i, (g j i + g i j)
      = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, g i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hgsymm j i]; ring
  have hRHS : ∑ i, ∑ j ∈ ({·}ᶜ : Fin 7 → Finset (Fin 7)) i, g j i = ∑ i, ∑ j, g i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_compl_add_sum {i}, Finset.sum_singleton, hgdiag, add_zero]
    refine Finset.sum_congr rfl fun j _ => hgsymm j i
  rw [hLHS, hRHS] at hoff
  rw [← hoff]
  rcases eq_or_ne (spread x) 0 with hd | hd
  · -- `d = 0`, so every `x_i = 1` and both sides vanish.
    have hz : ∑ i, (x i - 1) ^ 2 = 0 := by
      have hs : spread x * 7 = ∑ i, (x i - 1) ^ 2 := by rw [spread]; field_simp
      rw [hd] at hs; linarith
    have hx1 : ∀ i, x i = 1 := fun i => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i - 1)).mp hz i
        (Finset.mem_univ i)
      have := sq_eq_zero_iff.mp h0; linarith
    rw [hd, zero_mul, mul_zero,
      show (∑ i, ∑ j ∈ Finset.Ioi i, g i j) = 0 from
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          simp only [hgdef]; rw [hx1 i, hx1 j]; ring]
    ring
  · -- `d ≠ 0`: rescale the pair average.
    have hpa : pairAverage x f = (∑ i, ∑ j ∈ Finset.Ioi i, g i j) / (49 * spread x) := by
      rw [pairAverage, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hgdef]; rw [div_mul_eq_mul_div]
    rw [hpa]; field_simp; ring

/-- The row cost of the trivial multiplier `F = 1` at `l = A_*`, expressed through the spread
and the pair average. -/
theorem rowCost_one {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (h7 : ∑ i, x i = 7) :
    rowCost x (fun _ _ => 1) (spreadGain x)
      = 49 * spread x * ((1 - spreadGain x) - (3 - 2 * spreadGain x) ^ 2 / 3
          * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) := by
  classical
  -- `∑ x_i² = 7 + 7 d`.
  have hsumsq : ∑ i, x i ^ 2 = 7 + 7 * spread x := by
    have he : 7 * spread x = ∑ i, (x i - 1) ^ 2 := by
      rw [spread]; field_simp
    have hexp : ∑ i, (x i - 1) ^ 2 = (∑ i, x i ^ 2) - 2 * ∑ i, x i + ∑ _i : Fin 7, (1 : ℝ) := by
      simp_rw [sub_sq, one_pow, mul_one]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, h7, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at he
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at he
    linarith
  -- Constant inner sum over `Fin 7`.
  have hconst7 : ∀ c : ℝ, ∑ _j : Fin 7, c = 7 * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hAA : ∑ i, ∑ _j : Fin 7, x i ^ 2 = 7 * ∑ i, x i ^ 2 := by
    rw [Finset.sum_comm]; exact hconst7 (∑ i, x i ^ 2)
  have hBB : ∑ _i : Fin 7, ∑ j, x j ^ 2 = 7 * ∑ i, x i ^ 2 := hconst7 (∑ j, x j ^ 2)
  have hABs : ∑ i, ∑ j, x i * x j = 49 := by
    rw [← Finset.sum_mul_sum, h7]; norm_num
  -- `∑∑ (x_i - x_j)² = 98 d`.
  have hKdiff : ∑ i, ∑ j, (x i - x j) ^ 2 = 98 * spread x := by
    have he : ∑ i, ∑ j, (x i - x j) ^ 2
        = (∑ i, ∑ _j : Fin 7, x i ^ 2) - 2 * (∑ i, ∑ j, x i * x j)
          + ∑ _i : Fin 7, ∑ j, x j ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he, hAA, hBB, hABs, hsumsq]; ring
  -- `∑∑ (x_i² + x_j²) = 14 ∑ x_i²`.
  have hKsq2 : ∑ i, ∑ j, (x i ^ 2 + x j ^ 2) = 14 * ∑ i, x i ^ 2 := by
    have he : ∑ i, ∑ j, (x i ^ 2 + x j ^ 2)
        = (∑ i, ∑ _j : Fin 7, x i ^ 2) + ∑ _i : Fin 7, ∑ j, x j ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
    rw [he, hAA, hBB]; ring
  -- `l (9 + 23 d) = 21 d`.
  have hld : spreadGain x * (9 + 23 * spread x) = 21 * spread x := by
    rw [spreadGain, div_mul_cancel₀]
    have : 0 ≤ spread x := by
      rw [spread]; positivity
    positivity
  set l := spreadGain x with hldef
  set d := spread x with hddef
  set H := pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) with hHdef
  -- The double sum `S`.
  set S : ℝ := ∑ i, ∑ j, x i * ((x i - x j) * (1 : ℝ) - l * x i) ^ 2 / (x i + 2 * x j) with hSdef
  -- `2 S = ∑∑ (G_ij + G_ji)`, evaluated by `rowCost_pair`.
  have hS2 : 2 * S = ∑ i, ∑ j, ((x i - x j) ^ 2
        * ((1 - 2 * l + 2 / 3 * l ^ 2)
          - (3 - 4 * l + 4 / 3 * l ^ 2) * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i))))
        + l ^ 2 * (x i ^ 2 + x j ^ 2) / 3) := by
    rw [two_mul, hSdef]
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact rowCost_pair (hx i) (hx j) l
  rcases eq_or_ne d 0 with hd0 | hd0
  · -- Degenerate case: `d = 0`, so every `x_i = 1` and both sides vanish.
    have hx1 : ∀ i, x i = 1 := by
      have hz : ∑ i, (x i - 1) ^ 2 = 0 := by
        have : (7 : ℝ) * d = ∑ i, (x i - 1) ^ 2 := by rw [hddef, spread]; field_simp
        rw [hd0] at this; linarith
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hz i
        (Finset.mem_univ i)
      have := sq_eq_zero_iff.mp this
      linarith
    have hl0 : l = 0 := by
      rw [hldef, spreadGain, ← hddef, hd0]; simp
    rw [hd0]
    simp only [mul_zero, zero_mul]
    rw [rowCost, hl0]
    simp [hx1]
  · -- Non-degenerate case.
    have hd49 : (49 : ℝ) * d ≠ 0 := by positivity
    -- `∑∑ (x_i - x_j)² h_ij = 2 (49 d H)`.
    have hK2 : ∑ i, ∑ j, (x i - x j) ^ 2 * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i)))
        = 2 * (49 * d * H) := by
      set f : Fin 7 → Fin 7 → ℝ :=
        fun i j => (x i - x j) ^ 2 * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i))) with hfdef
      have hfsymm : ∀ i j, f i j = f j i := fun i j => by rw [hfdef]; simp only; ring
      have hfdiag : ∀ i, f i i = 0 := fun i => by rw [hfdef]; simp
      have hoff := Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag f
      have hLHS : ∑ i, ∑ j ∈ Finset.Ioi i, (f j i + f i j)
          = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfsymm j i]; ring
      have hRHS : ∑ i, ∑ j ∈ ({·}ᶜ : Fin 7 → Finset (Fin 7)) i, f j i
          = ∑ i, ∑ j, f i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_compl_add_sum {i}, Finset.sum_singleton, hfdiag, add_zero]
        refine Finset.sum_congr rfl fun j _ => hfsymm j i
      rw [hLHS, hRHS] at hoff
      have hHval : 49 * d * H = ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
        rw [hHdef, pairAverage, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfdef, ← hddef]
        field_simp
      rw [← hoff, hHval, two_mul]
    -- Collapse the double sum to the three spread combinations.
    have hsplit : (∑ i, ∑ j, ((x i - x j) ^ 2
          * ((1 - 2 * l + 2 / 3 * l ^ 2)
            - (3 - 4 * l + 4 / 3 * l ^ 2) * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i))))
          + l ^ 2 * (x i ^ 2 + x j ^ 2) / 3))
        = (1 - 2 * l + 2 / 3 * l ^ 2) * (98 * d)
          - (3 - 4 * l + 4 / 3 * l ^ 2) * (2 * (49 * d * H))
          + l ^ 2 / 3 * (14 * ∑ i, x i ^ 2) := by
      have step : ∀ i, ∑ j, ((x i - x j) ^ 2
            * ((1 - 2 * l + 2 / 3 * l ^ 2)
              - (3 - 4 * l + 4 / 3 * l ^ 2) * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i))))
            + l ^ 2 * (x i ^ 2 + x j ^ 2) / 3)
          = (1 - 2 * l + 2 / 3 * l ^ 2) * (∑ j, (x i - x j) ^ 2)
            - (3 - 4 * l + 4 / 3 * l ^ 2)
              * (∑ j, (x i - x j) ^ 2 * (x i * x j / ((x i + 2 * x j) * (x j + 2 * x i))))
            + l ^ 2 / 3 * (∑ j, (x i ^ 2 + x j ^ 2)) := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [step]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hKdiff, hK2, hKsq2]
    -- Assemble.
    rw [rowCost]
    change 2 / 3 * l ^ 2 * (∑ i, x i ^ 2) + S = _
    have hSval : S = (1 - 2 * l + 2 / 3 * l ^ 2) * (49 * d)
        - (3 - 4 * l + 4 / 3 * l ^ 2) * (49 * d * H) + l ^ 2 / 3 * (7 * ∑ i, x i ^ 2) := by
      have := hS2
      rw [hsplit] at this
      linarith
    rw [hSval, hsumsq]
    linear_combination (7 / 3) * l * hld

/-- The explicit choice of row multipliers `B` and diagonal shift `δ` realising the square
completion (E.TC). -/
theorem exists_row_choice {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) {Y : Fin 7 → Fin 7 → ℝ}
    (hY : ∀ i, ∑ j, Y i j = 0) (F : Fin 7 → Fin 7 → ℝ) (l : ℝ) :
    ∃ (B : Fin 7 → Fin 7 → ℝ) (δ : Fin 7 → ℝ), (∀ i, B i i = 0) ∧
      (∑ i, ∑ j, (x i + 2 * x j) * B i j * Y i j) + ∑ i, x i * δ i * Y i i
        = 1 / 10 * ∑ i, ∑ j, (x i - x j) * F i j * Y i j ∧
      (∑ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2) + ∑ i, x i ^ 2 * δ i ^ 2
        = 1 / 100 * rowCost x F l := by
  classical
  set B : Fin 7 → Fin 7 → ℝ :=
    fun i j => if i = j then 0 else ((x i - x j) * F i j - l * x i) / (10 * (x i + 2 * x j))
    with hB
  set δ : Fin 7 → ℝ := fun _ => -l / 10 with hδ
  -- Per-term identity for the linear part.
  have hterm1 : ∀ i j, (x i + 2 * x j) * B i j * Y i j
      = 1 / 10 * ((x i - x j) * F i j - l * x i) * Y i j
        + (if i = j then l / 10 * x i * Y i i else 0) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [hB, ite_true]; ring
    · simp only [hB]
      rw [ite_eq_right hij, ite_eq_right hij]
      rcases eq_or_ne (x i + 2 * x j) 0 with hd | hd
      · have hxi : x i = 0 := by linarith [hx i, hx j]
        have hxj : x j = 0 := by linarith [hx i, hx j]
        rw [hxi, hxj]; simp
      · field_simp; ring
  -- Per-term identity for the quadratic part.
  have hterm2 : ∀ i j, x i * (x i + 2 * x j) * B i j ^ 2
      = 1 / 100 * (x i * ((x i - x j) * F i j - l * x i) ^ 2 / (x i + 2 * x j))
        - (if i = j then l ^ 2 * x i ^ 2 / 300 else 0) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [hB, ite_true]
      rcases eq_or_ne (x i) 0 with hxi | hxi
      · rw [hxi]; simp
      · have h3 : x i + 2 * x i ≠ 0 := by
          rw [show x i + 2 * x i = 3 * x i from by ring]; exact mul_ne_zero (by norm_num) hxi
        field_simp; ring
    · simp only [hB]
      rw [ite_eq_right hij, ite_eq_right hij]
      rcases eq_or_ne (x i + 2 * x j) 0 with hd | hd
      · have hxi : x i = 0 := by linarith [hx i, hx j]
        have hxj : x j = 0 := by linarith [hx i, hx j]
        rw [hxi, hxj]; simp
      · field_simp; ring
  refine ⟨B, δ, fun i => by simp [hB], ?_, ?_⟩
  · -- the linear equation
    have hsum : ∑ i, ∑ j, (x i + 2 * x j) * B i j * Y i j
        = 1 / 10 * (∑ i, ∑ j, (x i - x j) * F i j * Y i j) + ∑ i, l / 10 * x i * Y i i := by
      have step : ∀ i, ∑ j, (x i + 2 * x j) * B i j * Y i j
          = 1 / 10 * (∑ j, (x i - x j) * F i j * Y i j) + l / 10 * x i * Y i i := by
        intro i
        rw [Finset.sum_congr rfl (fun j _ => hterm1 i j), Finset.sum_add_distrib,
          Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
        congr 1
        have hexp : ∑ j, 1 / 10 * ((x i - x j) * F i j - l * x i) * Y i j
            = (∑ j, 1 / 10 * ((x i - x j) * F i j * Y i j)) - 1 / 10 * l * x i * ∑ j, Y i j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hexp, hY i, mul_zero, sub_zero, Finset.mul_sum]
      simp_rw [step]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    simp only [hδ]
    have hz : (∑ i, l / 10 * x i * Y i i) + ∑ i, x i * (-l / 10) * Y i i = 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun i _ => by ring
    linarith [hz]
  · -- the quadratic equation
    have hsum : ∑ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2
        = 1 / 100 * (∑ i, ∑ j, x i * ((x i - x j) * F i j - l * x i) ^ 2 / (x i + 2 * x j))
          - ∑ i, l ^ 2 * x i ^ 2 / 300 := by
      have step : ∀ i, ∑ j, x i * (x i + 2 * x j) * B i j ^ 2
          = 1 / 100 * (∑ j, x i * ((x i - x j) * F i j - l * x i) ^ 2 / (x i + 2 * x j))
            - l ^ 2 * x i ^ 2 / 300 := by
        intro i
        rw [Finset.sum_congr rfl (fun j _ => hterm2 i j), Finset.sum_sub_distrib,
          Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.mul_sum]
      simp_rw [step]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum]
    simp only [hδ, rowCost]
    rw [mul_add]
    have hc : ∑ i, x i ^ 2 * (-l / 10) ^ 2 = ∑ i, l ^ 2 * x i ^ 2 / 100 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hc]
    have hcomb : (∑ i, l ^ 2 * x i ^ 2 / 100) - ∑ i, l ^ 2 * x i ^ 2 / 300
        = 1 / 100 * (2 / 3 * l ^ 2 * ∑ i, x i ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith [hcomb]

/-- The scalar collection step: the termwise combination of the spectral identities, the
degree-coupling bound and the odd-tail inequality yields the core inequality. -/
theorem third_harmonic_scalar {q M N : ℕ → ℝ} {m k X : ℝ} (hqs : Summable q)
    (hq : HasSum (fun j => (sphericalEigenvalue 6 j - 6) * q j) 1)
    (ha : HasSum (fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * M j) (-(0.3 * k)))
    (hb : HasSum (fun j => 13 * ((sphericalEigenvalue 6 j - 24) * M j)
      + 18 * ((cDegree j - 22) * N j)) (6 * k))
    (hM : M 1 = -(2 / 9 * m))
    (hQ : ∀ i : ℕ, M (2 * i + 5)
      ≤ 2 * ((2 * i + 5 : ℕ) : ℝ) / (2 * ((2 * i + 5 : ℕ) : ℝ) + 7) * q (2 * i + 5))
    (hq0 : ∀ j, 0 ≤ q j)
    (hT : -(13 * (X - 1) * ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * q (2 * i + 5))
      ≤ ∑' i : ℕ, (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * M (2 * i + 5))
        + 18 * ((cDegree (2 * i + 5) - 22) * N (2 * i + 5)))) :
    1.52 * m - 0.36 * k - 0.3
        - (0.10 + 0.13 * (X - 1))
          * (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * q (2 * i + 5))
        + (∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * q (2 * i)
          + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
              - 2.1)
            * M (2 * i)
          + 0.18 * (cDegree (2 * i) - 22) * N (2 * i)))
        + (11.7 * (6 / 13 * q 3 - M 3) - 3.96 * N 1) ≤ 0 := by
  -- Injections used to split off even and far-odd indices.
  have hinj2 : Function.Injective (fun i : ℕ => 2 * i) := by
    intro a b h; simp only at h; omega
  have hinj5 : Function.Injective (fun i : ℕ => 2 * i + 5) := by
    intro a b h; simp only at h; omega
  -- The even/far-odd split of a summable sequence.
  have tsum_split : ∀ (f : ℕ → ℝ), Summable f →
      ∑' j, f j = (∑' i, f (2 * i)) + (f 1 + f 3 + ∑' i, f (2 * i + 5)) := by
    intro f hf
    have he : Summable fun i => f (2 * i) := hf.comp_injective hinj2
    have ho : Summable fun i => f (2 * i + 1) :=
      hf.comp_injective (by intro a b h; simp only at h; omega)
    rw [← tsum_even_add_odd he ho]
    congr 1
    rw [← ho.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    exact tsum_congr fun i => by rw [show 2 * (i + 2) + 1 = 2 * i + 5 from by omega]
  -- Value equations from the three spectral identities.
  have e1 : sphericalEigenvalue 6 1 = 6 := by norm_num [sphericalEigenvalue]
  have e3 : sphericalEigenvalue 6 3 = 24 := by norm_num [sphericalEigenvalue]
  have c1 : cDegree 1 = 0 := by norm_num [cDegree]
  have c3 : cDegree 3 = 22 := by norm_num [cDegree]
  have fact1 : (∑' i, (sphericalEigenvalue 6 (2 * i) - 6) * q (2 * i)) + 18 * q 3
      + ∑' i, (sphericalEigenvalue 6 (2 * i + 5) - 6) * q (2 * i + 5) = 1 := by
    have hs := tsum_split (fun j => (sphericalEigenvalue 6 j - 6) * q j) hq.summable
    rw [hq.tsum_eq] at hs
    simp only [e1, e3] at hs
    linarith [hs]
  have fact2 : (∑' i, (0.4 * sphericalEigenvalue 6 (2 * i) + 2.1) * M (2 * i))
      + 4.5 * M 1 + 11.7 * M 3
      + ∑' i, (0.4 * sphericalEigenvalue 6 (2 * i + 5) + 2.1) * M (2 * i + 5) = -(0.3 * k) := by
    have hs := tsum_split (fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * M j) ha.summable
    rw [ha.tsum_eq] at hs
    simp only [e1, e3] at hs
    linarith [hs]
  have fact3 : (∑' i, (13 * ((sphericalEigenvalue 6 (2 * i) - 24) * M (2 * i))
        + 18 * ((cDegree (2 * i) - 22) * N (2 * i))))
      + (-234 * M 1 - 396 * N 1)
      + ∑' i, (13 * ((sphericalEigenvalue 6 (2 * i + 5) - 24) * M (2 * i + 5))
        + 18 * ((cDegree (2 * i + 5) - 22) * N (2 * i + 5))) = 6 * k := by
    have hs := tsum_split (fun j => 13 * ((sphericalEigenvalue 6 j - 24) * M j)
      + 18 * ((cDegree j - 22) * N j)) hb.summable
    rw [hb.tsum_eq] at hs
    simp only [e1, e3, c1, c3] at hs
    linarith [hs]
  -- Even summabilities.
  have hqe : Summable fun i => (sphericalEigenvalue 6 (2 * i) - 6) * q (2 * i) :=
    hq.summable.comp_injective hinj2
  have hae : Summable fun i => (0.4 * sphericalEigenvalue 6 (2 * i) + 2.1) * M (2 * i) :=
    ha.summable.comp_injective hinj2
  have hbe : Summable fun i => 13 * ((sphericalEigenvalue 6 (2 * i) - 24) * M (2 * i))
      + 18 * ((cDegree (2 * i) - 22) * N (2 * i)) := hb.summable.comp_injective hinj2
  -- The even sum of the claim recombines the even parts of the three identities.
  have fact6 : (∑' i, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * q (2 * i)
        + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1)
          * M (2 * i)
        + 0.18 * (cDegree (2 * i) - 22) * N (2 * i)))
      = 0.3 * (∑' i, (sphericalEigenvalue 6 (2 * i) - 6) * q (2 * i))
        + 0.01 * (∑' i, (13 * ((sphericalEigenvalue 6 (2 * i) - 24) * M (2 * i))
          + 18 * ((cDegree (2 * i) - 22) * N (2 * i))))
        - (∑' i, (0.4 * sphericalEigenvalue 6 (2 * i) + 2.1) * M (2 * i)) := by
    rw [← hqe.tsum_mul_left 0.3, ← hbe.tsum_mul_left 0.01,
      ← (hqe.mul_left _).tsum_add (hbe.mul_left _),
      ← Summable.tsum_sub ((hqe.mul_left _).add (hbe.mul_left _)) hae]
    exact tsum_congr fun i => by ring
  -- The degree-coupling bound on the far-odd part of the first identity.
  have hao5 : Summable fun i => (0.4 * sphericalEigenvalue 6 (2 * i + 5) + 2.1) * M (2 * i + 5) :=
    ha.summable.comp_injective hinj5
  have ho6 : Summable fun i => (sphericalEigenvalue 6 (2 * i + 5) - 6) * q (2 * i + 5) :=
    hq.summable.comp_injective hinj5
  have hq5 : Summable fun i => q (2 * i + 5) := hqs.comp_injective hinj5
  have h24 : Summable fun i => (sphericalEigenvalue 6 (2 * i + 5) - 24) * q (2 * i + 5) := by
    have hd : Summable fun i => (sphericalEigenvalue 6 (2 * i + 5) - 6) * q (2 * i + 5)
        - 18 * q (2 * i + 5) := ho6.sub (hq5.mul_left 18)
    exact hd.congr fun i => by ring
  have hbound : ∀ i, (0.4 * sphericalEigenvalue 6 (2 * i + 5) + 2.1) * M (2 * i + 5)
      ≤ 0.3 * (sphericalEigenvalue 6 (2 * i + 5) - 6) * q (2 * i + 5)
        + 0.1 * (sphericalEigenvalue 6 (2 * i + 5) - 24) * q (2 * i + 5) := by
    intro i
    have hr : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hlam : sphericalEigenvalue 6 (2 * i + 5) = (2 * (i : ℝ) + 5) * (2 * (i : ℝ) + 10) := by
      simp only [sphericalEigenvalue]; push_cast; ring
    have hQi := hQ i
    rw [show ((2 * i + 5 : ℕ) : ℝ) = 2 * (i : ℝ) + 5 from by push_cast; ring] at hQi
    have hpos : (0 : ℝ) ≤ 0.4 * sphericalEigenvalue 6 (2 * i + 5) + 2.1 := by
      rw [hlam]; nlinarith [hr]
    have hden : (2 * (2 * (i : ℝ) + 5) + 7) ≠ 0 := by positivity
    have hkey : (0.4 * sphericalEigenvalue 6 (2 * i + 5) + 2.1)
        * (2 * (2 * (i : ℝ) + 5) / (2 * (2 * (i : ℝ) + 5) + 7))
        = 0.2 * (2 * (i : ℝ) + 5) * (2 * (2 * (i : ℝ) + 5) + 3) := by
      rw [hlam]; field_simp; ring
    have hm1 : (0.4 * sphericalEigenvalue 6 (2 * i + 5) + 2.1) * M (2 * i + 5)
        ≤ 0.2 * (2 * (i : ℝ) + 5) * (2 * (2 * (i : ℝ) + 5) + 3) * q (2 * i + 5) := by
      calc (0.4 * sphericalEigenvalue 6 (2 * i + 5) + 2.1) * M (2 * i + 5)
          ≤ (0.4 * sphericalEigenvalue 6 (2 * i + 5) + 2.1)
            * (2 * (2 * (i : ℝ) + 5) / (2 * (2 * (i : ℝ) + 5) + 7) * q (2 * i + 5)) :=
            mul_le_mul_of_nonneg_left hQi hpos
        _ = 0.2 * (2 * (i : ℝ) + 5) * (2 * (2 * (i : ℝ) + 5) + 3) * q (2 * i + 5) := by
            rw [← mul_assoc, hkey]
    rw [hlam] at hm1 ⊢
    have hslack : 0.3 * ((2 * (i : ℝ) + 5) * (2 * (i : ℝ) + 10) - 6) * q (2 * i + 5)
        + 0.1 * ((2 * (i : ℝ) + 5) * (2 * (i : ℝ) + 10) - 24) * q (2 * i + 5)
        - 0.2 * (2 * (i : ℝ) + 5) * (2 * (2 * (i : ℝ) + 5) + 3) * q (2 * i + 5)
        = (2.8 * (i : ℝ) + 2.8) * q (2 * i + 5) := by ring
    linarith [hm1, hslack, mul_nonneg (hq0 (2 * i + 5))
      (show (0 : ℝ) ≤ 2.8 * (i : ℝ) + 2.8 by linarith [hr])]
  have hrhss : Summable fun i => 0.3 * (sphericalEigenvalue 6 (2 * i + 5) - 6) * q (2 * i + 5)
      + 0.1 * (sphericalEigenvalue 6 (2 * i + 5) - 24) * q (2 * i + 5) :=
    ((ho6.mul_left 0.3).add (h24.mul_left 0.1)).congr fun i => by ring
  have fact4 : (∑' i, (0.4 * sphericalEigenvalue 6 (2 * i + 5) + 2.1) * M (2 * i + 5))
      ≤ 0.3 * (∑' i, (sphericalEigenvalue 6 (2 * i + 5) - 6) * q (2 * i + 5))
        + 0.1 * (∑' i, (sphericalEigenvalue 6 (2 * i + 5) - 24) * q (2 * i + 5)) := by
    refine le_trans (hao5.tsum_le_tsum hbound hrhss) (le_of_eq ?_)
    rw [← ho6.tsum_mul_left 0.3, ← h24.tsum_mul_left 0.1,
      ← Summable.tsum_add (ho6.mul_left 0.3) (h24.mul_left 0.1)]
    exact tsum_congr fun i => by ring
  -- Assemble.
  rw [fact6]
  nlinarith [fact1, fact2, fact3, fact4, hT, hM]

end HarmonicMap
