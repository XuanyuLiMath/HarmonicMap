module

public import HarmonicMap.Analysis.EvenAbsorption
public import HarmonicMap.SixSphere.ReductionCoeffs

/-!
# II.4: the even-degree absorption and the two assembled rows

`main.tex` lines 1719–1724 and 1782–1833. The sum over the even degrees `j ≥ 4` of (E.12) is
bounded below by absorbing each off-diagonal pairing `A_j N_j` into its two neighbouring diagonal
terms (telescoping absorption, `EvenAbsorption`). `even_degrees_ge` is this bound for a general
test; `rowOne_ge` and `rowTwo_ge` assemble the whole comparison sum for the two rows of constants
(`β = 3/10` and `β = 2/5`), giving the reduced lower bound that the scalar certificates
then exclude.
-/

@[expose] public section

namespace HarmonicMap

open scoped Topology

/-- The pointwise even-degree defect `L₂` of (E.27). -/
noncomputable def rowDefect (K : Comparison) : ℝ :=
  0.098 * spread K.D.x + 0.036 + (0.146 + 0.056 * (K.D.x 0 - 2)) * K.D.θ

/-- `L₂ ≥ 0`. -/
theorem rowDefect_nonneg {K : Comparison} (h : K.D.Coupled) (hd : 0 ≤ spread K.D.x) :
    0 ≤ rowDefect K := by
  have hX := h.X_nonneg
  have hθ := h.θ_nonneg
  have : 0 ≤ (0.146 + 0.056 * (K.D.x 0 - 2)) * K.D.θ := mul_nonneg (by linarith) hθ
  simp only [rowDefect]; linarith

/-- The spherical eigenvalue `λ_j = j (j + 5)` on `S⁶` is nonnegative. -/
theorem eig6_nonneg (j : ℕ) : 0 ≤ sphericalEigenvalue 6 j := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
  simp only [sphericalEigenvalue]; push_cast; nlinarith [hj]

/-- The spherical eigenvalue `λ_j` on `S⁶` is monotone in the degree. -/
theorem eig6_mono {i j : ℕ} (hij : i ≤ j) :
    sphericalEigenvalue 6 i ≤ sphericalEigenvalue 6 j := by
  have hc : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hi : (0 : ℝ) ≤ (i : ℝ) := by positivity
  simp only [sphericalEigenvalue]; push_cast; nlinarith [hc, hi]

/-- The even degrees in the reduced comparison: the mixed terms are absorbed into the neighbouring
degrees, with the weights `κ₄, p₄, p₆, ρ₆, r` (`main.tex` lines 1782–1833). -/
theorem even_degrees_ge {K : Comparison} (h : K.D.Coupled) (hd : 0 ≤ spread K.D.x)
    {κ₄ p₄ p₆ ρ₆ r M M' : ℝ} (hκ : 0 ≤ κ₄) (hp : 0 ≤ p₄) (hp' : 0 ≤ p₆) (hρ : 0 ≤ ρ₆)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hV : 0 ≤ K.Vc)
    (a2 : K.A 2 ^ 2 ≤ 4 * r * κ₄) (a4 : (K.A 4 * K.D.x 0 / 8) ^ 2 ≤ p₄ * p₆)
    (a6 : (K.A 6 * K.D.x 0 / 8) ^ 2 ≤ ρ₆)
    (a8 : ∀ j, 8 ≤ j → (K.A j * K.D.x 0 / 8) ^ 2 ≤ (0.07 * sphericalEigenvalue 6 j) ^ 2)
    (q4 : κ₄ + p₄ ≤ K.Q 4 - K.Vc) (q6 : 1 + p₆ ≤ K.Q 6 - K.Vc)
    (q8 : 0.07 * 104 + ρ₆ ≤ K.Q 8 - K.Vc)
    (q10 : ∀ j, 10 ≤ j → 0.14 * sphericalEigenvalue 6 j ≤ K.Q j - K.Vc)
    (hA : ∀ j, 2 ≤ j → |K.A j| ≤ M * sphericalEigenvalue 6 j)
    (hQ : ∀ j, 4 ≤ j → K.Q j ≤ M' * sphericalEigenvalue 6 j) :
    -(r * rowDefect K * K.D.q 2) ≤ (∑' i : ℕ, K.Q (2 * i + 4) * K.D.q (2 * i + 4))
      - K.Vc * K.D.U + ∑' i : ℕ, K.A (2 * i + 2) * K.D.N (2 * i + 2) := by
  classical
  have hL₂0 : 0 ≤ rowDefect K := rowDefect_nonneg h hd
  have hX0 : 0 ≤ K.D.x 0 := h.X_nonneg
  have hq : ∀ j, 0 ≤ K.D.q j := h.q_nonneg
  have hlam8 : sphericalEigenvalue 6 8 = 104 := by simp only [sphericalEigenvalue]; norm_num
  have hlam4 : sphericalEigenvalue 6 4 = 36 := by simp only [sphericalEigenvalue]; norm_num
  -- squared off-diagonal bound from (E.PL)
  have hNsq : ∀ j, 2 ≤ j →
      K.D.N j ^ 2 ≤ K.D.x 0 ^ 2 / 16 * (K.D.q j * K.D.q (j + 2)) := by
    intro j hj
    have hb := h.N_le j hj
    have h1 : K.D.N j ^ 2 ≤ (K.D.x 0 / 4 * √(K.D.q j * K.D.q (j + 2))) ^ 2 := by
      rw [← sq_abs (K.D.N j)]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2 : (K.D.x 0 / 4 * √(K.D.q j * K.D.q (j + 2))) ^ 2
        = K.D.x 0 ^ 2 / 16 * (K.D.q j * K.D.q (j + 2)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq j) (hq (j + 2)))]; ring
    linarith [h1, h2.le, h2.ge]
  set L₂ := rowDefect K with hL₂def
  -- weight functions (transparent `let`)
  let u : ℕ → ℝ := fun n => match n with
    | 0 => r * L₂ | 1 => p₄ | 2 => 1 | (m + 3) => 0.07 * sphericalEigenvalue 6 (2 * (m + 3) + 2)
  let v : ℕ → ℝ := fun n => match n with
    | 0 => κ₄ | 1 => p₆ | 2 => ρ₆ | (m + 3) => 0.07 * sphericalEigenvalue 6 (2 * (m + 3) + 2)
  set q0 : ℕ → ℝ := fun i => K.D.q (2 * i + 2) with hq0def
  set f : ℕ → ℝ := fun i => (K.Q (2 * i + 4) - K.Vc) * K.D.q (2 * i + 4) with hfdef
  set g : ℕ → ℝ := fun i => K.A (2 * i + 2) * K.D.N (2 * i + 2) with hgdef
  have hq0e : ∀ i, q0 i = K.D.q (2 * i + 2) := fun i => by rw [hq0def]
  -- weight nonnegativity
  have hunn : ∀ n, 0 ≤ u n := by
    intro n
    match n with
    | 0 => exact mul_nonneg hr hL₂0
    | 1 => exact hp
    | 2 => norm_num
    | (m + 3) => exact mul_nonneg (by norm_num) (eig6_nonneg _)
  have hvnn : ∀ n, 0 ≤ v n := by
    intro n
    match n with
    | 0 => exact hκ
    | 1 => exact hp'
    | 2 => exact hρ
    | (m + 3) => exact mul_nonneg (by norm_num) (eig6_nonneg _)
  -- h0
  have h0 : u 0 * q0 0 ≤ r * L₂ * K.D.q 2 := le_of_eq (by rw [hq0e])
  -- hu
  have huu : ∀ i, 0 ≤ u i * q0 i := fun i => mul_nonneg (hunn i) (by rw [hq0e]; exact hq _)
  -- weight sum vs Q - Vc
  have hUV : ∀ i, u (i + 1) + v i ≤ K.Q (2 * i + 4) - K.Vc := by
    intro i
    match i with
    | 0 => change p₄ + κ₄ ≤ K.Q 4 - K.Vc; linarith [q4]
    | 1 => change (1 : ℝ) + p₆ ≤ K.Q 6 - K.Vc; linarith [q6]
    | 2 =>
      change 0.07 * sphericalEigenvalue 6 8 + ρ₆ ≤ K.Q 8 - K.Vc
      rw [hlam8]; linarith [q8]
    | (m + 3) =>
      change 0.07 * sphericalEigenvalue 6 (2 * (m + 4) + 2)
        + 0.07 * sphericalEigenvalue 6 (2 * (m + 3) + 2) ≤ K.Q (2 * (m + 3) + 4) - K.Vc
      have e1 : 2 * (m + 4) + 2 = 2 * (m + 3) + 4 := by ring
      rw [e1]
      linarith [q10 (2 * (m + 3) + 4) (by omega),
        eig6_mono (show 2 * (m + 3) + 2 ≤ 2 * (m + 3) + 4 by omega)]
  have hf : ∀ i, (u (i + 1) + v i) * q0 (i + 1) ≤ f i := by
    intro i
    rw [hq0e, hfdef]
    exact mul_le_mul_of_nonneg_right (hUV i) (hq _)
  -- pairing bounds
  have hg : ∀ i, -(u i * q0 i + v i * q0 (i + 1)) ≤ g i := by
    intro i
    rw [hq0e, hq0e, hgdef]
    match i with
    | 0 =>
      change -(r * L₂ * K.D.q 2 + κ₄ * K.D.q 4) ≤ K.A 2 * K.D.N 2
      refine pairing_ge (L := L₂) (hq 2) (hq 4) (mul_nonneg hr hL₂0) hκ ?_ ?_
      · have hn2 := h.N_two; rw [hL₂def]; simp only [rowDefect]; nlinarith [hn2]
      · nlinarith [mul_le_mul_of_nonneg_right a2 hL₂0]
    | 1 =>
      change -(p₄ * K.D.q 4 + p₆ * K.D.q 6) ≤ K.A 4 * K.D.N 4
      refine pairing_ge (L := K.D.x 0 ^ 2 / 16) (hq 4) (hq 6) hp hp' ?_ ?_
      · have := hNsq 4 (by norm_num); rwa [show (4 : ℕ) + 2 = 6 from rfl] at this
      · nlinarith [a4]
    | 2 =>
      change -(1 * K.D.q 6 + ρ₆ * K.D.q 8) ≤ K.A 6 * K.D.N 6
      refine pairing_ge (L := K.D.x 0 ^ 2 / 16) (hq 6) (hq 8) (by norm_num) hρ ?_ ?_
      · have := hNsq 6 (by norm_num); rwa [show (6 : ℕ) + 2 = 8 from rfl] at this
      · nlinarith [a6]
    | (m + 3) =>
      change -(0.07 * sphericalEigenvalue 6 (2 * (m + 3) + 2) * K.D.q (2 * (m + 3) + 2)
          + 0.07 * sphericalEigenvalue 6 (2 * (m + 3) + 2) * K.D.q (2 * (m + 3) + 4))
        ≤ K.A (2 * (m + 3) + 2) * K.D.N (2 * (m + 3) + 2)
      have hj8 : 8 ≤ 2 * (m + 3) + 2 := by omega
      have hNm := hNsq (2 * (m + 3) + 2) (by omega)
      have ha8 := a8 (2 * (m + 3) + 2) hj8
      rw [show 2 * (m + 3) + 2 + 2 = 2 * (m + 3) + 4 from by omega] at hNm
      refine pairing_ge (L := K.D.x 0 ^ 2 / 16) (hq _) (hq _)
        (mul_nonneg (by norm_num) (eig6_nonneg _))
        (mul_nonneg (by norm_num) (eig6_nonneg _)) hNm ?_
      nlinarith [ha8]
  -- summability
  have sqeven : Summable fun i : ℕ => K.D.q (2 * i + 4) := by
    have hc1 : ∀ i : ℕ, |(1 : ℝ)| ≤ 1 * sphericalEigenvalue 6 (2 * i + 4) := fun i => by
      rw [abs_one, one_mul]
      nlinarith [eig6_mono (show 4 ≤ 2 * i + 4 by omega), hlam4]
    have hsm := summable_even_mul (q := K.D.q) (c := fun _ => (1 : ℝ)) hq h.summable (M := 1)
      (n := 4) hc1
    simpa using hsm
  have hQVc : ∀ i : ℕ, 0 ≤ K.Q (2 * i + 4) - K.Vc
      ∧ K.Q (2 * i + 4) - K.Vc ≤ M' * sphericalEigenvalue 6 (2 * i + 4) := by
    intro i
    refine ⟨?_, by linarith [hQ (2 * i + 4) (by omega), hV]⟩
    match i with
    | 0 => change 0 ≤ K.Q 4 - K.Vc; linarith [q4, hκ, hp]
    | 1 => change 0 ≤ K.Q 6 - K.Vc; linarith [q6, hp']
    | 2 => change 0 ≤ K.Q 8 - K.Vc; linarith [q8, hρ]
    | (m + 3) =>
      change 0 ≤ K.Q (2 * (m + 3) + 4) - K.Vc
      have hnn : (0 : ℝ) ≤ 0.14 * sphericalEigenvalue 6 (2 * (m + 3) + 4) :=
        mul_nonneg (by norm_num) (eig6_nonneg _)
      linarith [q10 (2 * (m + 3) + 4) (by omega)]
  have sf : Summable f := by
    simp only [hfdef]
    exact summable_even_mul (q := K.D.q) (c := fun j => K.Q j - K.Vc) hq h.summable (M := M')
      (n := 4)
      (fun i => abs_le.mpr ⟨by linarith [(hQVc i).1, (hQVc i).2], (hQVc i).2⟩)
  have sg : Summable g := by
    simp only [hgdef]
    exact summable_even_pair h.X_nonneg hq h.summable h.N_le hA hM
  -- telescoping absorption
  have hmain : 0 ≤ r * L₂ * K.D.q 2 + ∑' i, f i + ∑' i, g i :=
    tsum_absorb (c := r * L₂ * K.D.q 2) h0 hf hg huu sf sg
  -- rewrite ∑' f
  have hUeq : K.D.U = ∑' i, K.D.q (2 * i + 4) := rfl
  have sb : Summable (fun i => K.Vc * K.D.q (2 * i + 4)) := sqeven.mul_left K.Vc
  have sa : Summable (fun i => K.Q (2 * i + 4) * K.D.q (2 * i + 4)) := by
    refine (sf.add sb).congr (fun i => ?_)
    simp only [hfdef]; ring
  have hfsum : ∑' i, f i
      = (∑' i, K.Q (2 * i + 4) * K.D.q (2 * i + 4)) - K.Vc * K.D.U := by
    have hsub : ∑' i, f i
        = ∑' i, (K.Q (2 * i + 4) * K.D.q (2 * i + 4) - K.Vc * K.D.q (2 * i + 4)) := by
      apply tsum_congr; intro i; simp only [hfdef]; ring
    rw [hsub, Summable.tsum_sub sa sb, tsum_mul_left, hUeq]
  rw [hfsum] at hmain
  linarith [hmain]

/-- Crude eigenvalue bound for the off-diagonal coefficient `A_j = .18 j² + 1.26 j - a₀`
(`main.tex` line 1721): `|A_j| ≤ 40 λ_j` for `j ≥ 2`. -/
theorem rowA_abs {a0 : ℝ} (ha : 14 ≤ a0) (ha' : a0 ≤ 30) {j : ℕ} (hj : 2 ≤ j) :
    |0.18 * (j : ℝ) ^ 2 + 1.26 * j - a0| ≤ 40 * sphericalEigenvalue 6 j := by
  have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlam : sphericalEigenvalue 6 j = (j : ℝ) * ((j : ℝ) + 5) := by
    simp only [sphericalEigenvalue]; push_cast; ring
  rw [hlam, abs_le]
  refine ⟨?_, ?_⟩ <;> nlinarith [hjr, sq_nonneg ((j : ℝ) - 2)]

/-- Tight tail bound `(A_j X / 8)² ≤ (.07 λ_j)²` for `j ≥ 8`, `X² ≤ 6.76`, from `|A_j| ≤ .2 λ_j`
(`main.tex` lines 1719–1724). -/
theorem rowA_tail {a0 X : ℝ} (ha : 20 ≤ a0) (ha' : a0 ≤ 30) (hX2 : X ^ 2 ≤ 6.76)
    {j : ℕ} (hj : 8 ≤ j) :
    ((0.18 * (j : ℝ) ^ 2 + 1.26 * j - a0) * X / 8) ^ 2 ≤ (0.07 * sphericalEigenvalue 6 j) ^ 2 := by
  have hjr : (8 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlam : sphericalEigenvalue 6 j = (j : ℝ) * ((j : ℝ) + 5) := by
    simp only [sphericalEigenvalue]; push_cast; ring
  rw [hlam]
  have hup : 0.18 * (j : ℝ) ^ 2 + 1.26 * j - a0 ≤ 0.2 * ((j : ℝ) * ((j : ℝ) + 5)) := by
    nlinarith [hjr, sq_nonneg ((j : ℝ) - 6.5)]
  have hlo : -(0.2 * ((j : ℝ) * ((j : ℝ) + 5))) ≤ 0.18 * (j : ℝ) ^ 2 + 1.26 * j - a0 := by
    nlinarith [hjr, mul_nonneg (show (0 : ℝ) ≤ (j : ℝ) - 8 by linarith)
      (show (0 : ℝ) ≤ (j : ℝ) by positivity)]
  have hAsq : (0.18 * (j : ℝ) ^ 2 + 1.26 * j - a0) ^ 2 ≤ (0.2 * ((j : ℝ) * ((j : ℝ) + 5))) ^ 2 :=
    sq_le_sq' hlo hup
  have hprod : (0.18 * (j : ℝ) ^ 2 + 1.26 * j - a0) ^ 2 * X ^ 2
      ≤ (0.2 * ((j : ℝ) * ((j : ℝ) + 5))) ^ 2 * 6.76 :=
    mul_le_mul hAsq hX2 (sq_nonneg X) (by positivity)
  nlinarith [hprod, sq_nonneg ((j : ℝ) * ((j : ℝ) + 5))]

end HarmonicMap
