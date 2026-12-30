module

public import HarmonicMap.Defs.SelfFinalPoly
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation of the polynomials in the last finite check

III.8.6 of `main.tex`: the sum, the difference and the product of two polynomials have the expected
values, and on a rectangle the value is the average of the Bernstein coefficients in degree
`(4, 2)`.
-/

@[expose] public section

namespace HarmonicMap

/-- Value of a row at `x`. -/
def rowEval (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: a => c + x * rowEval x a

/-- Value of a list of rows at `(x, y)`. -/
def rowsEval (x y : ℝ) : List (List ℚ) → ℝ
  | [] => 0
  | r :: a => rowEval x r + y * rowsEval x y a

/-- Value of a polynomial at `(x, y)`. -/
def PairPoly.eval (x y : ℝ) (q : PairPoly) : ℝ := rowsEval x y q.rows

theorem rowEval_add (x : ℝ) : ∀ a b, rowEval x (rowAdd a b) = rowEval x a + rowEval x b
  | [], b => by simp [rowAdd, rowEval]
  | c :: a, [] => by simp [rowAdd, rowEval]
  | c :: a, d :: b => by
    simp only [rowAdd, rowEval, rowEval_add x a b]
    push_cast
    ring

theorem rowEval_smul (x : ℝ) (c : ℚ) : ∀ a, rowEval x (rowSmul c a) = c * rowEval x a
  | [] => by simp [rowSmul, rowEval]
  | d :: a => by
    simp only [rowSmul, rowEval, rowEval_smul x c a]
    push_cast
    ring

theorem rowEval_mul (x : ℝ) : ∀ a b, rowEval x (rowMul a b) = rowEval x a * rowEval x b
  | [], b => by simp [rowMul, rowEval]
  | c :: a, b => by
    simp only [rowMul, rowEval, rowEval_add, rowEval_smul, rowEval_mul x a b]
    push_cast
    ring

theorem rowsEval_add (x y : ℝ) :
    ∀ a b, rowsEval x y (rowsAdd a b) = rowsEval x y a + rowsEval x y b
  | [], b => by simp [rowsAdd, rowsEval]
  | c :: a, [] => by simp [rowsAdd, rowsEval]
  | c :: a, d :: b => by
    simp only [rowsAdd, rowsEval, rowEval_add, rowsEval_add x y a b]
    ring

theorem rowsEval_smul (x y : ℝ) (r : List ℚ) :
    ∀ a, rowsEval x y (rowsSmul r a) = rowEval x r * rowsEval x y a
  | [] => by simp [rowsSmul, rowsEval]
  | d :: a => by
    simp only [rowsSmul, rowsEval, rowEval_mul, rowsEval_smul x y r a]
    ring

theorem rowsEval_mul (x y : ℝ) :
    ∀ a b, rowsEval x y (rowsMul a b) = rowsEval x y a * rowsEval x y b
  | [], b => by simp [rowsMul, rowsEval]
  | c :: a, b => by
    simp only [rowsMul, rowsEval, rowsEval_add, rowsEval_smul, rowsEval_mul x y a b, rowEval]
    ring

namespace PairPoly

variable (x y : ℝ) (a b : PairPoly)

theorem eval_add : (a + b).eval x y = a.eval x y + b.eval x y := rowsEval_add x y _ _

theorem eval_mul : (a * b).eval x y = a.eval x y * b.eval x y := rowsEval_mul x y _ _

theorem eval_sub : (a - b).eval x y = a.eval x y - b.eval x y := by
  change rowsEval x y (rowsAdd a.rows (rowsSmul [-1] b.rows)) = _
  rw [rowsEval_add, rowsEval_smul]
  simp only [rowEval, eval]
  push_cast
  ring

theorem eval_const (c : ℚ) : (const c).eval x y = c := by
  simp [const, eval, rowsEval, rowEval]

theorem eval_varP : varP.eval x y = x := by
  simp [varP, eval, rowsEval, rowEval]

theorem eval_varG : varG.eval x y = y := by
  simp [varG, eval, rowsEval, rowEval]

end PairPoly

/-- The average of the values `F i j` with the Bernstein weights of degree `(4, 2)`; `u, v` and
`w, z` are the barycentric coordinates in the two intervals. -/
def bernSum (u v w z : ℝ) (F : ℕ → ℕ → ℝ) : ℝ :=
  let S := fun j => u ^ 4 * F 0 j + 4 * u ^ 3 * v * F 1 j + 6 * u ^ 2 * v ^ 2 * F 2 j +
    4 * u * v ^ 3 * F 3 j + v ^ 4 * F 4 j
  w ^ 2 * S 0 + 2 * w * z * S 1 + z ^ 2 * S 2

/-- The average is positive if all values at the indices are positive. -/
theorem bernSum_pos {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (huv : u + v = 1) (hwz : w + z = 1) {F : ℕ → ℕ → ℝ} (hF : ∀ i < 5, ∀ j < 3, 0 < F i j) :
    0 < bernSum u v w z F := by
  have hS (j : ℕ) (hj : j < 3) : 0 < u ^ 4 * F 0 j + 4 * u ^ 3 * v * F 1 j +
      6 * u ^ 2 * v ^ 2 * F 2 j + 4 * u * v ^ 3 * F 3 j + v ^ 4 * F 4 j := by
    have h₀ := hF 0 (by norm_num) j hj
    have h₁ := hF 1 (by norm_num) j hj
    have h₂ := hF 2 (by norm_num) j hj
    have h₃ := hF 3 (by norm_num) j hj
    have h₄ := hF 4 (by norm_num) j hj
    rcases hu.eq_or_lt with h | h
    · have hv₁ : v = 1 := by linarith only [huv, h]
      rw [← h, hv₁]
      linarith only [h₄]
    · have := mul_pos (pow_pos h 4) h₀
      positivity
  have h₀ := hS 0 (by norm_num)
  have h₁ := hS 1 (by norm_num)
  have h₂ := hS 2 (by norm_num)
  unfold bernSum
  dsimp only
  rcases hw.eq_or_lt with h | h
  · have hz₁ : z = 1 := by linarith only [hwz, h]
    rw [← h, hz₁]
    linarith only [h₂]
  · have := mul_pos (pow_pos h 2) h₀
    positivity

/-- The average is nonnegative if all values at the indices are nonnegative. -/
theorem bernSum_nonneg {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    {F : ℕ → ℕ → ℝ} (hF : ∀ i < 5, ∀ j < 3, 0 ≤ F i j) : 0 ≤ bernSum u v w z F := by
  have hS (j : ℕ) (hj : j < 3) : 0 ≤ u ^ 4 * F 0 j + 4 * u ^ 3 * v * F 1 j +
      6 * u ^ 2 * v ^ 2 * F 2 j + 4 * u * v ^ 3 * F 3 j + v ^ 4 * F 4 j := by
    have h₀ := hF 0 (by norm_num) j hj
    have h₁ := hF 1 (by norm_num) j hj
    have h₂ := hF 2 (by norm_num) j hj
    have h₃ := hF 3 (by norm_num) j hj
    have h₄ := hF 4 (by norm_num) j hj
    positivity
  have h₀ := hS 0 (by norm_num)
  have h₁ := hS 1 (by norm_num)
  have h₂ := hS 2 (by norm_num)
  unfold bernSum
  positivity

theorem bernSum_add (u v w z : ℝ) (F G : ℕ → ℕ → ℝ) :
    bernSum u v w z (fun i j => F i j + G i j) = bernSum u v w z F + bernSum u v w z G := by
  unfold bernSum; ring

theorem bernSum_sub (u v w z : ℝ) (F G : ℕ → ℕ → ℝ) :
    bernSum u v w z (fun i j => F i j - G i j) = bernSum u v w z F - bernSum u v w z G := by
  unfold bernSum; ring

theorem bernSum_mul (u v w z : ℝ) (F : ℕ → ℕ → ℝ) (c : ℝ) :
    bernSum u v w z (fun i j => F i j * c) = bernSum u v w z F * c := by
  unfold bernSum; ring

theorem bernSum_const (u w c : ℝ) : bernSum u (1 - u) w (1 - w) (fun _ _ => c) = c := by
  unfold bernSum; ring

/-- The value of a row of length at most five in terms of its Bernstein coefficients. -/
theorem rowEval_bern (a b : ℚ) (u : ℝ) :
    ∀ r : List ℚ, r.length ≤ 5 → rowEval (u * a + (1 - u) * b) r =
      u ^ 4 * (rowDot (bernFour a b 0) r : ℝ) +
        4 * u ^ 3 * (1 - u) * (rowDot (bernFour a b 1) r : ℝ) +
        6 * u ^ 2 * (1 - u) ^ 2 * (rowDot (bernFour a b 2) r : ℝ) +
        4 * u * (1 - u) ^ 3 * (rowDot (bernFour a b 3) r : ℝ) +
        (1 - u) ^ 4 * (rowDot (bernFour a b 4) r : ℝ)
  | [], _ => by simp [rowEval, rowDot, bernFour]
  | [c₀], _ => by
    simp only [rowEval, rowDot, bernFour]; push_cast; ring
  | [c₀, c₁], _ => by
    simp only [rowEval, rowDot, bernFour]; push_cast; ring
  | [c₀, c₁, c₂], _ => by
    simp only [rowEval, rowDot, bernFour]; push_cast; ring
  | [c₀, c₁, c₂, c₃], _ => by
    simp only [rowEval, rowDot, bernFour]; push_cast; ring
  | [c₀, c₁, c₂, c₃, c₄], _ => by
    simp only [rowEval, rowDot, bernFour]; push_cast; ring
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

/-- The value of a polynomial of degree at most `(4, 2)` on a rectangle is the average of its
Bernstein coefficients. -/
theorem PairPoly.eval_bern (a b c d : ℚ) (u w : ℝ) (q : PairPoly) (hq : q.degOk = true) :
    q.eval (u * a + (1 - u) * b) (w * c + (1 - w) * d) = bernSum u (1 - u) w (1 - w)
      (fun i j => (rowsDot (bernFour a b i) (bernTwo c d j) q.rows : ℝ)) := by
  obtain ⟨q⟩ := q
  rw [PairPoly.degOk, Bool.and_eq_true, List.all_eq_true] at hq
  obtain ⟨hl, hr⟩ := hq
  have hl' := Nat.le_of_ble_eq_true hl
  have hr' (r : List ℚ) (h : r ∈ q) : r.length ≤ 5 := Nat.le_of_ble_eq_true (hr r h)
  unfold PairPoly.eval bernSum
  dsimp only at hl' ⊢
  match q, hl', hr' with
  | [], _, _ => simp [rowsEval, rowsDot, bernTwo]
  | [r₀], _, h =>
    simp only [rowsEval, rowsDot, bernTwo, rowEval_bern a b u r₀ (h r₀ (by simp))]
    push_cast; ring
  | [r₀, r₁], _, h =>
    simp only [rowsEval, rowsDot, bernTwo, rowEval_bern a b u r₀ (h r₀ (by simp)),
      rowEval_bern a b u r₁ (h r₁ (by simp))]
    push_cast; ring
  | [r₀, r₁, r₂], _, h =>
    simp only [rowsEval, rowsDot, bernTwo, rowEval_bern a b u r₀ (h r₀ (by simp)),
      rowEval_bern a b u r₁ (h r₁ (by simp)), rowEval_bern a b u r₂ (h r₂ (by simp))]
    push_cast; ring
  | _ :: _ :: _ :: _ :: _, hl, _ => simp only [List.length_cons] at hl; omega

end HarmonicMap
