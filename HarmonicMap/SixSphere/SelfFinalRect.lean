module

public import HarmonicMap.Defs.SelfFinalTable
public import HarmonicMap.Defs.SelfFE
public import HarmonicMap.SixSphere.SelfFinalEval
public import HarmonicMap.SixSphere.SelfFinalIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of the tests at one index

III.8.6 of `main.tex`: the form in (8.11) plus `k B₁`, with the inverse costs written through dual
variables, is linear in the data (8.15), and it is positive at an index if `finalSign` succeeds
there.
-/

public section

namespace HarmonicMap

/-- The form is linear in the data, so it is the average of its values at the indices. -/
theorem finalForm_bern (u r x z σ U V e₁ e₂ e₃ : ℝ) (g h Z T s w S A B C : ℕ → ℕ → ℝ) :
    let m := bernSum u (1 - u) r (1 - r)
    finalForm x z σ U V e₁ e₂ e₃ (m g) (m h) (m Z) (m T) (m s) (m w) (m S) (m A) (m B) (m C) =
      m (fun i j => finalForm x z σ U V e₁ e₂ e₃ (g i j) (h i j) (Z i j) (T i j) (s i j) (w i j)
        (S i j) (A i j) (B i j) (C i j)) := by
  intro m
  simp only [finalForm, m, bernSum_add, bernSum_sub, bernSum_mul, bernSum_const]

/-- The real form of the test at one index. -/
theorem finalSign_sound {p g Z T s w E A B C σ : ℚ} (h : finalSign p g Z T s w E A B C σ = true)
    (hZ : 0 < Z) (hT : 0 ≤ T) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (hd : 3266 / 100 * (3266 / 100) < (Z + 2287 / 100) * (Z + 464 / 10 + 712 / 100 * s)) {S : ℚ}
    (hE : E = finalE g Z T S) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : 20 * x ^ 2 + 280 * z ^ 2 = 1) (U V e₁ e₂ e₃ : ℝ) :
    0 < finalForm x z σ U V e₁ e₂ e₃ g ((p : ℝ) * g) Z T s w S A B C := by
  rw [finalSign, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
  simp only [finalQ] at h
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hT' : (0 : ℝ) ≤ T := by exact_mod_cast hT
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have hg' : (0 : ℝ) ≤ g := by exact_mod_cast hg
  have hd' : (0 : ℝ) < ((Z : ℝ) + 2287 / 100) * (Z + 464 / 10 + 712 / 100 * s) -
      3266 / 100 * (3266 / 100) := by
    have h₀ := (Rat.cast_lt (K := ℝ)).mpr hd
    push_cast at h₀
    exact sub_pos.mpr h₀
  have h₁ := self_final_dual_one (b := 1448 / 1000 * (T : ℝ) + 187 / 1000 * g)
    (show (0 : ℝ) < Z + 3872 / 100 * T by positivity) e₁
  have h₂ := self_final_dual_one (b := 134 / 1000 * (g : ℝ))
    (show (0 : ℝ) < 185 / 10 + 3872 / 100 * g by positivity) e₂
  have h₃ := self_final_dual_one (b := (S : ℝ))
    (show (0 : ℝ) < 4725 / 100 + 1168 / 100 * g by positivity) e₃
  have he : ((1448 / 1000 * (T : ℝ) + 187 / 1000 * g) * e₁ - (Z + 3872 / 100 * T) * e₁ ^ 2) +
      (134 / 1000 * (g : ℝ) * e₂ - (185 / 10 + 3872 / 100 * g) * e₂ ^ 2) +
      (S * e₃ - (4725 / 100 + 1168 / 100 * g) * e₃ ^ 2) ≤ (E : ℝ) := by
    refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
    rw [hE, finalE]
    push_cast
    ring
  have key := self_final_index (D := (Z : ℝ) + 464 / 10 + 712 / 100 * s) (M := Z + 2287 / 100)
    (q := 3266 / 100) (A := A) (B := B) (C := C) (E := E) (U := U) (V := V)
    (a₀ := 20 * (102 / 1000 * (T : ℝ) - 116 / 1000 * w + 8 / 1000) + g * (311 / 10 + 55 / 10 * p))
    (a₁ := 20 * (112 / 100 * (T : ℝ)) + g * (11 / 10 * p - 23 / 10))
    (b₀ := (g : ℝ) * (44 / 10 + 152 / 10 * p - 625 / 10 * σ))
    (b₁ := (g : ℝ) * (28 / 10 + 33 / 10 * p - 125 / 10 * σ))
    (c₀ := 280 * (102 / 1000 * (T : ℝ) - 116 / 1000 * w + 8 / 1000) + 26 * g)
    (c₁ := 280 * (112 / 100 * (T : ℝ)) + 5 * g) hx hz hxz (by positivity) hd' he
    (by have h₀ := (Rat.cast_lt (K := ℝ)).mpr h.1; push_cast at h₀; exact h₀)
    (h.2.imp
      (fun h => ⟨by have h₀ := (Rat.cast_le (K := ℝ)).mpr h.1; push_cast at h₀; exact h₀,
        by have h₀ := (Rat.cast_le (K := ℝ)).mpr h.2; push_cast at h₀; exact h₀⟩)
      (fun h => by have h₀ := (Rat.cast_le (K := ℝ)).mpr h; push_cast at h₀; exact h₀))
  refine key.trans_eq ?_
  unfold finalForm
  linear_combination ((102 / 1000 * (T : ℝ) - 116 / 1000 * w + 8 / 1000) * U +
    112 / 100 * (T : ℝ) * V) * (-hxz)

/-- The product of the values of `p` and `g` at an index is the value of their product. -/
theorem rowsDot_mul (a b c d : ℚ) (i j : ℕ) :
    rowsDot (bernFour a b i) (bernTwo c d j) (PairPoly.varP * PairPoly.varG).rows =
      rowsDot (bernFour a b i) (bernTwo c d j) PairPoly.varP.rows *
        rowsDot (bernFour a b i) (bernTwo c d j) PairPoly.varG.rows := by
  have hm : (PairPoly.varP * PairPoly.varG).rows = [[0, 0], [0, 1]] := by
    change rowsMul [[0, 1]] [[], [1]] = _
    norm_num [rowsMul, rowsSmul, rowsAdd, rowMul, rowSmul, rowAdd]
  rw [hm]
  have hP : ∃ y t, bernFour a b i = 1 :: y :: t := by
    match i with
    | 0 | 1 | 2 | 3 | _ + 4 => exact ⟨_, _, rfl⟩
  have hG : ∃ y t, bernTwo c d j = 1 :: y :: t := by
    match j with
    | 0 | 1 | _ + 2 => exact ⟨_, _, rfl⟩
  obtain ⟨y, t, hy⟩ := hP
  obtain ⟨y', t', hy'⟩ := hG
  rw [hy, hy']
  simp [PairPoly.varP, PairPoly.varG, rowsDot, rowDot]

/-- The test of the chord at one value. -/
theorem finalChord_sound {X : FinalBox} {z : ℚ} (h : finalChord X z = true) :
    (X.f₀ : ℝ) + X.f₁ * z ≤ 65 * (z - 1 / 100) - 154 / 100 ∧
      (X.f₀ : ℝ) + X.f₁ * z ≤ 26 * (z - 2 / 100) - 89 / 100 ∧
      (X.f₀ : ℝ) + X.f₁ * z ≤ 114 / 7 * (z - 4 / 100) - 37 / 100 ∧
      (X.f₀ : ℝ) + X.f₁ * z ≤ 68 / 10 * (z - 75 / 1000) + 20 / 100 ∧
      (X.f₀ : ℝ) + X.f₁ * z ≤ 10 / 3 * (z - 125 / 1000) + 54 / 100 ∧
      (X.f₀ : ℝ) + X.f₁ * z ≤ 16 / 10 * (z - 20 / 100) + 79 / 100 ∧
      (X.f₀ : ℝ) + X.f₁ * z ≤ 72 / 100 * (z - 35 / 100) + 103 / 100 ∧
      (X.f₀ : ℝ) + X.f₁ * z ≤ 35 / 100 * (z - 60 / 100) + 121 / 100 ∧
      (X.f₀ : ℝ) + X.f₁ * z ≤ 135 / 100 := by
  simp only [finalChord, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩ := h
  have hc {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.mpr h
  have g₁ := hc h₁; have g₂ := hc h₂; have g₃ := hc h₃; have g₄ := hc h₄; have g₅ := hc h₅
  have g₆ := hc h₆; have g₇ := hc h₇; have g₈ := hc h₈; have g₉ := hc h₉
  push_cast at g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉
  exact ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉⟩

end HarmonicMap
