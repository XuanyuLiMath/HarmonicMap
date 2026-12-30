module

public import HarmonicMap.SixSphere.SelfFinalContradiction
import HarmonicMap.SixSphere.SelfFinalCost
import HarmonicMap.SixSphere.SelfMNTraceRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The necessary inequality cannot hold

III.8.5 and III.8.6 of `main.tex`: the reduction to the edges (8.13) and the finite check contradict
(8.11) on the whole domain of the parameters.
-/

public section

namespace HarmonicMap

/-- Positivity of the linear form at `Y = ± X V` on one rectangle, for all `L` and `R` in the range
`selfPRange`, which is contained in the domain (8.5). -/
private theorem self_final_rectangle {i j : ℕ} (hi : i < 5) (hj : j < 6) {p g L R x z : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (h₁ : (finalP i : ℝ) ≤ p)
    (h₂ : p ≤ (finalP (i + 1) : ℝ)) (h₃ : (finalG j : ℝ) ≤ g) (h₄ : g ≤ (finalG (j + 1) : ℝ))
    (hL : 0 ≤ L) (hL' : L ≤ 1) (hR : 0 ≤ R)
    (hR' : R ≤ 0.954 - 0.228 * p ^ 2 - 0.241 * L - 0.114 * g) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : 20 * x ^ 2 + 280 * z ^ 2 = 1) (U V e₁ e₂ e₃ : ℝ) :
    let X := finalBox i j 0 0
    ∀ n, n = 0.144 - 0.12 * p ∨ n = 0.050 + 0.455 * p - 0.305 * p * (X.h₀ + X.h₁ * g) →
    let F := fun σ : ℝ => selfPLinear p g R L (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁ X.e₂
      (X.t₀ + X.t₁ * p) (X.q₀ + X.q₁ * g)
      (selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + L))) n
      (finalK i j 0 + (finalK i j 1 - finalK i j 0) * L)
      (g * x ^ 2) (g * (x * z)) (g * z ^ 2) (σ * (g * (x * z))) U V e₁ e₂ e₃
    0 < F (-1) ∧ 0 < F 1 := by
  intro X n hn F
  obtain ⟨-, hτ, hd, hd', hB₁, hB₂, hB₃⟩ := finalBox_p (j := j) hi h₁ h₂
  obtain ⟨-, -, -, hc₂⟩ := finalBox_g (i := i) hj h₃ h₄
  obtain ⟨k₁, k₂, k₃⟩ := finalK_bounds i hi j hj
  let B : ℝ := X.b₀ + X.b₁ * p - 0.114 * g
  have hB : B ≤ 0.954 := by unfold B; linarith only [hB₂, hg]
  have hB₀ : 0 < B - 0.22 * L := by
    change (0.762 : ℝ) ≤ X.b₀ + X.b₁ * p at hB₃
    unfold B
    linarith only [hB₃, hg', hL']
  have hRB : R ≤ B - 0.22 * L := by
    change _ ≤ (X.b₀ + X.b₁ * p : ℝ) at hB₁
    unfold B
    linarith only [hR', hB₁, hL]
  -- the four edges
  have hrect := finalRect_all i hi j hj
  rw [finalRect, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hrect
  obtain ⟨⟨⟨E₀₀, E₀₁⟩, E₁₀⟩, E₁₁⟩ := hrect
  have hPi : (finalP i : ℝ) < finalP (i + 1) := by
    have : ∀ i < 5, finalP i < finalP (i + 1) := by decide +kernel
    exact Rat.cast_lt.mpr (this i hi)
  have hGj : (finalG j : ℝ) < finalG (j + 1) := by
    have : ∀ j < 6, finalG j < finalG (j + 1) := by decide +kernel
    exact Rat.cast_lt.mpr (this j hj)
  obtain ⟨u, hu, hu', rfl⟩ := exists_average hPi h₁ h₂
  obtain ⟨s, hs, hs', rfl⟩ := exists_average hGj h₃ h₄
  have H₀₀ := self_final_edge E₀₀ hu hu' hs hs' hx hz hxz U V e₁ e₂ e₃ hg n hn
  have H₀₁ := self_final_edge E₀₁ hu hu' hs hs' hx hz hxz U V e₁ e₂ e₃ hg n hn
  have H₁₀ := self_final_edge E₁₀ hu hu' hs hs' hx hz hxz U V e₁ e₂ e₃ hg n hn
  have H₁₁ := self_final_edge E₁₁ hu hu' hs hs' hx hz hxz U V e₁ e₂ e₃ hg n hn
  simp only [Nat.cast_zero, Nat.cast_one] at H₀₀ H₀₁ H₁₀ H₁₁
  -- the ranges of the three products
  let p : ℝ := u * finalP i + (1 - u) * finalP (i + 1)
  let g : ℝ := s * finalG j + (1 - s) * finalG (j + 1)
  let τ : ℝ := X.t₀ + X.t₁ * p
  have hτ₀ : 0 ≤ τ ∧ τ ≤ 2 := by
    have h₅ : 0 ≤ min p 0.75 := le_min hp (by norm_num)
    have h₆ : min p 0.75 ≤ 0.75 := min_le_right _ _
    change 1 + 0.43 * min p 0.75 = τ at hτ
    constructor <;> linarith only [hτ, h₅, h₆]
  have hx₂ : g * x ^ 2 ≤ 1 / 12 := by
    have h₅ := mul_le_mul_of_nonneg_right hg' (sq_nonneg x)
    linarith only [h₅, hxz, sq_nonneg z]
  have hz₂ : g * z ^ 2 ≤ 1 / 168 := by
    have h₅ := mul_le_mul_of_nonneg_right hg' (sq_nonneg z)
    linarith only [h₅, hxz, sq_nonneg x]
  have hw₀ : 0 ≤ x * z := mul_nonneg hx hz
  have hw₂ : g * (x * z) ≤ 1 / 80 := by
    have h₅ := mul_le_mul_of_nonneg_right hg' hw₀
    linarith only [h₅, hxz, sq_nonneg (x - 3.74 * z), sq_nonneg z, hw₀]
  have hK₀ : (0 : ℝ) ≤ finalK i j 0 := by exact_mod_cast k₁
  have hK₁ : (0 : ℝ) ≤ finalK i j 1 - finalK i j 0 := sub_nonneg.mpr (Rat.cast_le.mpr k₂)
  have hK₂ : (finalK i j 1 : ℝ) - finalK i j 0 ≤ 1 := by
    have h₅ := (Rat.cast_le (K := ℝ)).mpr k₃
    push_cast at h₅
    linarith only [h₅]
  let z₀ := fun R' L' : ℝ => 0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R' + L')
  -- concavity in `L` on the two edges in `R`
  have key (σ r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
      (h₀ : 0 < selfPLinear p g (r * (B - 0.22 * 0)) 0 (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁ X.e₂
        τ (X.q₀ + X.q₁ * g) (selfFEValue (z₀ (r * (B - 0.22 * 0)) 0)) n (finalK i j 0)
        (g * x ^ 2) (g * (x * z)) (g * z ^ 2) (σ * (g * (x * z))) U V e₁ e₂ e₃)
      (h₁ : 0 < selfPLinear p g (r * (B - 0.22 * 1)) 1 (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁ X.e₂
        τ (X.q₀ + X.q₁ * g) (selfFEValue (z₀ (r * (B - 0.22 * 1)) 1)) n (finalK i j 1)
        (g * x ^ 2) (g * (x * z)) (g * z ^ 2) (σ * (g * (x * z))) U V e₁ e₂ e₃) :
      0 < selfPLinear p g (r * (B - 0.22 * L)) L (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁ X.e₂
        τ (X.q₀ + X.q₁ * g) (selfFEValue (z₀ (r * (B - 0.22 * L)) L)) n
        (finalK i j 0 + (finalK i j 1 - finalK i j 0) * L) (g * x ^ 2) (g * (x * z)) (g * z ^ 2)
        (σ * (g * (x * z))) U V e₁ e₂ e₃ := by
    rw [mul_zero, sub_zero] at h₀
    rw [mul_one] at h₁
    have hf := self_final_fe_concave (a := z₀ (r * B) 0) (b := z₀ (r * (B - 0.22)) 1) hL hL'
    rw [show (1 - L) * z₀ (r * B) 0 + L * z₀ (r * (B - 0.22)) 1 = z₀ (r * (B - 0.22 * L)) L by
      unfold z₀; ring] at hf
    refine lt_of_lt_of_le ?_ (self_final_concave (N := n) (Y := σ * (g * (x * z))) (U := U) (V := V)
      (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (c := X.c₀ + X.c₁ * p) (c₁ := X.e₁) (q := X.q₀ + X.q₁ * g)
      hp hg hB hL hL' hr hr' hd hd' hc₂ hτ₀.1 hτ₀.2 hK₀ hK₁ hK₂ (by positivity) hx₂
      (by positivity) hz₂ (by positivity) hw₂ hf)
    rw [show (finalK i j 0 : ℝ) + (finalK i j 1 - finalK i j 0) = finalK i j 1 by ring]
    rcases hL.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact h₀
    · have h₅ := mul_nonneg (sub_nonneg.mpr hL') h₀.le
      have h₆ := mul_pos h h₁
      linarith only [h₅, h₆]
  -- the affine dependence on `R`
  have fin (σ : ℝ) (h₀ : 0 < selfPLinear p g (0 * (B - 0.22 * L)) L (X.c₀ + X.c₁ * p)
        (X.d₀ + X.d₁ * p) X.e₁ X.e₂ τ (X.q₀ + X.q₁ * g) (selfFEValue (z₀ (0 * (B - 0.22 * L)) L)) n
        (finalK i j 0 + (finalK i j 1 - finalK i j 0) * L) (g * x ^ 2) (g * (x * z)) (g * z ^ 2)
        (σ * (g * (x * z))) U V e₁ e₂ e₃)
      (h₁ : 0 < selfPLinear p g (1 * (B - 0.22 * L)) L (X.c₀ + X.c₁ * p)
        (X.d₀ + X.d₁ * p) X.e₁ X.e₂ τ (X.q₀ + X.q₁ * g) (selfFEValue (z₀ (1 * (B - 0.22 * L)) L)) n
        (finalK i j 0 + (finalK i j 1 - finalK i j 0) * L) (g * x ^ 2) (g * (x * z)) (g * z ^ 2)
        (σ * (g * (x * z))) U V e₁ e₂ e₃) : 0 < F σ := by
    rw [zero_mul] at h₀
    rw [one_mul] at h₁
    let ρ := R / (B - 0.22 * L)
    have hρ : 0 ≤ ρ := div_nonneg hR hB₀.le
    have hρ' : ρ ≤ 1 := (div_le_one hB₀).mpr hRB
    have hRρ : ρ * (B - 0.22 * L) = R := div_mul_cancel₀ _ hB₀.ne'
    have hf := self_final_fe_concave (a := z₀ 0 L) (b := z₀ (B - 0.22 * L) L) hρ hρ'
    rw [show (1 - ρ) * z₀ 0 L + ρ * z₀ (B - 0.22 * L) L = z₀ R L by
      rw [← hRρ]; unfold z₀; ring] at hf
    have hv := self_final_affine p g (B - 0.22 * L) L (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁ X.e₂
      τ (X.q₀ + X.q₁ * g) (selfFEValue (z₀ R L)) (selfFEValue (z₀ 0 L))
      (selfFEValue (z₀ (B - 0.22 * L) L)) n (finalK i j 0 + (finalK i j 1 - finalK i j 0) * L)
      (g * x ^ 2) (g * (x * z)) (g * z ^ 2) (σ * (g * (x * z))) U V e₁ e₂ e₃ ρ
    rw [hRρ] at hv
    refine lt_of_lt_of_eq ?_ hv.symm
    have h₅ := mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ g * x ^ 2 by positivity)
    rcases hρ.eq_or_lt with h | h
    · rw [← h] at h₅ ⊢
      linarith only [h₅, h₀]
    · have h₆ := mul_nonneg (sub_nonneg.mpr hρ') h₀.le
      have h₇ := mul_pos h h₁
      linarith only [h₅, h₆, h₇]
  exact ⟨fin (-1) (key (-1) 0 le_rfl zero_le_one H₀₀.1 H₁₀.1)
      (key (-1) 1 zero_le_one le_rfl H₀₁.1 H₁₁.1),
    fin 1 (key 1 0 le_rfl zero_le_one H₀₀.2 H₁₀.2) (key 1 1 zero_le_one le_rfl H₀₁.2 H₁₁.2)⟩

/-- The necessary inequality (8.11) contradicts (8.2) on the whole range of the parameters. -/
theorem self_final_exclusion {p g R L X V Y : ℝ} (h : selfPRange p g R L X V Y) :
    ¬ selfPNecessary p g R L X V Y := by
  intro hN
  obtain ⟨hp, hp', hX, hV, hY, hg, hg', hR, hL, hL', hR', hB⟩ := h
  have hg₀ : 0 ≤ g := by rw [hg]; positivity
  obtain ⟨i, hi, h₁, h₂⟩ := exists_finalP hp hp'
  obtain ⟨j, hj, h₃, h₄⟩ := exists_finalG hg₀ hg'
  obtain ⟨hcd, hτ, -⟩ := finalBox_p (j := j) hi h₁ h₂
  obtain ⟨he, hq, hh, -⟩ := finalBox_g (i := i) hj h₃ h₄
  let Z := finalBox i j 0 0
  let k : ℝ := finalK i j 0 + (finalK i j 1 - finalK i j 0) * L
  obtain ⟨k₁, k₂, -⟩ := finalK_bounds i hi j hj
  have hk : 0 ≤ k :=
    add_nonneg (by exact_mod_cast k₁) (mul_nonneg (sub_nonneg.mpr (Rat.cast_le.mpr k₂)) hL)
  have hn := hN (Z.c₀ + Z.c₁ * p) (Z.d₀ + Z.d₁ * p) Z.e₁ Z.e₂ ⟨hcd.1, hcd.2, he⟩
  let N := max (0.144 - 0.12 * p) (0.050 + 0.455 * p - 0.305 * p * min g 1)
  have hN' : N = 0.144 - 0.12 * p ∨ N = 0.050 + 0.455 * p - 0.305 * p * (Z.h₀ + Z.h₁ * g) := by
    rw [← hh]
    exact max_choice _ _
  -- the inverse costs are attained
  have hA : g + 0.05 ≤ selfPA p g R L := by
    unfold selfPA; linarith only [hR, hL, sq_nonneg p]
  have hA₀ : 0 ≤ selfPA p g R L := by linarith only [hA, hg₀]
  have hS : 0.05 ≤ selfPS p g R L := by
    refine le_trans (by linarith only [hA, hg₀]) (le_mul_of_one_le_left hA₀ ?_)
    linarith only [hp, sq_nonneg p]
  have hT : 0 ≤ (1 + 0.43 * min p 0.75) * selfPA p g R L :=
    mul_nonneg (by linarith only [le_min hp (by norm_num : (0 : ℝ) ≤ 0.75)]) hA₀
  have hZ : 0 < selfPZ p g R L :=
    (self_mn_trace_range hp hp' hg₀ hg' hR hL hL' (by linarith only [hR', hg₀])).1
  obtain ⟨U, W, e₁, e₂, e₃, hE⟩ := self_final_attained (c := Z.c₀ + Z.c₁ * p) (d := Z.d₀ + Z.d₁ * p)
    (c₁ := Z.e₁) (c₂ := Z.e₂) (q := min g 0.70) (f := selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 +
    0.012 * (R + L))) (N := N) (k := k) (X := X) (V := V) (Y := Y) hg₀ hT hZ hS
  have hle : selfPLinear p g R L (Z.c₀ + Z.c₁ * p) (Z.d₀ + Z.d₁ * p) Z.e₁ Z.e₂
      (1 + 0.43 * min p 0.75) (min g 0.70) (selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 +
      0.012 * (R + L))) N k (X ^ 2) (X * V) (V ^ 2) Y U W e₁ e₂ e₃ ≤ 0 := by
    rw [← hE]
    exact add_nonpos hn (mul_nonpos_of_nonneg_of_nonpos hk hB)
  -- the normalized coordinates and the sign of `Y`
  obtain ⟨x, z, hx, hz, hxz, e₄, e₅, e₆⟩ := exists_final_coordinates hX hV hg
  obtain ⟨σ, hσ, hσ', hYσ⟩ : ∃ σ : ℝ, -1 ≤ σ ∧ σ ≤ 1 ∧ Y = σ * (X * V) := by
    rcases (mul_nonneg hX hV).eq_or_lt with h | h
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      rw [← h, abs_nonpos_iff] at hY
      rw [hY, zero_mul]
    · obtain ⟨h₅, h₆⟩ := abs_le.mp hY
      exact ⟨Y / (X * V), (le_div_iff₀ h).mpr (by linarith only [h₅]),
        (div_le_one h).mpr h₆, (div_mul_cancel₀ _ h.ne').symm⟩
  obtain ⟨F₁, F₂⟩ := self_final_rectangle hi hj hp hg₀ hg' h₁ h₂ h₃ h₄ hL hL' hR hR' hx hz hxz U W
    e₁ e₂ e₃ N hN'
  dsimp only at F₁ F₂
  rw [neg_one_mul] at F₁
  rw [one_mul] at F₂
  rw [← hτ, ← hq, ← e₄, ← e₅, ← e₆] at F₁ F₂
  rw [hYσ] at hle
  have hS := (self_final_sign _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ _ _ _ _ _).symm.le.trans hle
  dsimp only at hS
  rcases hσ.eq_or_lt with h | h
  · rw [← h] at hS
    linarith only [hS, F₁]
  · have h₅ := mul_pos (show 0 < (1 + σ) / 2 by linarith only [h]) F₂
    have h₆ := mul_nonneg (show 0 ≤ (1 - σ) / 2 by linarith only [hσ']) F₁.le
    linarith only [hS, h₅, h₆]

end HarmonicMap
