module

public import HarmonicMap.SixSphere.SelfFinalEdge
import HarmonicMap.SixSphere.SelfFinalCheck.Part1
import HarmonicMap.SixSphere.SelfFinalCheck.Part2
import HarmonicMap.SixSphere.SelfFinalCheck.Part3
import HarmonicMap.SixSphere.SelfFinalCheck.Part4
import HarmonicMap.SixSphere.SelfFinalCheck.Part5
import HarmonicMap.SixSphere.SelfFinalCheck.Part6
import HarmonicMap.SixSphere.SelfFinalCheck.Part7
import HarmonicMap.SixSphere.SelfFinalCheck.Part8
import HarmonicMap.SixSphere.SelfFinalCheck.Part9
import HarmonicMap.SixSphere.SelfFinalCheck.Part10
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The final quadratic form is positive

III.8.5 and III.8.6 of `main.tex`: the finite check on all rectangles, the reduction to the four
edges, and the contradiction with (8.11).
-/

public section

namespace HarmonicMap

/-- The finite check on all thirty rectangles. -/
theorem finalRect_all : ∀ i < 5, ∀ j < 6, finalRect i j = true
  | 0, _, 0, _ => finalRect_0_0 | 0, _, 1, _ => finalRect_0_1 | 0, _, 2, _ => finalRect_0_2
  | 0, _, 3, _ => finalRect_0_3 | 0, _, 4, _ => finalRect_0_4 | 0, _, 5, _ => finalRect_0_5
  | 1, _, 0, _ => finalRect_1_0 | 1, _, 1, _ => finalRect_1_1 | 1, _, 2, _ => finalRect_1_2
  | 1, _, 3, _ => finalRect_1_3 | 1, _, 4, _ => finalRect_1_4 | 1, _, 5, _ => finalRect_1_5
  | 2, _, 0, _ => finalRect_2_0 | 2, _, 1, _ => finalRect_2_1 | 2, _, 2, _ => finalRect_2_2
  | 2, _, 3, _ => finalRect_2_3 | 2, _, 4, _ => finalRect_2_4 | 2, _, 5, _ => finalRect_2_5
  | 3, _, 0, _ => finalRect_3_0 | 3, _, 1, _ => finalRect_3_1 | 3, _, 2, _ => finalRect_3_2
  | 3, _, 3, _ => finalRect_3_3 | 3, _, 4, _ => finalRect_3_4 | 3, _, 5, _ => finalRect_3_5
  | 4, _, 0, _ => finalRect_4_0 | 4, _, 1, _ => finalRect_4_1 | 4, _, 2, _ => finalRect_4_2
  | 4, _, 3, _ => finalRect_4_3 | 4, _, 4, _ => finalRect_4_4 | 4, _, 5, _ => finalRect_4_5
  | _ + 5, h, _, _ => absurd h (by omega)
  | 0, _, _ + 6, h => absurd h (by omega) | 1, _, _ + 6, h => absurd h (by omega)
  | 2, _, _ + 6, h => absurd h (by omega) | 3, _, _ + 6, h => absurd h (by omega)
  | 4, _, _ + 6, h => absurd h (by omega)

/-- The function in (FE2) is concave. -/
theorem self_final_fe_concave {θ a b : ℝ} (h : 0 ≤ θ) (h' : θ ≤ 1) :
    (1 - θ) * selfFEValue a + θ * selfFEValue b ≤ selfFEValue ((1 - θ) * a + θ * b) := by
  have hv (c z : ℝ) (hc : c ≤ selfFEValue z) : c ≤ 65 * (z - 0.01) - 1.54 ∧
      c ≤ 26 * (z - 0.02) - 0.89 ∧ c ≤ (114 / 7) * (z - 0.04) - 0.37 ∧
      c ≤ 6.8 * (z - 0.075) + 0.20 ∧ c ≤ (10 / 3) * (z - 0.125) + 0.54 ∧
      c ≤ 1.6 * (z - 0.20) + 0.79 ∧ c ≤ 0.72 * (z - 0.35) + 1.03 ∧
      c ≤ 0.35 * (z - 0.60) + 1.21 ∧ c ≤ 1.35 := by
    simpa only [selfFEValue, le_min_iff] using hc
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := hv _ a le_rfl
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hv _ b le_rfl
  have hc {x y : ℝ} (hx : selfFEValue a ≤ x) (hy : selfFEValue b ≤ y) :
      (1 - θ) * selfFEValue a + θ * selfFEValue b ≤ (1 - θ) * x + θ * y :=
    add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h')) (mul_le_mul_of_nonneg_left hy h)
  exact self_final_le_fe ((hc a₁ b₁).trans_eq (by ring)) ((hc a₂ b₂).trans_eq (by ring))
    ((hc a₃ b₃).trans_eq (by ring)) ((hc a₄ b₄).trans_eq (by ring)) ((hc a₅ b₅).trans_eq (by ring))
    ((hc a₆ b₆).trans_eq (by ring)) ((hc a₇ b₇).trans_eq (by ring)) ((hc a₈ b₈).trans_eq (by ring))
    ((hc a₉ b₉).trans_eq (by ring))

/-- The form is affine in the value of the function in (FE2). -/
theorem self_final_value (p g R L c d c₁ c₂ τ q f f' N k X₂ W V₂ Y U V e₁ e₂ e₃ : ℝ) :
    selfPLinear p g R L c d c₁ c₂ τ q f N k X₂ W V₂ Y U V e₁ e₂ e₃ =
      selfPLinear p g R L c d c₁ c₂ τ q f' N k X₂ W V₂ Y U V e₁ e₂ e₃ + (f - f') * X₂ := by
  unfold selfPLinear selfPI
  ring

/-- Positivity on one edge, with the function in (FE2) itself. -/
theorem self_final_edge {i j l r : ℕ} (h : finalEdge (finalBox i j l r) = true) {u s : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : 20 * x ^ 2 + 280 * z ^ 2 = 1) (U V e₁ e₂ e₃ : ℝ) :
    let X := finalBox i j 0 0
    let p : ℝ := u * finalP i + (1 - u) * finalP (i + 1)
    let g : ℝ := s * finalG j + (1 - s) * finalG (j + 1)
    let R : ℝ := r * (X.b₀ + X.b₁ * p - 0.114 * g - 0.22 * l)
    0 ≤ g → ∀ n, n = 0.144 - 0.12 * p ∨ n = 0.050 + 0.455 * p - 0.305 * p * (X.h₀ + X.h₁ * g) →
    let F := fun σ : ℝ => selfPLinear p g R l (X.c₀ + X.c₁ * p) (X.d₀ + X.d₁ * p) X.e₁ X.e₂
      (X.t₀ + X.t₁ * p) (X.q₀ + X.q₁ * g)
      (selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + l))) n (finalK i j l)
      (g * x ^ 2) (g * (x * z)) (g * z ^ 2) (σ * (g * (x * z))) U V e₁ e₂ e₃
    0 < F (-1) ∧ 0 < F 1 := by
  intro X p g R hg n hn F
  let Y := finalBox i j l r
  let κ : ℚ → ℝ := fun c => (c : ℝ)
  obtain ⟨hf, hF⟩ := finalEdge_sound h hu hu' hs hs'
  have hR : Y.genR κ p g = R := by
    unfold FinalBox.genR R κ
    change ((r : ℚ) : ℝ) * ((X.b₀ : ℝ) + X.b₁ * p - ((22 / 100 * (l : ℚ) : ℚ) : ℝ) -
      ((114 / 1000 : ℚ) : ℝ) * g) = _
    push_cast
    ring
  have hz' : Y.genF κ p g = 0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + l) := by
    unfold FinalBox.genF
    rw [hR]
    unfold κ
    change _ + ((12 / 1000 : ℚ) : ℝ) * (R + ((l : ℚ) : ℝ)) = _
    push_cast
    ring
  have hn' : n = FinalBox.genN₁ κ p ∨ n = Y.genN₂ κ p g := by
    refine hn.imp (fun h => h.trans ?_) (fun h => h.trans ?_)
    · unfold FinalBox.genN₁ κ; push_cast; ring
    · unfold FinalBox.genN₂ κ
      change _ = _ + _ - _ * (p * ((X.h₀ : ℝ) + X.h₁ * g))
      push_cast
      ring
  obtain ⟨h₁, h₂⟩ := hF x z hx hz hxz U V e₁ e₂ e₃ n hn'
  obtain ⟨g₁, g₂⟩ := selfPLinear_eq_finalForm Y p g n x z U V e₁ e₂ e₃ hxz
  have hX₂ : 0 ≤ (selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + l)) -
      (Y.f₀ + Y.f₁ * Y.genF κ p g)) * (g * x ^ 2) := by
    refine mul_nonneg (sub_nonneg.mpr ?_) (by positivity)
    rw [← hz']
    exact hf
  have hv (σ : ℝ) : F σ = selfPLinear p g (Y.genR κ p g) Y.L (Y.c₀ + Y.c₁ * p) (Y.d₀ + Y.d₁ * p)
      Y.e₁ Y.e₂ (Y.t₀ + Y.t₁ * p) (Y.q₀ + Y.q₁ * g) (Y.f₀ + Y.f₁ * Y.genF κ p g) n Y.k (g * x ^ 2)
      (g * (x * z)) (g * z ^ 2) (σ * (g * (x * z))) U V e₁ e₂ e₃ +
      (selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + l)) -
        (Y.f₀ + Y.f₁ * Y.genF κ p g)) * (g * x ^ 2) := by
    rw [← self_final_value, hR]
    have hL : ((Y.L : ℚ) : ℝ) = l := by change (((l : ℚ)) : ℝ) = l; push_cast; rfl
    rw [hL]
    rfl
  rw [hv, hv]
  exact ⟨add_pos_of_pos_of_nonneg (h₁.trans_eq g₁.symm) hX₂,
    add_pos_of_pos_of_nonneg (h₂.trans_eq g₂.symm) hX₂⟩

end HarmonicMap
