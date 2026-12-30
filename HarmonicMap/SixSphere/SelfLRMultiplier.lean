module

public import HarmonicMap.SixSphere.SelfLSRows

/-!
# The two cubic row multipliers

III.1.19, `main.tex` lines 8840–8868. Equal axes among the first
six need no divided difference. A pair with the seventh axis has
a nonzero gap by the sixth-axis bound.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The coefficient on every ordered pair after the rotation correction. -/
theorem self_lr_multiplier {x : Fin 7 → ℝ} (hx : Antitone x) (h₆ : x (Fin.last 6) < x 5)
    (L p g : ℝ) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let F := fun i j => if i = Fin.last 6 ∨ j = Fin.last 6 then
      L + p * (r i - r j) / (x i - x j) else L + p - 2 * g * x j / (x i + x j)
    let E := fun i j => if i = Fin.last 6 ∨ j = Fin.last 6 then (0 : ℝ)
      else 2 * (x i - x j) * x j / (x i + x j)
    ∀ i j, (x i - x j) * F i j =
      L * (x i - x j) + p * (r i - r j) - g * E i j := by
  intro y r F E i j
  have h (k : Fin 7) (hk : k ≠ Fin.last 6) : x (Fin.last 6) < x k := by
    have hl := lt_of_le_of_ne (Fin.le_last k) hk
    exact h₆.trans_le (hx (show k ≤ (5 : Fin 7) from Nat.le_of_lt_succ hl))
  unfold F E
  split
  next hlast =>
    by_cases he : i = j
    · subst i
      simp
    have hne : x i - x j ≠ 0 := by
      rcases hlast with hi | hj
      · subst i
        exact sub_ne_zero.mpr (h j (Ne.symm he)).ne
      · subst j
        exact sub_ne_zero.mpr (h i he).ne'
    rw [mul_add, mul_div_cancel₀ _ hne]
    ring
  next hlast =>
    obtain ⟨hi, hj⟩ := not_or.mp hlast
    simp only [r, ite_eq_right hi, ite_eq_right hj]
    ring

/-- The changed linear term before estimating its rotation error. -/
theorem self_lr_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (h₆ : x (Fin.last 6) < x 5) (L p g : ℝ) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let F := fun i j => if i = Fin.last 6 ∨ j = Fin.last 6 then
      L + p * (r i - r j) / (x i - x j) else L + p - 2 * g * x j / (x i + x j)
    let E := fun i j => if i = Fin.last 6 ∨ j = Fin.last 6 then (0 : ℝ)
      else 2 * (x i - x j) * x j / (x i + x j)
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    (∑ i, ∑ j, (x i - x j) * F i j * cubicEntry u e i j) =
      L * weightedPair u 1 +
        p * (∫ ξ, ζ ξ * ⟪harmonicPart u 1 ξ, harmonicPart u 3 ξ⟫ ∂(sphereMeasure 𝔼)) -
        g * ∑ i, ∑ j, E i j * cubicEntry u e i j := by
  intro y r F E ζ
  rw [weightedPair_one hu hF hs, self_ls_rows hu e r]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : (x i - x j) * F i j =
      L * (x i - x j) + p * (r i - r j) - g * E i j := self_lr_multiplier hF.antitone h₆ L p g i j
  rw [he]
  ring

end HarmonicMap
