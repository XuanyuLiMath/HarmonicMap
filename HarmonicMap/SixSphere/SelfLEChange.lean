module

public import HarmonicMap.SixSphere.SelfRotationLinear
public import HarmonicMap.SixSphere.SelfRotationArray
public import HarmonicMap.SixSphere.SelfLEEntry
public import HarmonicMap.SixSphere.SelfDiagonal

/-!
# Rotation error for the second cubic functional

III.1.19, `main.tex` lines 8843–8867. Exchanging the two indices
in the ordered rotation coefficient gives the sign in (LE).
Use the squared normalizing constant directly, including at zero.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(LE)** as an equality for the absolute change in the linear functional.
Here `A` is the squared normalizing constant of the first six axes. -/
theorem self_le_change {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (h₆ : 0 < x 5)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) {g : ℝ} (hg : 0 ≤ g) :
    let t := linkEnergy u - 6
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 1 i)), P 3 h⟫
    let E := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else 2 * (x i - x h) * x h / (x i + x h)
    |9 * g / t * ∑ i, ∑ h, E i h * cubicEntry u e i h| =
      g * Real.sqrt (9 / 7 * A) * (|N| / t) := by
  intro t w A b P N E
  let J := fun i h => ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 1 i)), P 3 h⟫
  have hw (i h) : w i h = -w h i := by
    by_cases hi : i = Fin.last 6
    · simp [w, hi]
    by_cases hh : h = Fin.last 6
    · simp [w, hh]
    simp only [w, ite_eq_right (not_or.mpr ⟨hi, hh⟩), ite_eq_right (not_or.mpr ⟨hh, hi⟩)]
    rw [add_comm (x h), mul_right_comm (4 : ℝ) (x h), ← neg_mul, neg_sub]
  have hw₇ (i) : w i (Fin.last 6) = 0 := by simp [w]
  obtain ⟨ha, -, -, -, -, hb, -⟩ := self_rotation_array w hw hw₇
  have hx (i : Fin 7) (hi : i ≠ Fin.last 6) : 0 < x i :=
    h₆.trans_le (hF.antitone (show i ≤ (5 : Fin 7) from
      Nat.le_of_lt_succ (show i < Fin.last 6 from lt_of_le_of_ne (Fin.le_last i) hi)))
  have hentry (i h) : E h i * cubicEntry u e h i = -(w i h * J i h) := by
    by_cases hi : i = Fin.last 6
    · simp [E, w, hi]
    by_cases hh : h = Fin.last 6
    · simp [E, w, hh]
    simp only [E, w, ite_eq_right (not_or.mpr ⟨hi, hh⟩), ite_eq_right (not_or.mpr ⟨hh, hi⟩)]
    have hJ : α h * J i h = α i * cubicEntry u e h i := self_rotation_linear hu hA hA' i h
    rw [self_le_entry hs (hx i hi) (hx h hh) (hα i) (hα h)
      (self_axis_sq hF hA i) (self_axis_sq hF hA h) hJ, add_comm (x h)]
    ring
  have hsum : (∑ i, ∑ h, E i h * cubicEntry u e i h) =
      -(Real.sqrt A * ∑ i, ∑ h, b i h * J i h) := by
    rw [sum_comm, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [hentry, ← mul_assoc, hb]
  rw [hsum, mul_neg, abs_neg]
  exact self_le_scale ha hg (sub_pos.mpr ht)

end HarmonicMap
