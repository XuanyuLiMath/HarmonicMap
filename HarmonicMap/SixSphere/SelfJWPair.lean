module

public import HarmonicMap.SixSphere.OddReservePair

/-!
# The optimized pair gain in (JW)

The variable part of the gain in III.1.11, after summing both orientations of an edge.
-/

@[expose] public section

namespace HarmonicMap

/-- The two ordered contributions at the optimizing weight, including degenerate pairs. -/
theorem self_jw_pair {X Y β : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hβ : 0 ≤ β) (A b b' : ℝ) :
    let τ := (b' - b) * (X * Y) / (X - Y)
    let n := (b' - b) * (X + Y) / (X - Y)
    let L := n * (1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)))
      + b * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X))
    let D := 1 + (52.5 * β / 3.96) / 5 * (Y * b' ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X))
    let R := 4 * X * Y / (X + Y) ^ 2
    let N := 245 * β / 12
    let f := L / ((X + Y) * D)
    pairTerm β τ A X Y b' f + pairTerm β τ A Y X b f
      = (X - Y) ^ 2 / 49 * (N * R * L ^ 2 / (4 * D)) := by
  intro τ n L D R N f
  rcases hx.eq_or_lt with h | hX
  · simp [pairTerm, τ, R, ← h]
  rcases hy.eq_or_lt with h | hY
  · simp [pairTerm, τ, R, ← h]
  by_cases h : X = Y
  · simp [pairTerm, h]
  have hXY : X - Y ≠ 0 := sub_ne_zero.mpr h
  have hd : b' = b + τ * (X - Y) / (X * Y) := by
    dsimp only [τ]
    field_simp
    ring
  have hτ : τ = n * (X * Y) / (X + Y) := by
    dsimp only [τ, n]
    field_simp
  have hD : 0 < D := by dsimp only [D]; positivity
  have hpair (t : ℝ) :
      pairTerm β τ A X Y b' t + pairTerm β τ A Y X b t
        = (X - Y) ^ 2 * (5 * β / 12) * (X * Y) * (2 * L * t / (X + Y) - D * t ^ 2) := by
    rw [pairTerm_sum_eq hX hY hd, hτ]
    dsimp only [L, D]
    field_simp
    ring
  rw [hpair]
  dsimp only [f, R, N]
  field_simp
  ring

end HarmonicMap
