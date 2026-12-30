module

public import HarmonicMap.SixSphere.DegreeCoupling

/-!
# III.1.4 — the second and third moments of the frame weights

The inequality (Q1) uses a supporting line at the positive part of the mean.
For a frame weight `xᵢ`, the remainder of the cubic factors as
`(1 - xᵢ - r)² (X - xᵢ + 2r)`. This also covers negative values of `1 - xᵢ`.
-/

public section

namespace HarmonicMap

/-- (Q1) for a probability vector of degree-two slice weights. -/
theorem self_frame_moment_le {x ω : Fin 7 → ℝ} (hX : ∀ i, x i ≤ x 0)
    (hω : ∀ i, 0 ≤ ω i) (hcap : ∀ i, ω i ≤ 6 / 7) (hone : ∑ i, ω i = 1)
    (hd : 0 < spread x) :
    let r := max (1 - ∑ i, x i * ω i) 0
    (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x) ≤
      x 0 - (x 0 - 1 + r) * r ^ 2 / (6 * spread x) := by
  intro r
  let b := 2 * (x 0 - 1) * r + 3 * r ^ 2
  let f := (x 0 - 1 + r) * r ^ 2
  have hr : 0 ≤ r := le_max_right _ _
  have hpoint (i : Fin 7) :
      ω i * (f + b * ((1 - x i) - r)) ≤
        6 / 7 * ((x 0 - x i) * (x i - 1) ^ 2) := by
    have h := sub_nonneg.mpr (hX i)
    apply le_trans _ (mul_le_mul_of_nonneg_right (hcap i)
      (mul_nonneg h (sq_nonneg (x i - 1))))
    apply mul_le_mul_of_nonneg_left _ (hω i)
    have hp := mul_nonneg (sq_nonneg (1 - x i - r)) (add_nonneg h (by positivity : 0 ≤ 2 * r))
    dsimp [f, b]
    linarith only [hp]
  have hmean : b * (1 - (∑ i, x i * ω i) - r) = 0 := by
    unfold b r
    rcases le_total (1 - ∑ i, x i * ω i) 0 with h | h
    · rw [max_eq_right h]
      ring
    · rw [max_eq_left h, sub_self, mul_zero]
  have hl : ∑ i, ω i * (f + b * ((1 - x i) - r)) = f := by
    calc
      _ = ∑ i, (ω i * f + b * (ω i - x i * ω i - ω i * r)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = f := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hone,
          one_mul, one_mul, hmean, add_zero]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint i
  rw [hl, ← Finset.mul_sum] at hu
  have he : (∑ i, (x 0 - x i) * (x i - 1) ^ 2) =
      x 0 * (7 * spread x) - ∑ i, x i * (x i - 1) ^ 2 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold spread
    ring
  rw [he] at hu
  change _ ≤ x 0 - f / (6 * spread x)
  rw [le_sub_iff_add_le]
  field_simp
  linarith only [hu]

open MeasureTheory
open scoped RealInnerProductSpace

/-- (PL) in the original, unnormalized variables. Includes the pair of degrees one
and three that is erased from the normalized sequence `SixHarmonics.N`. -/
theorem self_pair_le {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (j : ℕ) :
    |weightedPair u j| ≤ x 0 / 4 * √(degreeMass u j * degreeMass u (j + 2)) := by
  obtain ⟨hx0, hxX, hx7⟩ := frame_weights hF hs
  obtain ⟨o, ho, hoh1⟩ := exists_one_normSq_proj_one (d := 6) e
  have hoh1' : ∀ χ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (6 + 1)))),
      ‖(sphericalHarmonic 6 1).starProjection χ‖ ^ 2
        = 7 * ∑ k, ⟪χ, sphereMul 6 (e k) o⟫ ^ 2 := fun χ => by rw [hoh1 χ]; norm_num
  obtain ⟨hP1, -, -, -⟩ := ladder_coupling
    (fun i => sphere_harmonicLadder (e.norm_eq_one i)) (sum_sphereMul_basis e)
    (fun i k φ => sphereMul_comm (e i) (e k) φ) ho hoh1' hx0 hxX hx7
    (fun j φ hφ => hasSum_quadraticOp e (fun i => 1 - x i) hφ)
    (φ := fun j α => harmonicProj 6 j fun η => u η α) (fun j α => harmonicProj_mem 6 j _)
    (a := degreeMass u) (M := weightedMass u) (N := weightedPair u)
    (fun j => degreeMass_eq u j)
    (fun j => by
      rw [weightedMass]; simp_rw [← real_inner_self_eq_norm_sq]
      exact integral_lengthDefect_inner hF hs j j)
    (fun j => by rw [weightedPair]; exact integral_lengthDefect_inner hF hs j (j + 2))
  have hx00 : 0 ≤ x 0 := hx0 0
  calc
    _ ≤ √((x 0 / 4) ^ 2 * (degreeMass u j * degreeMass u (j + 2))) :=
      Real.abs_le_sqrt (hP1 j)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end HarmonicMap
