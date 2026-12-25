module

public import HarmonicMap.SixSphere.ExteriorSeries
public import HarmonicMap.SixSphere.CurrentBessel

/-!
# The estimate (E.PE) for the even exterior product

`main.tex` lines 3156–3238. Each term of the series is the sum of three squares and of a telescoping
difference, by the balances of the projections at a fixed degree. The finite sums of the squares are
bounded by Bessel's inequality. No convergence has to be proved: if the series does not converge,
its value is `0` by convention, and the claim holds because the masses are nonnegative.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The two sums of squares of `a • x + b • y` over a finite family. -/
private theorem sum_normSq_combo {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ι → H) (a b : ℝ) :
    ∑ p, ‖x p + y p‖ ^ 2 = ∑ p, ‖x p‖ ^ 2 + 2 * ∑ p, ⟪x p, y p⟫ + ∑ p, ‖y p‖ ^ 2 ∧
      ∑ p, ‖a • x p - b • y p‖ ^ 2
        = a ^ 2 * ∑ p, ‖x p‖ ^ 2 - 2 * a * b * ∑ p, ⟪x p, y p⟫ + b ^ 2 * ∑ p, ‖y p‖ ^ 2 := by
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => norm_add_sq_real _ _
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The balances of the projections for the even degree `2 i`, with the coefficients of (E.PE). -/
theorem degree_balance_even (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (i : ℕ) :
    raisedWedge u (2 * i) + raisedMass u (2 * i) + loweredWedge u (2 * i) + loweredMass u (2 * i)
        = degreeMass u (2 * i) - weightedMass u (2 * i) ∧
      (4 * (i : ℝ) + 7) / (2 * i + 1) * raisedWedge u (2 * i)
          + (4 * (i : ℝ) + 3) / (2 * i + 4) * loweredWedge u (2 * i)
        = (2 + 20 / nuDegree (2 * i)) * degreeMass u (2 * i)
          - (2 + 2.5 / nuDegree (2 * i)) * weightedMass u (2 * i) - contractionCost u (2 * i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨hM, -, hD⟩ := weighted_degree_zero hu hF hs
    have h1 := degree_balance_zero u
    have h2 := raisedMass_zero_eq hu
    have h3 : loweredWedge u 0 = 0 := rfl
    have h4 : loweredMass u 0 = 0 := rfl
    rw [← h2] at hD
    simp only [Nat.mul_zero, h3, h4, hM, hD, nuDegree]
    rw [hM] at h1
    push_cast
    constructor
    · linarith
    · norm_num
      linarith
  · obtain ⟨l, hl⟩ : ∃ l, 2 * i = l + 1 := ⟨2 * i - 1, by omega⟩
    have h1 := degree_balance_succ (u := u) hs l
    rw [← hl] at h1
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    push_cast at h2
    rw [← h2]
    congr 2 <;> · congr 1; ring

/-- The identity behind one term of (E.PE), in real numbers. The balances are `h1`, `h2`. -/
private theorem series_term_scalar {i W d Wm dm W' d' X Y T D n M ν : ℝ} (hi : 0 ≤ i)
    (h1 : W + d + Wm + dm = n - M)
    (h2 : (4 * i + 7) / (2 * i + 1) * W + (4 * i + 3) / (2 * i + 4) * Wm
      = (2 + 20 / ν) * n - (2 + 2.5 / ν) * M - D) (hT : T = -(X + Y)) :
    (36.25 + 100 / ν) * n - (36.25 + 12.5 / ν) * M - 5 * D - 52.5 * T
      = 31.25 * (W + 2 * X + W')
        + 5 * (((2 * i + 6) ^ 2 * W - 2 * (2 * i + 6) * (2 * i + 1) * X + (2 * i + 1) ^ 2 * W')
          / ((2 * i + 1) * (2 * i + 6)))
        + 26.25 * (d + 2 * Y + d')
        + (((26.25 + 5 * (4 * i + 3) / (2 * i + 4)) * Wm + 26.25 * dm)
          - ((26.25 + 5 * (4 * (i + 1) + 3) / (2 * (i + 1) + 4)) * W' + 26.25 * d')) := by
  have h3 : (36.25 + 100 / ν) * n - (36.25 + 12.5 / ν) * M - 5 * D - 52.5 * T
      = 26.25 * (W + d + Wm + dm)
        + 5 * ((4 * i + 7) / (2 * i + 1) * W + (4 * i + 3) / (2 * i + 4) * Wm)
        + 52.5 * (X + Y) := by
    rw [h1, h2, hT]
    ring
  have a1 : 2 * i + 1 ≠ 0 := by positivity
  have a2 : 2 * i + 4 ≠ 0 := by positivity
  have a3 : 2 * i + 6 ≠ 0 := by positivity
  have a4 : 2 * (i + 1) + 4 ≠ 0 := by positivity
  rw [h3]
  field_simp
  ring

/-- **(E.PE)**, `main.tex` lines 3173–3184: the series over the even degrees is at most
`(31.25 ‖p ∧ v‖² + .8 ℛ) / s + 26.25 ‖V · p‖²`. -/
theorem series_current_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    (∑' i : ℕ, ((36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
        - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
        - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i)))
      - 26.25 * evenContractionMass u
      ≤ (31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u := by
  obtain ⟨V, hV⟩ : ∃ V, V = normalizedHarmonic u := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, β = fun i : ℕ =>
      (26.25 + 5 * (4 * (i : ℝ) + 3) / (2 * i + 4)) * loweredWedge u (2 * i)
        + 26.25 * loweredMass u (2 * i) := ⟨_, rfl⟩
  have hβ0 : β 0 = 0 := by
    have h3 : loweredWedge u 0 = 0 := rfl
    have h4 : loweredMass u 0 = 0 := rfl
    simp only [hβ, h3, h4, mul_zero, add_zero]
  have hβn : ∀ i, 0 ≤ β i := fun i => by
    have h3 : 0 ≤ loweredWedge u (2 * i) := by rw [loweredWedge]; split_ifs <;> positivity
    have h4 : 0 ≤ loweredMass u (2 * i) := by rw [loweredMass]; split_ifs <;> positivity
    rw [hβ]
    positivity
  -- one term
  have hterm : ∀ i : ℕ, (36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
        - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
        - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i)
      = 31.25 * (∑ p, ‖wedgeStep (2 * i + 1) V (componentClass (2 * i) u) p
          + wedgeStep (2 * i + 1) V (componentClass (2 * i + 2) u) p‖ ^ 2)
        + 5 * ((∑ p, ‖(2 * (i : ℝ) + 6) • wedgeStep (2 * i + 1) V (componentClass (2 * i) u) p
            - (2 * (i : ℝ) + 1) • wedgeStep (2 * i + 1) V (componentClass (2 * i + 2) u) p‖ ^ 2)
          / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 6)))
        + 26.25 * ‖contractStep (2 * i + 1) V (componentClass (2 * i) u)
          + contractStep (2 * i + 1) V (componentClass (2 * i + 2) u)‖ ^ 2
        + (β i - β (i + 1)) := fun i => by
    obtain ⟨h1, h2⟩ := degree_balance_even hu hF hs i
    have hT := weightedPair_eq u (2 * i)
    have hW : raisedWedge u (2 * i)
        = ∑ p, ‖wedgeStep (2 * i + 1) V (componentClass (2 * i) u) p‖ ^ 2 := by rw [hV]; rfl
    have hW' : loweredWedge u (2 * (i + 1))
        = ∑ p, ‖wedgeStep (2 * i + 1) V (componentClass (2 * i + 2) u) p‖ ^ 2 := by
      rw [loweredWedge, ite_eq_right (by omega), hV]
      rfl
    have hd : raisedMass u (2 * i)
        = ‖contractStep (2 * i + 1) V (componentClass (2 * i) u)‖ ^ 2 := by
      rw [hV]; exact raisedMass_eq u (2 * i)
    have hd' : loweredMass u (2 * (i + 1))
        = ‖contractStep (2 * i + 1) V (componentClass (2 * i + 2) u)‖ ^ 2 := by
      rw [hV]; exact loweredMass_eq u (2 * i + 1)
    obtain ⟨c1, c2⟩ := sum_normSq_combo
      (fun p => wedgeStep (2 * i + 1) V (componentClass (2 * i) u) p)
      (fun p => wedgeStep (2 * i + 1) V (componentClass (2 * i + 2) u) p)
      (2 * (i : ℝ) + 6) (2 * (i : ℝ) + 1)
    rw [← hV] at hT
    rw [c1, c2, norm_add_sq_real, ← hW, ← hW', ← hd, ← hd', hβ]
    push_cast
    exact series_term_scalar (Nat.cast_nonneg i) h1 h2 hT
  -- the partial sums
  have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N,
      ((36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
        - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
        - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i))
      ≤ (31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u
        + 26.25 * evenContractionMass u := fun N => by
    obtain ⟨b1, b2⟩ := even_bessel hu hs N
    have b3 := current_bessel u hu hharm hs N
    simp only [currentZ] at b3
    rw [← hV] at b1 b2 b3
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub', hβ0]
    have b4 := hβn N
    set S₁ := ∑ i ∈ Finset.range N, ∑ p,
      ‖wedgeStep (2 * i + 1) V (componentClass (2 * i) u) p
        + wedgeStep (2 * i + 1) V (componentClass (2 * i + 2) u) p‖ ^ 2
    set S₂ := ∑ i ∈ Finset.range N,
      (∑ p, ‖(2 * (i : ℝ) + 6) • wedgeStep (2 * i + 1) V (componentClass (2 * i) u) p
        - (2 * (i : ℝ) + 1) • wedgeStep (2 * i + 1) V (componentClass (2 * i + 2) u) p‖ ^ 2)
      / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 6))
    have b5 : 31.25 * S₁ + 5 * S₂
        ≤ (31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u := by
      rw [le_div_iff₀ hs]
      linarith
    linarith
  -- the series
  have hC := hpart 0
  rw [Finset.sum_range_zero] at hC
  by_cases h : Summable fun i : ℕ => (36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
      - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
      - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i)
  · have h1 := h.tsum_le_of_sum_range_le hpart
    linarith
  · rw [tsum_eq_zero_of_not_summable h]
    linarith

end HarmonicMap
