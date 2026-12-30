module

public import HarmonicMap.Defs.SelfMomentPair
public import HarmonicMap.Defs.SelfOdd

/-!
# Splitting the adjacent-degree pairing into target blocks

III.3E.5–6, `main.tex` lines 13411–13450. The skew term uses only
the first six target coordinates. The scalar term pairs matching
coordinates, so the weak input sees only the last row.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Additivity of the pairing in the even field. -/
theorem self_moment_pair_add_left (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (g a : ℝ)
    (t d : Fin 6 → ℝ) (U V W : Fin 7 → 𝓛) :
    selfMomentPair e g a t d (U + V) W =
      selfMomentPair e g a t d U W + selfMomentPair e g a t d V W := by
  unfold selfMomentPair
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, map_add, inner_add_left, add_sub_add_comm, mul_add, sum_add_distrib]
  exact add_add_add_comm ..

/-- Additivity of the pairing in the odd field. -/
theorem self_moment_pair_add_right (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (g a : ℝ)
    (t d : Fin 6 → ℝ) (U V W : Fin 7 → 𝓛) :
    selfMomentPair e g a t d U (V + W) =
      selfMomentPair e g a t d U V + selfMomentPair e g a t d U W := by
  unfold selfMomentPair
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, inner_add_right, add_sub_add_comm, mul_add, sum_add_distrib]
  exact add_add_add_comm ..

/-- Separate the strong pairing and the contribution from the last target coordinate. -/
theorem self_moment_pair_target (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (g a : ℝ)
    (t d : Fin 6 → ℝ) (U V : Fin 7 → 𝓛) :
    selfMomentPair e g a t d U V =
      selfMomentPair e g a t d (selfStrongTarget U) (selfStrongTarget V) +
      selfMomentPair e g a t d (selfWeakTarget U) V := by
  have hU : U = selfStrongTarget U + selfWeakTarget U := by
    funext r
    simp only [Pi.add_apply, selfStrongTarget, selfWeakTarget]
    split <;> simp only [zero_add, add_zero]
  conv_lhs => rw [hU, self_moment_pair_add_left]
  refine congrArg (· + selfMomentPair e g a t d (selfWeakTarget U) V) ?_
  simp only [selfMomentPair, Fin.sum_univ_castSucc (n := 6), selfStrongTarget,
    Fin.castSucc_ne_last, ite_false, ite_true, map_zero, inner_zero_left]

end HarmonicMap
