module

public import HarmonicMap.Defs.SelfLAProduct
import HarmonicMap.SixSphere.SelfAKPair
import HarmonicMap.SixSphere.SelfLALadder
import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pairing degree-two products

III.6A.3 of `main.tex`, immediately after (EV8). The two ordered
lowering terms at degree one are constant functions. Their different
coefficients give the two matrix evaluations in the pairing.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The unnormalized linear coordinates have inner product scaled by one sixth. -/
theorem self_la_linear_pair (a b : 𝔽) :
    ⟪selfLALinear a, selfLALinear b⟫ = ⟪a, b⟫ / 6 := by
  unfold selfLALinear
  rw [inner_eq_integral_of_aeeq _ _ (self_wh_six_lift a).2.1 (self_wh_six_lift b).2.1,
    sphere_inner_moment 5]
  norm_num

private theorem la_linear_constant (a x : 𝔽) :
    ⇑(dirStep 5 0 a (selfLALinear x)) =ᵐ[σ] fun _ => ⟪a, x⟫ / 6 := by
  have hm : ⇑(sphereMul 5 a (selfLALinear x)) =ᵐ[σ] fun η =>
      ⟪(η : 𝔽), a⟫ * ⟪(η : 𝔽), x⟫ := by
    filter_upwards [coeFn_sphereMul 5 a (selfLALinear x), (self_wh_six_lift x).2.1]
      with η hm hx
    rw [hm, show selfLALinear x η = ⟪(η : 𝔽), x⟫ from hx]
  have hp := self_mode_mean ((Lp.memLp _).ae_eq hm)
  rw [harmonicProj_of_ae_eq hm.symm] at hp
  simp only [sphere_inner_moment 5, Nat.cast_ofNat, show (5 : ℝ) + 1 = 6 by norm_num] at hp
  exact hp

private theorem la_row_pair (a b x y : 𝔽) :
    ⟪Real.sqrt 6 • dirStep 5 2 a (selfLALinear x),
      Real.sqrt 6 • dirStep 5 2 b (selfLALinear y)⟫ =
    ⟪x, y⟫ * ⟪a, b⟫ / 8 + ⟪b, x⟫ * ⟪a, y⟫ / 8 - ⟪a, x⟫ * ⟪b, y⟫ / 24 := by
  have hd (u v : 𝔽) :
      ⟪dirStep 5 0 u (selfLALinear x), dirStep 5 0 v (selfLALinear y)⟫ =
      (⟪u, x⟫ / 6) * (⟪v, y⟫ / 6) := by
    rw [inner_eq_integral_of_aeeq _ _ (la_linear_constant u x) (la_linear_constant v y)]
    simp
  have hp := self_la_ladder 0 a b (φ := selfLALinear x) (ψ := selfLALinear y)
    (self_wh_six_lift x).1 (self_wh_six_lift y).1
  rw [self_la_linear_pair, hd, hd] at hp
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num at hp
  linarith only [hp]

/-- The full pairing before the raising, lowering and tangential split of (EV8). -/
theorem self_la_product_pair (M R : 𝕄) (a b : 𝔽) :
    (∑ k, ⟪selfLAProduct M a k, selfLAProduct R b k⟫) =
      (M * Rᵀ).trace * ⟪a, b⟫ / 8 + ⟪toEuclideanLin M b, toEuclideanLin R a⟫ / 8 -
        ⟪toEuclideanLin M a, toEuclideanLin R b⟫ / 24 := by
  let row := fun (A : 𝕄) (k : Fin 6) => (WithLp.toLp 2 (A k) : 𝔽)
  have he (A : 𝕄) (k : Fin 6) (w : 𝔽) : ⟪w, row A k⟫ = toEuclideanLin A w k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  have htr : (∑ k, ⟪row M k, row R k⟫) = (M * Rᵀ).trace := by
    rw [self_ak_pair]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  have hev (u v : 𝔽) :
      (∑ k, ⟪u, row M k⟫ * ⟪v, row R k⟫) = ⟪toEuclideanLin M u, toEuclideanLin R v⟫ := by
    rw [real_inner_comm (toEuclideanLin R v) (toEuclideanLin M u)]
    simp only [he]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [selfLAProduct, la_row_pair, sum_sub_distrib, sum_add_distrib,
    ← sum_div, ← sum_mul]
  rw [← htr, ← hev, ← hev]

end HarmonicMap
