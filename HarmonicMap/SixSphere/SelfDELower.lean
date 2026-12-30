module

public import HarmonicMap.SixSphere.SelfDEPair
public import HarmonicMap.SixSphere.SelfDETail
public import HarmonicMap.SixSphere.SelfDEScale
public import HarmonicMap.SixSphere.SelfG15ThetaTwo
import HarmonicMap.SixSphere.DegreeCoupling
import HarmonicMap.SixSphere.CoreEven
import HarmonicMap.SixSphere.AngularFrame

/-!
# Eliminating the even masses in (3A.1)

III.3A.1, `main.tex` lines 11887–11902. Use the degree-two pairing
estimate before absorbing the three remaining losses into the higher
degrees. This gives the bound ℒ ≥ .82 n₂ even when n₂ vanishes.
-/

open Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼}

private theorem de_lower_root {a b u v c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : c ^ 2 ≤ 4 * u * v) :
    c * Real.sqrt (a * b) ≤ u * a + v * b := by
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb))
  rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
  linarith only [sq_nonneg (u * a - v * b), mul_le_mul_of_nonneg_right hc (mul_nonneg ha hb)]

private theorem de_lower_cost {n : ℕ → ℝ} {H W θ N : ℝ}
    (hH : 0.9045 ≤ H) (hH' : H ≤ 0.995)
    (hn : ∀ i, 0 ≤ n i) (hs : Summable fun j => sphericalEigenvalue 6 j * n j)
    (hW : 0 ≤ W) (hθ : 0 ≤ θ) (hθ' : n 2 ≠ 0 → 0.147 ≤ θ)
    (hN : N ^ 2 ≤ (0.0582 + 0.135 * θ) * (n 2 * n 4)) :
    0.82 * n 2 ≤ selfDECost H θ W N n := by
  have hp := self_de_pair (hn 2) (hn 4) hθ hθ' hH hH' hN
  have h4 := de_lower_root (hn 4) (hn 6) (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 14) (by norm_num : (12.51 : ℝ) ^ 2 ≤ 4 * 3 * 14)
  have h6 := de_lower_root (hn 6) (hn 8) (by norm_num : (0 : ℝ) ≤ 5)
    (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (10 : ℝ) ^ 2 ≤ 4 * 5 * 5)
  have h8 := self_de_tail hn hs
  dsimp only [selfDECost] at hp ⊢
  linarith only [hp, h4, h6, h8, hW, hn 6, mul_le_mul_of_nonneg_right hH (hn 6)]

/-- Lower bound for ℒ in the original mass units, using (TH2) and (E.27). -/
theorem self_de_lower (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hX : x 0 ≤ 1.754) (hd : spread x ≤ 0.226)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    {H W : ℝ} (hH : 0.9045 ≤ H) (hH' : H ≤ 0.995) (hW : 0 ≤ W) :
    let D := sixHarmonics u x
    0.82 * degreeMass u 2 ≤ selfDECost H D.θ W (weightedPair u 2) (degreeMass u) := by
  intro D
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  obtain ⟨hq, hsum⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  obtain ⟨-, -, hp, hθ, -⟩ := degree_coupling hu hF hs ht
  have hθ' : D.q 2 ≠ 0 → 0.147 ≤ D.θ := fun h => by
    have hℓ := (frame_facts hF hs).1 (Fin.last 6)
    linarith only [self_g_fifteen_theta_two hF hs ht hl hv hv' h, hℓ, hv']
  have hN : D.N 2 ^ 2 ≤ (0.0582 + 0.135 * D.θ) * (D.q 2 * D.q 4) := by
    rw [mul_comm]
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hq 2) (hq 4)))
    linarith only [hd, hθ, mul_le_mul_of_nonneg_right hX hθ]
  have h := de_lower_cost hH hH' hq hsum (div_nonneg hW ht₀.le) hθ hθ' hN
  have h2 : D.t * D.q 2 = degreeMass u 2 := mul_div_cancel₀ _ ht₀.ne'
  rw [← self_de_scale (x := x) ht H W, ← h2, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h ht₀.le

end HarmonicMap
