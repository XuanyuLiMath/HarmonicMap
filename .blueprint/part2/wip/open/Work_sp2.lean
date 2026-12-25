module

public import P2.Work_sp
public import P2.Work_decay
public import P2.LengthLaplace
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# II.C.1: `S₁²/S₂` is monotone, hence `S₁² ≥ k_i S₂`

`main.tex` lines 3493–3509.  `S₁' = -S₂`, `S₂' = -2S₃`, and `(S₁²/S₂)' = 2 S₁(S₁S₃-S₂²)/S₂² ≥ 0`
by Cauchy; with `S₁(0)²/S₂(0) = k_i` this gives `S₁(t)² ≥ k_i S₂(t)`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `a_k(t) = x_k/(1+x_k t)` has derivative `-a_k(t)²` for `t ≥ 0`. -/
private theorem hasDerivAt_ak (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (k : Fin 7) :
    HasDerivAt (fun s => x k / (1 + x k * s)) (-(x k / (1 + x k * t)) ^ 2) t := by
  have hpos : (0:ℝ) < 1 + x k * t := by nlinarith [mul_nonneg (hx k) ht]
  have hd : HasDerivAt (fun s : ℝ => 1 + x k * s) (x k) t := by
    simpa using ((hasDerivAt_id t).const_mul (x k)).const_add 1
  have h := (hasDerivAt_const t (x k)).div hd hpos.ne'
  convert h using 1
  rw [div_pow]; ring

/-- `ContinuousOn (a_k)` on `[0,∞)`. -/
private theorem continuousOn_ak (hx : ∀ k, 0 ≤ x k) (k : Fin 7) :
    ContinuousOn (fun s => x k / (1 + x k * s)) (Ici 0) := by
  refine ContinuousOn.div continuousOn_const (by fun_prop) (fun s hs => ?_)
  have : (0:ℝ) ≤ s := hs; nlinarith [mul_nonneg (hx k) this]

/-- `ContinuousOn S₁`, `ContinuousOn S₂` on `[0,∞)`. -/
private theorem continuousOn_sOne (hx : ∀ k, 0 ≤ x k) (i : Fin 7) :
    ContinuousOn (sOne x i) (Ici 0) :=
  continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul (continuousOn_ak hx k))

private theorem continuousOn_sTwo (hx : ∀ k, 0 ≤ x k) (i : Fin 7) :
    ContinuousOn (sTwo x i) (Ici 0) :=
  continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul ((continuousOn_ak hx k).pow 2))

/-- `S₁' = -S₂`. -/
theorem hasDerivAt_sOne (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    HasDerivAt (sOne x i) (-sTwo x i t) t := by
  have he : -sTwo x i t
      = ∑ k, (if k = i then (3:ℝ) else 1) * (-(x k / (1 + x k * t)) ^ 2) := by
    rw [sTwo, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [show sOne x i = fun s => ∑ k, (if k = i then (3:ℝ) else 1) * (x k / (1 + x k * s)) from rfl,
    he]
  exact HasDerivAt.fun_sum (fun k _ => (hasDerivAt_ak hx ht k).const_mul _)

/-- `S₂' = -2 S₃`. -/
theorem hasDerivAt_sTwo (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    HasDerivAt (sTwo x i) (-2 * sThree x i t) t := by
  have he : -2 * sThree x i t
      = ∑ k, (if k = i then (3:ℝ) else 1)
        * (2 * (x k / (1 + x k * t)) ^ (2 - 1) * -(x k / (1 + x k * t)) ^ 2) := by
    rw [sThree, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [show sTwo x i
      = fun s => ∑ k, (if k = i then (3:ℝ) else 1) * (x k / (1 + x k * s)) ^ 2 from rfl, he]
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  exact ((hasDerivAt_ak hx ht k).pow 2).const_mul _

/-- `S₁(0) = 7 + 2 x_i`. -/
theorem sOne_zero (hsum : ∑ k, x k = 7) (i : Fin 7) : sOne x i 0 = 7 + 2 * x i := by
  rw [sOne]
  have hpt : ∀ k, (if k = i then (3:ℝ) else 1) * (x k / (1 + x k * 0))
      = x k + (if k = i then 2 * x k else 0) := by
    intro k; simp only [mul_zero, add_zero, div_one]; split <;> ring
  rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, hsum,
    Finset.sum_ite_eq' Finset.univ i (fun k => 2 * x k)]
  simp

/-- `S₂(0) = 7(1 + d) + 2 x_i²`. -/
theorem sTwo_zero (hsum : ∑ k, x k = 7) (i : Fin 7) :
    sTwo x i 0 = 7 * (1 + spread x) + 2 * (x i) ^ 2 := by
  rw [sTwo, ← sumSq_eq hsum]
  have hpt : ∀ k, (if k = i then (3:ℝ) else 1) * (x k / (1 + x k * 0)) ^ 2
      = x k ^ 2 + (if k = i then 2 * (x k) ^ 2 else 0) := by
    intro k; simp only [mul_zero, add_zero, div_one]; split <;> ring
  rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i (fun k => 2 * (x k) ^ 2)]
  simp

/-- **The convexity inequality** (`main.tex` lines 3493–3509): `k_i S₂(t) ≤ S₁(t)²`. -/
theorem sOne_sq_ge (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    kVal x i * sTwo x i t ≤ sOne x i t ^ 2 := by
  have hS2pos : ∀ {s : ℝ}, 0 ≤ s → 0 < sTwo x i s := fun hs => sTwo_pos hx hsum hs i
  have hmono : MonotoneOn (fun s => sOne x i s ^ 2 / sTwo x i s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuousOn_sOne hx i).pow 2).div (continuousOn_sTwo hx i)
        (fun s hs => (hS2pos hs).ne')
    · rw [interior_Ici]
      intro s hs
      have hs0 : (0:ℝ) ≤ s := le_of_lt hs
      exact (((hasDerivAt_sOne hx hs0 i).pow 2).div (hasDerivAt_sTwo hx hs0 i)
        (hS2pos hs0).ne').differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hs0 : (0:ℝ) ≤ s := le_of_lt hs
      have hR := ((hasDerivAt_sOne hx hs0 i).pow 2).div (hasDerivAt_sTwo hx hs0 i) (hS2pos hs0).ne'
      change 0 ≤ deriv (sOne x i ^ 2 / sTwo x i) s
      rw [hR.deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hcs := sTwo_sq_le hx hs0 i
      have h1nn := sOne_nonneg hx hs0 i
      have hps : sOne x i s ^ (2 - 1) = sOne x i s := by norm_num
      simp only [Pi.pow_apply, hps]
      push_cast
      nlinarith [mul_nonneg h1nn (by linarith [hcs] :
        (0:ℝ) ≤ sOne x i s * sThree x i s - sTwo x i s ^ 2)]
  have hφt := hmono (le_refl (0:ℝ)) ht ht
  have hφ0 : sOne x i 0 ^ 2 / sTwo x i 0 = kVal x i := by
    rw [sOne_zero hsum, sTwo_zero hsum, kVal]
  simp only [] at hφt
  rw [hφ0, le_div_iff₀ (hS2pos ht)] at hφt
  exact hφt

end HarmonicMap
