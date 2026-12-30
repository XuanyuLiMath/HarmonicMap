module

public import HarmonicMap.Defs.SelfMoment
public import HarmonicMap.SixSphere.SelfMomentOneScalar
public import HarmonicMap.SixSphere.SelfMomentOneSkew
import Mathlib.Tactic.Ring

/-!
# The opposite-parity moment identity (M.1)

III.3E.1, `main.tex` lines 13107–13133. Index each adjacent pair
by its lower degree and orient it with its even argument first.
The arbitrary factor multiplies the even argument on every edge.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Both sign changes in the skew term cancel upon reversing an edge. -/
theorem self_moment_edge_symm (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (P : ℕ → 𝔼 → 𝓛) (t d : 𝔼) (i j : ℕ) :
    selfMomentEdge e f P t d i j = selfMomentEdge e f P t d j i := by
  have hs (a : 𝔼) (p q : 𝔼) : ⟪sphereMul 6 a (P i p), P j q⟫ =
      ⟪sphereMul 6 a (P j q), P i p⟫ := by
    rw [sphereMul_symm, real_inner_comm]
  unfold selfMomentEdge
  refine sum_congr rfl fun k _ => ?_
  simp only [hs, add_comm (sphericalEigenvalue 6 i) (sphericalEigenvalue 6 j)]
  ring

/-- Unscaled series in increasing degree order. -/
theorem self_moment_one_series {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (t d : 𝔼) :
    let P := fun j (c : 𝔼) => harmonicProj 6 j (fun ξ => ⟪u ξ, c⟫)
    HasSum (fun n => selfMomentEdge e f P t d n (n + 1)) 0 := by
  intro P
  have h := hasSum_sum (s := univ) fun (k : Fin 6) _ =>
    (self_moment_one_skew hu hharm (e.norm_eq_one k.castSucc) t (f k.castSucc)).add
      (self_moment_one_scalar hu hharm (e.norm_eq_one k.castSucc) f
        ⟪t, f k.castSucc⟫ ⟪d, f k.castSucc⟫)
  simpa only [selfMomentEdge, P, add_zero, sum_const_zero] using h

/-- (M.1) for the strong coordinates of Z, after rescaling all even degrees by β. -/
theorem self_moment_one {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (t d : 𝔼) (β : ℝ) :
    let P := fun j (c : 𝔼) => harmonicProj 6 j (fun ξ => ⟪u ξ, c⟫)
    let B := selfMomentEdge e f P t d
    HasSum (fun n => β * (if Even n then B n (n + 1) else B (n + 1) n)) 0 := by
  intro P B
  have h := (self_moment_one_series hu hharm e f t d).mul_left β
  rw [mul_zero] at h
  refine h.congr_fun fun n => ?_
  unfold B
  rw [self_moment_edge_symm e f P t d (n + 1) n, ite_self]

end HarmonicMap
