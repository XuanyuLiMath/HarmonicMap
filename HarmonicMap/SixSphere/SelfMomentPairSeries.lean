module

public import HarmonicMap.Defs.SelfMomentPair
public import HarmonicMap.SixSphere.SelfMomentOne
import HarmonicMap.Link.ArrayCurrent

/-!
# The parity sum in the seven target rows

III.3E.1 and III.3E.4, `main.tex` lines 13107–13133 and 13309–13373.
Project the lifted strong vector by linearity and expand the two
skew contractions in the target frame.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

variable {u : 𝔼 → 𝔼}

/-- The strong coordinates of the lift. -/
theorem self_moment_lift_inner (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (t : Fin 6 → ℝ) (i : Fin 6) :
    ⟪selfMomentLift f t, f i.castSucc⟫ = t i := by
  simp only [selfMomentLift, sum_inner, real_inner_smul_left, f.inner_eq_ite, Fin.castSucc_inj,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- Projection of a component in a lifted strong direction. -/
theorem self_moment_lift_proj (hu : IsSmoothLink 6 6 u) (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (t : Fin 6 → ℝ) (j : ℕ) :
    harmonicProj 6 j (fun ξ => ⟪u ξ, selfMomentLift f t⟫) =
      ∑ i : Fin 6, t i • harmonicProj 6 j (fun ξ => ⟪u ξ, f i.castSucc⟫) := by
  have hc (k : Fin 7) : selfMomentLift f t k = ∑ i, t i * f i.castSucc k := by
    change (EuclideanSpace.proj k : 𝔼 →L[ℝ] ℝ) (selfMomentLift f t) = _
    rw [selfMomentLift, map_sum]
    exact sum_congr rfl fun i _ => rfl
  simp only [harmonicProj_inner_const j hu.contDiffOn, hc, sum_smul, smul_sum, smul_smul]
  rw [sum_comm]

/-- The coordinate formula for an edge of (M.1). -/
theorem self_moment_pair_eq (hu : IsSmoothLink 6 6 u) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (t d : Fin 6 → ℝ) (i j : ℕ) :
    let P := fun n (a : 𝔼) => harmonicProj 6 n (fun ξ => ⟪u ξ, a⟫)
    let J := fun n r => P n (f r)
    selfMomentEdge e f P (selfMomentLift f t) (selfMomentLift f d) i j =
      selfMomentPair e (sphericalEigenvalue 6 i - sphericalEigenvalue 6 j)
        ((sphericalEigenvalue 6 i + sphericalEigenvalue 6 j - 20) / 2) t d (J i) (J j) := by
  intro P J
  simp only [selfMomentEdge, selfMomentPair, J, P, self_moment_lift_inner,
    self_moment_lift_proj hu, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, mul_sub, sum_sub_distrib]

/-- The rescaled parity identity with the even row always in the first argument. -/
theorem self_moment_pair_series (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (t d : Fin 6 → ℝ) (β : ℝ) :
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let A := fun i j => selfMomentPair e (sphericalEigenvalue 6 i - sphericalEigenvalue 6 j)
      ((sphericalEigenvalue 6 i + sphericalEigenvalue 6 j - 20) / 2) t d (J i) (J j)
    HasSum (fun n => β * (if Even n then A n (n + 1) else A (n + 1) n)) 0 := by
  intro J A
  have h := self_moment_one hu hharm e f (selfMomentLift f t) (selfMomentLift f d) β
  refine h.congr_fun fun n => ?_
  split_ifs <;> exact congrArg (β * ·) (self_moment_pair_eq hu e f t d _ _).symm

end HarmonicMap
