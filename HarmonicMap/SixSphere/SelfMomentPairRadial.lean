module

public import HarmonicMap.Defs.SelfMomentPair
public import HarmonicMap.Defs.SelfOdd
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Reflection parity of the moment pairing

III.3E.5–6, `main.tex` lines 13432–13450. The six strong coordinates
commute with the last reflection. Each contraction therefore splits
into two pairings of matching reflection parity.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Split both the scalar and skew terms of (M.1) by last-coordinate reflection. -/
theorem self_moment_pair_radial (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (g a : ℝ) (t d : Fin 6 → ℝ) (U V : Fin 7 → 𝓛) :
    selfMomentPair e g a t d U V =
      selfMomentPair e g a t d (selfRadialEven T U) (selfRadialEven T V) +
      selfMomentPair e g a t d (selfRadialOdd T U) (selfRadialOdd T V) := by
  have hflip (i : Fin 6) (P Q : 𝓛) :
      ⟪sphereMul 6 (e i.castSucc) (T P), Q⟫ = ⟪sphereMul 6 (e i.castSucc) P, T Q⟫ := by
    rw [← T.inner_map_map (sphereMul 6 (e i.castSucc) (T P)) Q, hm,
      ite_eq_right (Fin.castSucc_ne_last i).symm, one_smul, hT]
  have hs (i : Fin 6) (r s : Fin 7) :
      ⟪sphereMul 6 (e i.castSucc) (U r), V s⟫ =
        ⟪sphereMul 6 (e i.castSucc) (selfRadialEven T U r), selfRadialEven T V s⟫ +
        ⟪sphereMul 6 (e i.castSucc) (selfRadialOdd T U r), selfRadialOdd T V s⟫ := by
    simp only [selfRadialEven, selfRadialOdd, map_smul, map_add, map_sub, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hflip, hT (V s)]
    ring
  simp only [selfMomentPair, hs, add_sub_add_comm, mul_add, sum_add_distrib]
  abel

end HarmonicMap
