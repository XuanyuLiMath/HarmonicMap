module

public import HarmonicMap.Sphere.CurrentOperator
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Contraction of the raising mode on the angular sphere

III.2C.1, `main.tex` lines 11214–11248. Euler's identity for the homogeneous
representative gives the contraction factor for every raising mode.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Contracting the unnormalized raising array multiplies its source by `uᵢ²`. -/
theorem self_mode_raising (i : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) :
    (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (degreeStep 5 i a φ)) =
      (((i : ℝ) + 1) / (2 * i + 6)) • φ := by
  obtain ⟨P, hP, hΔ, hrep⟩ := exists_harmonicPoly_of_mem hφ
  let F := fun a => sphereMul 5 (EuclideanSpace.single a 1) (degreeStep 5 i a φ)
  have hstep : ∀ᵐ ξ ∂(sphereMeasure 𝔽), ∀ a, F a ξ * (2 * (i : ℝ) + 6) =
      (ξ : 𝔽) a * MvPolynomial.eval (fun k => (ξ : 𝔽) k) (MvPolynomial.pderiv a P) := by
    refine ae_all_iff.mpr fun a => ?_
    filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single a 1) (degreeStep 5 i a φ),
      degreeStep_ae_eq_pderiv a hP hΔ hrep] with ξ hmul hder
    unfold F
    rw [hmul, ← hder, EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul, Nat.cast_ofNat]
    ring
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ F,
    Lp.coeFn_smul (((i : ℝ) + 1) / (2 * i + 6)) φ, hstep, hrep] with ξ hsum hsmul hs he
  have hE := congrArg (MvPolynomial.eval (fun k => (ξ : 𝔽) k)) hP.sum_X_mul_pderiv
  rw [map_sum, map_nsmul] at hE
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hE
  change (∑ a, F a) ξ = _
  rw [hsum, Finset.sum_apply, hsmul, Pi.smul_apply, smul_eq_mul, he, div_mul_eq_mul_div,
    eq_div_iff (by positivity), Finset.sum_mul, Finset.sum_congr rfl fun a _ => hs a]
  exact hE

end HarmonicMap
