module

public import HarmonicMap.SixSphere.SelfZonalBasic
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniform density of the zonal modes

III.2D.3, `main.tex` lines 11662–11776. The three-term recurrence
makes the span invariant under multiplication by height. Starting
from the constant mode gives all polynomials on the height interval.
-/

open Set

public section

namespace HarmonicMap

local notation "J" => Icc (-1 : ℝ) 1

/-- Every continuous height profile is a uniform limit of finite zonal expansions. -/
theorem self_zonal_dense (f : C(J, ℝ)) :
    f ∈ (Submodule.span ℝ (Set.range (fun j : ℕ =>
      (⟨fun t : J => selfZonal j t, (self_zonal_continuous j).comp continuous_subtype_val⟩ :
        C(J, ℝ))))).topologicalClosure := by
  let P : ℕ → C(J, ℝ) := fun j =>
    ⟨fun t => selfZonal j t, (self_zonal_continuous j).comp continuous_subtype_val⟩
  let V := Submodule.span ℝ (Set.range P)
  let E := Polynomial.toContinuousMapOnAlgHom J
  have hP (j : ℕ) : P j ∈ V := Submodule.subset_span ⟨j, rfl⟩
  have hZ (g : C(J, ℝ)) (hg : g ∈ V) : E Polynomial.X * g ∈ V := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      have h : E Polynomial.X * P j =
          selfZonalC j • P (j + 1) + selfZonalLower j • P (j - 1) := by
        ext t
        change Polynomial.eval (t : ℝ) Polynomial.X * selfZonal j t = _
        rw [Polynomial.eval_X]
        exact self_zonal_step j t
      rw [h]
      exact V.add_mem (V.smul_mem _ (hP _)) (V.smul_mem _ (hP _))
    | zero => rw [mul_zero]; exact V.zero_mem
    | add g h _ _ hg hh => rw [mul_add]; exact V.add_mem hg hh
    | smul c g _ hg => rw [mul_smul_comm]; exact V.smul_mem c hg
  have hpoly (p : Polynomial ℝ) : E p ∈ V := by
    induction p using Polynomial.induction_on with
    | C a =>
      have h : E (Polynomial.C a) = a • P 0 := by
        ext t
        change Polynomial.eval (t : ℝ) (Polynomial.C a) = a * selfZonal 0 t
        rw [Polynomial.eval_C, selfZonal, mul_one]
      rw [h]
      exact V.smul_mem _ (hP 0)
    | add p q hp hq => rw [map_add]; exact V.add_mem hp hq
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, mul_comm]
      exact hZ _ ih
  have hsub : (polynomialFunctions J : Set C(J, ℝ)) ⊆ V := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    exact hpoly p
  exact closure_mono hsub (continuousMap_mem_polynomialFunctions_closure (-1) 1 f)

end HarmonicMap
