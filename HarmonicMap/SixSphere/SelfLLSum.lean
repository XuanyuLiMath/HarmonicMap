module

public import HarmonicMap.Defs.SelfLL

/-!
# Linearity of the tangent integrand

III.6B.2 of `main.tex`. The two energy densities enter
linearly at each height.
-/

public section

namespace HarmonicMap

/-- Sum the tangent potential and derivative over finitely many components. -/
theorem self_ll_sum {ι : Type*} [Fintype ι] (C L k b t : ℝ) (f D : ι → ℝ) :
    selfLLForm C L k b t (∑ i, f i) (∑ i, D i) =
      ∑ i, selfLLForm C L k b t (f i) (D i) := by
  simp only [selfLLForm, Finset.mul_sum, Finset.sum_add_distrib]

end HarmonicMap
