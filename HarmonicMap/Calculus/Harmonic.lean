module

public import HarmonicMap.Defs.Calculus

/-!
# Congruence for the harmonic-map equation

`IsHarmonicMapOn` only depends on the germ of the map: it transfers between maps that agree on
an open superset.
-/

@[expose] public section

namespace HarmonicMap

/-- `IsHarmonicMapOn` transfers between functions agreeing on an open superset of the set. -/
theorem isHarmonicMapOn_congr_of_eqOn_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f g : E → F} {s t : Set E} (hs : IsOpen s) (hfg : Set.EqOn f g s)
    (hts : t ⊆ s) (hg : IsHarmonicMapOn g t) : IsHarmonicMapOn f t := by
  intro x hx
  have hev : f =ᶠ[nhds x] g := hfg.eventuallyEq_of_mem (hs.mem_nhds (hts hx))
  have hlap : Laplacian.laplacian f x = Laplacian.laplacian g x :=
    (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
  have hgrad : gradNormSq f x = gradNormSq g x := by
    simp only [gradNormSq, hev.fderiv_eq]
  rw [hlap, hgrad, hfg (hts hx)]
  exact hg x hx

end HarmonicMap
