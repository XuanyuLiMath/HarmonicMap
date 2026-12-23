module

public import HarmonicMap.Defs.SixSphereArray

/-!
# II.A.1: the trace of an array of variations

`main.tex` lines 2630–2712, equations (E.A1) and (E.A2) in one formula. Used by II.1.3 (`r = k`),
II.2, II.3.2, II.5.1–II.5.2, II.6 and II.D.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- **(E.A1)–(E.A2).** The reduced trace of `Y_f + C_L` for a harmonic link `u : S^d → S^k`:
`H^{[r]}(Y_f + C_L) = ∫ (|df|² + h |f|²) + (r - 1) ∫ (|∇q|² + (h - |∇u|²) q²)`
`+ 2 δ₀ ∫ ⟨u ∧ du, f ∧ dL⟩ + δ₀ ∫ |C_L|²`, with `q = u · f` and `δ₀ = h - d + 2`. Stability is not
used. For `d = 6` and `h = 25/4`, `δ₀ = 9/4`. -/
theorem reducedTrace_eq {d k : ℕ}
    {u f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (r h : ℝ)
    (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    reducedTrace r h u f L
      = (∫ ξ, (gradNormSq (homExt f) ξ + h * ‖f ξ‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + (r - 1) * scalarJacobiForm h u (fun ξ => ⟪u ξ, f ξ⟫)
        + 2 * (h - d + 2) * (∫ ξ, currentPairing u f L ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + (h - d + 2) * ∫ ξ, (∑ α, ‖conformalField u (L.adjoint (EuclideanSpace.single α 1)) ξ‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

end HarmonicMap
