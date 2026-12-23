module

public import HarmonicMap.Link.ArrayCurrent

/-!
# II.A.1: the trace of an array of variations

`main.tex` lines 2630–2712, equations (E.A1) and (E.A2) in one formula. Used by II.1.3 (`r = k`),
II.2, II.3.2, II.5.1–II.5.2, II.6 and II.D. The general statements are in `Link/Array.lean`
(pairings), `Link/ArrayLinear.lean` (E.A3) and `Link/ArrayCurrent.lean` (E.A4).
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
  rw [← reducedBilin_diag, reducedBilin_eq hu hharm r h hf hf L L]
  simp only [gradInner_self, real_inner_self_eq_norm_sq, scalarJacobiBilin_self]
  ring

/-- (E.A3) in the numbers of the paper: `d = 6`, `h = 25/4`, `δ₀ = 9/4`. For `P = Y_u`, `Y_L` and
`C_M`: `H(P, Y_L + C_M) = (12 + r/4)/7 A : L + (13.5/7) A : M`, and
`H(Y_L) = (1.75 + .75 (r - 1)) |L|² + (r - 1) (∫ |Lᵗ u|² - ℒ_L) - 5.25 (r - 1) p_L`. -/
theorem arrayForms_six {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r : ℝ)
    (L M : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) :
    reducedBilin (d := 6) r (hShift 6) u u 0 (fun ξ => L ξ) M
        = (12 + 0.25 * r) / 7 * (∑ i, ⟪firstHarmonic u (e i), L (e i)⟫)
          + 13.5 / 7 * ∑ i, ⟪firstHarmonic u (e i), M (e i)⟫ ∧
      reducedTrace (d := 6) r (hShift 6) u (fun ξ => L ξ) 0
        = (1.75 + 0.75 * (r - 1)) * (∑ i, ‖L (e i)‖ ^ 2)
          + (r - 1) * ((∫ ξ, ‖L.adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
            - ∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) L ξ
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - 5.25 * (r - 1) * ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2)
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) := by
  have h1 := reducedBilin_self_clm (d := 6) hu hharm r (hShift 6) L M e
  have h2 := reducedTrace_clm (d := 6) hu hharm r (hShift 6) L e
  have hs : hShift 6 = 25 / 4 := by norm_num [hShift]
  rw [hs] at h1 h2 ⊢
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · push_cast; ring
  · push_cast; ring


end HarmonicMap
