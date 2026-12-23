module

public import HarmonicMap.Defs.SixSphereArray
public import HarmonicMap.Defs.JacobiBilin

/-!
# Pairings of arrays of variations

`main.tex` II.A.1, for every `d` and `k`; shared with Part III. The reduced trace
`H^{[r]}(Y_f + C_L)` of `Defs/SixSphereArray.lean` is a quadratic form in the pair `(f, L)`.

* `reducedBilin r h u f L g M` is its polarization `H^{[r]}(Y_f + C_L, Y_g + C_M)`, and
  `scalarJacobiBilin` that of the scalar form which is subtracted.
* `wedgePairing u f g` is the density `⟨u ∧ du, f ∧ dg⟩`; `currentPairing u f L` is the case
  `g ξ = L ξ`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ}

/-- The polarized scalar form `∫ (⟨∇p, ∇q⟩ + (h - |∇u|²) p q)`; `scalarJacobiForm h u q` is its
value at `p = q`. -/
noncomputable def scalarJacobiBilin (h : ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (p q : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ :=
  ∫ ξ, (gradInner (homExt p) (homExt q) ξ + (h - gradNormSq (homExt u) ξ) * (p ξ * q ξ))
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))

/-- The pairing `H^{[r]}(Y_f + C_L, Y_g + C_M)`, the polarization of `reducedTrace`. -/
noncomputable def reducedBilin (r h : ℝ)
    (u f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (g : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (M : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  (∑ α, shiftedJacobiBilin h u (arrayColumn u f L (EuclideanSpace.single α 1))
      (arrayColumn u g M (EuclideanSpace.single α 1)))
    - ((k : ℝ) - r) * scalarJacobiBilin h u (fun ξ => ⟪u ξ, f ξ⟫) fun ξ => ⟪u ξ, g ξ⟫

/-- The density `⟨u ∧ du, f ∧ dg⟩ = ∑_i ((u · f) (∂_i u · ∂_i g) - (u · ∂_i g) (∂_i u · f))` for two
functions `f, g` on the sphere. For linear `g` it is `currentPairing`. -/
noncomputable def wedgePairing
    (u f g : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ i, (⟪u ξ, f ξ⟫ * ⟪conformalField u (EuclideanSpace.single i 1) ξ,
      conformalField g (EuclideanSpace.single i 1) ξ⟫
    - ⟪u ξ, conformalField g (EuclideanSpace.single i 1) ξ⟫
      * ⟪conformalField u (EuclideanSpace.single i 1) ξ, f ξ⟫)

end HarmonicMap
