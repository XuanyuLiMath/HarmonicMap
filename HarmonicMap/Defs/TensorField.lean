module

public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.Defs.GradInner

/-!
# Symmetric tensors along a link and the second derivatives of a link

`main.tex` II.1.1 and II.A.2, for every source dimension `d`. Let `F = du`, with columns
`Z_i = conformalField u e_i` for the standard basis `e_i` of `ℝ^{d+1}`; since `F ξ = 0`, sums over
`i` are sums over an orthonormal frame of the tangent space. Let `Q = F Fᵗ` and `P = I - u uᵗ`.

* `gramNormSq u` is `tr Q² = |Fᵗ F|²`, and `gramField u b` is `Q b`.
* `tensorField u f ψ b` is the field `(f P - ψ Q) b`. The paper tests stability with `T P`,
  `T = a |∇u| I - Q / |∇u|`; its columns are these fields with `f = a |∇u|` and `ψ = 1 / |∇u|`.
* `hessianNormSq u` is `N = |∇du|²` and `hessianGram u` is `Q : C`,
  `C = ∑ ∇du(e_i, e_j) ⊗ ∇du(e_i, e_j)`. They are defined from the ambient derivatives of
  `homExt Z_i`; the subtracted terms are the contributions of the radial source direction and of the
  target normal `u` (`exists_hessian_frame` identifies them with sums over a tangent frame).
* `tensorDensity h u f ψ` is the density of `∑_b H_h((f P - ψ Q) b)` after integration by parts.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))

/-- `tr Q² = |Fᵗ F|² = ∑_{i,j} ⟨Z_i, Z_j⟩²`. -/
noncomputable def gramNormSq (ξ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ i, ∑ j, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
    conformalField u (EuclideanSpace.single j 1) ξ⟫ ^ 2

/-- `Q b = ∑_i ⟨Z_i, b⟩ Z_i`, `Q = F Fᵗ`. -/
noncomputable def gramField (b : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun ξ => ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, b⟫
    • conformalField u (EuclideanSpace.single i 1) ξ

/-- The field `(f P - ψ Q) b = f (b - ⟨u, b⟩ u) - ψ Q b` along `u`. -/
noncomputable def tensorField (f ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun ξ => f ξ • (b - ⟪u ξ, b⟫ • u ξ) - ψ ξ • gramField u b ξ

/-- `N = |∇du|²` (`main.tex` line 2717): `∑_i |d Z_i|² - |∇u|² - tr Q²`, where the first subtracted
term is the radial source direction and the second is the component along `u`. -/
noncomputable def hessianNormSq (ξ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (∑ i, gradNormSq (homExt (conformalField u (EuclideanSpace.single i 1))) ξ)
    - gradNormSq (homExt u) ξ - gramNormSq u ξ

/-- `Q : C = ∑_{i,j,l} ⟨Z_l, ∇du(e_i, e_j)⟩²` (`main.tex` lines 2716–2728):
`∑ ⟨Z_l, ∂_j Z_i⟩² - tr Q²`, where the subtracted term is the radial source direction. -/
noncomputable def hessianGram (ξ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (∑ i, ∑ l, ∑ j, ⟪conformalField u (EuclideanSpace.single l 1) ξ,
    fderiv ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1))) j)⟫ ^ 2) - gramNormSq u ξ

/-- The density of `∑_b H_h((f P - ψ Q) b)` after integration by parts, for scalar weights `f, ψ`
(`main.tex` lines 2731–2752, before the choice of the weights). -/
noncomputable def tensorDensity (h : ℝ) (f ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  k * gradNormSq (homExt f) ξ + 2 * f ξ ^ 2 * gradNormSq (homExt u) ξ
    + gradNormSq (homExt ψ) ξ * gramNormSq u ξ
    - 2 * gradNormSq (homExt u) ξ * gradInner (homExt f) (homExt ψ) ξ
    - 2 * ψ ξ * gradInner (homExt f) (homExt (gradNormSq (homExt u))) ξ
    - 4 * f ξ * ψ ξ * gramNormSq u ξ
    + 2 * (gradNormSq (homExt u) ξ - (d - 2)) * ψ ξ ^ 2 * gramNormSq u ξ
    - 2 * ψ ξ ^ 2 * (hessianGram u ξ + gramNormSq u ξ)
    + (h - gradNormSq (homExt u) ξ)
      * (k * f ξ ^ 2 - 2 * f ξ * ψ ξ * gradNormSq (homExt u) ξ + ψ ξ ^ 2 * gramNormSq u ξ)

end HarmonicMap
