module

public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.Defs.SixSphereExterior

/-!
# Directional and tensor steps on `L²(S^d)`

`main.tex` II.B.3 (lines 3127–3295). For a linear map `V : ℝ^{d+1} → ℝ^{k+1}` and a family
`G_α` of scalar classes in `L²(S^d)`, the paper's array `t^m_{βα} = Π_m(V_β G_α)` and the derived
contraction `Π_m(V · G)` and exterior part `Π_m((G ∧ V)_p)` are packaged here. The single
directional operator `φ ↦ Π_m(⟨ξ, a⟩ φ)` (`dirStep`) generalizes `degreeStep` to an arbitrary
direction `a`, so that the array is `dirStep` in the direction `Vᵗ ε_β` applied to `G_α`.

The classes `componentClass j u` are the degree-`j` harmonic parts of the coordinates of a link,
and `raisedWedge`, `loweredWedge`, `loweredTensor` are the paper's `‖W_j^+‖²`, `‖W_j^-‖²`, `T_j^-`
of the array built from `V = normalizedHarmonic u`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {d k : ℕ}

/-- `φ ↦ Π_m(⟨ξ, a⟩ φ)`, multiplication by the coordinate `⟨ξ, a⟩` followed by the projection onto
degree `m`; `degreeStep d m b` is the special case `a = e_b`. -/
noncomputable def dirStep (d m : ℕ) (a : 𝔼 d) : 𝓛 d →L[ℝ] 𝓛 d :=
  (sphericalHarmonic d m).starProjection ∘L sphereMul d a

/-- `t^m_{βα} = Π_m(V_β G_α)`, the array that collects the degree-`m` parts of the coordinates of
`V` times the components of `G`. -/
noncomputable def tensorStep (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d)
    (β α : Fin (k + 1)) : 𝓛 d :=
  dirStep d m (V.adjoint (EuclideanSpace.single β 1)) (G α)

/-- `Π_m((G ∧ V)_p)`, the degree-`m` part of a component of the exterior product `G ∧ V`. -/
noncomputable def wedgeStep (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d)
    (p : Fin (k + 1) × Fin (k + 1)) : 𝓛 d :=
  (√2)⁻¹ • (tensorStep m V G p.2 p.1 - tensorStep m V G p.1 p.2)

/-- `Π_m(V · G)`, the degree-`m` part of the contraction `V · G`. -/
noncomputable def contractStep (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d) : 𝓛 d :=
  ∑ α, tensorStep m V G α α

/-- `Π_j u_α`, the degree-`j` harmonic part of the coordinate `α` of a map `u`. -/
noncomputable def componentClass (j : ℕ) (u : (𝔼 d) → 𝔼 k) (α : Fin (k + 1)) : 𝓛 d :=
  harmonicProj d j fun ξ => u ξ α

section Link

variable {k : ℕ} (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))

/-- `‖W_j^+‖² = ∑_p ‖Π_{j+1}((u_j ∧ V)_p)‖²`, the raised exterior mass of the degree-`j` array,
`V = normalizedHarmonic u`. -/
noncomputable def raisedWedge (j : ℕ) : ℝ :=
  ∑ p, ‖wedgeStep (j + 1) (normalizedHarmonic u) (componentClass j u) p‖ ^ 2

/-- `‖W_j^-‖² = ∑_p ‖Π_{j-1}((u_j ∧ V)_p)‖²`, the lowered exterior mass of the degree-`j` array,
zero for `j = 0`. -/
noncomputable def loweredWedge (j : ℕ) : ℝ :=
  if j = 0 then 0
  else ∑ p, ‖wedgeStep (j - 1) (normalizedHarmonic u) (componentClass j u) p‖ ^ 2

/-- `T^-` for degree `l + 1`: `∑_{β α} ‖Π_l(V_β (u_{l+1})_α)‖²`, `V = normalizedHarmonic u`. -/
noncomputable def loweredTensor (l : ℕ) : ℝ :=
  ∑ β, ∑ α, ‖tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2

end Link

end HarmonicMap
