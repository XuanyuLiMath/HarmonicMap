module

public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Calculus.HomExt
public import Mathlib.Analysis.Normed.Group.BallSphere

/-!
# The even and the odd part of a link

`main.tex` lines 1361–1362 and 1396: `u = p + z_o` with `p(-ξ) = p(ξ)` and `z_o(-ξ) = -z_o(ξ)`.
On the unit sphere both parts are continuous, orthogonal, and `|p|² + |z_o|² = 1`.
-/

open Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `u = p + z_o`. -/
theorem evenPart_add_oddPart (ξ : 𝔼 6) : evenPart u ξ + oddPart u ξ = u ξ := by
  rw [evenPart, oddPart, ← smul_add, add_add_sub_cancel, ← two_smul ℝ (u ξ), smul_smul]
  norm_num

/-- The even part is even. -/
theorem evenPart_neg (ξ : 𝔼 6) : evenPart u (-ξ) = evenPart u ξ := by
  rw [evenPart, evenPart, neg_neg, add_comm (u (-ξ))]

/-- The odd part is odd. -/
theorem oddPart_neg (ξ : 𝔼 6) : oddPart u (-ξ) = -oddPart u ξ := by
  rw [oddPart, oddPart, neg_neg, ← smul_neg, neg_sub]

/-- The even part of a continuous map is continuous on the sphere. -/
theorem continuous_evenPart (hu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ := by
  have h : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)) :=
    hu.comp (g := fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) (continuous_neg (G := sphere (0 : 𝔼 6) 1))
  exact (hu.add h).const_smul (1 / 2 : ℝ)

/-- The odd part of a continuous map is continuous on the sphere. -/
theorem continuous_oddPart (hu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u ξ := by
  have h : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (-(ξ : 𝔼 6)) :=
    hu.comp (g := fun ξ : sphere (0 : 𝔼 6) 1 => u ξ) (continuous_neg (G := sphere (0 : 𝔼 6) 1))
  exact (hu.sub h).const_smul (1 / 2 : ℝ)

/-- On a link `|p|² + |z_o|² = 1` and `p · z_o = 0` at every point of the sphere. -/
theorem normSq_evenPart_add_oddPart (hu : IsSmoothLink 6 k u) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ‖evenPart u ξ‖ ^ 2 + ‖oddPart u ξ‖ ^ 2 = 1 ∧ ⟪evenPart u ξ, oddPart u ξ⟫ = 0 := by
  have h1 : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have hξ' : -ξ ∈ sphere (0 : 𝔼 6) 1 := by
    rw [mem_sphere_zero_iff_norm] at hξ ⊢
    rwa [norm_neg]
  have h2 : ‖u (-ξ)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere (-ξ) hξ')
  constructor
  · rw [evenPart, oddPart, norm_smul, norm_smul, mul_pow, mul_pow, @norm_add_sq_real,
      @norm_sub_sq_real, h1, h2]
    norm_num
    ring
  · rw [evenPart, oddPart, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1,
      h2, real_inner_comm (u ξ) (u (-ξ))]
    ring

/-- The even and the odd part of a link are orthogonal at every point of the sphere. -/
theorem inner_evenPart_oddPart (hu : IsSmoothLink 6 k u) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) : ⟪evenPart u ξ, oddPart u ξ⟫ = 0 :=
  (normSq_evenPart_add_oddPart hu hξ).2

/-- The even part of a link is continuous on the sphere. -/
theorem continuous_evenPart_sphere (hu : IsSmoothLink 6 k u) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ :=
  continuous_evenPart (continuous_sphere_restrict hu.contDiffOn.continuousOn)

/-- The odd part of a link is continuous on the sphere. -/
theorem continuous_oddPart_sphere (hu : IsSmoothLink 6 k u) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u ξ :=
  continuous_oddPart (continuous_sphere_restrict hu.contDiffOn.continuousOn)

end HarmonicMap
