module

public import HarmonicMap.Defs.SelfRE
public import HarmonicMap.SixSphere.SelfG18Target
import HarmonicMap.Sphere.QuadraticEnergy
import HarmonicMap.Analysis.QuadraticLadder
import HarmonicMap.Link.ArrayCurrent

/-!
# The matched-frame pairing in the rotation identity

III.3A.2, `main.tex` lines 11922–11955. Convert the integral of
the scalar multiplier to the matched target frame before combining
it with the skew term.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The rotation field with a diagonal scalar multiplier. -/
theorem self_re_field_diagonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (h : ℝ) (V : Fin 7 → 𝓛) (r : Fin 7) :
    selfREField e (Matrix.diagonal w) b h V r =
      quadraticOp (fun i => sphereMul 6 (e i)) w (V r) - h • selfRESkew e b V r := by
  unfold selfREField
  rw [quadraticOp_apply]
  refine congrArg (· - h • selfRESkew e b V r) ?_
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro k _ hk
    rw [Matrix.diagonal_apply_ne _ hk.symm, zero_smul]
  · simp

/-- Diagonal scalar multiplication between two degrees in an arbitrary target frame. -/
theorem self_re_pairing {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (w : Fin 7 → ℝ) (j k : ℕ) :
    let ζ := fun ξ : 𝔼 => ∑ i, w i * ⟪ξ, e i⟫ ^ 2
    let A := quadraticOp (fun i => sphereMul 6 (e i)) w
    let P := fun m i => harmonicProj 6 m (fun ξ => ⟪u ξ, f i⟫)
    (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u k ξ⟫ ∂μ) =
      ∑ i, ⟪A (P j i), P k i⟫ := by
  intro ζ A P
  rw [self_g_eighteen_target_pair hu f j k A]
  let φ := fun m α => harmonicProj 6 m (fun ξ => u ξ α)
  change _ = ∑ α, ⟪A (φ j α), φ k α⟫
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun α _ => L2.integrable_inner (𝕜 := ℝ) (A (φ j α)) (φ k α))]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun α => coeFn_quadraticOp e w (φ j α))] with ξ hξ
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine sum_congr rfl fun α _ => ?_
  unfold A
  rw [hξ α]
  change ζ ξ * ⟪φ j α ξ, φ k α ξ⟫ = ⟪ζ ξ * φ j α ξ, φ k α ξ⟫
  simp only [RCLike.inner_apply, conj_trivial]
  ring

end HarmonicMap
