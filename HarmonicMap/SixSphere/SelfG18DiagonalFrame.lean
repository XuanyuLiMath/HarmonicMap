module

public import HarmonicMap.SixSphere.SelfG18Diagonal
public import HarmonicMap.SixSphere.SelfG18Target
import HarmonicMap.Sphere.QuadraticEnergy

/-!
# The centered quadratic moment in the target frame

III.1.26, `main.tex` lines 10191–10240. Express the diagonal moment as
a sum over the target components, rotate to the chosen target frame,
then evaluate the trace-free multiplier on the downward slices.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

private theorem eighteen_diagonal_integral (u : 𝔼 → 𝔼) (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) :
    let ζ := fun ξ : 𝔼 => ∑ i, w i * ⟪ξ, e i⟫ ^ 2
    let A := quadraticOp (fun i => sphereMul 6 (e i)) w
    let φ := componentClass 2 u
    (∫ ξ, ζ ξ * ⟪harmonicPart u 2 ξ, harmonicPart u 2 ξ⟫ ∂μ) =
      ∑ α, ⟪A (φ α), φ α⟫ := by
  intro ζ A φ
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun α _ => L2.integrable_inner (𝕜 := ℝ) (A (φ α)) (φ α))]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun α => coeFn_quadraticOp e w (φ α))] with ξ hξ
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine sum_congr rfl fun α _ => ?_
  unfold A
  rw [hξ α]
  change ζ ξ * ⟪φ α ξ, φ α ξ⟫ = ⟪ζ ξ • φ α ξ, φ α ξ⟫
  rw [real_inner_smul_left]

/-- Evaluate the centered degree-two moment in any orthonormal target frame. -/
theorem self_g_eighteen_diagonal_frame {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let p := fun a => harmonicProj 6 2 (fun ξ => ⟪u ξ, f a⟫)
    (∫ ξ, ζ ξ * ⟪harmonicPart u 2 ξ, harmonicPart u 2 ξ⟫ ∂μ) =
      4 / 11 * (9 / 2 * ∑ a, ∑ i, (-r i) * ‖dirStep 6 1 (e i) (p a)‖ ^ 2) := by
  intro y r ζ p
  have hr : ∑ i, -r i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs ⊢
    simp only [r, ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_last _).ne,
      neg_zero, add_zero, sum_neg_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, y]
    linarith only [hs]
  let A := quadraticOp (fun i => sphereMul 6 (e i)) (fun i => -r i)
  refine (eighteen_diagonal_integral u e (fun i => -r i)).trans ?_
  refine (self_g_eighteen_target_pair hu f 2 2 A).symm.trans ?_
  exact self_g_eighteen_diagonal e p (fun _ => harmonicProj_mem 6 2 _) (fun i => -r i) hr

end HarmonicMap
