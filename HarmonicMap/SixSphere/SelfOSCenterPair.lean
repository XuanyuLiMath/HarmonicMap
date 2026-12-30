module

public import HarmonicMap.SixSphere.SelfDeltaProduct
import HarmonicMap.Sphere.Isometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Centered angular pairing after trace removal

III.4G.4, (4G.1) of `main.tex`. Removing the trace from the two
displacements contributes a product of their odd and even traces.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem os_center_norm {p : 𝔽 → 𝔽} (hp : Continuous fun η : 𝕋 => p η)
    (m : 𝔽) (c : ℝ) :
    (∫ η : 𝕋, ‖p η - c • (η : 𝔽) - m‖ ^ 2 ∂σ) =
      (∫ η : 𝕋, ‖p η - m‖ ^ 2 ∂σ) - 2 * c * (∫ η : 𝕋, ⟪p η, (η : 𝔽)⟫ ∂σ) + c ^ 2 := by
  have iη : Integrable (fun η : 𝕋 => (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ continuous_subtype_val
  have hη : (∫ η : 𝕋, (η : 𝔽) ∂σ) = 0 :=
    sphere_integral_eq_zero_of_odd' (d := 5) (f := fun x => x) fun _ => rfl
  have ip : Integrable (fun η : 𝕋 => (⟪p η, (η : 𝔽)⟫ : ℝ)) σ :=
    integrable_sphere_of_continuous 5 _ (hp.inner continuous_subtype_val)
  have im : Integrable (fun η : 𝕋 => (⟪m, (η : 𝔽)⟫ : ℝ)) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_const.inner continuous_subtype_val)
  have iq : Integrable (fun η : 𝕋 => ‖p η - m‖ ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ ((hp.sub continuous_const).norm.pow 2)
  have h (η : 𝕋) : ‖p η - c • (η : 𝔽) - m‖ ^ 2 =
      ‖p η - m‖ ^ 2 - 2 * c * (⟪p η, (η : 𝔽)⟫ - ⟪m, (η : 𝔽)⟫) + c ^ 2 := by
    rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right, inner_sub_left,
      norm_smul, mem_sphere_zero_iff_norm.mp η.2, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  simp only [h]
  rw [integral_add (iq.sub' ((ip.sub' im).const_mul (2 * c))) (integrable_const _),
    integral_sub iq ((ip.sub' im).const_mul (2 * c)), integral_const_mul,
    integral_sub ip im, integral_inner iη, hη, inner_zero_right, sub_zero,
    integral_const, probReal_univ, one_smul]

private theorem os_center_product {x y : 𝔽 → 𝔽}
    (hx : Continuous fun η : 𝕋 => x η) (hy : Continuous fun η : 𝕋 => y η) :
    let M := fun p : 𝔽 → 𝔽 => ∫ η : 𝕋, p η ∂σ
    let Q := fun (p : 𝔽 → 𝔽) (η : 𝕋) => p η - (η : 𝔽) - M p
    let b := fun w => (1 / 2 : ℝ) • ((x w - w) + (-1 : ℝ) • (y w - w))
    let c := fun w => (1 / 2 : ℝ) • ((x w - w) + (1 : ℝ) • (y w - w))
    (∫ η : 𝕋, ⟪b η - M b, c η - M c⟫ ∂σ) =
      ((∫ η, ‖Q x η‖ ^ 2 ∂σ) - (∫ η, ‖Q y η‖ ^ 2 ∂σ)) / 4 := by
  intro M Q b c
  have iη : Integrable (fun η : 𝕋 => (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ continuous_subtype_val
  have hη : (∫ η : 𝕋, (η : 𝔽) ∂σ) = 0 :=
    sphere_integral_eq_zero_of_odd' (d := 5) (f := fun x => x) fun _ => rfl
  have ix := integrable_sphere_of_continuous 5 _ hx
  have iy := integrable_sphere_of_continuous 5 _ hy
  have hb : M b = (1 / 2 : ℝ) • (M x - M y) := by
    simp only [M, b, neg_one_smul, ← sub_eq_add_neg]
    rw [integral_smul, integral_sub (ix.sub' iη) (iy.sub' iη), integral_sub ix iη,
      integral_sub iy iη, hη, sub_zero, sub_zero]
  have hc : M c = (1 / 2 : ℝ) • (M x + M y) := by
    simp only [M, c, one_smul]
    rw [integral_smul, integral_add (ix.sub' iη) (iy.sub' iη), integral_sub ix iη,
      integral_sub iy iη, hη, sub_zero, sub_zero]
  have h (η : 𝕋) : ⟪b η - M b, c η - M c⟫ =
      ⟪(1 / 2 : ℝ) • (Q x η + Q y η), (1 / 2 : ℝ) • (Q x η - Q y η)⟫ := by
    rw [real_inner_comm, hb, hc]
    simp only [b, c, Q, one_smul, neg_one_smul, ← smul_sub]
    congr 2 <;> abel
  have cq (p : 𝔽 → 𝔽) (hp : Continuous fun η : 𝕋 => p η) : Continuous (Q p) :=
    (hp.sub continuous_subtype_val).sub continuous_const
  simp only [h]
  exact self_delta_product (cq x hx) (cq y hy)

/-- Trace correction to the mixed product of centered displacements at opposite heights. -/
theorem self_os_center_pair {x y : 𝔽 → 𝔽}
    (hx : Continuous fun η : 𝕋 => x η) (hy : Continuous fun η : 𝕋 => y η) :
    let J := fun p : 𝔽 → 𝔽 => ∫ η : 𝕋, ⟪p η, (η : 𝔽)⟫ ∂σ
    let M := fun p : 𝔽 → 𝔽 => ∫ η : 𝕋, p η ∂σ
    let R := fun (p : 𝔽 → 𝔽) (η : 𝕋) => p η - J p • (η : 𝔽) - M p
    let b := fun w => (1 / 2 : ℝ) • ((x w - w) + (-1 : ℝ) • (y w - w))
    let c := fun w => (1 / 2 : ℝ) • ((x w - w) + (1 : ℝ) • (y w - w))
    (∫ η : 𝕋, ⟪(1 / 2 : ℝ) • (R x η + R y η), (1 / 2 : ℝ) • (R x η - R y η)⟫ ∂σ) =
      (∫ η : 𝕋, ⟪b η - M b, c η - M c⟫ ∂σ) - ((J y - J x) / 2) * (1 - (J x + J y) / 2) := by
  intro J M R b c
  let Q := fun (p : 𝔽 → 𝔽) (η : 𝕋) => p η - (η : 𝔽) - M p
  have cr (p : 𝔽 → 𝔽) (hp : Continuous fun η : 𝕋 => p η) : Continuous (R p) :=
    (hp.sub (continuous_subtype_val.const_smul (J p))).sub (continuous_const (y := M p))
  have hr := self_delta_product (cr x hx) (cr y hy)
  have hq : (∫ η : 𝕋, ⟪b η - M b, c η - M c⟫ ∂σ) =
      ((∫ η, ‖Q x η‖ ^ 2 ∂σ) - (∫ η, ‖Q y η‖ ^ 2 ∂σ)) / 4 := os_center_product hx hy
  dsimp only at hr
  rw [hr, hq]
  have hn (p : 𝔽 → 𝔽) (hp : Continuous fun η : 𝕋 => p η) :
      (∫ η, ‖R p η‖ ^ 2 ∂σ) = (∫ η, ‖Q p η‖ ^ 2 ∂σ) - (J p - 1) ^ 2 := by
    have h₁ := os_center_norm hp (M p) 1
    simp only [one_smul] at h₁
    unfold Q R
    rw [os_center_norm hp (M p) (J p), h₁]
    unfold J
    ring
  rw [hn x hx, hn y hy]
  ring

end HarmonicMap
