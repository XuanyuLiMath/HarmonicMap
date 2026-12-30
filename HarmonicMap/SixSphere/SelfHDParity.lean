module

public import HarmonicMap.Defs.SelfHD
import HarmonicMap.SixSphere.SelfAWFourContinuous
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.Hessian
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The ordinary strong trial at opposite latitudes

III.4G.4 and III.5B of `main.tex`, (W7). The angular currents and
the angular derivatives take the same parity as the displacement.
The radial derivatives take the opposite parity.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem hd_half_norm (u v : 𝔽) :
    (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 =
      ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 + ‖(1 / 2 : ℝ) • (u - v)‖ ^ 2 := by
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linarith only [parallelogram_law_with_norm ℝ u v]

private theorem hd_half_grad {F G : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt G) {0}ᶜ) (η : 𝕋) :
    (gradNormSq (homExt F) η + gradNormSq (homExt G) η) / 2 =
      gradNormSq (homExt fun w => (1 / 2 : ℝ) • (F w + G w)) η +
      gradNormSq (homExt fun w => (1 / 2 : ℝ) • (F w - G w)) η := by
  have f := hasFDerivAt_homExt_sphere hf η.2
  have g := hasFDerivAt_homExt_sphere hg η.2
  have ep : fderiv ℝ (homExt fun w => (1 / 2 : ℝ) • (F w + G w)) η =
      (1 / 2 : ℝ) • (fderiv ℝ (homExt F) η + fderiv ℝ (homExt G) η) :=
    ((f.add g).const_smul (1 / 2 : ℝ)).fderiv
  have em : fderiv ℝ (homExt fun w => (1 / 2 : ℝ) • (F w - G w)) η =
      (1 / 2 : ℝ) • (fderiv ℝ (homExt F) η - fderiv ℝ (homExt G) η) :=
    ((f.sub g).const_smul (1 / 2 : ℝ)).fderiv
  simp only [gradNormSq, ep, em, smul_apply, add_apply, sub_apply]
  rw [← sum_add_distrib, sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => hd_half_norm _ _

private theorem hd_half_current {F G : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt G) {0}ᶜ) (η : 𝕋) :
    currentOperator (fun w => (1 / 2 : ℝ) • (F w + G w)) η =
      (1 / 2 : ℝ) • (currentOperator F η + currentOperator G η) ∧
    currentOperator (fun w => (1 / 2 : ℝ) • (F w - G w)) η =
      (1 / 2 : ℝ) • (currentOperator F η - currentOperator G η) := by
  have df (j : Fin 6) := hasFDerivAt_homExt_sphere
    (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ) hf) η.2
  have dg (j : Fin 6) := hasFDerivAt_homExt_sphere
    (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ) hg) η.2
  constructor
  · ext i
    change ∑ j, angularDeriv i j (fun w => 1 / 2 * (F w j + G w j)) η =
      1 / 2 * ((∑ j, angularDeriv i j (fun w => F w j) η) +
        ∑ j, angularDeriv i j (fun w => G w j) η)
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have he : fderiv ℝ (homExt fun w => 1 / 2 * (F w j + G w j)) η =
        (1 / 2 : ℝ) • (fderiv ℝ (homExt fun w => F w j) η +
          fderiv ℝ (homExt fun w => G w j) η) :=
      (((df j).add (dg j)).const_smul (1 / 2 : ℝ)).fderiv
    simp only [angularDeriv, he, smul_apply, add_apply, smul_eq_mul]
    ring
  · ext i
    change ∑ j, angularDeriv i j (fun w => 1 / 2 * (F w j - G w j)) η =
      1 / 2 * ((∑ j, angularDeriv i j (fun w => F w j) η) -
        ∑ j, angularDeriv i j (fun w => G w j) η)
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have he : fderiv ℝ (homExt fun w => 1 / 2 * (F w j - G w j)) η =
        (1 / 2 : ℝ) • (fderiv ℝ (homExt fun w => F w j) η -
          fderiv ℝ (homExt fun w => G w j) η) :=
      (((df j).sub (dg j)).const_smul (1 / 2 : ℝ)).fderiv
    simp only [angularDeriv, he, smul_apply, sub_apply, smul_eq_mul]
    ring

private theorem hd_avg {f g p m : 𝕋 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : Continuous p) (hm : Continuous m) (h : ∀ η, (f η + g η) / 2 = p η + m η) :
    ((∫ η, f η ∂σ) + (∫ η, g η ∂σ)) / 2 = (∫ η, p η ∂σ) + (∫ η, m η ∂σ) := by
  have hi {u : 𝕋 → ℝ} (hu : Continuous u) : Integrable u σ :=
    (memLp_of_continuous_sphere hu).integrable (by norm_num)
  rw [← integral_add (hi hf) (hi hg), ← integral_div, ← integral_add (hi hp) (hi hm)]
  exact integral_congr_ae (Filter.Eventually.of_forall h)

private theorem hd_collect (B A l d V : ℝ)
    {a b c e f g h i j k m n p q t u v w x y : ℝ}
    (he : (a + b) / 2 = c + e) (hc : (f + g) / 2 = h + i)
    (hm : (j + k) / 2 = m + n) (ht : (p + q) / 2 = t + u) (hd : (v + w) / 2 = x + y) :
    (B * v + (A * (a - 5 * j) + l * (f - 5 * j) - d * j + V * (j - p)) +
      (B * w + (A * (b - 5 * k) + l * (g - 5 * k) - d * k + V * (k - q)))) / 2 =
    B * y + (A * (c - 5 * m) + l * (h - 5 * m) - d * m + V * (m - t)) +
      (B * x + (A * (e - 5 * n) + l * (i - 5 * n) - d * n + V * (n - u))) := by
  linear_combination A * he + l * hc + (V - 5 * A - 5 * l - d) * hm - V * ht + B * hd

/-- The ordinary trial splits at opposite heights with reversed derivative parity. -/
theorem self_hd_parity {F G D E : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt G) {0}ᶜ) (hd : Continuous fun η : 𝕋 => D η)
    (he : Continuous fun η : 𝕋 => E η) (z : ℝ) :
    (selfHDTrial F D z + selfHDTrial G E (-z)) / 2 =
      selfHDTrial (fun w => (1 / 2 : ℝ) • (F w + G w))
        (fun w => (1 / 2 : ℝ) • (D w - E w)) z +
      selfHDTrial (fun w => (1 / 2 : ℝ) • (F w - G w))
        (fun w => (1 / 2 : ℝ) • (D w + E w)) z := by
  let P := fun w => (1 / 2 : ℝ) • (F w + G w)
  let N := fun w => (1 / 2 : ℝ) • (F w - G w)
  have hp : ContDiffOn ℝ ∞ (homExt P) {0}ᶜ := (hf.add hg).const_smul (1 / 2 : ℝ)
  have hn : ContDiffOn ℝ ∞ (homExt N) {0}ᶜ := (hf.sub hg).const_smul (1 / 2 : ℝ)
  have cg {U : 𝔽 → 𝔽} (h : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) :
      Continuous fun η : 𝕋 => gradNormSq (homExt U) η :=
    (continuousOn_gradNormSq h).comp_continuous continuous_subtype_val
      fun η => ne_of_mem_sphere η.2 one_ne_zero
  have cc {U : 𝔽 → 𝔽} (h : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) :
      Continuous fun η : 𝕋 => (⟪U η, currentOperator U η⟫ : ℝ) :=
    (continuous_sphere_restrict h.continuousOn).inner (self_aw_four_continuous h)
  have cm {U : 𝔽 → 𝔽} (h : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) :
      Continuous fun η : 𝕋 => ‖U η‖ ^ 2 := (continuous_sphere_restrict h.continuousOn).norm.pow 2
  have ct {U : 𝔽 → 𝔽} (h : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) :
      Continuous fun η : 𝕋 => (⟪(η : 𝔽), U η⟫ : ℝ) ^ 2 :=
    (continuous_subtype_val.inner (continuous_sphere_restrict h.continuousOn)).pow 2
  have e₁ := hd_avg (cg hf) (cg hg) (cg hp) (cg hn) (hd_half_grad hf hg)
  have e₂ := hd_avg (cc hf) (cc hg) (cc hp) (cc hn) (by
    intro η
    obtain ⟨ep, en⟩ := hd_half_current hf hg η
    unfold P N
    rw [ep, en]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right]
    ring)
  have e₃ := hd_avg (cm hf) (cm hg) (cm hp) (cm hn) (fun η => hd_half_norm (F η) (G η))
  have e₄ := hd_avg (ct hf) (ct hg) (ct hp) (ct hn) (by
    intro η
    simp only [P, N, real_inner_smul_right, inner_add_right, inner_sub_right]
    ring)
  have e₅ := hd_avg (hd.norm.pow 2) (he.norm.pow 2)
    (((hd.add he).const_smul (1 / 2 : ℝ)).norm.pow 2)
    (((hd.sub he).const_smul (1 / 2 : ℝ)).norm.pow 2) (fun η => hd_half_norm (D η) (E η))
  simp only [selfHDTrial, neg_sq]
  exact hd_collect _ _ _ _ _ e₁ e₂ e₃ e₄ e₅

end HarmonicMap
