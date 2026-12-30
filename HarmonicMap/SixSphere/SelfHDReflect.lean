module

public import HarmonicMap.SixSphere.SelfHDReflectPolar
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.LinearCombination

/-!
# Reflection of the full adjacent interaction

III.4G.4 and III.5B.2 of `main.tex`. The reflected field has the
opposite derivative sign because the height variable is reversed.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem hd_reflect_trace {F G : 𝔽 → 𝔽}
    (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt G) {0}ᶜ)
    (d : 𝔽) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let T := fun (B : 𝔽 → 𝔽) (η : 𝕋) => ∑ i, (⟪fderiv ℝ (homExt B) η (e i), e i⟫ : ℝ)
    let I := fun (B : 𝔽 → 𝔽) => ∫ η : 𝕋, T B η * ⟪B η, d⟫ ∂σ
    I F + I G = 2 * (I ((1 / 2 : ℝ) • (F + G)) + I ((1 / 2 : ℝ) • (F - G))) := by
  intro e T I
  have ct {B : 𝔽 → 𝔽} (hb : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) : Continuous (T B) := by
    have hd : Continuous (fun η : 𝕋 => fderiv ℝ (homExt B) η) :=
      (hb.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).comp_continuous
        continuous_subtype_val (fun η => ne_of_mem_sphere η.2 one_ne_zero)
    exact continuous_finsetSum _ fun i _ =>
      (hd.clm_apply (continuous_const (y := e i))).inner continuous_const
  have hp (η : 𝕋) : T ((1 / 2 : ℝ) • (F + G)) η = 1 / 2 * (T F η + T G η) := by
    have h : fderiv ℝ (homExt ((1 / 2 : ℝ) • (F + G))) η =
        (1 / 2 : ℝ) • (fderiv ℝ (homExt F) η + fderiv ℝ (homExt G) η) :=
      (((hasFDerivAt_homExt_sphere hf η.2).add
        (hasFDerivAt_homExt_sphere hg η.2)).const_smul (1 / 2 : ℝ)).fderiv
    simp only [T, h, smul_apply, add_apply,
      real_inner_smul_left, inner_add_left, ← mul_sum, sum_add_distrib]
  have hm (η : 𝕋) : T ((1 / 2 : ℝ) • (F - G)) η = 1 / 2 * (T F η - T G η) := by
    have h : fderiv ℝ (homExt ((1 / 2 : ℝ) • (F - G))) η =
        (1 / 2 : ℝ) • (fderiv ℝ (homExt F) η - fderiv ℝ (homExt G) η) :=
      (((hasFDerivAt_homExt_sphere hf η.2).sub
        (hasFDerivAt_homExt_sphere hg η.2)).const_smul (1 / 2 : ℝ)).fderiv
    simp only [T, h, smul_apply, sub_apply,
      real_inner_smul_left, inner_sub_left, ← mul_sum, sum_sub_distrib]
  have h := self_hd_reflect_product (ct hf) (ct hg)
    ((continuous_sphere_restrict hf.continuousOn).inner (𝕜 := ℝ) (continuous_const (y := d)))
    ((continuous_sphere_restrict hg.continuousOn).inner (𝕜 := ℝ) (continuous_const (y := d)))
  simpa only [I, hp, hm, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, real_inner_smul_left,
    inner_add_left, inner_sub_left] using h

private theorem hd_reflect_radial {F G D E : 𝕋 → 𝔽} (hf : Continuous F) (hg : Continuous G)
    (hd : Continuous D) (he : Continuous E) (a : 𝔽) :
    (∫ η : 𝕋, ⟪(η : 𝔽), D η⟫ * ⟪F η, a⟫ ∂σ) -
      (∫ η : 𝕋, ⟪(η : 𝔽), E η⟫ * ⟪G η, a⟫ ∂σ) =
    2 * ((∫ η : 𝕋, ⟪(η : 𝔽), (1 / 2 : ℝ) • (D η - E η)⟫ *
          ⟪(1 / 2 : ℝ) • (F η + G η), a⟫ ∂σ) +
      ∫ η : 𝕋, ⟪(η : 𝔽), (1 / 2 : ℝ) • (D η + E η)⟫ *
          ⟪(1 / 2 : ℝ) • (F η - G η), a⟫ ∂σ) := by
  have h := self_hd_reflect_product (continuous_subtype_val.inner (𝕜 := ℝ) hd)
    (continuous_subtype_val.inner (𝕜 := ℝ) he).neg
    (hf.inner (𝕜 := ℝ) (continuous_const (y := a)))
    (hg.inner (𝕜 := ℝ) (continuous_const (y := a)))
  simpa only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, Pi.neg_apply, neg_mul, integral_neg, sub_neg_eq_add,
    ← sub_eq_add_neg] using h

private theorem hd_reflect_algebra (z a b c d A B C D p q r s P Q R S : ℝ)
    (ha : a + A = 2 * (p + P)) (hb : b + B = 2 * (q + Q))
    (hc : c + C = 2 * (r + R)) (hd : d - D = 2 * (s + S)) :
    (1 / 2 * a + b + 2 * c - 2 * z * d + (1 / 2 * A + B + 2 * C - 2 * -z * D)) / 2 =
      1 / 2 * p + q + 2 * r - 2 * z * s + (1 / 2 * P + Q + 2 * R - 2 * z * S) := by
  linear_combination ha / 4 + hb / 2 + hc - z * hd

/-- The two reflected latitudes give the interactions of both height parities. -/
theorem self_hd_reflect {F G D E : 𝔽 → 𝔽}
    (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt G) {0}ᶜ)
    (hd : Continuous fun η : 𝕋 => D η) (he : Continuous fun η : 𝕋 => E η)
    (z : ℝ) (b v : 𝔽) :
    (selfHDInteraction F D z b v + selfHDInteraction G E (-z) b v) / 2 =
      selfHDInteraction ((1 / 2 : ℝ) • (F + G)) ((1 / 2 : ℝ) • (D - E)) z b v +
      selfHDInteraction ((1 / 2 : ℝ) • (F - G)) ((1 / 2 : ℝ) • (D + E)) z b v := by
  have cf := continuous_sphere_restrict hf.continuousOn
  have cg := continuous_sphere_restrict hg.continuousOn
  have hi (a : 𝔽) :
      (∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ * ⟪F η, a⟫ ∂σ) +
        (∫ η : 𝕋, ⟪(η : 𝔽), G η⟫ * ⟪G η, a⟫ ∂σ) =
      2 * ((∫ η : 𝕋, ⟪(η : 𝔽), (1 / 2 : ℝ) • (F η + G η)⟫ *
            ⟪(1 / 2 : ℝ) • (F η + G η), a⟫ ∂σ) +
        ∫ η : 𝕋, ⟪(η : 𝔽), (1 / 2 : ℝ) • (F η - G η)⟫ *
            ⟪(1 / 2 : ℝ) • (F η - G η), a⟫ ∂σ) := by
    simpa only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_left,
      inner_add_right, inner_sub_right] using
      self_hd_reflect_product (continuous_subtype_val.inner (𝕜 := ℝ) cf)
        (continuous_subtype_val.inner (𝕜 := ℝ) cg)
        (cf.inner (𝕜 := ℝ) (continuous_const (y := a)))
        (cg.inner (𝕜 := ℝ) (continuous_const (y := a)))
  simp only [selfHDInteraction, selfPairDOne, selfPairP, selfPairD, neg_sq]
  apply hd_reflect_algebra
  · exact self_hd_reflect_norm cf cg _
  · exact hi _
  · exact hd_reflect_trace hf hg _
  · exact hd_reflect_radial cf cg hd he _

end HarmonicMap
