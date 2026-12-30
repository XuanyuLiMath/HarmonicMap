module

public import HarmonicMap.Defs.ArrayPairing
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.Ring

/-!
# Splitting the seventh column of two rotation fields

III.2B.1, `main.tex` lines 10935–10944 and 10966–10974. Orthogonality
of the first prescribed field to the axis leaves two scalar entries
and a vector pairing with a common height factor.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Separate the axial and height-weighted parts of a single column pairing. -/
theorem self_strong_column_split {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (h : ℝ) (b : 𝔼) (hb : ‖b‖ = 1) {v : 𝔼 → 𝔼}
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (ho : ∀ ξ, ⟪v ξ, b⟫ = (0 : ℝ))
    {g : 𝔼 → 𝔼} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let q := fun ξ => (⟪u ξ, v ξ⟫ : ℝ)
    shiftedJacobiBilin h u (arrayColumn (d := 6) u v 0 b) (arrayColumn (d := 6) u g 0 b) =
      scalarJacobiBilin h u q (fun ξ => ⟪u ξ, g ξ⟫) +
        (shiftedJacobiBilin h u (fun ξ => y ξ • v ξ) (fun ξ => y ξ • g ξ) -
          scalarJacobiBilin h u q (fun ξ => ⟪y ξ • g ξ, b⟫)) := by
  intro y q
  let p := fun ξ => (⟪u ξ, g ξ⟫ : ℝ)
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hq : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ := hu.contDiffOn.inner ℝ hv
  have hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ := hu.contDiffOn.inner ℝ hg
  have hqb : ContDiffOn ℝ ∞ (homExt fun ξ => q ξ • b) {0}ᶜ := hq.smul contDiffOn_const
  have hpb : ContDiffOn ℝ ∞ (homExt fun ξ => p ξ • b) {0}ᶜ := hp.smul contDiffOn_const
  have hyv : ContDiffOn ℝ ∞ (homExt fun ξ => y ξ • v ξ) {0}ᶜ := hy.smul hv
  have hyg : ContDiffOn ℝ ∞ (homExt fun ξ => y ξ • g ξ) {0}ᶜ := hy.smul hg
  have hV := contDiffOn_homExt_arrayColumn hu.contDiffOn hv 0 b
  have he (w : 𝔼 → 𝔼) : arrayColumn (d := 6) u w 0 b =
      fun ξ => (⟪u ξ, w ξ⟫ : ℝ) • b + (-1 : ℝ) • (y ξ • w ξ) := by
    funext ξ
    simp only [arrayColumn, y, conformalField, zero_apply, map_zero, add_zero,
      neg_one_smul, sub_eq_add_neg]
  have hbV : (fun ξ => (⟪arrayColumn (d := 6) u v 0 b ξ, b⟫ : ℝ)) = q := by
    funext ξ
    simp only [he, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hb, one_pow, ho, mul_one, mul_zero, add_zero, q]
  rw [he g, shiftedJacobiBilin_comm, shiftedJacobiBilin_add_smul_left h (-1) hu.contDiffOn
    hpb hyg hV, shiftedJacobiBilin_comm h u (fun ξ => p ξ • b),
    shiftedJacobiBilin_smul_const h b hV hp, hbV,
    shiftedJacobiBilin_comm h u (fun ξ => y ξ • g ξ), he v,
    shiftedJacobiBilin_add_smul_left h (-1) hu.contDiffOn hqb hyv hyg,
    shiftedJacobiBilin_comm h u (fun ξ => q ξ • b),
    shiftedJacobiBilin_smul_const h b hyg hq, scalarJacobiBilin_comm h (fun ξ => ⟪y ξ • g ξ, b⟫) q]
  unfold p
  ring

end HarmonicMap
