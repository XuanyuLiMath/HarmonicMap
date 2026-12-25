module

public import P2.Work_e5h

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The exterior step lies in the degree-`m` harmonics. -/
theorem wedgeStep_mem {d k : ℕ} (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d)
    (p : Fin (k + 1) × Fin (k + 1)) : wedgeStep m V G p ∈ sphericalHarmonic d m := by
  rw [wedgeStep]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (dirStep_mem m _ _) (dirStep_mem m _ _))

/-- A coordinate of a bivector of two smooth fields is smooth off the origin. -/
theorem contDiffOn_bivector_coord {k : ℕ} {a b : (𝔼 6) → 𝔼 k}
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (hb : ContDiffOn ℝ ∞ b {0}ᶜ)
    (p : Fin (k + 1) × Fin (k + 1)) :
    ContDiffOn ℝ ∞ (fun x => bivector (a x) (b x) p) {0}ᶜ := by
  have he : (fun x => bivector (a x) (b x) p)
      = fun x => (a x p.1 * b x p.2 - a x p.2 * b x p.1) / √2 := by
    funext x; rw [bivector_apply]
  rw [he]
  have h1 : ContDiffOn ℝ ∞ (fun x => a x p.1) {0}ᶜ :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.1).contDiff.comp_contDiffOn ha
  have h2 : ContDiffOn ℝ ∞ (fun x => a x p.2) {0}ᶜ :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.2).contDiff.comp_contDiffOn ha
  have h3 : ContDiffOn ℝ ∞ (fun x => b x p.1) {0}ᶜ :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.1).contDiff.comp_contDiffOn hb
  have h4 : ContDiffOn ℝ ∞ (fun x => b x p.2) {0}ᶜ :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.2).contDiff.comp_contDiffOn hb
  exact ((h1.mul h4).sub (h2.mul h3)).div_const _

/-- The current one-form, as a function on `ℝ⁷ \ {0}`, is smooth off the origin. -/
theorem contDiffOn_currentForm {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u) (i : Fin 7)
    (p : Fin (k + 1) × Fin (k + 1)) :
    ContDiffOn ℝ ∞ (fun x => (bivector (homExt u x) (conformalField u (EuclideanSpace.single i 1) x)
        - bivector (firstHarmonic u x)
          (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) x)
        - (5 / 2 : ℝ) • bivector (homExt u x - firstHarmonic u x)
          (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) x)) p) {0}ᶜ := by
  have hA : ContDiffOn ℝ ∞ (homExt fun x : 𝔼 6 => firstHarmonic u x) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (firstHarmonic u).contDiff.contDiffOn
  have cU : ContDiffOn ℝ ∞ (conformalField u (EuclideanSpace.single i 1)) {0}ᶜ :=
    contDiffOn_conformalField hu.contDiffOn _
  have cV : ContDiffOn ℝ ∞
      (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1)) {0}ᶜ :=
    contDiffOn_conformalField hA _
  have cfh : ContDiffOn ℝ ∞ (fun x : 𝔼 6 => firstHarmonic u x) {0}ᶜ :=
    (firstHarmonic u).contDiff.contDiffOn
  have hbiv1 := contDiffOn_bivector_coord hu.contDiffOn cU p
  have hbiv2 := contDiffOn_bivector_coord cfh cV p
  have hbiv3 := contDiffOn_bivector_coord (hu.contDiffOn.sub cfh) cV p
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  exact (hbiv1.sub hbiv2).sub (contDiffOn_const.mul hbiv3)

end HarmonicMap
