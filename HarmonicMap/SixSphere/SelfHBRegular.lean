module

public import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAWFourTangent
import HarmonicMap.SixSphere.SelfStrongBasis

/-!
# Smooth angular slices of the reflected displacement

III.5D.1 of `main.tex`, (HB). Project the link to the strong target
and subtract the angular position before combining opposite heights.
-/

open Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- The reflected displacement is smooth in the angular variable, including at the poles. -/
theorem self_hb_regular {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    ∀ z ∈ Icc (-1 : ℝ) 1, ContDiffOn ℝ ∞ (homExt (F z)) {0}ᶜ := by
  intro B a r Z q F z hz
  let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
  obtain ⟨C, -, -, hC⟩ := self_strong_basis f
  let L := C.toContinuousLinearMap.adjoint
  have hL : ⇑L = P := hC
  have hq (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ContDiffOn ℝ ∞ (homExt (q t)) {0}ᶜ := by
    have hs : ContDiffOn ℝ ∞ (homExt (fun w => u (Z t w))) {0}ᶜ :=
      (self_aw_four_profiles hu e f).2.2.2 t ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
    change ContDiffOn ℝ ∞ (homExt (fun w => P (u (Z t w)) - w)) {0}ᶜ
    rw [← hL]
    exact (self_aw_four_smooth hs 0 L).2
  have hn : -z ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  exact ((hq z hz).add ((hq (-z) hn).const_smul c)).const_smul (1 / 2 : ℝ)

end HarmonicMap
