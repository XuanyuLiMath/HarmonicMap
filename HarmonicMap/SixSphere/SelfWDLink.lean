module

public import HarmonicMap.SixSphere.SelfWDInteraction
public import HarmonicMap.SixSphere.SelfWDSlice
public import HarmonicMap.SixSphere.SelfAWFourProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Degree two and the adjacent series on a smooth link

III.4E.4 of `main.tex`. Both heights give the same multiplier
of (2B.2). Use its coefficients in (WJ) and the two parts
of the moment budget.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem wd_profile (m b : 𝔽) (t R α p : ℝ) (ht : t ^ 2 < 1)
    (hR : 0 ≤ R) (hl : α ^ 2 ≤ 0.10) (hp : p ^ 2 ≤ 1) :
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let r := Real.sqrt (1 - t ^ 2)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let S := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let Q := 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * t ^ 2) + 0.369 * Real.sqrt R)
    let U := selfWDD false r R (α ^ 2) (p ^ 2) (Q ^ 2 / 8)
    let V := selfWDD true r R (α ^ 2) (p ^ 2) (Q ^ 2 / 8)
    S + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 →
      ‖J‖ ^ 2 ≤ 84.2 ^ 2 * τ ∧
      selfWDPair r (‖J‖ ^ 2) τ U V (selfWDHO (t ^ 2) τ) (selfWDHE (t ^ 2)) := by
  intro v j r J S τ Q U V hb
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
  have h := self_wj_expansion m b t ht'
  have g := self_wd_slice m b t R α p ht hR hl hp hb
  rw [h] at g
  exact g

/-- The reflected estimate on the angular slices at every interior height. -/
theorem self_wd_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (m b : 𝔽) (β Y α z p : ℝ)
    (hz : z ^ 2 < 1) (hl : α ^ 2 ≤ 0.10) (hp : p ^ 2 ≤ 1) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun t => selfWJCoeffB (ρ t) • b + selfWJCoeffV (ρ t) • v
    let S := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let x := z ^ 2
    let r := Real.sqrt (1 - x)
    let R := selfWRSixR β Y
    let l := α ^ 2
    let D := selfWRSixD β Y x
    let C := selfWRFourC β Y x
    let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * R + (395 - 76.5 * x) * l * x
    let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * R + (417 - 134.5 * x) * l * x
    let Q := 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * z ^ 2) + 0.369 * Real.sqrt R)
    let Z := Q ^ 2 / 8
    let E := fun i => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun i => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let T := fun t => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J t⟫ * y t η ^ 2 ∂σ) -
      ⟪sphereMul 5 (J t) (V 0 t), V 1 t⟫
    let H := fun t => (27.5 + 34 * τ) * ‖V 4 t‖ ^ 2 +
      (45 + 34 * τ) * (∑' i, ‖V (i + 5) t‖ ^ 2)
    let A := r * ((qE + 37 * p ^ 2) * ‖E 2‖ ^ 2 + (qO + 52 * p ^ 2) * ‖O 2‖ ^ 2)
    let M := ‖E 2‖ ^ 2 + ‖O 2‖ ^ 2
    let hO := selfWDHO x τ
    let hE := selfWDHE x
    S + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 →
    |(T z + T (-z)) / 2| + A + (D + 2.625 + 2.15) * M - 2 * α * z * C * ⟪E 2, O 2⟫ + Z * M ≤
      hO * ‖E 1‖ ^ 2 + hE * ‖O 1‖ ^ 2 +
      (22.49 + 53.31 * (1 - x) + 9.34 / (1 - x) - 14 * r) * M + 36 * ‖O 2‖ ^ 2 +
      τ * ((12 / r ^ 2 - 11.26) * ‖E 2‖ ^ 2 + (8 / r ^ 2 - 2) * ‖O 2‖ ^ 2) +
      (16.85 + 36 * τ) * ‖E 3‖ ^ 2 + (16.85 + 14 * τ) * ‖O 3‖ ^ 2 + (H z + H (-z)) / 2 := by
  intro I a a' ρ y v j J S τ x r R l D C qE qO Q Z E O V T H A M hO hE hb
  have hs : 0 ≤ τ := by unfold τ; positivity
  have hR : 0 ≤ R := by unfold R selfWRSixR; positivity
  obtain ⟨hj, h⟩ := wd_profile m b z R α p hz hR hl hp hb
  have hy (t : ℝ) (ht : t ^ 2 ≤ 1) : ContDiffOn ℝ ∞ (homExt (y t)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 t ht).inner ℝ contDiffOn_const
  have hJ : J (-z) = J z := by simp only [J, ρ, neg_sq]
  unfold T
  rw [hJ]
  exact self_wd_interaction (hy z hz.le) (hy (-z) (by rw [neg_sq]; exact hz.le))
    (J z) β Y α z p Z τ hz.le hs hj h

end HarmonicMap
