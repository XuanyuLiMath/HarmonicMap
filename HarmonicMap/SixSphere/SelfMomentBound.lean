module

public import HarmonicMap.SixSphere.SelfMomentNormalized
import HarmonicMap.SixSphere.SelfMomentCentered
import HarmonicMap.SixSphere.SelfMomentExclude
import HarmonicMap.SixSphere.SelfMomentSevenScaled
import HarmonicMap.SixSphere.SelfDiagonal
import HarmonicMap.SixSphere.AngularFrame

/-!
# The strict strong moment bound on a matched frame

III.3E, `main.tex` lines 13081–13605. If the strong moment
were too large, the common contraction would normalize the two
strong rows and the centered estimates would contradict (M.13).
-/

open Metric Matrix MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "μ" => sphereMeasure 𝔼

/-- The strong moments obey the additional joint constraint of III.3E. -/
theorem self_moment_bound {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
      0.060 * x (Fin.last 6) < 0.044) :
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let R := 75 * Real.pi / 256
    let S := (Real.sqrt 6 / (7 * R)) •
      Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
    let p := 52 * ‖S‖ / 6.85
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let a := P (sphereAverage u)
    let w := a + (0.2 : ℝ) • P b
    let g := 20 * ‖P b‖ ^ 2 + 280 * ‖w‖ ^ 2
    ‖S‖ ^ 2 = 6 / (7 * R ^ 2) * ((∑ j : Fin 6, (α j.castSucc - ρ) ^ 2) / 7) →
    p < 1 → g < 5 / 3 := by
  intro b ρ R S p P a w g hr hp
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  by_contra! hg
  let m := Real.sqrt v
  let β := Real.sqrt ((5 / 3) / g)
  obtain ⟨hβ, hβ', h₁, -, hm, hp₂, hD⟩ :=
    self_moment_normalized hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' hZ hz' hze hw hg
  have hsq : m ^ 2 = v := Real.sq_sqrt hv
  rw [hsq] at hD hp₂
  have hs' : (sixHarmonics u x).Z₀ < 0.50 := hZ.trans (by norm_num)
  have hs₀ : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hx, h₇, -⟩ := frame_facts hF hs₀
  obtain ⟨hfull, -, -, hj, hn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs₁ : firstHarmonicMass u ≤ 1 := hj.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  have hs₂ : 1 / 1.044 ≤ firstHarmonicMass u := by
    have hw₁ : (1 - firstHarmonicMass u) / firstHarmonicMass u < 0.044 := by
      change (sixHarmonics u x).w < 0.044
      linarith only [hw, hv, hx (Fin.last 6)]
    rw [div_le_iff₀ (by norm_num)]
    rw [div_lt_iff₀ hs₀] at hw₁
    linarith only [hw₁]
  have hα' := self_axis_sq hF hA
  obtain ⟨T, hT, h₀, hmul, U, hU, hu', ho, F, o, B, hf, hF', hTF, hB,
    ⟨hρ, hρ', ho₀, ho₁, hM, hN, hM', hN', hB', hF₁, hk⟩, -, -, hY, -, hR⟩ :=
    self_moment_centered hu hF f hA' hA hα hα' hs ht ht' hs' hd hz' hze hX h₆ hl hv hv' hw
      ‖S‖ p rfl (by unfold p; positivity) hp.le hr hm.le hp₂ hD
  have hnorm := (self_moment_seven_scaled a (P b) hβ.le h₁).2.2.1
  exact self_moment_exclude hu.toIsSmoothLink hu.harmonic hA' h₇ hT h₀ hmul B o β U F
    hU hu' ho hF' hf hB hTF hβ' hβ.le hs₂ hs₁ hα' (hx _) hl hv hm.le hD hnorm
    hρ hρ' ho₀ ho₁ hM hN hM' hN' hB' hF₁ hk hY (hR β hβ')

end HarmonicMap
