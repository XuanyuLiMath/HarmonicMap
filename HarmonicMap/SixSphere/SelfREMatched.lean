module

public import HarmonicMap.SixSphere.SelfREBounds
public import HarmonicMap.SixSphere.SelfREMass
public import HarmonicMap.SixSphere.SelfREFrame
public import HarmonicMap.SixSphere.SelfREEta
public import HarmonicMap.SixSphere.SelfRERho
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.DegreeSums

/-!
# The cubic estimates in the matched frame

III.3A.3, `main.tex` lines 11994–12139. Apply the two-sided estimate
to the normalized strong singular values. Return a single field
realizing both the strong expansion and the sharp cubic bound.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- **(RE14)** and the last component of (RE3) with p in the units of (SM). -/
theorem self_re_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hα : ∀ i, 0 ≤ α i) (hα₂ : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    (r p : ℝ) (hp : p = 52 * r / 6.85) (hp₀ : 0 ≤ p) (hp' : p ≤ 1)
    (hr : let m := (∑ j : Fin 6, α j.castSucc) / 6
          r ^ 2 = 6 / (7 * (75 * Real.pi / 256) ^ 2) *
            ((∑ j : Fin 6, (α j.castSucc - m) ^ 2) / 7)) :
    let s := firstHarmonicMass u
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let a := fun i : Fin 6 => Real.sqrt (x i.castSucc)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let Q := fun i j => -18 * a i * δ j - 16 * ((δ i - δ j) * a j - (S * δ i - T) / 6)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let V := fun j => harmonicProj 6 1 (fun ξ => ⟪u ξ, f j⟫)
    let P := fun i => (sphericalHarmonic 6 3).starProjection
      (selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) 16 V i)
    (0.2827 - 0.0339 * p - 0.0026 * p ^ 2 - 0.0206 * ℓ) * p ≤ Real.sqrt v ∧
      Real.sqrt v ≤ (0.290 + 0.0344 * p) * p ∧
      ‖P (Fin.last 6)‖ ^ 2 = (s * ℓ) * (4 * 11.5 ^ 2 / 693 + 72 * v / 11) ∧
      ∃ F : Fin 6 → 𝓛, (∀ i, F i ∈ sphericalHarmonic 6 3) ∧
      (∀ i, ⇑(F i) =ᵐ[μ] fun ξ => Real.sqrt s * ⟪(ξ : 𝔼), e i.castSucc⟫ *
        (∑ j : Fin 6, (Q i j - Q i i / 4) * ⟪(ξ : 𝔼), e j.castSucc⟫ ^ 2)) ∧
      (∀ i : Fin 6, ⇑(P i.castSucc) =ᵐ[μ] fun ξ =>
        Real.sqrt s * b i * ⟪(ξ : 𝔼), e i.castSucc⟫ *
          (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9) + F i ξ) ∧
      (∑ i, ‖F i‖ ^ 2) ≤ s * v * (0.708 - 1932 / 693 * η + 6.72 * p ^ 2) := by
  intro s ℓ v a δ S T Q η b V P
  obtain ⟨hx, h7, -⟩ := frame_facts hF hs
  have hℓ := hx (Fin.last 6)
  have hw₀ : (1 - s) / s ≤ 0.044 := by
    change (sixHarmonics u x).w ≤ _
    linarith only [hw, hv, hℓ]
  obtain ⟨hs', hα', -, ha₀, hn⟩ := self_re_frame hs hw₀ hα hα₂ hF.antitone h₆
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu
  have hs₁ : s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hNN j)
  obtain ⟨hd, hd2, -⟩ := self_re_spread h7 hl hv'
  have ha (i) : a i ^ 2 = (7 - ℓ) / 6 + δ i := by
    unfold a δ
    rw [Real.sq_sqrt (hx _)]
    ring
  have hV := self_re_scale_p hp hr
  obtain ⟨hm, hm', he⟩ := self_re_bounds a δ hd hd2 ha ha₀ hℓ hl hs' hs₁ hp₀ hp' hV hn
  have h7w := (self_re_weak hu hA hd hd2).2
  rw [hα₂] at h7w
  obtain ⟨F, hF3, hf, hP, hmass⟩ := self_re_mass hu hA hs.le hd hd2 ha (fun i => hα' i.castSucc)
  exact ⟨hm, hm', h7w, F, hF3, hf, hP, hmass.trans_le he⟩

end HarmonicMap
