module

public import HarmonicMap.SixSphere.SelfEvenNineApplied
public import HarmonicMap.SixSphere.SelfEvenTenSplit
public import HarmonicMap.SixSphere.SelfEvenMoment
import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.SixSphere.AngularFrame

/-!
# The two moment costs in the link comparison

III.3C.4, `main.tex` lines 12599–12814. Apply (RE10) on the
strong and weak blocks of the reflected quadratic in (RE9).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- (RE10) in the full comparison for a smooth link. -/
theorem self_even_ten_applied {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    {R : Fin 7 → 𝔼 →L[ℝ] 𝔼} {g : Fin 7 → 𝔼 → ℝ}
    (hR : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (R α) (g α))
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let Y := sixHarmonics u x
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let M := fun j => ∫ ξ, Ξ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ
    let V := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let D := Matrix.diagonal (selfREWeight δ)
    let C := fun j => ∑ r, ⟪selfREField e D (selfREArray δ) (h j) (V j) r, V (j + 2) r⟫
    let H := selfDEHeight Y.z Y.w (spread x)
    let U := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪R α (e i), e j⟫ ^ 2
    let n := degreeMass u
    let m := Real.sqrt v
    let E := selfRadialEven T (V 2)
    let O := selfRadialOdd T (V 2)
    let a := fun r => ⟪sphereAverage u, f r⟫
    let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let b := fun r => ⟪B, f r⟫
    (1 - m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4)) +
      (8.88 * (1 - m) * selfOddMass O +
        (selfRETenCost e ℓ v 13.25 (selfStrongMoment a) (selfStrongMoment b) (selfStrongTarget E) +
          selfRETenCost e ℓ v 8.5 (selfWeakMoment a) (selfWeakMoment b) (selfWeakTarget E))) ≤
      8 * n 2 + (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
        1.9 * selfDECost H Y.θ U (weightedPair u 2) n
        - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i)) := by
  intro Y ℓ v δ Ξ M V h D C H U n m E O a B b
  have hV (j i) : V j i ∈ sphericalHarmonic 6 j := harmonicProj_mem 6 j _
  have hf := frame_facts hF hs
  obtain ⟨-, he, -, he', -⟩ := self_even_radial e hT h₀ hm (hV 2)
  have hz (r) := self_even_entry_even e hT h₀ hm (he r) (he' r)
  have hp := self_even_moment hu.toIsSmoothLink e f hT h₀ hm
  have hr := self_even_ten_split e E he hz hf.2.1 (hf.1 _) hl hv hv' (V 0) a b (hV 0)
    (fun r => (hp r).1) (fun r => (hp r).2)
  refine le_trans ?_ (self_even_nine_applied hu hF f hs ht hd hz' hv hl hv' hw hR hT h₀ hm)
  refine add_le_add le_rfl ?_
  rw [add_sub_assoc]
  refine add_le_add le_rfl ?_
  have hh : h 0 = 112 / 9 := by norm_num [h]
  change _ ≤ selfEvenForm e x E - 2 * (∑ r, ⟪selfREField e D (selfREArray δ) (h 0) (V 0) r, E r⟫)
  rw [hh]
  exact hr

end HarmonicMap
