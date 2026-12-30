module

public import HarmonicMap.SixSphere.SelfXOCertificate
public import HarmonicMap.SixSphere.SelfXOReduce
public import HarmonicMap.SixSphere.SelfXOTail
public import HarmonicMap.SixSphere.SelfXOAtZero
import HarmonicMap.SixSphere.AngularFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An independent estimate on the even tail

III.4D.3 of `main.tex`, (4D.2). Use (RE11) once at a = 1 and
γ = 0, independently of its later application. The estimate holds
on the full even tail, hence also on its strong radial projection.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Even mass from degree four onward, before taking angular means. -/
theorem self_xo_four_two_energy {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {α : Fin 7 → ℝ} (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hα₀ : ∀ i, 0 ≤ α i) (hα : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.226) (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    (r p : ℝ) (hp : p = 52 * r / 6.85) (hp₀ : 0 ≤ p) (hp' : p ≤ 1)
    (hr : let m := (∑ j : Fin 6, α j.castSucc) / 6
          r ^ 2 = 6 / (7 * (75 * Real.pi / 256) ^ 2) *
            ((∑ j : Fin 6, (α j.castSucc - m) ^ 2) / 7)) :
    36 * (∑' i : ℕ, degreeMass u (2 * i + 4)) < 0.147 := by
  refine self_xo_at_zero hu hF f hA hα₀ hα hs ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw ?_
  intro T U Y ℓ v δ J l n m V W E O φ p₀ q Z Rw s a c k Jₛ N S t b η d Dₛ Di Rₛ ρ ε Λ
    Aₛ T₃ Cₛ K M B b₂ E₂ O₂ R₁ R₀ Rᵧ a₀ γ t₀ Ps Py h₀
  have hs₀ : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hℓ := (frame_facts hF hs₀).1 (Fin.last 6)
  have hR := self_xo_reduce (l := l) (K := K) (N := N) (Rw := Rw) (e := e)
    (Z := selfEvenAngularMass e (selfStrongTarget E₂)) (O₂ := O₂) (W₂ := selfWeakTarget E₂)
    (E := E) (O := O) (W := W) (M := M) (B := b₂)
    (U := 11.68 * (∑ i, ∑ j, T₃ i j ^ 2) + ∑ i, 2 * c * (k * Di i * a i - b i) * T₃ i i)
    hℓ hv hv'.le h₀
  have hc := self_xo_certificate hu.toIsSmoothLink hF hs₀ hα₀ hα h₆ hl hv hv' hw r p hp hp₀ hp' hr
  refine lt_of_le_of_lt (self_xo_tail hu.toIsSmoothLink) (hR ?_ ?_ ?_)
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · have hm : 0 < 1 - Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) :=
      sub_pos.mpr ((Real.sqrt_lt hv (by norm_num : (0 : ℝ) ≤ 1)).mpr
        (hv'.trans (by norm_num)))
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hm.le) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (sq_nonneg _))
  · exact hc T₃

end HarmonicMap
