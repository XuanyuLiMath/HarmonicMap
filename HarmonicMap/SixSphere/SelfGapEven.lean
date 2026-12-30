module

public import HarmonicMap.SixSphere.SelfRadialCompare
import HarmonicMap.SixSphere.SelfGapDerivative
import HarmonicMap.SixSphere.SelfGapEndpoint
import HarmonicMap.SixSphere.SelfGapPrimitive
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two even radial gaps by a single square completion

III.2D.1, `main.tex` lines 11526–11566. In the height variable the
weight is t^(2m) (1-t²)^n, where n = j − 1. The centered primitive vanishes
at both poles and at zero. Its square divided by the Jacobi weight
extends continuously at all three points. Only the weighted derivative
energy is required to be continuous at zero and the poles.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

private theorem boundary_algebra (L g h q f : ℝ) :
    L * g * (h * (g / q) - 2 * f) = L * (h * (g ^ 2 / q) - 2 * f * g) := by
  ring

private theorem even_boundary (m n : ℕ) {f G : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hG : ContinuousOn G (Icc (-1) 1))
    (hL : G (-1) = 0) (hZ : G 0 = 0) (hR : G 1 = 0)
    (hg : ∀ t ∈ Ioo (-1) 1, HasDerivAt G (t ^ (2 * m) * (1 - t ^ 2) ^ n * f t) t) :
    let s := fun t : ℝ => 1 - t ^ 2
    let L := 4 * (n : ℝ)
    let H := fun t => (2 * (m : ℝ) + 1) * s t - 2 * (n : ℝ) * t ^ 2
    let u := fun t => G t / (t ^ (2 * m + 1) * s t ^ (n + 1))
    ContinuousOn (fun t => L * G t * (H t * u t - 2 * f t)) (Icc (-1) 1) := by
  intro s L H u
  have hH : Continuous H := by unfold H s; fun_prop
  have hc := self_gap_endpoint m n hf hG hL hZ hR hg
  have he : ContinuousOn (fun t => L * (H t * (G t ^ 2 /
      (t ^ (2 * m + 1) * s t ^ (n + 1))) - 2 * f t * G t)) (Icc (-1) 1) :=
    continuousOn_const.mul ((hH.continuousOn.mul hc).sub ((continuousOn_const.mul hf).mul hG))
  exact he.congr fun t _ => boundary_algebra L (G t) (H t) _ (f t)

/-- Weighted gap 4n on centered even functions. Use m = 0 for the ordinary
even gap and m = 1 for the even gap with the extra squared height. -/
theorem self_gap_even_centered (m n : ℕ) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hm : (∫ t in (-1 : ℝ)..1, t ^ (2 * m) * (1 - t ^ 2) ^ n * f t) = 0)
    (hD : ContinuousOn (fun t => t ^ (2 * m) * (1 - t ^ 2) ^ n * D t ^ 2) (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, t ≠ 0 → HasDerivAt f (D t / (1 - t ^ 2)) t) :
    (∫ t in (-1 : ℝ)..1, 4 * (n : ℝ) * (t ^ (2 * m) * (1 - t ^ 2) ^ n) * f t ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, t ^ (2 * m) * (1 - t ^ 2) ^ n * D t ^ 2 := by
  obtain ⟨G, hG, hL, hZ, hR, hg⟩ := self_gap_primitive m n hf he hm
  let s := fun t : ℝ => 1 - t ^ 2
  let w := fun t => t ^ (2 * m) * s t ^ n
  let L := 4 * (n : ℝ)
  let H := fun t => (2 * (m : ℝ) + 1) * s t - 2 * (n : ℝ) * t ^ 2
  let u := fun t => G t / (t ^ (2 * m + 1) * s t ^ (n + 1))
  let ψ := fun t => L * G t * (H t * u t - 2 * f t)
  let E := fun t => w t * D t ^ 2
  let V := fun t => L * w t * f t ^ 2
  let R := fun t => |w t| * (D t + L * t * u t) ^ 2 +
    L * |w t| * (f t - H t * u t) ^ 2
  have hψ : ContinuousOn ψ (Icc (-1) 1) := even_boundary m n hf hG hL hZ hR hg
  have hE : ContinuousOn E (Icc (-1) 1) := hD
  have hw : Continuous w := by unfold w s; fun_prop
  have hV : ContinuousOn V (Icc (-1) 1) :=
    (continuousOn_const.mul hw.continuousOn).mul (hf.pow 2)
  have hF : ContinuousOn (fun t => E t - V t) (Icc (-1) 1) := hE.sub hV
  have hder : ∀ t ∈ Ioo (-1) 1, t ≠ 0 → HasDerivAt ψ (E t - V t - R t) t := by
    intro t ht ht₀
    have hs : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hn : 0 ≤ w t := by
      unfold w s
      rw [pow_mul]
      positivity
    unfold R
    rw [abs_of_nonneg hn]
    exact self_gap_derivative m n ht₀ hs (hd t ht ht₀) (hg t ht)
  have hgap := self_radial_compare (G := R) hψ hF hder (fun t => by unfold R L; positivity)
  have h₁ : ψ 1 = 0 := by simp [ψ, hR]
  have h₂ : ψ (-1) = 0 := by simp [ψ, hL]
  have le : (-1 : ℝ) ≤ 1 := by norm_num
  rw [h₁, h₂, sub_zero, intervalIntegral.integral_sub
    (hE.intervalIntegrable_of_Icc le) (hV.intervalIntegrable_of_Icc le), sub_nonneg] at hgap
  exact hgap

end HarmonicMap
