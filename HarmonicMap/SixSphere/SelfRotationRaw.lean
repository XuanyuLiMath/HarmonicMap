module

public import HarmonicMap.SixSphere.SelfRotationPairing
public import HarmonicMap.SixSphere.SelfRotationFourth
public import HarmonicMap.SixSphere.SelfRotationTensors

/-!
# The degree-two rotation coefficient before estimating the slices

III.1.18, `main.tex` lines 8760–8818. Transfer the symmetrization
bound to the harmonic functions by the two lowering identities.
The estimate also applies to a quadratic supported on a subset
of the source pairs.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem rotation_scale {J N S G n : ℝ} (hJ : J = 2 / 63 * N)
    (hG : G = 24 / (7 * 9 * 11 * 13) * n) (h : J ^ 2 ≤ S / 12 * G) :
    |Real.sqrt 63 * N| ^ 2 ≤ 378 / (143 * 6) * (63 / 2 * S) * n := by
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)]
  rw [hJ, hG] at h
  linarith only [h]

/-- The rotation pairing with the two restricted costs retained. -/
theorem self_rotation_raw (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (hl : ∀ i, b i (Fin.last 6) = 0) (p q : Fin 7 → 𝓛)
    (hp : ∀ i, p i ∈ sphericalHarmonic 6 2) (hq : ∀ i, q i ∈ sphericalHarmonic 6 4) :
    let F := fun i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) (p i))
    let M := ∑ i, ∑ c, ∑ d, ‖F i c d‖ ^ 2
    let H := ∑ i, ∑ l ∈ univ.erase (Fin.last 6), ∑ d, ‖F i l d‖ ^ 2
    let W := ∑ i, ∑ h, ∑ l, (if h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6 then
      (b i h ^ 2 + b i l ^ 2) * ‖F i h l‖ ^ 2 else 0)
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h * ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (p i)), q h⟫
    |N| ^ 2 ≤ 378 / (143 * 6) * (63 / 2 * (M + 2 * H + W)) * ∑ h, ‖q h‖ ^ 2 := by
  intro F M H W N
  let G := fun h a i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c)
    (dirStep 6 2 (e i) (dirStep 6 3 (e a) (q h))))
  have hf (h) := self_rotation_fourth e (hq h)
  have hm : (∑ h, ∑ a, ∑ i, ∑ c, ∑ d, ‖G h a i c d‖ ^ 2) =
      24 / (7 * 9 * 11 * 13) * ∑ h, ‖q h‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun h _ => (hf h).2.2.2
  have hsym (i c d) : F i c d = F i d c := dirStep_second_comm (e d) (e c) (hp i)
  exact rotation_scale (self_rotation_pairing e b p q hp hq) hm
    (self_rotation_tensors hb hb' hl F G hsym (fun h => (hf h).1)
      (fun h => (hf h).2.1) (fun h => (hf h).2.2.1))

end HarmonicMap
