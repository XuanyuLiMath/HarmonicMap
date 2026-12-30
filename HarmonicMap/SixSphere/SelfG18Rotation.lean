module

public import HarmonicMap.SixSphere.SelfRotationRaw
public import HarmonicMap.SixSphere.SelfRotationBudget

/-!
# The rotation pairing on mixed quadratics

III.1.26, `main.tex` lines 10207–10216. In the twice-lowered tensor
of a mixed quadratic exactly one index is the last axis. Symmetry
puts half the squared mass on the first six rows, and the double swap
has no contribution. The other quadratic components use the weighted
estimate of (SN3) with their own slice moment.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem eighteen_half {E : Type*} [NormedAddCommGroup E] (F : Fin 7 → Fin 7 → E)
    (hsym : ∀ c d, F c d = F d c)
    (hs : ∀ c d, (c = Fin.last 6 ↔ d = Fin.last 6) → F c d = 0) :
    (∑ c, ∑ d, ‖F c d‖ ^ 2) = 2 * ∑ c ∈ univ.erase (Fin.last 6), ∑ d, ‖F c d‖ ^ 2 := by
  have hrow (c : Fin 7) (hc : c ≠ Fin.last 6) :
      (∑ d, ‖F c d‖ ^ 2) = ‖F (Fin.last 6) c‖ ^ 2 := by
    rw [hsym (Fin.last 6) c]
    refine sum_eq_single_of_mem _ (mem_univ _) fun d _ hd => ?_
    rw [hs c d (iff_of_false hc hd), norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hlast : (∑ d, ‖F (Fin.last 6) d‖ ^ 2) =
      ∑ c ∈ univ.erase (Fin.last 6), ∑ d, ‖F c d‖ ^ 2 := by
    rw [← sum_erase_add univ _ (mem_univ (Fin.last 6)),
      hs (Fin.last 6) (Fin.last 6) Iff.rfl, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact sum_congr rfl fun c hc => (hrow c (mem_erase.mp hc).1).symm
  rw [← sum_erase_add univ _ (mem_univ (Fin.last 6)), hlast, two_mul]

private theorem eighteen_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (p : Fin 7 → 𝓛) (hp : ∀ i, p i ∈ sphericalHarmonic 6 2) :
    let F := fun i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) (p i))
    (∑ i, ∑ c, ∑ d, ‖F i c d‖ ^ 2) = 2 / 63 * ∑ i, ‖p i‖ ^ 2 := by
  intro F
  rw [mul_sum]
  exact sum_congr rfl fun i _ => (self_rotation_quadratic e (hp i)).1

private theorem eighteen_rotation_factor {M H W P : ℝ} (hP : 0 ≤ P) (hM : M = 2 / 63 * P)
    (hH : M = 2 * H) (hW : W = 0) :
    378 / (143 * 6) * (63 / 2 * (M + 2 * H + W)) ≤ 0.882 * P := by
  linarith only [hP, hM, hH, hW]

/-- The mixed input in (SN3) has squared rotation factor at most .882. -/
theorem self_g_eighteen_rotation (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (hl : ∀ i, b i (Fin.last 6) = 0) (p q : Fin 7 → 𝓛)
    (hp : ∀ i, p i ∈ sphericalHarmonic 6 2) (hq : ∀ i, q i ∈ sphericalHarmonic 6 4)
    (hmix : ∀ i c d, (c = Fin.last 6 ↔ d = Fin.last 6) →
      dirStep 6 0 (e d) (dirStep 6 1 (e c) (p i)) = 0) :
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h * ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (p i)), q h⟫
    |N| ^ 2 ≤ 0.882 * (∑ i, ‖p i‖ ^ 2) * ∑ h, ‖q h‖ ^ 2 := by
  intro N
  let F := fun i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) (p i))
  have hsym (i c d) : F i c d = F i d c := dirStep_second_comm (e d) (e c) (hp i)
  have hH : (∑ i, ∑ c, ∑ d, ‖F i c d‖ ^ 2) =
      2 * ∑ i, ∑ c ∈ univ.erase (Fin.last 6), ∑ d, ‖F i c d‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => eighteen_half (F i) (hsym i) (hmix i)
  have hW : (∑ i, ∑ h, ∑ l, (if h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6 then
      (b i h ^ 2 + b i l ^ 2) * ‖F i h l‖ ^ 2 else 0)) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun h _ => sum_eq_zero fun l _ => ?_
    by_cases hh : h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6
    · have hf : F i h l = 0 := hmix i h l (iff_of_false hh.2.1 hh.2.2)
      rw [ite_eq_left hh, hf, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · exact ite_eq_right hh
  refine (self_rotation_raw e hb hb' hl p q hp hq).trans ?_
  exact mul_le_mul_of_nonneg_right (eighteen_rotation_factor (sum_nonneg fun _ _ => sq_nonneg _)
    (eighteen_mass e p hp) hH hW) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The weighted form of (SN3) on arbitrary quadratic and quartic inputs
with the slice moment of the quadratic input. -/
theorem self_g_eighteen_rotation_weighted (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hx : Antitone x) (hx0 : 0 ≤ x 6) (h₆ : 0.53 ≤ x 5)
    (hs : ∑ i, x i = 7) (hd : spread x ≤ 0.25) {m : ℝ} (hm : 0 < m) (hm' : m ≤ x 5)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (hl : ∀ i, b i (Fin.last 6) = 0)
    (he : ∀ i h l, h ≠ l → h ≠ Fin.last 6 → l ≠ Fin.last 6 →
      b i h ^ 2 + b i l ^ 2 ≤ 1.33 * ((x h + x l) / 2 - 0.135))
    (p q : Fin 7 → 𝓛) (hp : ∀ i, p i ∈ sphericalHarmonic 6 2)
    (hq : ∀ i, q i ∈ sphericalHarmonic 6 4) {θ : ℝ}
    (hθ : let F := fun i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) (p i))
          (∑ i, ∑ c, x c * ∑ d, ‖F i c d‖ ^ 2) = 2 / 63 * (θ * ∑ i, ‖p i‖ ^ 2)) :
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h * ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (p i)), q h⟫
    |N| ^ 2 ≤ 378 / (143 * 6) * (1 + 2 * θ / m + 1.33 * (θ - 0.135)) *
      (∑ i, ‖p i‖ ^ 2) * ∑ h, ‖q h‖ ^ 2 := by
  intro N
  let F := fun i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) (p i))
  have hsym (i c d) : F i c d = F i d c := dirStep_second_comm (e d) (e c) (hp i)
  have htr (i) : ∑ c, F i c c = 0 := sum_dirStep_second e (hp i)
  have hW := self_rotation_budget hx hx0 h₆ hs hd hm hm' he F hsym htr (eighteen_mass e p hp) hθ
  refine (self_rotation_raw e hb hb' hl p q hp hq).trans ?_
  rw [mul_assoc (378 / (143 * 6) : ℝ) (1 + _ + _) (∑ i, ‖p i‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num))
    (sum_nonneg fun _ _ => sq_nonneg _)

end HarmonicMap
