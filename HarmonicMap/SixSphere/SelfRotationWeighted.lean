module

public import HarmonicMap.SixSphere.SelfRotationRaw
public import HarmonicMap.SixSphere.SelfRotationBudget
public import HarmonicMap.SixSphere.SelfRotationTheta

/-!
# The weighted degree-two rotation estimate

III.1.18, `main.tex` lines 8760–8818. Bound the partial and double
swaps by the weighted quadratic mass in the singular frame.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The weighted form of (SN3) for an arbitrary admissible skew array. -/
theorem self_rotation_weighted {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.25)
    (h₆ : 0.53 ≤ x 5) (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {m : ℝ} (hm : 0 < m) (hm' : m ≤ x 5) {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (hl : ∀ i, b i (Fin.last 6) = 0)
    (he : ∀ i h l, h ≠ l → h ≠ Fin.last 6 → l ≠ Fin.last 6 →
      b i h ^ 2 + b i l ^ 2 ≤ 1.33 * ((x h + x l) / 2 - 0.135)) :
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 2 i)), P 4 h⟫
    let θ := (sixHarmonics u x).θ
    |N| ^ 2 ≤ 378 / (143 * 6) * (1 + 2 * θ / m + 1.33 * (θ - 0.135)) *
      degreeMass u 2 * degreeMass u 4 := by
  intro P N θ
  have hP (j i) : P j i ∈ sphericalHarmonic 6 j := harmonicProj_mem _ _ _
  let F := fun i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) (P 2 i))
  have hsym (i c d) : F i c d = F i d c := dirStep_second_comm (e d) (e c) (hP 2 i)
  have htr (i) : ∑ c, F i c c = 0 := sum_dirStep_second e (hP 2 i)
  have hM : (∑ i, ∑ c, ∑ d, ‖F i c d‖ ^ 2) = 2 / 63 * degreeMass u 2 := by
    rw [← self_rotation_mass hu f 2, mul_sum]
    exact sum_congr rfl fun i _ => (self_rotation_quadratic e (hP 2 i)).1
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hW := self_rotation_budget hF.antitone (hx 6) h₆ hsum hd hm hm' he F hsym htr hM
    (self_rotation_theta hu hF hs ht f)
  refine (self_rotation_raw e hb hb' hl (P 2) (P 4) (hP 2) (hP 4)).trans ?_
  have hmass : ∑ h, ‖P 4 h‖ ^ 2 = degreeMass u 4 := self_rotation_mass hu f 4
  rw [hmass, mul_assoc (378 / (143 * 6) : ℝ) (1 + _ + _) (degreeMass u 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num))
    (degreeMass_nonneg u 4)

end HarmonicMap
