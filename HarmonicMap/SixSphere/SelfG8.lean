module

public import HarmonicMap.SixSphere.SelfJFour
public import HarmonicMap.SixSphere.SelfG8Choice
public import HarmonicMap.SixSphere.SelfG8Upper
public import HarmonicMap.SixSphere.SelfLThreeAxes
import HarmonicMap.SixSphere.AngularFrame

/-!
# The spread bound (G8)

III.1.15, `main.tex` lines 8080–8161. The two smallest-axis
exclusions let us apply the centered trial in the same matched frame.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(G8)** for the frame of the (G7) reduction. -/
theorem self_g_eight {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.30) (hz' : (sixHarmonics u x).z < 0.44)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89) :
    spread x < 0.25 := by
  by_contra! hd₀
  obtain ⟨hl, h₆⟩ := self_l_three_axes hu hF hA hs ht ht' hZ hd hz' he' hze hw0 hX hd₀
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  obtain ⟨p, τ, hp, hp', hτ, hp₆, hp₇, hP, hm, hL, hL', hT, hlow⟩ :=
    self_g_eight_choice hx hsum hF.antitone hX.le hd₀ h₆ hl.le
  have hj := self_j_four hu hF hA hs ht ht' hZ hd hz' hze hw0 hX hp hp' h₆ hl.le hτ
    hp₆ hp₇ hP (hm.trans (by norm_num)) (hT.trans (by norm_num))
  have hz : 0 < (sixHarmonics u x).z := div_pos (sub_pos.mpr ht) hs0
  dsimp only at hj
  unfold spreadGain at hj
  rw [mul_add τ (0.585 * _) (0.13 * _),
    mul_left_comm τ (0.585 : ℝ), mul_left_comm τ (0.13 : ℝ)] at hj
  exact self_g_eight_upper hz hz'.le hd₀ hL hL' hm hT hlow hj

/-- An orthogonal self-link or a matched frame satisfying (G1) through (G8). -/
theorem isometry_or_g_eight_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
      (α x : Fin 7 → ℝ), IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      let D := sixScalars u x
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧
      linkEnergy u / (1 - D.B) - 6 < 1.8 ∧
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.065 ∧ D.z < 0.44 ∧
      D.z * D.eStar < 0.010 ∧ D.w < 0.0725 ∧ D.Z₀ < 0.50 ∧ 0.932 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 1.89 ∧ spread x < 0.25 := by
  rcases isometry_or_j_bounds_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd⟩
  · exact Or.inl h
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs, hw', hX,
    self_g_eight hu hF hA hs (sub_pos.mp ht) ht' hZ hd.le hz hb hp hw hX⟩

end HarmonicMap
