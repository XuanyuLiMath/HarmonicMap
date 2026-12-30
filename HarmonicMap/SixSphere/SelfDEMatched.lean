module

public import HarmonicMap.SixSphere.SelfDEColumn
public import HarmonicMap.SixSphere.SelfG16
public import HarmonicMap.SixSphere.SelfG14Frame
import HarmonicMap.SixSphere.AngularFrame

/-!
# (DE) and (FL4) in the frame used for the angular estimates

III.3A.1, `main.tex` lines 11794–11920. The energy bounds from (G16)
are independent of the frame. Choose the quadratic splitting once and
apply the comparison in every frame obeying the displacement bounds.
-/

open Metric Finset Matrix
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Isometry or (DE) and (FL4) in particular in the frame of (2B.3). -/
theorem isometry_or_de_self {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : 𝔼) 1, ∃ η ∈ sphere (0 : 𝔼) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : 𝔼) 1, u ξ = toEuclideanLin A ξ) ∨
    ∃ (T : Fin 7 → 𝔼 →L[ℝ] 𝔼) (h : Fin 7 → 𝔼 → ℝ),
      (∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (T α) (h α)) ∧
      ∀ (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (x : Fin 7 → ℝ), IsSingularFrame u e x →
      let D := sixHarmonics u x
      let ℓ := x (Fin.last 6)
      let v := spread x - (1 - ℓ) ^ 2 / 6
      ℓ ≤ 0.10 → 0 ≤ v → v < 0.059 → D.w + 0.29 * v + 0.060 * ℓ ≤ 0.044 →
      let l := D.s * ℓ
      let H := selfDEHeight D.z D.w (spread x)
      let W := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪T α (e i), e j⟫ ^ 2
      let L := selfDECost H D.θ W (weightedPair u 2) (degreeMass u)
      let n := degreeMass u
      (3.38 + 32.5 * v + 6.72 * ℓ) * D.B + 8 * n 2 +
        (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
        1.9 * L + 18 * n 3 +
        (∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * n (2 * i + 5)) ≤
          0.3393 * D.s + 0.8873 * D.s * v - 0.3838 * l ∧
      let δJ : ℝ := 9 / 4
      let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
      let cG := Λ ^ 2 / (1.1 * δJ)
      cG * (1 / 7 + D.t / 2 + 5 * l / 7) + 12.5 * (1 - D.s) + (5 / 7 + 1.25) * l <
        1.953 + 4.22 * l - 16.5 * D.B := by
  rcases isometry_or_g_sixteen_self hu hnc with hiso |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht₀, ht', _, _, hz, hze, _, hZ, hs, _⟩
  · exact Or.inl hiso
  choose T h hT using fun α => (exists_quadraticSplit_evenPart hu.toIsSmoothLink α).2
  refine Or.inr ⟨T, h, hT, ?_⟩
  intro e x hF D ℓ v hl hv hv' hw
  have ht : 6 < linkEnergy u := sub_pos.mp ht₀
  have hs' : 0.932 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hZ' : D.Z₀ < 0.50 := hZ.trans (by norm_num)
  obtain ⟨hx, hsum, -⟩ := frame_facts hF (lt_trans (by norm_num) hs')
  obtain ⟨-, hd, h₆, hX⟩ := self_g_fourteen_frame hF.antitone hsum (hx _) hl hv'.le
  exact ⟨self_de hu hF hs' ht ht' hZ' hd hz hze hX h₆ hl hv hv' hw hT,
    self_de_column hu hF hs' ht ht' hZ' hd hz hze hX h₆ hl hv hv' hw hT⟩

end HarmonicMap
