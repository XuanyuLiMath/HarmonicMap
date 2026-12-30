module

public import HarmonicMap.SixSphere.SelfRotationSeries
public import HarmonicMap.SixSphere.SelfRotationNETwo
public import HarmonicMap.SixSphere.SelfRotationSNThree

/-!
# Rotation estimates in the matched frame

III.1.18, `main.tex` lines 8655–8818. Split the absolutely convergent
tail in (NE) into even and odd degrees. Only the even tail still
needs to be combined with the even-degree costs in III.1.20.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem rotation_split {N : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : HasSum (fun j : ℕ => (4 * (j : ℝ) + 14) * N j) 0) :
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N j| / (18 * t)
    Summable (fun i : ℕ => F (2 * i + 2)) ∧ Summable (fun i : ℕ => F (2 * i + 3)) ∧
      |N 1| / t ≤ 7 * |N 0| / (9 * t) + (∑' i : ℕ, F (2 * i + 2)) +
        ∑' i : ℕ, F (2 * i + 3) := by
  intro F
  obtain ⟨hs, hn⟩ := self_rotation_ne ht h
  have hf : Summable (fun j : ℕ => F (j + 2)) ∧
      |N 1| / t ≤ 7 * |N 0| / (9 * t) + ∑' j : ℕ, F (j + 2) := by
    simpa only [F, Nat.cast_add, Nat.cast_ofNat] using And.intro hs hn
  have he := hf.1.comp_injective (i := fun i : ℕ => 2 * i) (fun _ _ h => by simpa using h)
  have ho := hf.1.comp_injective (i := fun i : ℕ => 2 * i + 1) (fun _ _ h => by simpa using h)
  refine ⟨he, ho, ?_⟩
  rw [add_assoc, tsum_even_add_odd (f := fun j : ℕ => F (j + 2)) he ho]
  exact hf.2

/-- Estimates (NE), (NE1), (NE2) and (SN3) for the same rotation array
and frame under the bounds supplied by (G11). -/
theorem self_rotation_estimates {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.25)
    (h₆ : 0.53 ≤ x 5) (hX : x 0 ≤ 1.89) (hl : x (Fin.last 6) ≤ 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let D := sixHarmonics u x
    let P := fun (k : ℕ) i => harmonicProj 6 k (fun ξ => ⟪u ξ, f i⟫)
    let N := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N j| / (18 * D.t)
    let c := fun j : ℕ => 36 / 65 * (7 / 18) * ((2 * (j : ℝ) + 7) * (j + 2) * (j + 1) /
      ((2 * j + 9) * (j - 1) * (j + 10)))
    Summable (fun i : ℕ => F (2 * i + 2)) ∧ Summable (fun i : ℕ => F (2 * i + 3)) ∧
      |N 1| / D.t ≤ 7 * |N 0| / (9 * D.t) + (∑' i : ℕ, F (2 * i + 2)) +
        Real.sqrt (14 / 1755 * D.rOdd * D.R₀) ∧
      N 0 ^ 2 ≤ ‖sphereAverage u‖ ^ 2 * degreeMass u 2 ∧
      |N 2| ^ 2 ≤ 378 / (143 * 6) * (1 + 2 * D.θ / 0.53 + 1.33 * (D.θ - 0.135)) *
        degreeMass u 2 * degreeMass u 4 ∧
      ∀ j : ℕ, 3 ≤ j → F j ^ 2 ≤
        c j * D.q j * (sphericalEigenvalue 6 (j + 2) - 24) * D.q (j + 2) := by
  intro w A b D P N F c
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  obtain ⟨hw, hw₇, -⟩ := self_rotation_norm hsum hF.antitone (hx _) hl h₆ hX
  obtain ⟨-, hb, -, hb', -⟩ := self_rotation_array w hw hw₇
  obtain ⟨he, ho, hn⟩ := rotation_split (t := D.t) (sub_pos.mpr ht)
    (self_rotation_series hu hharm e f hb)
  have h0 := self_rotation_zero hu e f hb hb'
  exact ⟨he, ho, hn.trans (add_le_add le_rfl (self_rotation_ne_two hu ht x e f hb hb')),
    h0.1.trans (mul_le_mul_of_nonneg_left h0.2 (sq_nonneg _)),
    self_rotation_sn_three hu hF hs ht hd h₆ hX hl hv f (by norm_num) h₆,
    fun _ hj => self_rotation_ne_one hu ht x e f hb hb' hj⟩

end HarmonicMap
