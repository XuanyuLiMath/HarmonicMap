module

public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfG18Parity
import HarmonicMap.SixSphere.SelfOddFlip
import Mathlib.Tactic.Abel

/-!
# Reflection parity for the odd cost

III.3B, `main.tex` lines 12142–12161. Simultaneous reflection of the
two inputs fixes both pairings, including the skew part of the field.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Split the mass, diagonal pairing and adjacent pairing by radial parity. -/
theorem self_odd_split_parity (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (w : Fin 7 → ℝ) (δ : Fin 6 → ℝ) (h : ℝ) (V W : Fin 7 → 𝓛) :
    let A := selfRadialEven T
    let B := selfRadialOdd T
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) w
    let F := selfREField e (Matrix.diagonal w) (selfREArray δ) h
    selfOddMass V = selfOddMass (A V) + selfOddMass (B V) ∧
    (∑ i, ⟪Q (V i), V i⟫) = (∑ i, ⟪Q (A V i), A V i⟫) + ∑ i, ⟪Q (B V i), B V i⟫ ∧
    (∑ i, ⟪F V i, W i⟫) = (∑ i, ⟪F (A V) i, A W i⟫) + ∑ i, ⟪F (B V) i, B W i⟫ := by
  intro A B Q F
  refine ⟨self_g_eighteen_parity_mass T V,
    self_g_eighteen_parity_pair T Q (self_reflection_quadratic e _ hm w) V V, ?_⟩
  have ha (i) : F (A V) i = A (F V) i := by
    unfold A selfRadialEven F
    rw [self_odd_flip e hm]
    simp only [self_re_field_diagonal, selfRESkew, map_smul, map_add, smul_add,
      smul_sub, smul_sum, sum_add_distrib, smul_comm (2 : ℝ)⁻¹]
    abel
  have hb (i) : F (B V) i = B (F V) i := by
    unfold B selfRadialOdd F
    rw [self_odd_flip e hm]
    simp only [self_re_field_diagonal, selfRESkew, map_smul, map_sub, smul_sub,
      smul_sum, sum_sub_distrib, smul_comm (2 : ℝ)⁻¹]
    abel
  simp only [ha, hb]
  exact self_g_eighteen_parity_pair T (.id ℝ 𝓛) (fun _ => rfl) (F V) W

end HarmonicMap
