module

public import HarmonicMap.SixSphere.SelfREPairing
public import HarmonicMap.SixSphere.SelfRotationSeries
public import HarmonicMap.SixSphere.SelfPolarized

/-!
# Rotation identity in the matched harmonic components

III.3A.2, `main.tex` lines 11922–11955. Combine the trace-free
scalar identity with the rotation series. The row index of the
skew multiplier is the index of the higher harmonic.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem re_series_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (w : Fin 7 → ℝ)
    (b : Fin 7 → Fin 7 → ℝ) (h : ℝ) (V W : Fin 7 → 𝓛) :
    (∑ r, ⟪selfREField e (Matrix.diagonal w) b h V r, W r⟫) =
      (∑ r, ⟪quadraticOp (fun i => sphereMul 6 (e i)) w (V r), W r⟫) -
      h * (∑ i, ∑ r, b i r *
        ⟪sphereMul 6 (e r) (sphereMul 6 (e i) (V i)), W r⟫) := by
  conv_rhs => rhs; rhs; rw [sum_comm]
  simp only [self_re_field_diagonal, selfRESkew, inner_sub_left, sum_inner,
    real_inner_smul_left, sum_sub_distrib, mul_sum]

private theorem re_series_coeff (j : ℕ) (r : ℝ) :
    16 / (9 * Real.sqrt 63) * ((4 * (j : ℝ) + 14) * (Real.sqrt 63 * r)) =
      2 * (16 * (2 * j + 7) / 9) * r := by
  have hp : 0 < Real.sqrt 63 := by positivity
  field_simp
  ring

/-- **(RE1)** as a convergent sum for a general trace-free diagonal
quadratic multiplier and a skew array in the matched bases. -/
theorem self_re_series {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {w : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ}
    (hw : ∑ i, w i = 0) (hb : ∀ i r, b i r = -b r i) :
    let ζ := fun ξ : 𝔼 => ∑ i, w i * ⟪ξ, e i⟫ ^ 2
    let M := fun j => ∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ
    let P := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let C := fun j => ∑ r,
      ⟪selfREField e (Matrix.diagonal w) b (h j) (P j) r, P (j + 2) r⟫
    Summable M ∧ Summable C ∧ HasSum (fun j => -M j - 2 * C j) 0 := by
  intro ζ M P h C
  have hζ : ∀ ξ : sphere (0 : 𝔼) 1, ζ ξ = ∑ i, w i * ⟪(ξ : 𝔼), e i⟫ ^ 2 := fun _ => rfl
  obtain ⟨hm, -, hs, -⟩ := polarized_raw_identities hu hharm hw hζ
  have hr := (self_rotation_series hu hharm e f hb).mul_left (16 / (9 * Real.sqrt 63))
  rw [mul_zero] at hr
  have hz : HasSum (fun j => -M j - 2 * C j) 0 := by
    have hsum := hr.sub hs
    rw [sub_zero] at hsum
    refine hsum.congr_fun fun j => ?_
    dsimp only [M, C, h, P]
    rw [re_series_coeff, re_series_pair, self_re_pairing hu e f w j (j + 2)]
    ring
  refine ⟨hm, ?_, hz⟩
  exact ((hm.neg.sub hz.summable).div_const 2).congr fun j => by
    dsimp only [M]
    ring

end HarmonicMap
