module

public import HarmonicMap.SixSphere.SelfPolarized
public import HarmonicMap.SixSphere.SelfSpectral

/-!
# The mixed cubic series

III.1.19–20, `main.tex` lines 8820–8848 and 8978–9015.
Keep both summable series in a single pairing for use before
the even and odd estimates.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- Summability for the first-six weight, including the zeroed linear terms. -/
theorem self_ls_sums {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    Summable M ∧ Summable (fun j => sphericalEigenvalue 6 j * M j) ∧
      Summable N ∧ Summable (fun j => cDegree j * N j) := by
  intro y r ζ D M N
  have hsum := (frame_weights hF hs).2.2
  have hr : ∑ i, r i = 0 := by
    have he (i) : r i = x i - y - (if i = Fin.last 6 then x (Fin.last 6) - y else 0) := by
      by_cases h : i = Fin.last 6
      · subst i
        simp [r]
      · simp only [r, ite_eq_right h, sub_zero]
    simp only [he, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, y]
    push_cast
    ring
  have hw : ∑ i, -r i = 0 := by rw [sum_neg_distrib, hr, neg_zero]
  exact polarized_spectral_summable (ζ := ζ) (e := e) hu hharm hw fun _ => rfl

/-- Combine the normalized mass and pairing series with arbitrary real coefficients. -/
theorem self_ls_series {M N M' N' : ℕ → ℝ} (hM : Summable M)
    (hL : Summable (fun j => sphericalEigenvalue 6 j * M j))
    (hN : Summable N) (hC : Summable (fun j => cDegree j * N j))
    (hM' : Summable M') (hL' : Summable (fun j => sphericalEigenvalue 6 j * M' j))
    (hN' : Summable N') (hC' : Summable (fun j => cDegree j * N' j)) (L p : ℝ) :
    let B := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * (L * M j + p * M' j)) +
      9 / 22 * ((cDegree j - 22) * (L * N j + p * N' j))
    let T := fun m n : ℕ → ℝ => 13 / 44 * (∑' j, (sphericalEigenvalue 6 j - 24) * m j) +
      9 / 22 * ∑' j, (cDegree j - 22) * n j
    HasSum B (L * T M N + p * T M' N') := by
  intro B T
  have h (m n : ℕ → ℝ) (hm : Summable m)
      (hl : Summable (fun j => sphericalEigenvalue 6 j * m j))
      (hn : Summable n) (hc : Summable (fun j => cDegree j * n j)) :
      HasSum (fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * m j) +
        9 / 22 * ((cDegree j - 22) * n j)) (T m n) := by
    have h₁ : Summable fun j => (sphericalEigenvalue 6 j - 24) * m j :=
      (hl.sub (hm.mul_left 24)).congr fun j => by ring
    have h₂ : Summable fun j => (cDegree j - 22) * n j :=
      (hc.sub (hn.mul_left 22)).congr fun j => by ring
    exact (h₁.hasSum.mul_left _).add (h₂.hasSum.mul_left _)
  refine (((h M N hM hL hN hC).mul_left L).add
    ((h M' N' hM' hL' hN' hC').mul_left p)).congr_fun fun j => ?_
  unfold B
  ring

end HarmonicMap
