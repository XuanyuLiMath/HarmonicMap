module

public import HarmonicMap.SixSphere.SelfLSSeries
public import HarmonicMap.SixSphere.SelfLSCancel
public import HarmonicMap.SixSphere.SelfG12Parity

/-!
# Both cubic identities after correcting the diagonal

III.1.19–20, `main.tex` lines 8820–8848 and 8898–8911. Record both
parity sums with the same coefficients used for the changed cubic rows.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The two cubic functionals and the signed first-six stress correction,
with the odd tail starting at degree five. -/
theorem self_ls_mixed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u)
    (h₆ : 0 < x 5) (hl : x (Fin.last 6) ≤ 1) {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (p : ℝ) (c : Fin 7 → ℝ)
    (hc : ∀ i : Fin 6, c i.castSucc = -(3 * p / (110 * β * ρ)) *
      (x i.castSucc - (7 - x (Fin.last 6)) / 6) / x i.castSucc) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let B := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * (0.44 * D.M j + p * M j)) +
      9 / 22 * ((cDegree j - 22) * (0.44 * D.N j + p * N j))
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Q := ∫ ξ, ζ ξ * ⟪harmonicPart u 1 ξ, harmonicPart u 3 ξ⟫ ∂μ
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let Z := -(2 * β * ρ) / D.t * (∑ i : Fin 6, x i.castSucc * c i.castSucc * G i.castSucc)
    0.44 * (9 * weightedPair u 1 / D.t) + p * (9 * (Q / D.t)) + Z =
      0.44 * (13 / 11 * D.m - 3 / 22 * D.kE) + p * (13 / 11 * (v / D.z)) +
        (∑' i, B (2 * i)) + ∑' i, B (2 * i + 5) := by
  intro y r ζ D M N B G Q v Z
  obtain ⟨hM, hL, hN, hC⟩ := self_spectral_summable hu hharm hF hs
  obtain ⟨hM', hL', hN', hC'⟩ := self_ls_sums hu hharm hF hs
  have hB := self_ls_series hM hL hN hC hM' hL' hN' hC' 0.44 p
  have h₁ : B 1 = 0 := by simp [B, M, N, D, sixHarmonics]
  have h₃ : B 3 = 0 := by norm_num [B, sphericalEigenvalue, cDegree]
  have he := self_g_twelve_parity (A := B) hB.summable h₁
  rw [h₃, zero_add] at he
  rw [add_assoc _ (∑' i, B (2 * i)), ← he, hB.tsum_eq, mul_div_assoc]
  have h := (self_spectral_cubic hu hharm hF hs).2
  have h' := self_ls_cancel hu hharm hF hs h₆ hl hβ hρ p c hc
  change p * (9 * (Q / D.t)) + Z =
    p * (13 / 11 * (v / D.z) + 13 / 44 * (∑' j, (sphericalEigenvalue 6 j - 24) * M j) +
      9 / 22 * ∑' j, (cDegree j - 22) * N j) at h'
  rw [add_assoc _ (p * (9 * (Q / D.t))), h', h]
  ring

end HarmonicMap
