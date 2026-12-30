module

public import HarmonicMap.SixSphere.SelfG15OddSum
public import HarmonicMap.SixSphere.SelfG19Rotation
public import HarmonicMap.SixSphere.SelfLRCubic
public import HarmonicMap.SixSphere.SelfLSMixed

/-!
# Localized spectral terms in the joint estimate

III.1.27, `main.tex` lines 10253–10283. Combine the gain and the
rotation cost before substituting the lower bound on the six-axis
ratio. Their joint coefficient is nonnegative throughout the range of z.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem g_nineteen_collect {m k z v ℓ P Q Z A B C O X Y r V T S R : ℝ}
    (hz : 0 < z) (hz' : z ≤ 0.388) (hv : 0 ≤ v) (hR : 0 < v → 1 - 2.51 * v ≤ R ∧ R ≤ 1)
    (h₁ : m - 0.3 * k ≤ X + 5.4 * Y + 0.4166 * r + B - C)
    (h₂ : P + Z = 0.44 * (13 / 11 * m - 3 / 22 * k) + 0.30 * (13 / 11 * (v / z)) + A + B)
    (h₃ : P - O + (35 / 22) * v / (7 * z) * T + (35 / 22) / (147 * z) * S ≤ C + Q)
    (h₄ : O ≤ V + 0.40 * r + 0.0675 * (R - (1 - 2.51 * v)) * v)
    (h₅ : (0.0515 + 0.43 * (R - 0.8518)) * v + 0.0185 * ℓ ≤
      (35 / 22) * v / 7 * T + (35 / 22) / 147 * S) :
    m - 0.3 * k + 0.44 * (13 / 11 * m - 3 / 22 * k) +
      0.30 * (13 / 11 * (v / z)) +
      ((0.0515 + 0.43 * (1 - 2.51 * v - 0.8518)) * v + 0.0185 * ℓ) / z - Q + A ≤
      X + 5.4 * Y + 0.8166 * r + Z + V := by
  have hc : 0 ≤ (R - (1 - 2.51 * v)) * v := by
    rcases hv.eq_or_lt with hv₀ | hv₀
    · simp only [← hv₀, mul_zero, le_refl]
    exact mul_nonneg (sub_nonneg.mpr (hR hv₀).1) hv
  have hcost : 0.0675 * (R - (1 - 2.51 * v)) * v ≤
      0.43 * (R - (1 - 2.51 * v)) * v / z := by
    rw [le_div_iff₀ hz]
    have hcoef : 0 ≤ 0.43 - 0.0675 * z := by linarith only [hz']
    linarith only [mul_nonneg hcoef hc]
  linear_combination h₁ - h₂ + h₃ + h₄ + (1 / z) * h₅ + hcost

/-- The two spectral identities with the odd terms removed. The first-six
stress term `Z` still occurs on the right for use in the diagonal comparison. -/
theorem self_g_nineteen_spectral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (hz' : (sixHarmonics u x).z ≤ 0.388)
    (c : Fin 7 → ℝ)
    (hc : ∀ i : Fin 6, c i.castSucc =
      -(3 * 0.30 / (110 * 0.40 * (2.25 * 0.43 * (251 / 171)))) *
        (x i.castSucc - (7 - x (Fin.last 6)) / 6) / x i.castSucc) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let B := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * (0.44 * D.M j + 0.30 * M j)) +
      9 / 22 * ((cDegree j - 22) * (0.44 * D.N j + 0.30 * N j))
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N' j| / (18 * D.t)
    let ρ : ℝ := 2.25 * 0.43 * (251 / 171)
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Z := -(2 * 0.40 * ρ) / D.t * (∑ i : Fin 6, x i.castSucc * c i.castSucc * G i.castSucc)
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let A' := fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * D.M j
    let V := 0.893 * (7 * |N' 0| / (9 * D.t) +
      Real.sqrt (v / 0.059) * (∑' i, F (2 * i + 2))) +
      0.0675 * (1 - 2.51 * v) * v + 0.032 * D.eStar
    D.m - 0.3 * D.kE + 0.44 * (13 / 11 * D.m - 3 / 22 * D.kE) +
      0.30 * (13 / 11 * (v / D.z)) +
      ((0.0515 + 0.43 * (1 - 2.51 * v - 0.8518)) * v + 0.0185 * x (Fin.last 6)) / D.z -
        0.308 * (1 - spreadGain x) * D.m + (∑' i, B (2 * i)) ≤
      (∑' i, A' (2 * i)) + 5.4 * (∑' i, D.q (2 * i + 3)) + 0.8166 * D.rOdd + Z + V := by
  intro y r ζ D M N B w A b P N' F ρ G Z v A' V
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hz : 0 < D.z := div_pos (sub_pos.mpr ht) hs
  have hsep : x (Fin.last 6) < x 5 := lt_of_le_of_lt hl (lt_of_lt_of_le (by norm_num) h₆)
  have hm := self_ls_mixed hu hharm hF hs ((hx _).trans_lt hsep) (hl.trans (by norm_num))
    (by norm_num : (0 : ℝ) < 0.40) (by unfold ρ; norm_num : 0 < ρ) 0.30 c hc
  have he := self_lr_cubic hu hF hs ht hsep (hl.trans (by norm_num)) hα hA hA'
    0.30 (by norm_num : (0 : ℝ) ≤ 0.50)
  have ho := self_g_fifteen_odd_sum hu hharm hF hs ht hX hl
  have hr := self_g_nineteen_rotation hu hharm hF hs ht f hX h₆ hl hd hv hv'
  have hp := self_g_nineteen_pairs hF.antitone hsum hX h₆ (hx _) hl hd hv hv'
  refine g_nineteen_collect hz hz' hv hp.1 ho hm he ?_ hp.2
  refine hr.trans_eq ?_
  unfold V
  ring

end HarmonicMap
