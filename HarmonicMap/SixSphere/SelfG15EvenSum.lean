module

public import HarmonicMap.SixSphere.SelfG15HighSum
public import HarmonicMap.SixSphere.SelfG15HighAdjacent
public import HarmonicMap.SixSphere.SelfG15DegreeTwo
public import HarmonicMap.SixSphere.SelfG15Split
import HarmonicMap.SixSphere.EvenSums

/-!
# The even sum in the localized comparison

III.1.23, `main.tex` lines 9673–9694. The adjacent estimate consumes
all of degree six. Its remaining charge at degree four is exactly
the difference between 6.65 and 5.1.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- Sum the degree-two and higher estimates, allowing any lower bound on degree two. -/
theorem self_g_fifteen_even_collect {η : ℝ} (hη : η ≤ 0.885)
    {H q₄ q₆ U X Q G T A K F p z P Z E B C : ℝ}
    (hX : X ≤ 1.754) (hU : 0 ≤ U)
    (h₁ : (12 * H + 6.65) * q₄ + (42 * H + 3.9) * q₆ + E ≤ T - G * U + P - 1.44 * U)
    (h₂ : -Z ≤ (6.65 - 5.1) * q₄ + (42 * H + 3.9) * q₆ + E)
    (h₃ : C ≤ Q + p + (12 * H + 5.1) * q₄ + z)
    (h₄ : A + 0.30 * K - 0.893 * B * F = p + P + (z + Z)) :
    C + η * U ≤
      Q - (G + (0.504 + 0.061047 * (X - 1))) * U + T + A + 0.30 * K - 0.893 * (B * F) := by
  linarith only [h₁, h₂, h₃, h₄, hU, mul_le_mul_of_nonneg_right hη hU,
    mul_le_mul_of_nonneg_right hX hU]

/-- All even contributions after the mean, projection and signed diagonal costs. -/
theorem self_g_nineteen_even_sum {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (h₆ : 0.563 ≤ x 5) (hX : x 0 ≤ 1.754) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hz : (sixHarmonics u x).z ≤ 0.388)
    {H : ℝ} (hH : 0.5166 ≤ H) (hH' : H ≤ 0.572 - 0.096 * (0.388 - (sixHarmonics u x).z)) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N' j| / (18 * D.t)
    let G : ℝ := 0.672741
    let a : ℝ := 0.57
    let L₀ := 0.4 * a ^ 2
    let JStar := 18 * 0.4 * (a * (4.5 - 7.1 * a))
    let D' := 1 * ((110 * L₀ + 5 * JStar) / 7)
    let QC := 8 * 0.3 - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * D.θ
    let Q : ℝ := 0.44
    let A₀ := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L₀ - 2 * JStar
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
       + 8 * G + JStar + L₀ * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + JStar + L₀ * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L₀ * (contractionCost u j / D.t)
    let K := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * M j) +
      9 / 22 * ((cDegree j - 22) * N j)
    let bᵥ := Real.sqrt ((spread x - (1 - x (Fin.last 6)) ^ 2 / 6) / 0.059)
    (0.846 - 0.270 * bᵥ + 3.1 * (D.θ - 0.147) + 0.80 * (0.388 - D.z)) * D.q 2 +
      0.885 * D.U ≤ (QC + 0.061047 * (4 / 11) * (1 - D.θ) - 0.416) * D.q 2 -
        (G * 0.265 * spread x + (0.504 + 0.061047 * (x 0 - 1))) * D.U +
        (∑' i, tail (2 * i + 4)) + ((∑' i, A₀ (2 * i + 2) * D.N (2 * i + 2))
          + 2 * 0.061047 * ∑' i : ℕ, D.N (2 * i + 2)) +
      0.30 * (∑' i, K (2 * i + 2)) - 0.893 * (bᵥ * (∑' i, F (2 * i + 2))) := by
  intro y r ζ D M N w A b P N' F G a L₀ JStar D' QC Q A₀ tail K bᵥ
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have h₁ := self_g_fifteen_high_sum hu hharm hF hs ht hX
    (le_trans (by norm_num) h₆) (hl.trans (by norm_num)) (hd.trans (by norm_num)) hH
  obtain ⟨hZ, h₂⟩ := self_g_fifteen_high_adjacent hu hharm hF hs ht hd h₆ hX hl hv f hH
  have h₃ := self_g_fifteen_degree_two hu hF hs ht hd h₆ hX hl hv f hz hH hH'
  obtain ⟨hM, hL, hN, hC⟩ := self_ls_sums hu hharm hF hs
  obtain ⟨-, -, hN₀, hC₀⟩ := self_spectral_summable hu hharm hF hs
  have hF₀ := (self_rotation_estimates hu hharm hF hs ht
    (hd.trans (by norm_num)) (le_trans (by norm_num) h₆) (hX.trans (by norm_num))
    (hl.trans (by norm_num)) (hv.trans (by norm_num)) f).1
  have h₄ := self_g_fifteen_split hM hL hN hC hN₀ hC₀ (F := F) bᵥ hF₀ hZ
  have hL₀ : (0.12996 : ℝ) = L₀ := by norm_num [L₀, a]
  have hJ : (1.859112 : ℝ) = JStar := by norm_num [JStar, a]
  dsimp only at h₁ h₄
  rw [hL₀, hJ] at h₁ h₄
  exact self_g_fifteen_even_collect le_rfl hX hU h₁ h₂ h₃ h₄

/-- (J10) with the rounded coefficients used by (G15) and (MB1). -/
theorem self_g_fifteen_even_sum {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (h₆ : 0.563 ≤ x 5) (hX : x 0 ≤ 1.754) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hz : (sixHarmonics u x).z ≤ 0.388)
    {H : ℝ} (hH : 0.5166 ≤ H) (hH' : H ≤ 0.572 - 0.096 * (0.388 - (sixHarmonics u x).z)) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N' j| / (18 * D.t)
    let G : ℝ := 0.672741
    let a : ℝ := 0.57
    let L₀ := 0.4 * a ^ 2
    let JStar := 18 * 0.4 * (a * (4.5 - 7.1 * a))
    let D' := 1 * ((110 * L₀ + 5 * JStar) / 7)
    let QC := 8 * 0.3 - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * D.θ
    let Q : ℝ := 0.44
    let A₀ := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L₀ - 2 * JStar
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
       + 8 * G + JStar + L₀ * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + JStar + L₀ * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L₀ * (contractionCost u j / D.t)
    let K := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * M j) +
      9 / 22 * ((cDegree j - 22) * N j)
    let bᵥ := Real.sqrt ((spread x - (1 - x (Fin.last 6)) ^ 2 / 6) / 0.059)
    (0.83 - 0.28 * bᵥ + 3.1 * (D.θ - 0.147) + 0.80 * (0.388 - D.z)) * D.q 2 +
      0.80 * D.U ≤ (QC + 0.061047 * (4 / 11) * (1 - D.θ) - 0.416) * D.q 2 -
        (G * 0.265 * spread x + (0.504 + 0.061047 * (x 0 - 1))) * D.U +
        (∑' i, tail (2 * i + 4)) + ((∑' i, A₀ (2 * i + 2) * D.N (2 * i + 2))
          + 2 * 0.061047 * ∑' i : ℕ, D.N (2 * i + 2)) +
      0.30 * (∑' i, K (2 * i + 2)) - 0.893 * (bᵥ * (∑' i, F (2 * i + 2))) := by
  intro y r ζ D M N w A b P N' F G a L₀ JStar D' QC Q A₀ tail K bᵥ
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hb : 0 ≤ bᵥ := Real.sqrt_nonneg _
  refine le_trans ?_ (self_g_nineteen_even_sum hu hharm hF hs ht hd h₆ hX hl hv f hz hH hH')
  dsimp only [D, bᵥ] at hq hU hb ⊢
  linarith only [hq 2, hU, mul_nonneg hb (hq 2)]

end HarmonicMap
