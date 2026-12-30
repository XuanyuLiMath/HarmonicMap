module

public import HarmonicMap.SixSphere.SelfG12HighSum
public import HarmonicMap.SixSphere.SelfG12HighAdjacent
public import HarmonicMap.SixSphere.SelfG12DegreeTwo
public import HarmonicMap.SixSphere.SelfG12QFour
public import HarmonicMap.SixSphere.SelfG12Split
import HarmonicMap.SixSphere.EvenSums

/-!
# The even sum in the localized comparison

III.1.20, `main.tex` lines 9149–9235. The adjacent estimate consumes
all of degree six. Its remaining charge at degree four is exactly
the difference between 7.15 and 5.39.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem g_twelve_even_collect {H q₄ q₆ U X Q G T A K F p z P Z E : ℝ}
    (hX : X ≤ 1.89) (hU : 0 ≤ U)
    (h₁ : (12 * H + 7.15) * q₄ + (42 * H + 4.4) * q₆ + E ≤ T - G * U + P - 0.90 * U)
    (h₂ : -Z ≤ (7.15 - 5.39) * q₄ + (42 * H + 4.4) * q₆ + E)
    (h₃ : 0 ≤ Q + p + (12 * H + 5.39) * q₄ + z)
    (h₄ : A + 0.4 * K - 1.353 * F = p + P + (z + Z)) :
    0 ≤ Q - (G + (0.809 + 0.092169 * (X - 1))) * U + T + A + 0.4 * K - 1.353 * F := by
  linarith only [h₁, h₂, h₃, h₄, hU, mul_le_mul_of_nonneg_right hX hU]

/-- All even contributions after the mean, projection and signed diagonal costs. -/
theorem self_g_twelve_even_sum {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.25)
    (h₆ : 0.53 ≤ x 5) (hX : x 0 ≤ 1.89) (hl : x (Fin.last 6) ≤ 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) {H : ℝ} (hH : 0.5166 ≤ H) (hH' : H ≤ 0.580) :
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
    0 ≤ (QC + 0.092169 * (4 / 11) * (1 - D.θ) - 0.545) * D.q 2 -
        (G * 0.265 * spread x + (0.809 + 0.092169 * (x 0 - 1))) * D.U +
        (∑' i, tail (2 * i + 4)) + ((∑' i, A₀ (2 * i + 2) * D.N (2 * i + 2))
          + 2 * 0.092169 * ∑' i : ℕ, D.N (2 * i + 2)) +
      0.4 * (∑' i, K (2 * i + 2)) - 1.353 * (∑' i, F (2 * i + 2)) := by
  intro y r ζ D M N w A b P N' F G a L₀ JStar D' QC Q A₀ tail K
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have h₁ := self_g_twelve_high_sum hu hharm hF hs ht hX h₆ hl hd hH
  obtain ⟨hZ, h₂⟩ := self_g_twelve_high_adjacent hu hharm hF hs ht hd h₆ hX hl hv f hH
  have h₃ := self_g_twelve_degree_two hu hharm hF hs ht hd h₆ hX hl hv f hH hH'
    (self_g_twelve_q_four hu hF hs ht hX h₆ hl hd hv)
  obtain ⟨hM, hL, hN, hC⟩ := self_ls_sums hu hharm hF hs
  obtain ⟨-, -, hN₀, hC₀⟩ := self_spectral_summable hu hharm hF hs
  have hF₀ := (self_rotation_estimates hu hharm hF hs ht hd h₆ hX hl hv f).1
  have h₄ := self_g_twelve_split hM hL hN hC hN₀ hC₀ (F := F) hF₀ hZ
  have hL₀ : (0.12996 : ℝ) = L₀ := by norm_num [L₀, a]
  have hJ : (1.859112 : ℝ) = JStar := by norm_num [JStar, a]
  dsimp only at h₁ h₄
  rw [hL₀, hJ] at h₁ h₄
  exact g_twelve_even_collect hX hU h₁ h₂ h₃ h₄

end HarmonicMap
