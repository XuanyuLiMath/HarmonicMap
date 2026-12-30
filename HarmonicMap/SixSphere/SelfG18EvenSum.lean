module

public import HarmonicMap.SixSphere.SelfG15EvenSum
public import HarmonicMap.SixSphere.SelfG18DegreeTwo
import HarmonicMap.SixSphere.EvenSums

/-!
# The even series with the mixed quadratic term

III.1.26, `main.tex` lines 10158–10240. Only the degree-two term
changes in the even sum. The higher adjacent pairs use III.1.23.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

local notation "𝓛" => Lp ℝ 2 μ

/-- All even contributions after the mean, projection and signed diagonal costs. -/
theorem self_g_eighteen_even_sum {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (h₆ : 0.563 ≤ x 5) (hX : x 0 ≤ 1.754) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hz : (sixHarmonics u x).z ≤ 0.388)
    {S : 𝓛 →ₗᵢ[ℝ] 𝓛} (hS : Function.Involutive S)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, S φ = φ)
    (hm : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ))
    (hv₀ : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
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
    let O := fun i => (2 : ℝ)⁻¹ • (P 2 i - S (P 2 i))
    let Mmix := ∑ i, ‖O i‖ ^ 2
    let Vmix := 9 / 2 * ∑ a, ∑ i, x i * ‖dirStep 6 1 (e i) (O a)‖ ^ 2
    (0.55 + 2.41 * x (Fin.last 6)) * (D.q 2 - Mmix / D.t) +
      (4.41 - 2.19 * bᵥ + 2.84 * x (Fin.last 6)) * (Mmix / D.t) -
      (0.200 * Mmix + 1.2 * G * Vmix) / D.t +
      0.80 * D.U ≤ (QC + 0.061047 * (4 / 11) * (1 - D.θ) - 0.416) * D.q 2 -
        (G * 0.265 * spread x + (0.504 + 0.061047 * (x 0 - 1))) * D.U +
        (∑' i, tail (2 * i + 4)) + ((∑' i, A₀ (2 * i + 2) * D.N (2 * i + 2))
          + 2 * 0.061047 * ∑' i : ℕ, D.N (2 * i + 2)) +
      0.30 * (∑' i, K (2 * i + 2)) - 0.893 * (bᵥ * (∑' i, F (2 * i + 2))) := by
  intro y r ζ D M N w A b P N' F G a L₀ JStar D' QC Q A₀ tail K bᵥ O Mmix Vmix
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have h₁ := self_g_fifteen_high_sum hu hharm hF hs ht hX
    (le_trans (by norm_num) h₆) (hl.trans (by norm_num)) (hd.trans (by norm_num)) hH
  obtain ⟨hZ, h₂⟩ := self_g_fifteen_high_adjacent hu hharm hF hs ht hd h₆ hX hl hv f hH
  have h₃ := self_g_eighteen_degree_two hu hF hs ht hd h₆ hX hl hv f hz
    hS h₀ hm hv₀ hH hH'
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
  exact self_g_fifteen_even_collect (by norm_num) hX hU h₁ h₂ h₃ h₄

end HarmonicMap
