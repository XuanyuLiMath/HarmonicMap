module

public import HarmonicMap.SixSphere.SelfG19Spectral
public import HarmonicMap.SixSphere.SelfGC

/-!
# Second localized comparison

III.1.27, `main.tex` lines 10253–10307. Use the improved first-six
ratio for the odd rotation term and retain the localized gain.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem g_nineteen_gc_scalar {m k z d y A r δ q u X Y Z V v ℓ F₀ F₁ B T C : ℝ}
    (hk : k = 1 + m + m * z / 18 - d / 18 * y - δ)
    (hq : 18 * q = 1 - r - u)
    (h : m - 0.3 * k + 0.44 * (13 / 11 * m - 3 / 22 * k) +
      0.30 * (13 / 11 * (v / z)) +
      ((0.0515 + 0.43 * (1 - 2.51 * v - 0.8518)) * v + 0.0185 * ℓ) / z -
        0.308 * (1 - A) * m + Y ≤ X + 5.4 * q + 0.8166 * r + Z + V)
    (hgd : F₀ - F₁ * m + B * y + T * δ + C ≤ 0) :
    0.4 * F₀ + (0.852 + 0.308 * A - 0.02 * z - 0.4 * F₁) * m +
      (0.4 * B + 0.36 * d / 18) * y - 0.5166 * r + (0.36 + 0.4 * T) * δ + 0.4 * C +
      (0.3 * u - X + Y) + 0.30 * (13 / 11 * (v / z)) +
      ((0.0515 + 0.43 * (1 - 2.51 * v - 0.8518)) * v + 0.0185 * ℓ) / z ≤
      0.66 + Z + V := by
  linear_combination h + 0.4 * hgd + 0.3 * hq + 0.36 * hk

/-- (GC) with the mixed weight, retaining the even part of the six-axis series. -/
theorem self_g_nineteen_gc {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
        (x i.castSucc - (7 - x (Fin.last 6)) / 6) / x i.castSucc)
    {F₀ F₁ B₀ T C : ℝ}
    (hgd : let D := sixHarmonics u x
           F₀ - F₁ * D.m + B₀ * (1 - 18 * ((1 - D.s) / D.t)) + T * D.deltaPhi + C ≤ 0) :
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
    let ρ : ℝ := 2.25 * 0.43 * (251 / 171)
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Z := -(2 * 0.40 * ρ) / D.t * (∑ i : Fin 6, x i.castSucc * c i.castSucc * G i.castSucc)
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let V := 0.893 * (7 * |N' 0| / (9 * D.t) +
      Real.sqrt (v / 0.059) * (∑' i, F (2 * i + 2))) +
      0.0675 * (1 - 2.51 * v) * v + 0.032 * D.eStar
    let H := 0.4 * B₀ + 0.36 * spread x / 18
    let G₀ := 0.36 + 0.4 * T
    let rₑ := ∑' i, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4)
    let J := fun j => 0.3 * (sphericalEigenvalue 6 j - 6) * D.q j
      + (13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24) - 0.4 * sphericalEigenvalue 6 j
        - 2.1) * D.M j + 9 / 22 * 0.44 * (cDegree j - 22) * D.N j
    let K := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * M j) +
      9 / 22 * ((cDegree j - 22) * N j)
    0.4 * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - 0.4 * F₁) * D.m +
      H * (rₑ - 10 * D.q 2 - 24 * D.eStar) + (H - 0.5166) * D.rOdd +
      G₀ * D.deltaPhi + 0.4 * C + (∑' i, J (2 * i)) + 0.30 * (∑' i, K (2 * i)) +
      0.30 * (13 / 11 * (v / D.z)) +
      ((0.0515 + 0.43 * (1 - 2.51 * v - 0.8518)) * v + 0.0185 * x (Fin.last 6)) / D.z ≤
      0.66 + Z + V := by
  intro y r ζ D M N w A b P N' F ρ G Z v V H G₀ rₑ J K
  let B := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * (0.44 * D.M j + 0.30 * M j)) +
      9 / 22 * ((cDegree j - 22) * (0.44 * D.N j + 0.30 * N j))
  have hu' := hu.toIsSmoothLink
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  have hsplit := self_kE_split D hs0 ht0
  rw [show D.x = x from rfl] at hsplit
  have h := g_nineteen_gc_scalar hsplit
    (self_odd_mass_eq (x := x) hu' ht)
    (self_g_nineteen_spectral hu' hu.harmonic hF hs ht hα hA hA' hX h₆ hl hd hv hv' hz' c hc)
    hgd
  obtain ⟨hM, hL, hN, hC⟩ := self_spectral_summable hu' hu.harmonic hF hs
  obtain ⟨hM', hL', hN', hC'⟩ := self_ls_sums hu' hu.harmonic hF hs
  have hS := self_gc_even_sum D (self_spectral_parseval (x := x) hu' ht).2.summable
    hM hL hN hC 0 0.44
  rw [add_zero] at hS
  let J' := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * D.M j) +
      9 / 22 * ((cDegree j - 22) * D.N j)
  have hi : Function.Injective (fun i : ℕ => 2 * i) := fun _ _ h => by simpa using h
  have hj : Summable J' :=
    (((hL.sub (hM.mul_left 24)).mul_left (13 / 44)).add
      ((hC.sub (hN.mul_left 22)).mul_left (9 / 22))).congr fun j => by unfold J' D; ring
  have hk : Summable K :=
    (((hL'.sub (hM'.mul_left 24)).mul_left (13 / 44)).add
      ((hC'.sub (hN'.mul_left 22)).mul_left (9 / 22))).congr fun j => by
        dsimp only [K, M, N, ζ, r, y, D]
        ring
  have hb : (∑' i, B (2 * i)) =
      0.44 * (∑' i, J' (2 * i)) + 0.30 * (∑' i, K (2 * i)) :=
    (((((hj.comp_injective hi).hasSum.mul_left 0.44).add
      ((hk.comp_injective hi).hasSum.mul_left 0.30))).congr_fun fun i => by
        dsimp only [Function.comp_apply, B, J', K]
        ring).tsum_eq
  have he : 1 - 18 * ((1 - D.s) / D.t) = D.rOdd - 24 * D.eStar - 10 * D.q 2 + rₑ := by
    have hw : (1 - D.s) / D.t = D.w / D.z := by
      change (1 - D.s) / D.t = (1 - D.s) / D.s / (D.t / D.s)
      field_simp
    rw [hw]
    exact (even_degree_identity (x := x) hu' hs ht).1
  rw [he, hb] at h
  unfold J
  rw [← hS]
  unfold H G₀
  unfold J' at h
  linear_combination h

end HarmonicMap
