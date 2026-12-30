module

public import HarmonicMap.SixSphere.SelfG15Rows
public import HarmonicMap.SixSphere.SelfG15DiagonalCost
import HarmonicMap.SixSphere.EvenSums

/-!
# The signed diagonal contribution to (J10)

III.1.23, `main.tex` lines 9583–9600. Subtract the six-column
term from (LS) before estimating the seventh column. Use (ZA)
with its full trace term, including the current.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The signed trial with the lower bound on its gain and the remaining axis costs. -/
theorem self_g_nineteen_diagonal_gain {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 ≤ 0.44)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    {p : Fin 7 → ℝ} (hp : ∀ i, 2.28 * (x i * p i) ≤ 0.028)
    (hS : ∑ i, x i * p i = 0.07 * x (Fin.last 6)) (h₇ : p (Fin.last 6) = 0.07)
    (hT : ∑ i, x i * p i ^ 2 ≤
      0.00259 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) + 0.0049 * x (Fin.last 6))
    (hT' : ∑ i, x i * p i ^ 2 ≤ 0.000643)
    (hv₀ : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hY : let τ := 3 * 0.30 / (110 * 0.4 * (2.25 * 0.43 * (251 / 171 : ℝ)))
          ∑ i, (x i * p i) ^ 2 = 7 * τ ^ 2 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
            0.0049 * x (Fin.last 6) ^ 2)
    (hX : let τ := 3 * 0.30 / (110 * 0.4 * (2.25 * 0.43 * (251 / 171 : ℝ)))
          ∑ i, x i * (x i * p i) = -(7 * τ * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)) +
            0.07 * x (Fin.last 6) ^ 2) :
    let D := sixHarmonics u x
    let k : ℝ := 251 / 171
    let ρ := 2.25 * 0.43 * k
    let H := 2.25 * k ^ 2
    let δ := 4.5 * k - 5
    let L := fun i => x i * p i
    let N := fun i => x i * p i ^ 2
    let S := ∑ i, L i
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Z := ∑ i : Fin 6, L i.castSucc * G i.castSucc
    let U : TestCoeffs := ⟨6, 0.57, 0.43, 1.82, 1, k, p⟩
    let W := corrMap u e U
    let I := ∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ
    let R := 13.5 * (1 + k) / 7
    let d₀ := 13.5 * D.s / (13.5 - 4 * D.t)
    let ZA := 2 * (R * d₀ * S - ∑ i, L i * (0.57 * (5.5 + 5 * Y i) + ρ * G i)) -
      (∑ i, N i * (5.5 + 5 * Y i + H * G i)) - δ * I + R ^ 2 * D.s * S ^ 2 / (13.5 - 4 * D.t)
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let ℓ := x (Fin.last 6)
    D.s * (0.4226 * v + 0.0772 * ℓ) -
      D.t * (0.0023 + 0.047 * D.q 2 + 0.123 * D.eStar + 0.062 * √(D.eStar * D.q 2)
        + 0.091 * D.U) ≤
      D.s * (0.30 * (13 / 11 * v) + 0.044 * v + 0.0185 * ℓ) + 0.4 * ZA + 0.8 * ρ * Z := by
  intro D k ρ H δ L N S Y G Z U W I R d₀ ZA v ℓ
  let T := ∑ i, N i
  have hx := (frame_weights hF hs).1
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu
  have hs1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  obtain ⟨hdeg, -, -, hq, ho⟩ := even_degree_identity (x := x) hu hs ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hr' : 1 - D.s ≤ D.t * (1 / 18 + 5 * D.q 2 / 9 + 4 * D.eStar / 3) := by
    have heven : 0 ≤ ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4) :=
      tsum_nonneg fun i => mul_nonneg
        (sub_nonneg.mpr (le_trans (by norm_num) (sphericalEigenvalue_six_ge (by omega)))) (hq _)
    have h : D.w / D.z ≤ 1 / 18 + 5 * D.q 2 / 9 + 4 * D.eStar / 3 := by
      unfold D at heven ⊢
      linarith only [hdeg, ho, heven]
    have hw : 1 - D.s = D.t * (D.w / D.z) := by
      change 1 - D.s = D.t * ((1 - D.s) / D.s / (D.t / D.s))
      field_simp
    exact hw.trans_le (mul_le_mul_of_nonneg_left h ht0.le)
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hT0 : 0 ≤ T := sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
  have hcost := self_g_fifteen_diagonal_cost hs0.le hs1 ht0.le ht' he (hq 2) hU
    (hx _) hl hv₀ hv hT hT0 hT' hr'
  obtain ⟨hlin, hquad⟩ := self_g_fifteen_rows hu hharm hF hs ht hA hp hS h₇
  have hcur := self_z_current hu hF hs hA U
  dsimp only at hcost hlin hquad hcur hY hX
  rw [hX, hS] at hlin
  rw [hY] at hquad
  change ∑ i, x i * U.p i = 0.07 * ℓ at hS
  rw [hS] at hcur
  have hδ : 0 ≤ δ := by norm_num [δ, k]
  have hi := mul_le_mul_of_nonneg_left hcur hδ
  unfold ZA R d₀ S Z I W Y G L N ρ H δ k v ℓ
  rw [show ∑ i, x i * p i = 0.07 * x (Fin.last 6) from hS]
  unfold ℓ δ k at hi
  rw [show firstHarmonicMass u = (sixHarmonics u x).s from rfl] at hi
  unfold D at hcost ⊢
  unfold SixScalars.R₀ at hquad
  linear_combination hcost + hlin + 0.4 * hquad + 0.4 * hi

/-- The rounded version of the same comparison used in (J10). -/
theorem self_g_fifteen_diagonal {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 ≤ 0.44)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    {p : Fin 7 → ℝ} (hp : ∀ i, 2.28 * (x i * p i) ≤ 0.028)
    (hS : ∑ i, x i * p i = 0.07 * x (Fin.last 6)) (h₇ : p (Fin.last 6) = 0.07)
    (hT : ∑ i, x i * p i ^ 2 ≤
      0.00259 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) + 0.0049 * x (Fin.last 6))
    (hT' : ∑ i, x i * p i ^ 2 ≤ 0.000643)
    (hv₀ : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hY : let τ := 3 * 0.30 / (110 * 0.4 * (2.25 * 0.43 * (251 / 171 : ℝ)))
          ∑ i, (x i * p i) ^ 2 = 7 * τ ^ 2 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
            0.0049 * x (Fin.last 6) ^ 2)
    (hX : let τ := 3 * 0.30 / (110 * 0.4 * (2.25 * 0.43 * (251 / 171 : ℝ)))
          ∑ i, x i * (x i * p i) = -(7 * τ * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)) +
            0.07 * x (Fin.last 6) ^ 2) :
    let D := sixHarmonics u x
    let k : ℝ := 251 / 171
    let ρ := 2.25 * 0.43 * k
    let H := 2.25 * k ^ 2
    let δ := 4.5 * k - 5
    let L := fun i => x i * p i
    let N := fun i => x i * p i ^ 2
    let S := ∑ i, L i
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Z := ∑ i : Fin 6, L i.castSucc * G i.castSucc
    let U : TestCoeffs := ⟨6, 0.57, 0.43, 1.82, 1, k, p⟩
    let W := corrMap u e U
    let I := ∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ
    let R := 13.5 * (1 + k) / 7
    let d₀ := 13.5 * D.s / (13.5 - 4 * D.t)
    let ZA := 2 * (R * d₀ * S - ∑ i, L i * (0.57 * (5.5 + 5 * Y i) + ρ * G i)) -
      (∑ i, N i * (5.5 + 5 * Y i + H * G i)) - δ * I + R ^ 2 * D.s * S ^ 2 / (13.5 - 4 * D.t)
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let ℓ := x (Fin.last 6)
    D.s * (0.421 * v + 0.077 * ℓ) -
      D.t * (0.0023 + 0.047 * D.q 2 + 0.123 * D.eStar + 0.062 * √(D.eStar * D.q 2)
        + 0.091 * D.U) ≤
      D.s * (0.30 * (13 / 11 * v) + 0.044 * v + 0.0185 * ℓ) + 0.4 * ZA + 0.8 * ρ * Z := by
  intro D k ρ H δ L N S Y G Z U W I R d₀ ZA v ℓ
  refine le_trans ?_ (self_g_nineteen_diagonal_gain hu hharm hF hs ht ht' hA hl hv hp hS h₇
    hT hT' hv₀ hY hX)
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hl₀ : 0 ≤ ℓ := (frame_weights hF hs).1 _
  have hv' : 0 ≤ v := hv₀
  change 0.421 * v + 0.077 * ℓ ≤ 0.4226 * v + 0.0772 * ℓ
  linarith only [hl₀, hv']

end HarmonicMap
