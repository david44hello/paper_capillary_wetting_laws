-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import CapillaryWetting.Proofs.SessileEquipartition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

namespace CapillaryWetting.Bridge

open MeasureTheory CapillaryWetting.Sessile

/-! ## Theorem 5A: Gravity-Included 3D Capillary-Bridge Pull-Off Virial -/

/-- **Theorem 5A (Gravity-Included 3D Capillary-Bridge Pull-Off Identity, Eq. (28), `eq:thm5a`).**
    Eliminating `p_0 V` between the vertical and horizontal bridge virials gives:
    1. `H F_top = B_0 + B_H + (γ/2) ∫_M (1 - 3 ν_z²) dμ_M + Δρ g V z̄`.
    2. `H F̄ = B_0 + B_H + (γ/2) ∫_M (1 - 3 ν_z²) dμ_M + Δρ g V (z̄ - H/2)`. -/
theorem theorem_5A_bridge_pull_off_virial (b : CapillaryBridge) :
    b.H * b.F_top =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * b.V * b.zBar ∧
    b.H * ((b.F_top + b.F_bot) / 2) =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * b.V * (b.zBar - b.H / 2) := by
  have : IsFiniteMeasure b.μM := b.hfin
  have hpart := normalPerpSqIntegral_add_normalZSqIntegral b.μM b.νE b.hmeas b.hunit
  have hint_z2 : Integrable (fun x => (vZ (b.νE x)) ^ 2) b.μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (b.hmeas.pow 2) ?_
    filter_upwards [b.hunit] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact vZ_sq_le_one hx
  have hint_13 : (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) =
      surfaceArea b.μM - 3 * normalZSqIntegral b.μM b.νE := by
    rw [integral_sub (integrable_const (1 : ℝ)) (hint_z2.const_mul 3), integral_const_mul]
    rfl
  have htop : b.H * b.F_top =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * b.V * b.zBar := by
    rw [hint_13]
    have h1 : normalPerpSqIntegral b.μM b.νE = surfaceArea b.μM - normalZSqIntegral b.μM b.νE := by
      linarith
    have hv := b.h_vert_virial
    have hh := b.h_horiz_virial
    rw [h1] at hv
    nlinarith
  refine ⟨htop, ?_⟩
  have hHbal := congrArg (b.H * ·) b.h_bal
  linarith

/-- **Theorem 5A (Horizontal Origin-Shift Invariance of `B_0 + B_H`).**
    Under `x_⊥ ↦ x_⊥ + c`, `B_0 + B_H` shifts by `(γ/2) ⟨c, F_horiz_0 + F_horiz_H⟩`,
    which vanishes identically under zero-lateral-gravity horizontal force balance. -/
theorem theorem_5A_origin_shift_invariance
    {γ : ℝ} {μ0 μH : Measure Vec2} [IsFiniteMeasure μ0] [IsFiniteMeasure μH]
    (cosθ0 cosθH : Vec2 → ℝ) (n0 nH : Vec2 → Vec2) (c : Vec2)
    (hint0 : Integrable (fun x => cosθ0 x * inner ℝ x (n0 x)) μ0)
    (hintH : Integrable (fun x => cosθH x * inner ℝ x (nH x)) μH)
    (hvec0 : Integrable (fun x => cosθ0 x • n0 x) μ0)
    (hvecH : Integrable (fun x => cosθH x • nH x) μH)
    (hhoriz_bal : (∫ x, cosθ0 x • n0 x ∂μ0) + (∫ x, cosθH x • nH x ∂μH) = 0) :
    (γ / 2) * (∫ x, cosθ0 x * inner ℝ (x + c) (n0 x) ∂μ0) +
      (γ / 2) * (∫ x, cosθH x * inner ℝ (x + c) (nH x) ∂μH) =
    (γ / 2) * (∫ x, cosθ0 x * inner ℝ x (n0 x) ∂μ0) +
      (γ / 2) * (∫ x, cosθH x * inner ℝ x (nH x) ∂μH) := by
  have hinner0 : (fun x => cosθ0 x * inner ℝ (x + c) (n0 x)) =
      fun x => cosθ0 x * inner ℝ x (n0 x) + inner ℝ c (cosθ0 x • n0 x) := by
    ext x
    rw [inner_add_left, inner_smul_right]
    ring
  have hinnerH : (fun x => cosθH x * inner ℝ (x + c) (nH x)) =
      fun x => cosθH x * inner ℝ x (nH x) + inner ℝ c (cosθH x • nH x) := by
    ext x
    rw [inner_add_left, inner_smul_right]
    ring
  have hc0 : Integrable (fun x => inner ℝ c (cosθ0 x • n0 x)) μ0 :=
    (innerSL ℝ c).integrable_comp hvec0
  have hcH : Integrable (fun x => inner ℝ c (cosθH x • nH x)) μH :=
    (innerSL ℝ c).integrable_comp hvecH
  rw [hinner0, hinnerH, integral_add hint0 hc0, integral_add hintH hcH]
  have hpull0 : (∫ x, inner ℝ c (cosθ0 x • n0 x) ∂μ0) =
      inner ℝ c (∫ x, cosθ0 x • n0 x ∂μ0) :=
    (innerSL ℝ c).integral_comp_comm hvec0
  have hpullH : (∫ x, inner ℝ c (cosθH x • nH x) ∂μH) =
      inner ℝ c (∫ x, cosθH x • nH x ∂μH) :=
    (innerSL ℝ c).integral_comp_comm hvecH
  have hsum : (∫ x, inner ℝ c (cosθ0 x • n0 x) ∂μ0) + (∫ x, inner ℝ c (cosθH x • nH x) ∂μH) = 0 := by
    rw [hpull0, hpullH, ← inner_add_right, hhoriz_bal, inner_zero_right]
  have hmul := congrArg ((γ / 2) * ·) hsum
  linarith

/-- **Theorem 5A (Sufficient Hydrophobic Repulsion and Hydrophilic Attraction Conditions at `g = 0`).**
    On homogeneous plates with free contact lines (`B_0 + B_H = γ (cos θ_0 A_0 + cos θ_H A_H)`)
    at zero gravity (`drho_g = 0`):
    1. If `θ_0, θ_H ∈ [π/2, π)` and `|M| < 2 (|cos θ_0| A_0 + |cos θ_H| A_H)`, then `F_top < 0`.
    2. If `θ_0, θ_H ∈ (0, π/2]` and `|ν_z| ≤ 1/√3` a.e. on `M`, then
       `F_top ≥ (γ / H) (cos θ_0 A_0 + cos θ_H A_H) ≥ 0` (strict if `cos θ_0 A_0 + cos θ_H A_H > 0`).
    3. On a circular cylinder (`θ_0 = θ_H = π/2`, `ν_z = 0`, `|M| = 2 π R H`), `F_top = π R γ`. -/
theorem theorem_5A_homogeneous_repulsion_and_attraction (b : CapillaryBridge)
    (θ0 θH A0 AH : ℝ) (hA0 : 0 ≤ A0) (hAH : 0 ≤ AH)
    (hg0 : b.drho_g = 0)
    (hB : b.B0 + b.BH = b.γ * (Real.cos θ0 * A0 + Real.cos θH * AH)) :
    (Real.pi / 2 ≤ θ0 → θ0 < Real.pi → Real.pi / 2 ≤ θH → θH < Real.pi →
      surfaceArea b.μM < 2 * (|Real.cos θ0| * A0 + |Real.cos θH| * AH) →
      b.F_top < 0) ∧
    (0 < θ0 → θ0 ≤ Real.pi / 2 → 0 < θH → θH ≤ Real.pi / 2 →
      (∀ᵐ x ∂b.μM, |vZ (b.νE x)| ≤ 1 / Real.sqrt 3) →
      (b.γ / b.H) * (Real.cos θ0 * A0 + Real.cos θH * AH) ≤ b.F_top ∧
      0 ≤ (b.γ / b.H) * (Real.cos θ0 * A0 + Real.cos θH * AH)) ∧
    (∀ R : ℝ, θ0 = Real.pi / 2 → θH = Real.pi / 2 →
      (∀ᵐ x ∂b.μM, vZ (b.νE x) = 0) →
      surfaceArea b.μM = 2 * Real.pi * R * b.H →
      b.F_top = Real.pi * R * b.γ) := by
  have : IsFiniteMeasure b.μM := b.hfin
  have hvir := (theorem_5A_bridge_pull_off_virial b).1
  rw [hg0, hB] at hvir
  simp only [zero_mul, add_zero] at hvir
  have hint_z2 : Integrable (fun x => (vZ (b.νE x)) ^ 2) b.μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (b.hmeas.pow 2) ?_
    filter_upwards [b.hunit] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact vZ_sq_le_one hx
  have hint_13 : Integrable (fun x => 1 - 3 * (vZ (b.νE x)) ^ 2) b.μM :=
    (integrable_const (1 : ℝ)).sub (hint_z2.const_mul 3)
  refine ⟨?_, ?_, ?_⟩
  · intro hθ0_lo hθ0_hi hθH_lo hθH_hi hM_lt
    have hc0 : Real.cos θ0 ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ0_lo (by linarith)
    have hcH : Real.cos θH ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθH_lo (by linarith)
    have habs0 : |Real.cos θ0| = -Real.cos θ0 := abs_of_nonpos hc0
    have habsH : |Real.cos θH| = -Real.cos θH := abs_of_nonpos hcH
    have hint_le : (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) ≤ surfaceArea b.μM := by
      refine integral_mono_ae hint_13 (integrable_const (1 : ℝ)) ?_
      filter_upwards with x
      nlinarith [sq_nonneg (vZ (b.νE x))]
    have hHF_lt : b.H * b.F_top < 0 := by
      have h1 : (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) ≤ (b.γ / 2) * surfaceArea b.μM :=
        mul_le_mul_of_nonneg_left hint_le (by linarith [b.hγ])
      have h2 : (b.γ / 2) * surfaceArea b.μM < b.γ * (|Real.cos θ0| * A0 + |Real.cos θH| * AH) := by
        nlinarith [b.hγ]
      rw [habs0, habsH] at h2
      linarith
    exact (mul_neg_iff.mp hHF_lt).resolve_right (fun h => by linarith [b.hH, h.1]) |>.2
  · intro hθ0_lo hθ0_hi hθH_lo hθH_hi hν_le
    have hc0 : 0 ≤ Real.cos θ0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ0_hi⟩
    have hcH : 0 ≤ Real.cos θH := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθH_hi⟩
    have hint_nonneg : 0 ≤ ∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hν_le] with x hx
      have hsq : (vZ (b.νE x)) ^ 2 ≤ 1 / 3 := by
        have h1 : |vZ (b.νE x)| ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
        exact h1
      show 0 ≤ 1 - 3 * (vZ (b.νE x)) ^ 2
      linarith
    have hHF_ge : b.γ * (Real.cos θ0 * A0 + Real.cos θH * AH) ≤ b.H * b.F_top := by
      nlinarith [b.hγ]
    refine ⟨?_, ?_⟩
    · have hdiv := div_le_div_of_nonneg_right hHF_ge (le_of_lt b.hH)
      have h1 : b.H * b.F_top / b.H = b.F_top := mul_div_cancel_left₀ b.F_top (ne_of_gt b.hH)
      have h2 : b.γ * (Real.cos θ0 * A0 + Real.cos θH * AH) / b.H =
          b.γ / b.H * (Real.cos θ0 * A0 + Real.cos θH * AH) := by ring
      linarith
    · have : 0 ≤ Real.cos θ0 * A0 + Real.cos θH * AH := by positivity
      exact mul_nonneg (div_nonneg (le_of_lt b.hγ) (le_of_lt b.hH)) this
  · intro R h0 hH hν0 hM
    rw [h0, hH, Real.cos_pi_div_two] at hvir
    have hint_eq : (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) = surfaceArea b.μM := by
      refine integral_congr_ae ?_
      filter_upwards [hν0] with x hx
      simp [hx]
    rw [hint_eq, hM] at hvir
    have hHne : b.H ≠ 0 := ne_of_gt b.hH
    have : b.H * b.F_top = b.H * (Real.pi * R * b.γ) := by linarith
    exact mul_left_cancel₀ hHne this

/-! ## Theorem 5B: 3D Non-Axisymmetric Rayleigh--Plateau Stability Ceilings -/

/-- **Theorem 5B (Dirichlet Single-Global-Volume-Constraint Rayleigh--Plateau Ceiling, Eq. (29), `eq:thm5b`).**
    Let `qInf := sInf ((fun x => (b.κ1 x)² + (b.κ2 x)²) '' b.Mset)` be the genuine infimum of
    `|A_M|² = κ_1² + κ_2²` over `b.Mset`. Then:
    1. Full unconditional chain: `p_0² / (2 γ²) ≤ qInf ≤ λ_2^Dir` (and hence `p_0² / (2 γ²) ≤ λ_2^Dir`).
    2. Nonpositive Gaussian curvature chain: if `κ_1 κ_2 ≤ 0` on `b.Mset`, then
       `p_0² / γ² ≤ qInf ≤ λ_2^Dir` (and hence `p_0² / γ² ≤ λ_2^Dir`).
    3. Exact equality on the pinned cylinder at `H = 2 π R`. -/
theorem theorem_5B_dirichlet_rayleigh_ceiling (b : BridgeDirichletStability) :
    let qInf := sInf ((fun x => (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) '' b.Mset)
    b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ qInf ∧
      qInf ≤ b.lam2 ∧
      b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ b.lam2 ∧
      ((∀ x ∈ b.Mset, b.κ1 x * b.κ2 x ≤ 0) →
        b.p0 ^ 2 / b.γ ^ 2 ≤ qInf ∧ b.p0 ^ 2 / b.γ ^ 2 ≤ b.lam2) ∧
      (∀ R H : ℝ, 0 < R → 0 < H →
        (min (4 * Real.pi ^ 2 / H ^ 2) (Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2) ≥ 1 / R ^ 2 ↔
          H ≤ 2 * Real.pi * R)) := by
  intro qInf
  have hS_ne : ((fun x => (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) '' b.Mset).Nonempty := b.hM_ne.image _
  have hS_bdd : BddBelow ((fun x => (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) '' b.Mset) := by
    refine ⟨0, ?_⟩
    rintro y ⟨x, _, rfl⟩
    positivity
  have hcurv_gen : ∀ x ∈ b.Mset, b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2 := by
    intro x hx
    have hYL := b.hYL x hx
    have hsq : (b.p0 / b.γ) ^ 2 = (b.κ1 x + b.κ2 x) ^ 2 := by rw [hYL]
    have hdiv : b.p0 ^ 2 / (2 * b.γ ^ 2) = (b.p0 / b.γ) ^ 2 / 2 := by ring
    rw [hdiv, hsq]
    nlinarith [sq_nonneg (b.κ1 x - b.κ2 x)]
  have hgen_le_qInf : b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ qInf := by
    refine le_csInf hS_ne ?_
    rintro y ⟨x, hx, rfl⟩
    exact hcurv_gen x hx
  have hqInf_le_pt : ∀ x ∈ b.Mset, qInf ≤ (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2 := by
    intro x hx
    exact csInf_le hS_bdd ⟨x, hx, rfl⟩
  have hq_mul_le : ∀ c1 c2 : ℝ, (∫ x, (c1 * b.u1 x + c2 * b.u2 x) ∂b.μM = 0) →
      qInf * (c1 ^ 2 + c2 ^ 2) ≤ c1 ^ 2 * b.lam1 + c2 ^ 2 * b.lam2 := by
    intro c1 c2 hmean
    have hst := b.h_dir_stab c1 c2 hmean
    have hmono : qInf * (∫ x, (c1 * b.u1 x + c2 * b.u2 x) ^ 2 ∂b.μM) ≤
        ∫ x, ((b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) * (c1 * b.u1 x + c2 * b.u2 x) ^ 2 ∂b.μM := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((b.h_l2_int c1 c2).const_mul qInf) (b.h_curv_int c1 c2) ?_
      filter_upwards [b.hM_supp] with x hx
      exact mul_le_mul_of_nonneg_right (hqInf_le_pt x hx) (sq_nonneg _)
    rw [b.h_l2_norm c1 c2] at hmono
    exact le_trans hmono hst
  set I1 := ∫ x, b.u1 x ∂b.μM
  set I2 := ∫ x, b.u2 x ∂b.μM
  have hq_le : qInf ≤ b.lam2 := by
    by_cases hzero : I1 = 0 ∧ I2 = 0
    · have hmean : ∫ x, ((1 : ℝ) * b.u1 x + 0 * b.u2 x) ∂b.μM = 0 := by
        simp only [one_mul, zero_mul, add_zero]
        exact hzero.1
      have hst := hq_mul_le 1 0 hmean
      linarith [b.hlam_le]
    · have hpos : 0 < I2 ^ 2 + (-I1) ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : I2 = 0 := by nlinarith [sq_nonneg I2, sq_nonneg (-I1)]
        have h2 : I1 = 0 := by nlinarith [sq_nonneg I2, sq_nonneg (-I1)]
        exact hzero ⟨h2, h1⟩
      have hmean : ∫ x, (I2 * b.u1 x + (-I1) * b.u2 x) ∂b.μM = 0 := by
        rw [integral_add (b.hu1_int.const_mul I2) (b.hu2_int.const_mul (-I1)),
          integral_const_mul, integral_const_mul]
        change I2 * I1 + (-I1) * I2 = 0
        ring
      have hst := hq_mul_le I2 (-I1) hmean
      have hub : I2 ^ 2 * b.lam1 + (-I1) ^ 2 * b.lam2 ≤ (I2 ^ 2 + (-I1) ^ 2) * b.lam2 := by
        nlinarith [b.hlam_le, sq_nonneg I2]
      have hcomb : qInf * (I2 ^ 2 + (-I1) ^ 2) ≤ (I2 ^ 2 + (-I1) ^ 2) * b.lam2 :=
        le_trans hst hub
      nlinarith
  have hcurv_neg : (∀ x ∈ b.Mset, b.κ1 x * b.κ2 x ≤ 0) →
      b.p0 ^ 2 / b.γ ^ 2 ≤ qInf ∧ b.p0 ^ 2 / b.γ ^ 2 ≤ b.lam2 := by
    intro hK
    have hle_qInf : b.p0 ^ 2 / b.γ ^ 2 ≤ qInf := by
      refine le_csInf hS_ne ?_
      rintro y ⟨x, hx, rfl⟩
      have hYL := b.hYL x hx
      have hdiv : b.p0 ^ 2 / b.γ ^ 2 = (b.p0 / b.γ) ^ 2 := by ring
      rw [hdiv, ← hYL]
      nlinarith [hK x hx]
    exact ⟨hle_qInf, le_trans hle_qInf hq_le⟩
  have hcyl : ∀ R H : ℝ, 0 < R → 0 < H →
      (min (4 * Real.pi ^ 2 / H ^ 2) (Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2) ≥ 1 / R ^ 2 ↔
        H ≤ 2 * Real.pi * R) := by
    intro R H hR hH
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsecond : 1 / R ^ 2 ≤ Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2 := by
      have : 0 ≤ Real.pi ^ 2 / H ^ 2 := by positivity
      linarith
    rw [ge_iff_le, le_min_iff]
    constructor
    · intro ⟨h1, _⟩
      have hsq : H ^ 2 ≤ (2 * Real.pi * R) ^ 2 := by
        have hmul := (div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)).mp h1
        nlinarith
      nlinarith [hR, hH, hpi, mul_pos hpi hR]
    · intro hle
      refine ⟨?_, hsecond⟩
      rw [div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)]
      nlinarith [hR, hH, hpi, mul_pos hpi hR]
  exact ⟨hgen_le_qInf, hq_le, le_trans hgen_le_qInf hq_le, hcurv_neg, hcyl⟩

/-- **Theorem 5B (Neutral Flat-Plate Neumann Rayleigh--Plateau Ceiling, Eq. (30), `eq:thm5b_neu`).**
    1. With `c := (∫_M cos(π z / H) dμ_M) / |M|`, testing `φ = cos(π z / H) - c` gives Eq. (30).
    2. Exact equality at the Athanassenas--Vogel cylinder ceiling `H = π R`. -/
theorem theorem_5B_neumann_rayleigh_ceiling (b : BridgeNeumannStability) :
    let c := (∫ x, Real.cos (Real.pi * vZ x / b.H) ∂b.μM) / surfaceArea b.μM
    (∫ x, b.A_M_sq x * (Real.cos (Real.pi * vZ x / b.H) - c) ^ 2 ∂b.μM) ≤
      (Real.pi / b.H) ^ 2 *
        ∫ x, (Real.sin (Real.pi * vZ x / b.H)) ^ 2 * (1 - (vZ (b.νE x)) ^ 2) ∂b.μM := by
  have : IsFiniteMeasure b.μM := b.hfin
  set c := (∫ x, Real.cos (Real.pi * vZ x / b.H) ∂b.μM) / surfaceArea b.μM
  have hmean : ∫ x, (Real.cos (Real.pi * vZ x / b.H) - c) ∂b.μM = 0 := by
    rw [integral_sub b.hcos_int (integrable_const c)]
    have hconst : (∫ _, c ∂b.μM) = c * surfaceArea b.μM := by
      have : (fun _ : Vec3 => c) = fun _ => c * (1 : ℝ) := by ext; ring
      rw [this, integral_const_mul]
      rfl
    rw [hconst, div_mul_cancel₀ _ (ne_of_gt b.hM_pos)]
    ring
  have hstab := b.h_neu_stab (fun x => Real.cos (Real.pi * vZ x / b.H) - c) (b.hadm_cos c) hmean
  rwa [b.h_cos_grad c] at hstab

/-- Exact cylinder integrals for Theorem 5B Eq. (30) (`eq:thm5b_neu`): on a vertical cylinder of radius `R > 0`
    and height `H > 0`, `c = 0`, `∫_0^H cos²(π z / H) dz = H / 2 = ∫_0^H sin²(π z / H) dz`,
    so Eq. (30) reduces to `(1 / R²) (H / 2) ≤ (π / H)² (H / 2) ↔ H ≤ π R`, with exact
    equality at `H = π R`. -/
theorem theorem_5B_cylinder_neumann_sharpness {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (∫ z in (0 : ℝ)..H, Real.cos (Real.pi * z / H)) = 0 ∧
    (∫ z in (0 : ℝ)..H, (Real.cos (Real.pi * z / H)) ^ 2) = H / 2 ∧
    (∫ z in (0 : ℝ)..H, (Real.sin (Real.pi * z / H)) ^ 2) = H / 2 ∧
    ((1 / R ^ 2) * (H / 2) ≤ (Real.pi / H) ^ 2 * (H / 2) ↔ H ≤ Real.pi * R) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hHne : H ≠ 0 := ne_of_gt hH
  have hpine : Real.pi ≠ 0 := ne_of_gt hpi
  have hint_cos : (∫ z in (0 : ℝ)..H, Real.cos (Real.pi * z / H)) = 0 := by
    let F : ℝ → ℝ := fun z => (H / Real.pi) * Real.sin (Real.pi * z / H)
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F (Real.cos (Real.pi * z / H)) z := by
      intro z _
      have harg : HasDerivAt (fun t => Real.pi * t / H) (Real.pi / H) z := by
        have h1 : HasDerivAt (fun t => Real.pi * t) Real.pi z := by
          simpa using (hasDerivAt_id z).const_mul Real.pi
        simpa using h1.div_const H
      have hsin := harg.sin
      have hmul := hsin.const_mul (H / Real.pi)
      have hcoef : H / Real.pi * (Real.cos (Real.pi * z / H) * (Real.pi / H)) =
          Real.cos (Real.pi * z / H) := by field_simp
      simpa [F, hcoef] using hmul
    have hcont : Continuous (fun z => Real.cos (Real.pi * z / H)) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const H)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [F, mul_div_cancel_right₀ _ hHne, Real.sin_pi]
  have hint_cos2 : (∫ z in (0 : ℝ)..H, (Real.cos (Real.pi * z / H)) ^ 2) = H / 2 := by
    let F : ℝ → ℝ := fun z => z / 2 + (H / (4 * Real.pi)) * Real.sin (2 * Real.pi * z / H)
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) H, HasDerivAt F ((Real.cos (Real.pi * z / H)) ^ 2) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) z := by
        simpa using (hasDerivAt_id z).div_const 2
      have harg : HasDerivAt (fun t => 2 * Real.pi * t / H) (2 * Real.pi / H) z := by
        have ha : HasDerivAt (fun t => (2 * Real.pi) * t) (2 * Real.pi) z := by
          simpa using (hasDerivAt_id z).const_mul (2 * Real.pi)
        simpa [mul_assoc] using ha.div_const H
      have h2 := (harg.sin).const_mul (H / (4 * Real.pi))
      have hsum : HasDerivAt F (1 / 2 + H / (4 * Real.pi) * (Real.cos (2 * Real.pi * z / H) * (2 * Real.pi / H))) z :=
        h1.add h2
      have hval : 1 / 2 + H / (4 * Real.pi) * (Real.cos (2 * Real.pi * z / H) * (2 * Real.pi / H)) =
          (Real.cos (Real.pi * z / H)) ^ 2 := by
        have hdouble : 2 * Real.pi * z / H = 2 * (Real.pi * z / H) := by ring
        rw [hdouble, Real.cos_two_mul]
        field_simp
        ring
      rwa [hval] at hsum
    have hcont : Continuous (fun z => (Real.cos (Real.pi * z / H)) ^ 2) :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const H)).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h2pi : 2 * Real.pi * H / H = 2 * Real.pi := by field_simp
    simp [F, h2pi, Real.sin_two_pi]
  have hint_sin2 : (∫ z in (0 : ℝ)..H, (Real.sin (Real.pi * z / H)) ^ 2) = H / 2 := by
    have hsum : (∫ z in (0 : ℝ)..H, (Real.sin (Real.pi * z / H)) ^ 2) +
        (∫ z in (0 : ℝ)..H, (Real.cos (Real.pi * z / H)) ^ 2) = H := by
      have hc1 : IntervalIntegrable (fun z => (Real.sin (Real.pi * z / H)) ^ 2) volume 0 H :=
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const H)).pow 2).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun z => (Real.cos (Real.pi * z / H)) ^ 2) volume 0 H :=
        ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const H)).pow 2).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hc1 hc2]
      have h1 : (fun z => (Real.sin (Real.pi * z / H)) ^ 2 + (Real.cos (Real.pi * z / H)) ^ 2) =
          fun _ => (1 : ℝ) := by
        ext z
        exact Real.sin_sq_add_cos_sq _
      rw [h1]
      simp
    linarith
  refine ⟨hint_cos, hint_cos2, hint_sin2, ?_⟩
  constructor
  · intro hle
    have h1 : 1 / R ^ 2 ≤ Real.pi ^ 2 / H ^ 2 := by
      have hpos : 0 < H / 2 := by linarith
      have h2 := le_of_mul_le_mul_right hle hpos
      have h3 : (Real.pi / H) ^ 2 = Real.pi ^ 2 / H ^ 2 := by ring
      linarith
    have hmul := (div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)).mp h1
    nlinarith [hR, hH, hpi, mul_pos hpi hR]
  · intro hle
    have h1 : 1 / R ^ 2 ≤ (Real.pi / H) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity : 0 < R ^ 2) (by positivity : 0 < H ^ 2)]
      nlinarith [hR, hH, hpi, mul_pos hpi hR]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)

/-! ## Theorem 5C: Lateral Pinning Decomposition, Furmidge Bounds, and Escapes -/

/-- **Theorem 5C (Smooth Contact-Line Lateral Decomposition, Eq. (31), `eq:thm5c`).**
    On smooth segments where `m_M = cos θ n_S - sin θ ν_S`, contracting with `e` decomposes
    `F_∥ = -γ ∮_Γ (cos θ (n_S · e) - sin θ (ν_S · e)) ds - ∫_W p (ν_S · e) dH²`. -/
lemma theorem_5C_lateral_balance_smooth (θ : ℝ) (nS νS e : Vec3) :
    inner ℝ (Real.cos θ • nS - Real.sin θ • νS) e =
      Real.cos θ * inner ℝ nS e - Real.sin θ * inner ℝ νS e := by
  rw [inner_sub_left, inner_smul_left, inner_smul_left]
  simp

/-- **Theorem 5C (Integrated Lateral Pinning Decomposition, Eq. (31), `eq:thm5c`).**
    Given the global lateral force balance `F_lat = -γ ∫_Γ (m_M · e) dμ_Γ - ∫_W p (ν_S · e) dμ_W`
    and smooth contact-line decomposition `m_M = cos θ n_S - sin θ ν_S` a.e. on `Γ`, integrating
    yields the second line of Eq. (31). -/
theorem theorem_5C_lateral_balance_integrated
    {γ F_lat : ℝ} {μΓ μW : Measure Vec3}
    {mM nS νS : Vec3 → Vec3} {θ_loc p_wall : Vec3 → ℝ} {e : Vec3}
    (_hm_int : Integrable (fun s => inner ℝ (mM s) e) μΓ)
    (_hp_int : Integrable (fun x => p_wall x * inner ℝ (νS x) e) μW)
    (h_eq31_gen : F_lat = -γ * (∫ s, inner ℝ (mM s) e ∂μΓ) -
      ∫ x, p_wall x * inner ℝ (νS x) e ∂μW)
    (hm_smooth : ∀ᵐ s ∂μΓ, mM s = Real.cos (θ_loc s) • nS s - Real.sin (θ_loc s) • νS s) :
    F_lat = -γ * (∫ s, (Real.cos (θ_loc s) * inner ℝ (nS s) e -
        Real.sin (θ_loc s) * inner ℝ (νS s) e) ∂μΓ) -
      ∫ x, p_wall x * inner ℝ (νS x) e ∂μW := by
  rw [h_eq31_gen]
  congr 1
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hm_smooth] with s hs
  rw [hs, theorem_5C_lateral_balance_smooth]

/-- **Theorem 5C (Flat-Plate Chord-Multiplicity Furmidge Bound `k ≤ 1` and Step Sharpness).**
    For `θ_R < θ_A` (`0 ≤ θ_R`, `θ_A ≤ π`) and `w > 0`:
    1. If `F_par = γ ∫_0^w S(y) dy` with `S(y) ≤ (cos θ_R - cos θ_A) N(y)`, then
       `F_par ≤ γ (cos θ_R - cos θ_A) ∫_0^w N(y) dy`.
    2. For an `e`-convex footprint (`N(y) = 1` on `[0, w]`), the Furmidge retention factor
       `k = F_par / (γ w (cos θ_R - cos θ_A))` satisfies `k ≤ 1`, with exact equality `k = 1`
       for the piecewise-constant step profile `S(y) = cos θ_R - cos θ_A`. -/
theorem theorem_5C_furmidge_chord_bound {γ w θR θA F_par : ℝ}
    {S N : ℝ → ℝ}
    (hγ : 0 < γ) (hw : 0 < w)
    (hθR0 : 0 ≤ θR) (hθ : θR < θA) (hθApi : θA ≤ Real.pi)
    (hS_int : IntervalIntegrable S volume 0 w)
    (hN_int : IntervalIntegrable N volume 0 w)
    (hF_eq : F_par = γ * ∫ y in (0 : ℝ)..w, S y)
    (hchord : ∀ y ∈ Set.Icc (0 : ℝ) w, S y ≤ (Real.cos θR - Real.cos θA) * N y) :
    0 < Real.cos θR - Real.cos θA ∧
      F_par ≤ γ * (Real.cos θR - Real.cos θA) * ∫ y in (0 : ℝ)..w, N y ∧
      ((∀ y ∈ Set.Icc (0 : ℝ) w, N y = 1) →
        F_par / (γ * w * (Real.cos θR - Real.cos θA)) ≤ 1) ∧
      ((∀ y ∈ Set.Icc (0 : ℝ) w, S y = Real.cos θR - Real.cos θA) →
        F_par / (γ * w * (Real.cos θR - Real.cos θA)) = 1) := by
  have hΔcos : 0 < Real.cos θR - Real.cos θA := by
    have := Real.strictAntiOn_cos ⟨hθR0, by linarith⟩ ⟨by linarith, hθApi⟩ hθ
    linarith
  have hle_int : (∫ y in (0 : ℝ)..w, S y) ≤ (Real.cos θR - Real.cos θA) * ∫ y in (0 : ℝ)..w, N y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (le_of_lt hw) hS_int (hN_int.const_mul _) hchord
  have hF_le : F_par ≤ γ * (Real.cos θR - Real.cos θA) * ∫ y in (0 : ℝ)..w, N y := by
    rw [hF_eq]
    nlinarith
  refine ⟨hΔcos, hF_le, ?_, ?_⟩
  · intro hN1
    have hNint : (∫ y in (0 : ℝ)..w, N y) = w := by
      have hcon : (∫ y in (0 : ℝ)..w, N y) = ∫ _ in (0 : ℝ)..w, (1 : ℝ) :=
        intervalIntegral.integral_congr (fun y hy => hN1 y (by rwa [Set.uIcc_of_le (le_of_lt hw)] at hy))
      rw [hcon]
      simp
    rw [hNint] at hF_le
    have hden : 0 < γ * w * (Real.cos θR - Real.cos θA) := by positivity
    exact (div_le_one hden).mpr (by linarith)
  · intro hstep
    have hSint : (∫ y in (0 : ℝ)..w, S y) = w * (Real.cos θR - Real.cos θA) := by
      have hcon : (∫ y in (0 : ℝ)..w, S y) = ∫ _ in (0 : ℝ)..w, (Real.cos θR - Real.cos θA) :=
        intervalIntegral.integral_congr (fun y hy => hstep y (by rwa [Set.uIcc_of_le (le_of_lt hw)] at hy))
      rw [hcon]
      simp
      ring
    rw [hF_eq, hSint]
    have hden : γ * w * (Real.cos θR - Real.cos θA) ≠ 0 := by positivity
    field_simp

/-- **Theorem 5C (Affine-in-`x` Cosine Profile Exact Identity `k_aff = A_0 / (w L)`).**
    For any `e_∥`-convex planar footprint bounded by chords `[x_min(y), x_max(y)]` over `y ∈ [0, w]`
    of area `A_0 = ∫_0^w (x_max(y) - x_min(y)) dy` carrying an admissible affine-in-`x` profile
    `cos θ(x) = a - b x` with `0 ≤ b ≤ (cos θ_R - cos θ_A) / L`:
    1. Chord integration yields `F_par = γ ∫_0^w (cos θ(x_min y) - cos θ(x_max y)) dy = γ b A_0`
       directly (Green's-theorem identity).
    2. `k = b A_0 / (w (cos θ_R - cos θ_A)) ≤ A_0 / (w L)`.
    3. For the endpoint-normalized full-range affine profile `b = (cos θ_R - cos θ_A) / L`,
       `k_aff = A_0 / (w L)` (giving `π/4` for ellipses `A_0 = π (w/2)(L/2)` and `1/2` for
       axis-aligned diamonds/triangles `A_0 = w L / 2`). -/
theorem theorem_5C_affine_profile_identity {γ w L a b θR θA : ℝ}
    {xMin xMax : ℝ → ℝ}
    (hγ : 0 < γ) (hw : 0 < w) (hL : 0 < L)
    (hθR0 : 0 ≤ θR) (hθ : θR < θA) (hθApi : θA ≤ Real.pi)
    (hb : b ≤ (Real.cos θR - Real.cos θA) / L)
    (hx_le : ∀ y ∈ Set.Icc (0 : ℝ) w, xMin y ≤ xMax y)
    (_hxMin_int : IntervalIntegrable xMin volume 0 w)
    (_hxMax_int : IntervalIntegrable xMax volume 0 w) :
    let cosProf := fun x : ℝ => a - b * x
    let A0 := ∫ y in (0 : ℝ)..w, (xMax y - xMin y)
    let F_par := γ * ∫ y in (0 : ℝ)..w, (cosProf (xMin y) - cosProf (xMax y))
    let k := F_par / (γ * w * (Real.cos θR - Real.cos θA))
    F_par = γ * b * A0 ∧
      k = b * A0 / (w * (Real.cos θR - Real.cos θA)) ∧
      k ≤ A0 / (w * L) ∧
      (b = (Real.cos θR - Real.cos θA) / L → k = A0 / (w * L)) ∧
      (Real.pi * (w / 2) * (L / 2)) / (w * L) = Real.pi / 4 ∧
      (w * L / 2) / (w * L) = 1 / 2 := by
  have hΔcos : 0 < Real.cos θR - Real.cos θA := by
    have := Real.strictAntiOn_cos ⟨hθR0, by linarith⟩ ⟨by linarith, hθApi⟩ hθ
    linarith
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hwne : w ≠ 0 := ne_of_gt hw
  have hLne : L ≠ 0 := ne_of_gt hL
  have hΔne : Real.cos θR - Real.cos θA ≠ 0 := ne_of_gt hΔcos
  dsimp only
  set A0 := ∫ y in (0 : ℝ)..w, (xMax y - xMin y)
  have hA0 : 0 ≤ A0 := by
    refine intervalIntegral.integral_nonneg (le_of_lt hw) ?_
    intro y hy
    linarith [hx_le y hy]
  have hF_eq : γ * (∫ y in (0 : ℝ)..w, ((a - b * xMin y) - (a - b * xMax y))) = γ * b * A0 := by
    have hfun : (fun y => (a - b * xMin y) - (a - b * xMax y)) = fun y => b * (xMax y - xMin y) := by
      ext y; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    simp only [A0]
    ring
  have hk_eq : (γ * ∫ y in (0 : ℝ)..w, ((a - b * xMin y) - (a - b * xMax y))) /
        (γ * w * (Real.cos θR - Real.cos θA)) =
      b * A0 / (w * (Real.cos θR - Real.cos θA)) := by
    rw [hF_eq]
    field_simp
  refine ⟨hF_eq, hk_eq, ?_, ?_, ?_, ?_⟩
  · rw [hk_eq]
    have hmul : b * A0 * (w * L) ≤ A0 * (w * (Real.cos θR - Real.cos θA)) := by
      have hbL : b * L ≤ Real.cos θR - Real.cos θA := (le_div_iff₀ hL).mp hb
      nlinarith [mul_nonneg hA0 (le_of_lt hw)]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hmul
  · intro hbeq
    rw [hk_eq, hbeq]
    field_simp
  · field_simp; ring
  · field_simp

/-- **Theorem 5C (Rough-Pocket Unbounded Retention Escape).**
    On a rough pocket with walls aligned to `g` and `θ_Y = π/2` (so the contact-line capillary
    term vanishes and `F_∥ = -∫_W p (ν_S · e) dH² = Δρ V g_∥`), for any fixed `γ > 0`, `Δρ > 0`,
    `V > 0` and any target `M : ℝ`, there exists `g_∥ > 0` with `Δρ V g_∥ / (γ V^(1/3)) > M`. -/
theorem theorem_5C_rough_pocket_escape {γ drho V : ℝ} (hγ : 0 < γ) (hρ : 0 < drho) (hV : 0 < V)
    (M : ℝ) :
    ∃ g_par : ℝ, 0 < g_par ∧ M < drho * V * g_par / (γ * V ^ ((1 : ℝ) / 3)) := by
  have hden : 0 < γ * V ^ ((1 : ℝ) / 3) := mul_pos hγ (Real.rpow_pos_of_pos hV _)
  have hnum_coef : 0 < drho * V := mul_pos hρ hV
  let g_par := (max M 0 + 1) * (γ * V ^ ((1 : ℝ) / 3)) / (drho * V)
  refine ⟨g_par, by positivity, ?_⟩
  have hcalc : drho * V * g_par / (γ * V ^ ((1 : ℝ) / 3)) = max M 0 + 1 := by
    simp only [g_par]
    have h1 : drho * V ≠ 0 := ne_of_gt hnum_coef
    have h2 : γ * V ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt hden
    field_simp
  rw [hcalc]
  linarith [le_max_left M 0]

/-- Step 1 for Theorem 5C rivulet: properties of `B_max` and the vertex factorization
    `u_{B_max}(ξ) = 1 - (B_max / 2) (ξ - ξ_*)²`. -/
lemma rivuletBMax_spec {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    let s := Real.sin θR + Real.sin θA
    let Bmax := rivuletBMax θR θA
    let ξStar := -s / Bmax
    0 < Real.sin θR ∧ 0 < Real.sin θA ∧ Real.sin θR < 1 ∧ Real.sin θA < 1 ∧
      0 < Real.cos θR ∧ 0 < Real.cos θA ∧ Real.cos θA < Real.cos θR ∧
      2 * s < Bmax ∧ ξStar ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧
      (∀ ξ : ℝ, rivuletSlope θR θA Bmax ξ = 1 - (Bmax / 2) * (ξ - ξStar) ^ 2) := by
  have hsR_pos : 0 < Real.sin θR := Real.sin_pos_of_pos_of_lt_pi hθR0 (by linarith)
  have hsA_pos : 0 < Real.sin θA := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsR_lt1 : Real.sin θR < 1 := by
    have := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith : θR < Real.pi / 2)
    simpa [Real.sin_pi_div_two] using this
  have hsA_lt1 : Real.sin θA < 1 := by
    have := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hθAhalf
    simpa [Real.sin_pi_div_two] using this
  have hcR_pos : 0 < Real.cos θR := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcA_pos : 0 < Real.cos θA := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθAhalf⟩
  have hcA_lt_cR : Real.cos θA < Real.cos θR :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ
  set s := Real.sin θR + Real.sin θA
  set d := Real.sin θR - Real.sin θA
  set Bmax := rivuletBMax θR θA
  have hrad_pos : 0 < (2 - d) ^ 2 - s ^ 2 := by
    have h1 : 2 - d - s = 2 * (1 - Real.sin θR) := by simp [s, d]; ring
    have h2 : 2 - d + s = 2 * (1 + Real.sin θA) := by simp [s, d]; ring
    nlinarith
  have hBmax_gt : 2 * s < Bmax := by
    have h1 : 2 - d > s := by simp [s, d]; linarith
    have h2 : 0 < Real.sqrt ((2 - d) ^ 2 - s ^ 2) := Real.sqrt_pos.mpr hrad_pos
    change 2 * s < 2 * ((2 - d) + Real.sqrt ((2 - d) ^ 2 - s ^ 2))
    linarith
  have hBmax_pos : 0 < Bmax := by linarith
  have hBmax_eq : Bmax ^ 2 - 4 * (2 - d) * Bmax + 4 * s ^ 2 = 0 := by
    have hsub : Bmax / 2 - (2 - d) = Real.sqrt ((2 - d) ^ 2 - s ^ 2) := by
      change 2 * ((2 - d) + Real.sqrt ((2 - d) ^ 2 - s ^ 2)) / 2 - (2 - d) = _
      ring
    have hsq := congrArg (fun x => x ^ 2) hsub
    rw [Real.sq_sqrt (le_of_lt hrad_pos)] at hsq
    linarith
  set ξStar := -s / Bmax
  have hξ_mem : ξStar ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by
    constructor
    · rw [lt_div_iff₀ hBmax_pos]; linarith
    · exact div_neg_of_neg_of_pos (by linarith) hBmax_pos
  have hu_form : ∀ ξ : ℝ, rivuletSlope θR θA Bmax ξ = 1 - (Bmax / 2) * (ξ - ξStar) ^ 2 := by
    intro ξ
    have hBne : Bmax ≠ 0 := ne_of_gt hBmax_pos
    simp only [rivuletSlope, ξStar]
    have hcalc : (1 - Bmax / 2 * (ξ - -s / Bmax) ^ 2) -
        (Real.sin θR * (1 / 2 - ξ) - Real.sin θA * (1 / 2 + ξ) + Bmax / 2 * (1 / 4 - ξ ^ 2)) =
        -(Bmax ^ 2 - 4 * (2 - d) * Bmax + 4 * s ^ 2) / (8 * Bmax) := by
      simp only [s, d]; field_simp; ring
    rw [hBmax_eq] at hcalc
    simp only [neg_zero, zero_div] at hcalc
    linarith
  exact ⟨hsR_pos, hsA_pos, hsR_lt1, hsA_lt1, hcR_pos, hcA_pos, hcA_lt_cR, hBmax_gt, hξ_mem, hu_form⟩

/-- Step 2 for Theorem 5C rivulet: uniform `(-1, 1)` bounds on `u_B(ξ)` for `B ∈ [0, B_max)`. -/
lemma rivuletSlope_bounds {θR θA B : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2)
    (hB0 : 0 ≤ B) (hB_lt : B < rivuletBMax θR θA) :
    ∃ M_u : ℝ, M_u < 1 ∧ ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      -Real.sin θA ≤ rivuletSlope θR θA B ξ ∧ rivuletSlope θR θA B ξ ≤ M_u := by
  have ⟨hsR_pos, hsA_pos, hsR_lt1, _hsA_lt1, _hcR, _hcA, _hc, hBmax_gt, _hξ, hu_form⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set Bmax := rivuletBMax θR θA
  have hBmax_pos : 0 < Bmax := by linarith
  have hlow : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), -Real.sin θA ≤ rivuletSlope θR θA B ξ := by
    intro ξ hξ
    have hquad : 0 ≤ 1 / 4 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    have hlin : -Real.sin θA ≤ Real.sin θR * (1 / 2 - ξ) - Real.sin θA * (1 / 2 + ξ) := by
      nlinarith [hξ.1, hξ.2, hsR_pos, hsA_pos]
    simp only [rivuletSlope]
    nlinarith
  have hlt1 : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), rivuletSlope θR θA B ξ < 1 := by
    intro ξ hξ
    have hdiff : rivuletSlope θR θA Bmax ξ - rivuletSlope θR θA B ξ =
        ((Bmax - B) / 2) * (1 / 4 - ξ ^ 2) := by
      simp [rivuletSlope]; ring
    by_cases hbdry : ξ = -1 / 2 ∨ ξ = 1 / 2
    · rcases hbdry with rfl | rfl
      · simp [rivuletSlope]; linarith
      · simp [rivuletSlope]; linarith
    · have hstrict : 0 < 1 / 4 - ξ ^ 2 := by
        have h1 : -1 / 2 < ξ := lt_of_le_of_ne hξ.1 (fun h => hbdry (Or.inl h.symm))
        have h2 : ξ < 1 / 2 := lt_of_le_of_ne hξ.2 (fun h => hbdry (Or.inr h))
        nlinarith
      have hBmax_le1 : rivuletSlope θR θA Bmax ξ ≤ 1 := by
        rw [hu_form ξ]
        nlinarith [sq_nonneg (ξ - -(Real.sin θR + Real.sin θA) / Bmax)]
      nlinarith
  have hc : Continuous (rivuletSlope θR θA B) := by
    unfold rivuletSlope
    exact ((continuous_const.mul (continuous_const.sub continuous_id)).sub
      (continuous_const.mul (continuous_const.add continuous_id))).add
      (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))
  obtain ⟨ξm, hξm_mem, hξm_max⟩ :=
    isCompact_Icc.exists_isMaxOn
      (show (Set.Icc (-1 / 2 : ℝ) (1 / 2)).Nonempty from ⟨0, by norm_num, by norm_num⟩)
      hc.continuousOn
  exact ⟨rivuletSlope θR θA B ξm, hlt1 ξm hξm_mem, fun ξ hξ => ⟨hlow ξ hξ, hξm_max hξ⟩⟩

/-- Step 3: strict monotonicity of `u ↦ u / √(1 - u²)` on `(-1, 1)`. -/
lemma slope_div_sqrt_strictMono {u1 u2 : ℝ} (h1 : -1 < u1) (hlt : u1 < u2) (h2 : u2 < 1) :
    u1 / Real.sqrt (1 - u1 ^ 2) < u2 / Real.sqrt (1 - u2 ^ 2) := by
  have hr1 : 0 < Real.sqrt (1 - u1 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : 0 < Real.sqrt (1 - u2 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [div_lt_div_iff₀ hr1 hr2]
  by_cases hu1 : u1 ≤ 0
  · by_cases hu2 : 0 ≤ u2
    · rcases lt_or_eq_of_le hu1 with h1neg | rfl
      · have : u1 * Real.sqrt (1 - u2 ^ 2) < 0 := mul_neg_of_neg_of_pos h1neg hr2
        have : 0 ≤ u2 * Real.sqrt (1 - u1 ^ 2) := mul_nonneg hu2 (le_of_lt hr1)
        linarith
      · have h2pos : 0 < u2 := by linarith
        have : 0 < u2 * Real.sqrt (1 - 0 ^ 2) := mul_pos h2pos hr1
        linarith
    · push Not at hu2
      have hsq : u2 ^ 2 * (1 - u1 ^ 2) < u1 ^ 2 * (1 - u2 ^ 2) := by nlinarith
      have hLneg : u1 * Real.sqrt (1 - u2 ^ 2) < 0 := mul_neg_of_neg_of_pos (by linarith) hr2
      have hRneg : u2 * Real.sqrt (1 - u1 ^ 2) < 0 := mul_neg_of_neg_of_pos hu2 hr1
      have hsq' : (u2 * Real.sqrt (1 - u1 ^ 2)) ^ 2 < (u1 * Real.sqrt (1 - u2 ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
        exact hsq
      nlinarith
  · push Not at hu1
    have hsq : u1 ^ 2 * (1 - u2 ^ 2) < u2 ^ 2 * (1 - u1 ^ 2) := by nlinarith
    have hsq' : (u1 * Real.sqrt (1 - u2 ^ 2)) ^ 2 < (u2 * Real.sqrt (1 - u1 ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
      exact hsq
    have hLpos : 0 < u1 * Real.sqrt (1 - u2 ^ 2) := mul_pos hu1 hr2
    have hRpos : 0 < u2 * Real.sqrt (1 - u1 ^ 2) := mul_pos (by linarith) hr1
    nlinarith

/-- Step 4 for Theorem 5C rivulet: exact value `I(0) = (cos θ_A - cos θ_R) / (sin θ_R + sin θ_A)`. -/
lemma rivuletClosureIntegral_zero {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    rivuletClosureIntegral θR θA 0 =
      (Real.cos θA - Real.cos θR) / (Real.sin θR + Real.sin θA) := by
  have ⟨hsR_pos, hsA_pos, _hsR1, hsA_lt1, hcR_pos, hcA_pos, _hc, hBmax_gt, _hξ, _hu⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set s := Real.sin θR + Real.sin θA
  set d := Real.sin θR - Real.sin θA
  have hs_pos : 0 < s := by linarith
  have hBmax_pos : 0 < rivuletBMax θR θA := by linarith
  unfold rivuletClosureIntegral
  let u0 : ℝ → ℝ := fun ξ => rivuletSlope θR θA 0 ξ
  have hu0_eq : ∀ ξ, u0 ξ = d / 2 - s * ξ := by
    intro ξ; simp [u0, rivuletSlope, s, d]; ring
  obtain ⟨Mu, hMu, hbd⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf le_rfl hBmax_pos
  have hu0_lt1 : ∀ ξ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), 0 < 1 - (u0 ξ) ^ 2 := by
    intro ξ hξ
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hξ
    have ⟨hlo, hhi⟩ := hbd ξ hξ
    nlinarith
  let F : ℝ → ℝ := fun ξ => Real.sqrt (1 - (u0 ξ) ^ 2) / s
  have hderiv : ∀ ξ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt F (u0 ξ / Real.sqrt (1 - (u0 ξ) ^ 2)) ξ := by
    intro ξ hξ
    have hpos := hu0_lt1 ξ hξ
    have hu' : HasDerivAt u0 (-s) ξ := by
      have h1 : u0 = fun t => d / 2 - s * t := funext hu0_eq
      rw [h1]
      have hd1 : HasDerivAt (fun t : ℝ => d / 2) 0 ξ := hasDerivAt_const ξ (d / 2)
      have hd2 : HasDerivAt (fun t : ℝ => s * t) s ξ := by
        have := (hasDerivAt_id ξ).const_mul s
        rwa [mul_one] at this
      have hd3 := hd1.sub hd2
      rwa [zero_sub] at hd3
    have h1sub : HasDerivAt (fun t => 1 - (u0 t) ^ 2) (2 * s * u0 ξ) ξ := by
      have hsq : HasDerivAt (fun t => (u0 t) ^ 2) (((2 : ℕ) : ℝ) * u0 ξ ^ (2 - 1) * (-s)) ξ :=
        hu'.pow 2
      have hsub : HasDerivAt (fun t => 1 - (u0 t) ^ 2)
          (0 - ((2 : ℕ) : ℝ) * u0 ξ ^ (2 - 1) * (-s)) ξ :=
        (hasDerivAt_const ξ (1 : ℝ)).sub hsq
      have heq_val : 0 - ((2 : ℕ) : ℝ) * u0 ξ ^ (2 - 1) * (-s) = 2 * s * u0 ξ := by
        norm_num; ring
      rwa [heq_val] at hsub
    have hrt := h1sub.sqrt (ne_of_gt hpos)
    have hdiv := hrt.div_const s
    have hval : 2 * s * u0 ξ / (2 * Real.sqrt (1 - u0 ξ ^ 2)) / s =
        u0 ξ / Real.sqrt (1 - u0 ξ ^ 2) := by
      have hsne : s ≠ 0 := ne_of_gt hs_pos
      have hrtne : Real.sqrt (1 - u0 ξ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp
    rwa [hval] at hdiv
  have hu0_cont : Continuous u0 := by
    have h1 : u0 = fun t => d / 2 - s * t := funext hu0_eq
    rw [h1]
    exact continuous_const.sub (continuous_const.mul continuous_id)
  have hcont : ContinuousOn (fun ξ => u0 ξ / Real.sqrt (1 - (u0 ξ) ^ 2)) (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
    refine ContinuousOn.div hu0_cont.continuousOn
      (Real.continuous_sqrt.comp (continuous_const.sub (hu0_cont.pow 2))).continuousOn ?_
    intro ξ hξ
    exact ne_of_gt (Real.sqrt_pos.mpr (hu0_lt1 ξ hξ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hA : u0 (1 / 2) = -Real.sin θA := by simp [u0, rivuletSlope]; ring
  have hR : u0 (-1 / 2) = Real.sin θR := by simp [u0, rivuletSlope]; ring
  have hsqA : Real.sqrt (1 - (-Real.sin θA) ^ 2) = Real.cos θA := by
    have : 1 - (-Real.sin θA) ^ 2 = (Real.cos θA) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θA]
    rw [this, Real.sqrt_sq (le_of_lt hcA_pos)]
  have hsqR : Real.sqrt (1 - (Real.sin θR) ^ 2) = Real.cos θR := by
    have : 1 - (Real.sin θR) ^ 2 = (Real.cos θR) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θR]
    rw [this, Real.sqrt_sq (le_of_lt hcR_pos)]
  simp only [F, hA, hR, hsqA, hsqR]
  ring

/-- Step 5 for Theorem 5C rivulet: `I(B)` is continuous and strictly increasing on `[0, B_max)`. -/
lemma rivuletClosureIntegral_cont_mono {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    ContinuousOn (rivuletClosureIntegral θR θA) (Set.Ico 0 (rivuletBMax θR θA)) ∧
      StrictMonoOn (rivuletClosureIntegral θR θA) (Set.Ico 0 (rivuletBMax θR θA)) := by
  have ⟨hsR_pos, hsA_pos, _hsR1, hsA_lt1, _hcR, _hcA, _hc, hBmax_gt, _hξ, _hu⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set Bmax := rivuletBMax θR θA
  have hBmax_pos : 0 < Bmax := by linarith
  have hslope_joint_cont : Continuous (fun p : ℝ × ℝ => rivuletSlope θR θA p.1 p.2) := by
    unfold rivuletSlope
    exact ((continuous_const.mul (continuous_const.sub continuous_snd)).sub
      (continuous_const.mul (continuous_const.add continuous_snd))).add
      ((continuous_fst.div_const 2).mul (continuous_const.sub (continuous_snd.pow 2)))
  constructor
  · intro B0 hB0
    let Bcap : ℝ := (B0 + Bmax) / 2
    have hB0_lt : B0 < Bcap := by show B0 < (B0 + Bmax) / 2; linarith [hB0.2]
    have hBcap_lt : Bcap < Bmax := by show (B0 + Bmax) / 2 < Bmax; linarith [hB0.2]
    have hBcap_nn : 0 ≤ Bcap := by show 0 ≤ (B0 + Bmax) / 2; linarith [hB0.1, hBmax_pos]
    obtain ⟨Mu, hMu_lt1, hMu_bd⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf hBcap_nn hBcap_lt
    have hcont_joint : ContinuousOn
        (fun p : ℝ × ℝ => rivuletSlope θR θA p.1 p.2 / Real.sqrt (1 - (rivuletSlope θR θA p.1 p.2) ^ 2))
        (Set.Icc 0 Bcap ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine ContinuousOn.div hslope_joint_cont.continuousOn
        (Real.continuous_sqrt.comp (continuous_const.sub (hslope_joint_cont.pow 2))).continuousOn ?_
      rintro ⟨B, ξ⟩ ⟨hB, hξ⟩
      have hlo : -Real.sin θA ≤ rivuletSlope θR θA B ξ := by
        have hquad : 0 ≤ 1 / 4 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
        have hlin : -Real.sin θA ≤ Real.sin θR * (1 / 2 - ξ) - Real.sin θA * (1 / 2 + ξ) := by
          nlinarith [hξ.1, hξ.2, hsR_pos, hsA_pos]
        simp only [rivuletSlope]
        nlinarith [hB.1]
      have hle_cap : rivuletSlope θR θA B ξ ≤ rivuletSlope θR θA Bcap ξ := by
        simp only [rivuletSlope]
        have hq : 0 ≤ 1 / 4 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
        nlinarith [hB.2]
      have hhi : rivuletSlope θR θA B ξ ≤ Mu := le_trans hle_cap (hMu_bd ξ hξ).2
      have hpos : 0 < 1 - (rivuletSlope θR θA B ξ) ^ 2 := by nlinarith
      exact ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcomp : IsCompact (Set.Icc (0 : ℝ) Bcap ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      isCompact_Icc.prod isCompact_Icc
    have hunif := hcomp.uniformContinuousOn_of_continuous hcont_joint
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (by linarith)
    refine ⟨min δ (Bcap - B0), lt_min hδ_pos (by linarith), ?_⟩
    intro B hB hdist
    have hB_le : B ≤ Bcap := by
      have h1 : |B - B0| < Bcap - B0 := by
        have := lt_of_lt_of_le hdist (min_le_right _ _)
        rwa [Real.dist_eq] at this
      linarith [(abs_lt.mp h1).2]
    have hB_mem : B ∈ Set.Icc (0 : ℝ) Bcap := ⟨hB.1, hB_le⟩
    have hB0_mem : B0 ∈ Set.Icc (0 : ℝ) Bcap := ⟨hB0.1, le_of_lt hB0_lt⟩
    have hI_int : ∀ B' ∈ Set.Icc (0 : ℝ) Bcap,
        IntervalIntegrable
          (fun ξ => rivuletSlope θR θA B' ξ / Real.sqrt (1 - (rivuletSlope θR θA B' ξ) ^ 2))
          volume (-1 / 2) (1 / 2) := by
      intro B' hB'
      have hc : ContinuousOn
          (fun ξ => rivuletSlope θR θA B' ξ / Real.sqrt (1 - (rivuletSlope θR θA B' ξ) ^ 2))
          (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        exact hcont_joint.comp (continuousOn_const.prodMk continuousOn_id)
          (fun ξ hξ => ⟨hB', hξ⟩)
      exact hc.intervalIntegrable
    rw [Real.dist_eq]
    unfold rivuletClosureIntegral
    rw [← intervalIntegral.integral_sub (hI_int B hB_mem) (hI_int B0 hB0_mem)]
    have hnorm : |∫ ξ in (-1 / 2 : ℝ)..(1 / 2),
        (rivuletSlope θR θA B ξ / Real.sqrt (1 - (rivuletSlope θR θA B ξ) ^ 2) -
         rivuletSlope θR θA B0 ξ / Real.sqrt (1 - (rivuletSlope θR θA B0 ξ) ^ 2))| ≤
        (ε / 2) * |1 / 2 - (-1 / 2 : ℝ)| := by
      have h0 : ‖∫ ξ in (-1 / 2 : ℝ)..(1 / 2),
          (rivuletSlope θR θA B ξ / Real.sqrt (1 - (rivuletSlope θR θA B ξ) ^ 2) -
           rivuletSlope θR θA B0 ξ / Real.sqrt (1 - (rivuletSlope θR θA B0 ξ) ^ 2))‖ ≤
          (ε / 2) * |1 / 2 - (-1 / 2 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun ξ hξ => ?_)
        rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hξ
        have hξ' : ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨le_of_lt hξ.1, hξ.2⟩
        have hd_pair : dist (B, ξ) (B0, ξ) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hval := hδ (B, ξ) ⟨hB_mem, hξ'⟩ (B0, ξ) ⟨hB0_mem, hξ'⟩ hd_pair
        rw [Real.dist_eq] at hval
        exact le_of_lt (by rwa [Real.norm_eq_abs])
      rwa [Real.norm_eq_abs] at h0
    have hlen : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
    rw [hlen, mul_one] at hnorm
    linarith
  · intro B1 hB1 B2 hB2 hlt
    have hcont_f : ∀ B' ∈ Set.Ico 0 Bmax,
        ContinuousOn
          (fun ξ => rivuletSlope θR θA B' ξ / Real.sqrt (1 - (rivuletSlope θR θA B' ξ) ^ 2))
          (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      intro B' hB'
      obtain ⟨Mu, hMu, hbd⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf hB'.1 hB'.2
      have hsc : Continuous (rivuletSlope θR θA B') :=
        hslope_joint_cont.comp (continuous_const.prodMk continuous_id)
      refine ContinuousOn.div hsc.continuousOn
        (Real.continuous_sqrt.comp (continuous_const.sub (hsc.pow 2))).continuousOn ?_
      intro ξ hξ
      have ⟨hlo, hhi⟩ := hbd ξ hξ
      exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
    obtain ⟨M1, hM1, hbd1⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf hB1.1 hB1.2
    obtain ⟨M2, hM2, hbd2⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf hB2.1 hB2.2
    have hle_pt : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        rivuletSlope θR θA B1 ξ / Real.sqrt (1 - (rivuletSlope θR θA B1 ξ) ^ 2) ≤
        rivuletSlope θR θA B2 ξ / Real.sqrt (1 - (rivuletSlope θR θA B2 ξ) ^ 2) := by
      intro ξ hξ
      have h1 := hbd1 ξ hξ
      have h2 := hbd2 ξ hξ
      have hq : 0 ≤ 1 / 4 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
      rcases eq_or_lt_of_le hq with hq0 | hqpos
      · have heq : rivuletSlope θR θA B1 ξ = rivuletSlope θR θA B2 ξ := by
          unfold rivuletSlope
          rw [← hq0]
          ring
        rw [heq]
      · have hult : rivuletSlope θR θA B1 ξ < rivuletSlope θR θA B2 ξ := by
          simp only [rivuletSlope]; nlinarith
        exact le_of_lt (slope_div_sqrt_strictMono (by linarith) hult (by linarith))
    have hlt_0 : rivuletSlope θR θA B1 0 / Real.sqrt (1 - (rivuletSlope θR θA B1 0) ^ 2) <
        rivuletSlope θR θA B2 0 / Real.sqrt (1 - (rivuletSlope θR θA B2 0) ^ 2) := by
      have h1 := hbd1 0 ⟨by norm_num, by norm_num⟩
      have h2 := hbd2 0 ⟨by norm_num, by norm_num⟩
      have hult : rivuletSlope θR θA B1 0 < rivuletSlope θR θA B2 0 := by
        simp only [rivuletSlope]; linarith
      exact slope_div_sqrt_strictMono (by linarith) hult (by linarith)
    unfold rivuletClosureIntegral
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (hcont_f B1 hB1) (hcont_f B2 hB2)
      (fun ξ hξ => hle_pt ξ ⟨le_of_lt hξ.1, hξ.2⟩)
      ⟨0, ⟨by norm_num, by norm_num⟩, hlt_0⟩

/-- Step 6a: split-integral lower bound for `rivuletClosureIntegral` with opaque parameters
    `δ, r, C_log, K_need, B_hi` (avoiding nested `let` unfolding in `intervalIntegral`). -/
lemma rivulet_spike_lower_bound {θR θA ξStar δ r C_log K_need B_hi : ℝ}
    (hcA_pos : 0 < Real.cos θA) (hsA_pos : 0 < Real.sin θA)
    (hδ_pos : 0 < δ) (hr_pos : 0 < r) (hC_pos : 0 < C_log)
    (ha_le : (-1 / 2 : ℝ) ≤ ξStar + r) (hb_le : ξStar + r ≤ ξStar + δ)
    (hc_le : ξStar + δ ≤ (1 / 2 : ℝ))
    (hlog_eq : Real.log (δ / r) = K_need)
    (hCK : C_log * K_need = Real.sin θA / Real.cos θA + 1 + C_log)
    (hg_cont : ContinuousOn
      (fun ξ => rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)))
    (hg_lo : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      -(Real.sin θA / Real.cos θA) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2))
    (hg_spike : ∀ ξ ∈ Set.Icc (ξStar + r) (ξStar + δ),
      C_log / (ξ - ξStar) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2)) :
    0 < rivuletClosureIntegral θR θA B_hi := by
  let g_hi : ℝ → ℝ := fun ξ =>
    rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2)
  have hint_sub : ∀ p q : ℝ, (-1 / 2 : ℝ) ≤ p → p ≤ q → q ≤ (1 / 2 : ℝ) →
      IntervalIntegrable g_hi volume p q := by
    intro p q hp hpq hq
    refine (hg_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hpq]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsplit : rivuletClosureIntegral θR θA B_hi =
      (∫ ξ in (-1 / 2 : ℝ)..(ξStar + r), g_hi ξ) +
      (∫ ξ in (ξStar + r)..(ξStar + δ), g_hi ξ) +
      (∫ ξ in (ξStar + δ)..(1 / 2 : ℝ), g_hi ξ) := by
    unfold rivuletClosureIntegral
    change (∫ ξ in (-1 / 2 : ℝ)..(1 / 2), g_hi ξ) = _
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub _ _ le_rfl (by linarith) hc_le)
      (hint_sub _ _ (by linarith) hc_le le_rfl)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub _ _ le_rfl ha_le (by linarith))
      (hint_sub _ _ ha_le hb_le hc_le)
    linarith
  have h1_lo : -(Real.sin θA / Real.cos θA) * (ξStar + r - (-1 / 2)) ≤
      ∫ ξ in (-1 / 2 : ℝ)..(ξStar + r), g_hi ξ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ha_le
      intervalIntegrable_const (hint_sub _ _ le_rfl ha_le (by linarith))
      (fun ξ hξ => hg_lo ξ ⟨hξ.1, by linarith [hξ.2]⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have h3_lo : -(Real.sin θA / Real.cos θA) * (1 / 2 - (ξStar + δ)) ≤
      ∫ ξ in (ξStar + δ)..(1 / 2 : ℝ), g_hi ξ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hc_le
      intervalIntegrable_const (hint_sub _ _ (by linarith) hc_le le_rfl)
      (fun ξ hξ => hg_lo ξ ⟨by linarith [hξ.1], hξ.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have h2_lo : C_log * K_need ≤ ∫ ξ in (ξStar + r)..(ξStar + δ), g_hi ξ := by
    have hcontL : ContinuousOn (fun ξ => C_log / (ξ - ξStar)) (Set.uIcc (ξStar + r) (ξStar + δ)) := by
      rw [Set.uIcc_of_le hb_le]
      refine ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).continuousOn ?_
      intro ξ hξ; exact ne_of_gt (by linarith [hξ.1])
    have hlog_int : (∫ ξ in (ξStar + r)..(ξStar + δ), C_log / (ξ - ξStar)) = C_log * K_need := by
      let FL : ℝ → ℝ := fun ξ => C_log * Real.log (ξ - ξStar)
      have hderivL : ∀ ξ ∈ Set.uIcc (ξStar + r) (ξStar + δ),
          HasDerivAt FL (C_log / (ξ - ξStar)) ξ := by
        intro ξ hξ
        rw [Set.uIcc_of_le hb_le] at hξ
        have hpos : ξ - ξStar ≠ 0 := ne_of_gt (by linarith [hξ.1])
        have h1 : HasDerivAt (fun t => t - ξStar) 1 ξ := (hasDerivAt_id ξ).sub_const ξStar
        have h2 := (h1.log hpos).const_mul C_log
        have hval : C_log * (1 / (ξ - ξStar)) = C_log / (ξ - ξStar) := by ring
        rwa [hval] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivL hcontL.intervalIntegrable]
      simp only [FL, add_sub_cancel_left]
      rw [← mul_sub, ← Real.log_div (ne_of_gt hδ_pos) (ne_of_gt hr_pos), hlog_eq]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hb_le
      hcontL.intervalIntegrable (hint_sub _ _ ha_le hb_le hc_le) hg_spike
    linarith
  have htan_pos : 0 < Real.sin θA / Real.cos θA := div_pos hsA_pos hcA_pos
  have hlen_le1 : (ξStar + r - (-1 / 2)) + (1 / 2 - (ξStar + δ)) ≤ 1 := by linarith
  nlinarith

/-- Step 6 for Theorem 5C rivulet: `I(B_hi) > 0` for `B_hi < B_max` sufficiently close to `B_max`. -/
lemma rivuletClosureIntegral_exists_pos {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    ∃ B_hi ∈ Set.Ioo (0 : ℝ) (rivuletBMax θR θA), 0 < rivuletClosureIntegral θR θA B_hi := by
  have ⟨hsR_pos, hsA_pos, _hsR1, hsA_lt1, _hcR, hcA_pos, _hc, hBmax_gt, hξ_mem, hu_Bmax_form⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set Bmax := rivuletBMax θR θA
  set ξStar := -(Real.sin θR + Real.sin θA) / Bmax
  have hBmax_pos : 0 < Bmax := by linarith
  have hslope_joint_cont : Continuous (fun p : ℝ × ℝ => rivuletSlope θR θA p.1 p.2) := by
    unfold rivuletSlope
    exact ((continuous_const.mul (continuous_const.sub continuous_snd)).sub
      (continuous_const.mul (continuous_const.add continuous_snd))).add
      ((continuous_fst.div_const 2).mul (continuous_const.sub (continuous_snd.pow 2)))
  set δ := min (1 / 4 : ℝ) (1 / (2 * Real.sqrt Bmax)) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_sq : (Bmax / 2) * δ ^ 2 ≤ 1 / 8 := by
    have h1 : δ ≤ 1 / (2 * Real.sqrt Bmax) := min_le_right _ _
    have h2 : δ ^ 2 ≤ (1 / (2 * Real.sqrt Bmax)) ^ 2 := pow_le_pow_left₀ (le_of_lt hδ_pos) h1 2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hBmax_pos)] at h2
    have h3 : (Bmax / 2) * (1 / (4 * Bmax)) = 1 / 8 := by field_simp; ring
    nlinarith
  have hsub_Icc : Set.Icc ξStar (ξStar + δ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro ξ hξ
    exact ⟨by linarith [hξ_mem.1, hξ.1], by linarith [hξ_mem.2, hξ.2, hδ_le_quarter]⟩
  set C_log := 1 / (2 * Real.sqrt (2 * Bmax)) with hC_def
  have hC_pos : 0 < C_log := by positivity
  set K_need := (Real.sin θA / Real.cos θA + 1) / C_log + 1 with hK_def
  set r := δ * Real.exp (-K_need) with hr_def
  have hK_pos : 0 < K_need := by positivity
  have hr_pos : 0 < r := mul_pos hδ_pos (Real.exp_pos _)
  have hr_lt_δ : r < δ := by
    have hexp : Real.exp (-K_need) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hlog_eq : Real.log (δ / r) = K_need := by
    have : δ / r = Real.exp K_need := by
      rw [hr_def, Real.exp_neg]
      have hδne : δ ≠ 0 := ne_of_gt hδ_pos
      field_simp
    rw [this, Real.log_exp]
  set gap := min (Bmax / 2) (min 1 (4 * Bmax * r ^ 2)) with hgap_def
  have hgap_pos : 0 < gap := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  set B_hi := Bmax - gap with hBhi_def
  have hBhi_pos : 0 < B_hi := by
    have : gap ≤ Bmax / 2 := min_le_left _ _
    linarith
  have hBhi_lt : B_hi < Bmax := by linarith
  have hgap_1 : (Bmax - B_hi) / 8 ≤ 1 / 8 := by
    have : gap ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hgap_r : (Bmax - B_hi) / 8 ≤ (Bmax / 2) * r ^ 2 := by
    have : gap ≤ 4 * Bmax * r ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨Mhi, hMhi, hbd_hi⟩ := rivuletSlope_bounds hθR0 hθ hθAhalf (le_of_lt hBhi_pos) hBhi_lt
  have hg_cont : ContinuousOn
      (fun ξ => rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    have hsc : Continuous (rivuletSlope θR θA B_hi) :=
      hslope_joint_cont.comp (continuous_const.prodMk continuous_id)
    refine ContinuousOn.div hsc.continuousOn
      (Real.continuous_sqrt.comp (continuous_const.sub (hsc.pow 2))).continuousOn ?_
    intro ξ hξ
    have ⟨hlo, hhi⟩ := hbd_hi ξ hξ
    exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
  have hg_lo : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      -(Real.sin θA / Real.cos θA) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) := by
    intro ξ hξ
    have ⟨hlo, hhi⟩ := hbd_hi ξ hξ
    have hcos_eq : Real.sqrt (1 - (-Real.sin θA) ^ 2) = Real.cos θA := by
      have : 1 - (-Real.sin θA) ^ 2 = (Real.cos θA) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θA]
      rw [this, Real.sqrt_sq (le_of_lt hcA_pos)]
    have hneg_eq : -(Real.sin θA / Real.cos θA) =
        (-Real.sin θA) / Real.sqrt (1 - (-Real.sin θA) ^ 2) := by
      rw [hcos_eq]; ring
    rw [hneg_eq]
    rcases eq_or_lt_of_le hlo with heq | hlt
    · simp [← heq]
    · exact le_of_lt (slope_div_sqrt_strictMono (by linarith) hlt (by linarith))
  have hg_spike : ∀ ξ ∈ Set.Icc (ξStar + r) (ξStar + δ),
      C_log / (ξ - ξStar) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) := by
    intro ξ hξ
    have hξ_Icc : ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := hsub_Icc ⟨by linarith [hξ.1], hξ.2⟩
    have hdx_pos : 0 < ξ - ξStar := by linarith [hξ.1]
    have hdx_le_δ : ξ - ξStar ≤ δ := by linarith [hξ.2]
    have hdx_ge_r : r ≤ ξ - ξStar := by linarith [hξ.1]
    have hdiff : rivuletSlope θR θA Bmax ξ - rivuletSlope θR θA B_hi ξ ≤ (Bmax - B_hi) / 8 := by
      have h1 : rivuletSlope θR θA Bmax ξ - rivuletSlope θR θA B_hi ξ =
          ((Bmax - B_hi) / 2) * (1 / 4 - ξ ^ 2) := by simp [rivuletSlope]; ring
      have h2 : 1 / 4 - ξ ^ 2 ≤ 1 / 4 := by nlinarith only [sq_nonneg ξ]
      have h3 : ((Bmax - B_hi) / 2) * (1 / 4 - ξ ^ 2) ≤ ((Bmax - B_hi) / 2) * (1 / 4) :=
        mul_le_mul_of_nonneg_left h2 (by linarith only [hBhi_lt])
      linarith only [h1, h3]
    have hu_ge_half : (1 / 2 : ℝ) ≤ rivuletSlope θR θA B_hi ξ := by
      have hdiff' := hdiff
      rw [hu_Bmax_form ξ] at hdiff'
      have hsq_le : (ξ - ξStar) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (le_of_lt hdx_pos) hdx_le_δ 2
      have h3 : (Bmax / 2) * (ξ - ξStar) ^ 2 ≤ (Bmax / 2) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by linarith only [hBmax_pos])
      linarith only [hdiff', h3, hδ_sq, hgap_1]
    have h1_sub_u : 1 - rivuletSlope θR θA B_hi ξ ≤ Bmax * (ξ - ξStar) ^ 2 := by
      have hdiff' := hdiff
      rw [hu_Bmax_form ξ] at hdiff'
      have hr_sq : r ^ 2 ≤ (ξ - ξStar) ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) hdx_ge_r 2
      have h3 : (Bmax / 2) * r ^ 2 ≤ (Bmax / 2) * (ξ - ξStar) ^ 2 :=
        mul_le_mul_of_nonneg_left hr_sq (by linarith only [hBmax_pos])
      linarith only [hdiff', h3, hgap_r]
    have h1_sub_u2 : 1 - (rivuletSlope θR θA B_hi ξ) ^ 2 ≤ 2 * Bmax * (ξ - ξStar) ^ 2 := by
      have hhi := (hbd_hi ξ hξ_Icc).2
      have h1u_pos : 0 ≤ 1 - rivuletSlope θR θA B_hi ξ := by linarith only [hhi, hMhi]
      have hplus : 1 + rivuletSlope θR θA B_hi ξ ≤ 2 := by linarith only [hhi, hMhi]
      have hprod := mul_le_mul hplus h1_sub_u h1u_pos (by norm_num : (0 : ℝ) ≤ 2)
      have hfact : (1 + rivuletSlope θR θA B_hi ξ) * (1 - rivuletSlope θR θA B_hi ξ) =
          1 - (rivuletSlope θR θA B_hi ξ) ^ 2 := by ring
      linarith only [hprod, hfact]
    have hrt_le : Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) ≤
        Real.sqrt (2 * Bmax) * (ξ - ξStar) := by
      calc Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2)
          ≤ Real.sqrt (2 * Bmax * (ξ - ξStar) ^ 2) := Real.sqrt_le_sqrt h1_sub_u2
        _ = Real.sqrt (2 * Bmax) * Real.sqrt ((ξ - ξStar) ^ 2) :=
            Real.sqrt_mul (by linarith only [hBmax_pos]) _
        _ = Real.sqrt (2 * Bmax) * (ξ - ξStar) := by rw [Real.sqrt_sq (le_of_lt hdx_pos)]
    have hrt_pos : 0 < Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) := by
      have hhi := (hbd_hi ξ hξ_Icc).2
      exact Real.sqrt_pos.mpr (by nlinarith only [hu_ge_half, hhi, hMhi])
    have hstep1 : (1 / 2 : ℝ) / (Real.sqrt (2 * Bmax) * (ξ - ξStar)) ≤
        rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) := by
      calc (1 / 2 : ℝ) / (Real.sqrt (2 * Bmax) * (ξ - ξStar))
          ≤ (1 / 2 : ℝ) / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) hrt_pos hrt_le
        _ ≤ rivuletSlope θR θA B_hi ξ / Real.sqrt (1 - (rivuletSlope θR θA B_hi ξ) ^ 2) :=
            div_le_div_of_nonneg_right hu_ge_half (le_of_lt hrt_pos)
    have hstep0 : C_log / (ξ - ξStar) = (1 / 2 : ℝ) / (Real.sqrt (2 * Bmax) * (ξ - ξStar)) := by
      rw [hC_def]
      have hrtne : Real.sqrt (2 * Bmax) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hdxne : ξ - ξStar ≠ 0 := ne_of_gt hdx_pos
      field_simp
    linarith
  have hCK : C_log * K_need = Real.sin θA / Real.cos θA + 1 + C_log := by
    rw [hK_def]
    have hCne : C_log ≠ 0 := ne_of_gt hC_pos
    field_simp
  refine ⟨B_hi, ⟨hBhi_pos, hBhi_lt⟩, ?_⟩
  exact rivulet_spike_lower_bound hcA_pos hsA_pos hδ_pos hr_pos hC_pos
    (by linarith [hξ_mem.1]) (by linarith) (by linarith [hξ_mem.2, hδ_le_quarter])
    hlog_eq hCK hg_cont hg_lo hg_spike

/-- **Theorem 5C (2D Narrow-Stripe Rivulet Escape: Existence, Uniqueness, and `Θ(a⁻²)` Divergence).**
    For every `0 < θ_R < θ_A < π/2`:
    1. `B_max > 2 (sin θ_R + sin θ_A) > 0`, and for every `B ∈ [0, B_max)` and `ξ ∈ [-1/2, 1/2]`,
       `-1 < -sin θ_A ≤ u_B(ξ) < 1`.
    2. At `B = 0`, `I(0) = (cos θ_A - cos θ_R) / (sin θ_R + sin θ_A) < 0`.
    3. `B ↦ I(B)` is continuous and strictly increasing on `[0, B_max)`, and becomes strictly
       positive near `B_max`.
    4. Hence there exists a UNIQUE `B_* ∈ (0, B_max)` with `I(B_*) = 0`, yielding positive
       dimensionless cross-section `A_* = (cos θ_R - cos θ_A) / B_* > 0`, and as stripe width
       `a → 0+`, `B_* / a²` (and fixed-volume `(cos θ_R - cos θ_A) V^(2/3) / (A_* a²)`)
       exceeds every bound `M : ℝ`. -/
theorem theorem_5C_narrow_stripe_rivulet_escape {θR θA : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) :
    let Bmax := rivuletBMax θR θA
    2 * (Real.sin θR + Real.sin θA) < Bmax ∧
      rivuletClosureIntegral θR θA 0 =
        (Real.cos θA - Real.cos θR) / (Real.sin θR + Real.sin θA) ∧
      (∃! BStar : ℝ, BStar ∈ Set.Ioo 0 Bmax ∧ rivuletClosureIntegral θR θA BStar = 0) ∧
      (∀ BStar : ℝ, 0 < BStar → ∀ V M : ℝ, 0 < V →
        ∃ a : ℝ, 0 < a ∧ M < BStar / a ^ 2 ∧
          M < (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
            (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2)) := by
  have ⟨hsR_pos, hsA_pos, _hsR1, _hsA1, _hcR, _hcA, hcA_lt_cR, hBmax_gt, _hξ, _hu⟩ :=
    rivuletBMax_spec hθR0 hθ hθAhalf
  set s := Real.sin θR + Real.sin θA
  set Bmax := rivuletBMax θR θA
  have hs_pos : 0 < s := by linarith
  have hI0 := rivuletClosureIntegral_zero hθR0 hθ hθAhalf
  have ⟨hI_cont, hI_strictMono⟩ := rivuletClosureIntegral_cont_mono hθR0 hθ hθAhalf
  have hex_pos := rivuletClosureIntegral_exists_pos hθR0 hθ hθAhalf
  have huniq : ∃! BStar : ℝ, BStar ∈ Set.Ioo 0 Bmax ∧ rivuletClosureIntegral θR θA BStar = 0 := by
    rcases hex_pos with ⟨B_hi, hBhi_mem, hI_hi_pos⟩
    have hI0_neg : rivuletClosureIntegral θR θA 0 < 0 := by
      rw [hI0]
      exact div_neg_of_neg_of_pos (by linarith) hs_pos
    have hcont_seg : ContinuousOn (rivuletClosureIntegral θR θA) (Set.Icc 0 B_hi) :=
      hI_cont.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hBhi_mem.2⟩)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (rivuletClosureIntegral θR θA 0) (rivuletClosureIntegral θR θA B_hi) :=
      ⟨le_of_lt hI0_neg, le_of_lt hI_hi_pos⟩
    obtain ⟨BStar, hBStar_Icc, hIStar⟩ :=
      intermediate_value_Icc (le_of_lt hBhi_mem.1) hcont_seg h0_mem
    have hBStar_pos : 0 < BStar := by
      refine lt_of_le_of_ne hBStar_Icc.1 ?_
      intro h0
      rw [← h0] at hIStar
      linarith
    have hBStar_lt : BStar < Bmax := lt_of_le_of_lt hBStar_Icc.2 hBhi_mem.2
    refine ⟨BStar, ⟨⟨hBStar_pos, hBStar_lt⟩, hIStar⟩, ?_⟩
    rintro B' ⟨hB'_mem, hIB'⟩
    rcases lt_trichotomy B' BStar with hlt | heq | hgt
    · have := hI_strictMono ⟨le_of_lt hB'_mem.1, hB'_mem.2⟩ ⟨le_of_lt hBStar_pos, hBStar_lt⟩ hlt
      linarith
    · exact heq
    · have := hI_strictMono ⟨le_of_lt hBStar_pos, hBStar_lt⟩ ⟨le_of_lt hB'_mem.1, hB'_mem.2⟩ hgt
      linarith
  have hdiverge : ∀ BStar : ℝ, 0 < BStar → ∀ V M : ℝ, 0 < V →
      ∃ a : ℝ, 0 < a ∧ M < BStar / a ^ 2 ∧
        M < (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
          (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2) := by
    intro BStar hBStar V M hV
    have hΔcos : 0 < Real.cos θR - Real.cos θA := by linarith
    have hV23 : 0 < V ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hV _
    let C := min BStar (BStar * V ^ ((2 : ℝ) / 3))
    have hC_pos : 0 < C := lt_min hBStar (mul_pos hBStar hV23)
    let a := Real.sqrt (C / (max M 0 + 1))
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = C / (max M 0 + 1) := Real.sq_sqrt (by positivity)
    have hsimp : (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
        (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2) = BStar * V ^ ((2 : ℝ) / 3) / a ^ 2 := by
      have h1 : Real.cos θR - Real.cos θA ≠ 0 := ne_of_gt hΔcos
      have h2 : BStar ≠ 0 := ne_of_gt hBStar
      have h3 : a ≠ 0 := ne_of_gt ha_pos
      field_simp
    refine ⟨a, ha_pos, ?_, ?_⟩
    · rw [ha2]
      have hC_le : C ≤ BStar := min_le_left _ _
      have h1 : BStar / (C / (max M 0 + 1)) = (BStar / C) * (max M 0 + 1) := by field_simp
      rw [h1]
      have hrat : 1 ≤ BStar / C := (one_le_div hC_pos).mpr hC_le
      nlinarith [le_max_left M 0, le_max_right M 0]
    · rw [hsimp, ha2]
      have hC_le : C ≤ BStar * V ^ ((2 : ℝ) / 3) := min_le_right _ _
      have h1 : BStar * V ^ ((2 : ℝ) / 3) / (C / (max M 0 + 1)) =
          (BStar * V ^ ((2 : ℝ) / 3) / C) * (max M 0 + 1) := by field_simp
      rw [h1]
      have hrat : 1 ≤ BStar * V ^ ((2 : ℝ) / 3) / C := (one_le_div hC_pos).mpr hC_le
      nlinarith [le_max_left M 0, le_max_right M 0]
  exact ⟨hBmax_gt, hI0, huniq, hdiverge⟩

/-! ## Theorem 5D: Non-Asymptotic Finite-Drop Periodic Poisson-Potential Homogenization -/

/-- **Theorem 5D (Periodic Chemical Pattern Homogenization Sandwich, Eq. (32), `eq:thm5d`).**
    On a flat plate with `Y`-periodic chemical pattern `θ_Y` and periodic Poisson field
    `div w = cos θ_Y - cos θ_CB`:
    1. `F(E) - F_CB(E) = -γ ∮_{∂*W} w · n_{∂*W} ds`.
    2. `|F(E) - F_CB(E)| ≤ γ ‖w‖_∞ H¹(∂*W)`. -/
theorem theorem_5D_periodic_homogenization (d : PeriodicHomogenizationData) :
    patternedEnergy d - homogenizedCBEnergy d =
      -d.γ * ∫ s, inner ℝ (d.wField s) (d.nOut s) ∂d.μBdryW ∧
    |patternedEnergy d - homogenizedCBEnergy d| ≤
      d.γ * d.wInf * (d.μBdryW Set.univ).toReal := by
  have : IsFiniteMeasure d.μW := d.hfinW
  have : IsFiniteMeasure d.μBdryW := d.hfinBdry
  have hdiff : patternedEnergy d - homogenizedCBEnergy d =
      -d.γ * ∫ x, (d.cosθ_Y x - d.cosθ_CB) ∂d.μW := by
    unfold patternedEnergy homogenizedCBEnergy
    rw [integral_sub d.hcos_int (integrable_const d.cosθ_CB)]
    have hconst : (∫ _, d.cosθ_CB ∂d.μW) = d.cosθ_CB * (d.μW Set.univ).toReal := by
      simp [Measure.real, mul_comm]
    rw [hconst]
    ring
  rw [d.h_gauss_green] at hdiff
  have hint_flux : Integrable (fun s => inner ℝ (d.wField s) (d.nOut s)) d.μBdryW := by
    refine Integrable.mono' (integrable_const d.wInf) d.hflux_meas ?_
    filter_upwards [d.hw_bound, d.hn_unit] with s hw hn
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (d.wField s) (d.nOut s)
    rw [hn, mul_one] at hcs
    exact le_trans hcs hw
  have habs_flux : |∫ s, inner ℝ (d.wField s) (d.nOut s) ∂d.μBdryW| ≤
      d.wInf * (d.μBdryW Set.univ).toReal := by
    calc |∫ s, inner ℝ (d.wField s) (d.nOut s) ∂d.μBdryW|
        ≤ ∫ s, |inner ℝ (d.wField s) (d.nOut s)| ∂d.μBdryW := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s => inner ℝ (d.wField s) (d.nOut s))
      _ ≤ ∫ _, d.wInf ∂d.μBdryW := by
          refine integral_mono_ae hint_flux.abs (integrable_const d.wInf) ?_
          filter_upwards [d.hw_bound, d.hn_unit] with s hw hn
          have hcs := abs_real_inner_le_norm (d.wField s) (d.nOut s)
          rw [hn, mul_one] at hcs
          exact le_trans hcs hw
      _ = d.wInf * (d.μBdryW Set.univ).toReal := by
          simp [Measure.real, mul_comm]
  refine ⟨hdiff, ?_⟩
  rw [hdiff, abs_mul, abs_neg, abs_of_pos d.hγ]
  have := mul_le_mul_of_nonneg_left habs_flux (le_of_lt d.hγ)
  linarith

/-- **Theorem 5D (Rough-Graph Wenzel Periodic Homogenization Sandwich).**
    For a `Y`-periodic Lipschitz rough graph `z = h(x, y)` with mean roughness `r_0` and
    periodic Poisson field `div w_r = √(1 + |∇h|²) - r_0` over a bounded finite-perimeter
    projected domain `D`:
    1. `H²(Σ_D) - r_0 |D| = ∮_{∂*D} w_r · n_{∂*D} ds`.
    2. `|H²(Σ_D) - r_0 |D|| ≤ ‖w_r‖_∞ H¹(∂*D)`. -/
theorem theorem_5D_rough_graph_wenzel
    {μD μBdryD : Measure Vec2} [IsFiniteMeasure μD] [IsFiniteMeasure μBdryD]
    {areaDens : Vec2 → ℝ} {r0 wrInf : ℝ} {wrField nOut : Vec2 → Vec2}
    (_hwrInf : 0 ≤ wrInf)
    (harea_int : Integrable areaDens μD)
    (hflux_meas : AEStronglyMeasurable (fun s => inner ℝ (wrField s) (nOut s)) μBdryD)
    (hwr_bound : ∀ᵐ s ∂μBdryD, ‖wrField s‖ ≤ wrInf)
    (hn_unit : ∀ᵐ s ∂μBdryD, ‖nOut s‖ = 1)
    (h_gauss_green : (∫ x, (areaDens x - r0) ∂μD) = ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD) :
    (∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal =
      ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD ∧
    |(∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal| ≤
      wrInf * (μBdryD Set.univ).toReal := by
  have heq : (∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal =
      ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD := by
    rw [← h_gauss_green, integral_sub harea_int (integrable_const r0)]
    simp [Measure.real, mul_comm]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hint_flux : Integrable (fun s => inner ℝ (wrField s) (nOut s)) μBdryD := by
    refine Integrable.mono' (integrable_const wrInf) hflux_meas ?_
    filter_upwards [hwr_bound, hn_unit] with s hw hn
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (wrField s) (nOut s)
    rw [hn, mul_one] at hcs
    exact le_trans hcs hw
  calc |∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD|
      ≤ ∫ s, |inner ℝ (wrField s) (nOut s)| ∂μBdryD := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun s => inner ℝ (wrField s) (nOut s))
    _ ≤ ∫ _, wrInf ∂μBdryD := by
        refine integral_mono_ae hint_flux.abs (integrable_const wrInf) ?_
        filter_upwards [hwr_bound, hn_unit] with s hw hn
        have hcs := abs_real_inner_le_norm (wrField s) (nOut s)
        rw [hn, mul_one] at hcs
        exact le_trans hcs hw
    _ = wrInf * (μBdryD Set.univ).toReal := by
        simp [Measure.real, mul_comm]

end CapillaryWetting.Bridge

end
