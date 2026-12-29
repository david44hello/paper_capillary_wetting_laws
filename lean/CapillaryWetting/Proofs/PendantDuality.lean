-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import CapillaryWetting.Proofs.SessileEquipartition
public import Mathlib.Tactic

@[expose] public section

namespace CapillaryWetting.Pendant

open MeasureTheory CapillaryWetting.Sessile

/-- Integral Cauchy--Schwarz lower bound on `I_z = ∫_M ν_z² dμ_M`:
    whenever `∫_M (-ν_z) dμ_M = A_0` and `|M| > 0`, `A_0² / |M| ≤ I_z` and hence
    `I_⊥ ≤ |M| - A_0² / |M|`. Proved directly from `0 ≤ ∫_M (ν_z + A_0 / |M|)² dμ_M`. -/
theorem area_cauchy_schwarz_integral
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3) (A0 : ℝ)
    (hM_pos : 0 < surfaceArea μM)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (hproj : ∫ x, (-vZ (νE x)) ∂μM = A0) :
    A0 ^ 2 / surfaceArea μM ≤ normalZSqIntegral μM νE ∧
      normalPerpSqIntegral μM νE ≤ surfaceArea μM - A0 ^ 2 / surfaceArea μM := by
  have hpart := normalPerpSqIntegral_add_normalZSqIntegral μM νE hmeas hunit
  have hint_nz : Integrable (fun x => vZ (νE x)) μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas ?_
    filter_upwards [hunit] with x hx
    rw [Real.norm_eq_abs]
    have := abs_vZ_le_norm (νE x)
    linarith
  have hint_nz2 : Integrable (fun x => (vZ (νE x)) ^ 2) μM := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hmeas.pow 2) ?_
    filter_upwards [hunit] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact vZ_sq_le_one hx
  set c := A0 / surfaceArea μM
  have hsq_nonneg : 0 ≤ ∫ x, (vZ (νE x) + c) ^ 2 ∂μM :=
    integral_nonneg (fun x => sq_nonneg _)
  have hexpand : (∫ x, (vZ (νE x) + c) ^ 2 ∂μM) =
      normalZSqIntegral μM νE + 2 * c * (∫ x, vZ (νE x) ∂μM) + c ^ 2 * surfaceArea μM := by
    have h1 : (fun x => (vZ (νE x) + c) ^ 2) =
        fun x => (vZ (νE x) ^ 2 + (2 * c) * vZ (νE x)) + c ^ 2 * (1 : ℝ) := by
      ext x; ring
    have hint12 : Integrable (fun x => vZ (νE x) ^ 2 + (2 * c) * vZ (νE x)) μM :=
      hint_nz2.add (hint_nz.const_mul (2 * c))
    rw [h1, integral_add hint12 (integrable_const (c ^ 2 * 1)),
      integral_add hint_nz2 (hint_nz.const_mul (2 * c)), integral_const_mul, integral_const_mul]
    rfl
  have hint_eq : (∫ x, vZ (νE x) ∂μM) = -A0 := by
    have : ∫ x, (-vZ (νE x)) ∂μM = -∫ x, vZ (νE x) ∂μM := integral_neg _
    linarith
  rw [hexpand, hint_eq] at hsq_nonneg
  have hM_ne : surfaceArea μM ≠ 0 := hM_pos.ne'
  have hsimp : 2 * c * (-A0) + c ^ 2 * surfaceArea μM = -(A0 ^ 2 / surfaceArea μM) := by
    simp only [c]
    field_simp [hM_ne]
    ring
  have hIz : A0 ^ 2 / surfaceArea μM ≤ normalZSqIntegral μM νE := by linarith
  exact ⟨hIz, by linarith⟩

/-- Vertical virial for a pendant drop derived directly from `deriv pendantGVert 1 = 0`:
    `p_0 V = γ I_⊥ - 2 U_p`. -/
theorem pendant_vertical_virial (γ p0 V W_wet Up : ℝ)
    (μM : Measure Vec3) [IsFiniteMeasure μM] (νE : Vec3 → Vec3)
    (hmeas : AEStronglyMeasurable (fun x => vZ (νE x)) μM)
    (hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1)
    (hstat : deriv (pendantGVert γ p0 V W_wet Up μM νE) 1 = 0) :
    p0 * V = γ * normalPerpSqIntegral μM νE - 2 * Up := by
  have hA := hasDerivAt_areaVertScale μM νE hmeas hunit
  have h1 := (hA.const_mul γ).sub_const (γ * W_wet)
  have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * Up) (2 * Up) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const Up
  have h3 : HasDerivAt (fun lam : ℝ => lam * (p0 * V)) (p0 * V) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (p0 * V)
  have hcomb := (h1.sub h2).sub h3
  have hG : HasDerivAt (pendantGVert γ p0 V W_wet Up μM νE)
      (γ * normalPerpSqIntegral μM νE - 2 * Up - p0 * V) 1 := by
    have hfun : (fun lam : ℝ =>
        γ * areaVertScale μM νE lam - γ * W_wet - lam ^ 2 * Up - lam * (p0 * V)) =
        pendantGVert γ p0 V W_wet Up μM νE := rfl
    rw [← hfun]
    exact hcomb
  have hzero := hG.deriv.symm.trans hstat
  linarith

/-- Horizontal virial for a homogeneous free-CL pendant drop derived directly from
    `deriv pendantGHoriz 1 = 0`. -/
theorem pendant_horizontal_virial (d : HomogeneousPendantDrop) :
    d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
      2 * d.γ * Real.cos d.θY * d.A0 - 2 * d.Up - 2 * d.p0 * d.V = 0 := by
  have : IsFiniteMeasure d.μM := d.hfin
  have hA := hasDerivAt_areaHorizScale d.μM d.νE d.hmeas d.hunit
  have h1 := hA.const_mul d.γ
  have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (d.γ * Real.cos d.θY * d.A0))
      (2 * (d.γ * Real.cos d.θY * d.A0)) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (d.γ * Real.cos d.θY * d.A0)
  have h3 : HasDerivAt (fun lam : ℝ => lam ^ 2 * d.Up) (2 * d.Up) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const d.Up
  have h4 : HasDerivAt (fun lam : ℝ => lam ^ 2 * (d.p0 * d.V)) (2 * (d.p0 * d.V)) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (d.p0 * d.V)
  have hcomb := ((h1.sub h2).sub h3).sub h4
  have hG : HasDerivAt (pendantGHoriz d.γ d.p0 d.V d.θY d.A0 d.Up d.μM d.νE)
      (d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
        2 * d.γ * Real.cos d.θY * d.A0 - 2 * d.Up - 2 * d.p0 * d.V) 1 := by
    have hfun : (fun lam : ℝ =>
        d.γ * areaHorizScale d.μM d.νE lam - lam ^ 2 * (d.γ * Real.cos d.θY * d.A0) -
          lam ^ 2 * d.Up - lam ^ 2 * (d.p0 * d.V)) =
        pendantGHoriz d.γ d.p0 d.V d.θY d.A0 d.Up d.μM d.νE := rfl
    have hderiv_eq :
        d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
            2 * (d.γ * Real.cos d.θY * d.A0) - 2 * d.Up - 2 * (d.p0 * d.V) =
        d.γ * (surfaceArea d.μM + normalZSqIntegral d.μM d.νE) -
            2 * d.γ * Real.cos d.θY * d.A0 - 2 * d.Up - 2 * d.p0 * d.V := by ring
    rw [← hfun, ← hderiv_eq]
    exact hcomb
  exact hG.deriv.symm.trans d.h_horiz_stat

/-- Theorem 4A (Universal Dirichlet Pressure-Stability Law, Zero Suction, and Strict 3D
    Tate Improvement, Eqs. (20)--(22), `eq:thm4a_stab`--`eq:thm4a_tate`):
    For every Dirichlet pressure-stable 3D pendant drop (pinned or free, arbitrary nozzle
    shape and `θ_Y`), gravity cancels identically between the `φ = z` Jacobi test and the
    vertical virial, proving:
    (1) `(2 Δρ g V h̄) / γ + ∫ |A_M|² z² ≤ I_⊥ ≤ |M| - A_0² / |M|`,
    (2) `p_0 V ≥ γ ∫ |A_M|² z² > 0` and `p_0 > 0` (zero ceiling suction), and
    (3) `Δρ g V ≤ γ S_Γ - (γ A_0 / V) ∫ |A_M|² z² < γ P_0`. -/
theorem theorem_4A_dirichlet_pressure_stability (d : PendantDrop) :
    (2 * d.drho_g * d.V * d.hBar) / d.γ + (∫ x, d.A_M_sq x * (vZ x) ^ 2 ∂d.μM) ≤
        normalPerpSqIntegral d.μM d.νE ∧
      normalPerpSqIntegral d.μM d.νE ≤ surfaceArea d.μM - d.A0 ^ 2 / surfaceArea d.μM ∧
      d.γ * (∫ x, d.A_M_sq x * (vZ x) ^ 2 ∂d.μM) ≤ d.p0 * d.V ∧
      0 < d.p0 ∧
      d.drho_g * d.V ≤
        d.γ * d.S_Gamma - (d.γ * d.A0 / d.V) * (∫ x, d.A_M_sq x * (vZ x) ^ 2 ∂d.μM) ∧
      d.drho_g * d.V < d.γ * d.P0 := by
  have : IsFiniteMeasure d.μM := d.hfin
  have hvert := pendant_vertical_virial d.γ d.p0 d.V d.W_wet (d.drho_g * d.V * d.hBar)
    d.μM d.νE d.hmeas d.hunit d.h_vert_stat
  have hcs := area_cauchy_schwarz_integral d.μM d.νE d.A0 d.hM_pos d.hmeas d.hunit d.h_proj_A0
  have hdiv_neg : (∫ x, vZ (d.νE x) * (vZ x) ^ 2 ∂d.μM) = -(2 * d.V * d.hBar) := by
    have hneg : (∫ x, (-vZ (d.νE x)) * (vZ x) ^ 2 ∂d.μM) =
        -(∫ x, vZ (d.νE x) * (vZ x) ^ 2 ∂d.μM) := by
      have hfn : (fun x => (-vZ (d.νE x)) * (vZ x) ^ 2) =
          fun x => -(vZ (d.νE x) * (vZ x) ^ 2) := by ext x; ring
      rw [hfn, integral_neg]
    linarith [d.h_div_z2]
  have hjac := d.h_jacobi_z
  rw [hdiv_neg] at hjac
  set QA := ∫ x, d.A_M_sq x * (vZ x) ^ 2 ∂d.μM
  have h_stab_γ : 2 * d.drho_g * d.V * d.hBar + d.γ * QA ≤ d.γ * normalPerpSqIntegral d.μM d.νE := by
    linarith
  have h1 : (2 * d.drho_g * d.V * d.hBar) / d.γ + QA ≤ normalPerpSqIntegral d.μM d.νE := by
    have hγ := d.hγ
    have : ((2 * d.drho_g * d.V * d.hBar) / d.γ + QA) * d.γ ≤
        normalPerpSqIntegral d.μM d.νE * d.γ := by
      have hrew : ((2 * d.drho_g * d.V * d.hBar) / d.γ + QA) * d.γ =
          2 * d.drho_g * d.V * d.hBar + d.γ * QA := by
        field_simp [hγ.ne']
      rw [hrew]; linarith
    exact le_of_mul_le_mul_right this hγ
  have hp0V : d.γ * QA ≤ d.p0 * d.V := by linarith
  have hp0_pos : 0 < d.p0 := by
    have hpos : 0 < d.γ * QA := mul_pos d.hγ d.hQ_pos
    have hV := d.hV
    nlinarith
  have hp0_ge : d.γ * QA / d.V ≤ d.p0 := (div_le_iff₀ d.hV).mpr (by linarith)
  have htate1 : d.drho_g * d.V ≤ d.γ * d.S_Gamma - (d.γ * d.A0 / d.V) * QA := by
    have hmul : (d.γ * d.A0 / d.V) * QA ≤ d.p0 * d.A0 := by
      have hrew : (d.γ * d.A0 / d.V) * QA = (d.γ * QA / d.V) * d.A0 := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hp0_ge d.hA0.le
    linarith [d.h_tate_bal]
  have htate_strict : d.drho_g * d.V < d.γ * d.P0 := by
    have hS : d.γ * d.S_Gamma ≤ d.γ * d.P0 := mul_le_mul_of_nonneg_left d.hS_le d.hγ.le
    have hcorr : 0 < (d.γ * d.A0 / d.V) * QA := by
      have := d.hγ; have := d.hA0; have := d.hV; have := d.hQ_pos; positivity
    linarith
  exact ⟨h1, hcs.2, hp0V, hp0_pos, htate1, htate_strict⟩

/-- Theorem 4A (Exact Hemispherical Pressure-Stability Bifurcation Sharpness):
    At `g = 0` on a lower hemisphere of radius `R > 0` (`p_0 = 2 γ / R`, `V = (2/3) π R³`,
    `|A_M|² = 2 / R²`, `z = -R u`), `p_0 V = γ · (2 π R² ∫_0^1 (2 / R²) (R u)² du)` holds identically. -/
theorem theorem_4A_hemisphere_sharpness (γ R : ℝ) (hR : R ≠ 0) :
    (2 * γ / R) * ((2 / 3 : ℝ) * Real.pi * R ^ 3) =
      γ * (2 * Real.pi * R ^ 2 * ∫ u in (0 : ℝ)..(1 : ℝ), (2 / R ^ 2) * (R * u) ^ 2) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 : ℝ),
      HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3) (2 * u ^ 2) u := by
    intro u _
    have hp := (hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)
    convert hp using 1; ring
  have hsimp : (fun u : ℝ => (2 / R ^ 2) * (R * u) ^ 2) = fun u : ℝ => 2 * u ^ 2 := by
    ext u; field_simp [hR]
  rw [hsimp]
  have hint : IntervalIntegrable (fun u : ℝ => 2 * u ^ 2) volume (0 : ℝ) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hR]
  ring

/-- Theorem 4B (Exact 2-to-1 Sessile-vs-Pendant Duality and Hydrophobic Quadratic Ceilings,
    Eqs. (23)--(25), `eq:thm4b_dual`--`eq:thm4b_hyd`):
    On a homogeneous ceiling with a free contact line:
    (1) `p_0 V = 2 γ (I_z - cos θ_Y A_0)`,
    (2) `|U_grav| = (1/2) F_cap - (3/4) p_0 V`, so `|U_grav| < (1/2) F_cap ↔ p_0 > 0`,
    (3) for hydrophobic ceilings (`θ_Y ≥ π/2`), `p_0 V ≥ 2 γ A_0 (-cos θ_Y + A_0 / |M|) > 0`
        and `|U_grav| < (1/2) F_cap`, and
    (4) when additionally `g > 0`, the hydrophobic quadratic volume inequality, hydraulic-radius
        bound `A_0 / P_0 ≤ l_c sin θ_Y / √(8(-cos θ_Y + A_0/|M|))`, and strict Tate root bound
        `V ≤ (l_c² sin θ_Y P_0 / 2)(1 + √(1 - 8 A_0²(-cos θ_Y + A_0/|M|)/(l_c² sin² θ_Y P_0²))) < l_c² sin θ_Y P_0` hold. -/
theorem theorem_4B_duality_and_hydrophobic_ceilings (d : HomogeneousPendantDrop) :
    d.p0 * d.V = 2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * d.A0) ∧
      d.Up = (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * d.A0) - (3 / 4 : ℝ) * (d.p0 * d.V) ∧
      (d.Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * d.A0) ↔ 0 < d.p0) ∧
      (Real.pi / 2 ≤ d.θY →
        2 * d.γ * d.A0 * (-Real.cos d.θY + d.A0 / surfaceArea d.μM) ≤ d.p0 * d.V ∧
          0 < d.p0 ∧
          d.Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * d.A0)) ∧
      (Real.pi / 2 ≤ d.θY → 0 < d.drho_g →
        let K0 := -Real.cos d.θY + d.A0 / surfaceArea d.μM
        let lc2 := d.γ / d.drho_g
        d.drho_g * d.V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * d.V + 2 * d.γ * d.A0 ^ 2 * K0 ≤ 0 ∧
          d.A0 / d.P0 ≤ Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0) ∧
          d.V ≤ (lc2 * Real.sin d.θY * d.P0 / 2) *
              (1 + Real.sqrt (1 - 8 * d.A0 ^ 2 * K0 / (lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2))) ∧
          d.V < lc2 * Real.sin d.θY * d.P0) := by
  have : IsFiniteMeasure d.μM := d.hfin
  have hvert := pendant_vertical_virial d.γ d.p0 d.V (Real.cos d.θY * d.A0) d.Up
    d.μM d.νE d.hmeas d.hunit d.h_vert_stat
  have hhoriz := pendant_horizontal_virial d
  have hpart := normalPerpSqIntegral_add_normalZSqIntegral d.μM d.νE d.hmeas d.hunit
  have hγpart : d.γ * normalPerpSqIntegral d.μM d.νE + d.γ * normalZSqIntegral d.μM d.νE =
      d.γ * surfaceArea d.μM := by linear_combination d.γ * hpart
  have hFcap : Fcap d.γ d.μM (Real.cos d.θY * d.A0) =
      d.γ * (surfaceArea d.μM - Real.cos d.θY * d.A0) := rfl
  have hp0 : d.p0 * d.V = 2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * d.A0) := by
    linarith
  have hUp_eq : d.Up = (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * d.A0) -
      (3 / 4 : ℝ) * (d.p0 * d.V) := by linarith
  have hiff : d.Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * d.A0) ↔ 0 < d.p0 := by
    constructor
    · intro hlt
      have hpos : 0 < d.p0 * d.V := by linarith
      have hV := d.hV
      nlinarith
    · intro hp
      have hpos : 0 < d.p0 * d.V := mul_pos hp d.hV
      linarith
  have hhydro : Real.pi / 2 ≤ d.θY →
      2 * d.γ * d.A0 * (-Real.cos d.θY + d.A0 / surfaceArea d.μM) ≤ d.p0 * d.V ∧
        0 < d.p0 ∧
        d.Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * d.A0) := by
    intro hθ
    have hγ := d.hγ; have hA0 := d.hA0
    have hcs := (area_cauchy_schwarz_integral d.μM d.νE d.A0 d.hM_pos d.hmeas d.hunit d.h_proj_A0).1
    have hcos_nonpos : Real.cos d.θY ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [d.hθpi, Real.pi_pos])
    have hp0_ge : 2 * d.γ * d.A0 * (-Real.cos d.θY + d.A0 / surfaceArea d.μM) ≤ d.p0 * d.V := by
      have h1 : d.A0 * (-Real.cos d.θY + d.A0 / surfaceArea d.μM) ≤
          normalZSqIntegral d.μM d.νE - Real.cos d.θY * d.A0 := by
        have hrew : d.A0 * (-Real.cos d.θY + d.A0 / surfaceArea d.μM) =
            d.A0 ^ 2 / surfaceArea d.μM - Real.cos d.θY * d.A0 := by ring
        rw [hrew]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * d.γ)
      linarith
    have hK0_pos : 0 < -Real.cos d.θY + d.A0 / surfaceArea d.μM := by
      have : 0 < d.A0 / surfaceArea d.μM := div_pos d.hA0 d.hM_pos
      linarith
    have hp0V_pos : 0 < d.p0 * d.V := lt_of_lt_of_le (by positivity) hp0_ge
    have hp0_pos : 0 < d.p0 := by have := d.hV; nlinarith
    exact ⟨hp0_ge, hp0_pos, hiff.mpr hp0_pos⟩
  refine ⟨hp0, hUp_eq, hiff, hhydro, ?_⟩
  intro hθ hg_pos
  dsimp only
  have hγ := d.hγ; have hA0 := d.hA0; have hP0 := d.hP0; have hV := d.hV
  set K0 := -Real.cos d.θY + d.A0 / surfaceArea d.μM
  set lc2 := d.γ / d.drho_g
  have hcos_nonpos : Real.cos d.θY ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [d.hθpi, Real.pi_pos])
  have hK0_pos : 0 < K0 := by
    have : 0 < d.A0 / surfaceArea d.μM := div_pos d.hA0 d.hM_pos
    linarith
  have hsin_pos : 0 < Real.sin d.θY := Real.sin_pos_of_pos_of_lt_pi d.hθ0 d.hθpi
  have hlc2_pos : 0 < lc2 := div_pos d.hγ hg_pos
  have hp0_ge := (hhydro hθ).1
  have hquad : d.drho_g * d.V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * d.V + 2 * d.γ * d.A0 ^ 2 * K0 ≤ 0 := by
    have hmul : d.drho_g * d.V ^ 2 = (d.γ * Real.sin d.θY * d.P0) * d.V - (d.p0 * d.V) * d.A0 := by
      linear_combination d.V * d.h_tate_bal
    have h2 : 2 * d.γ * d.A0 ^ 2 * K0 ≤ (d.p0 * d.V) * d.A0 := by
      have := mul_le_mul_of_nonneg_right hp0_ge d.hA0.le
      linarith
    linarith
  have hdisc : 8 * d.drho_g * d.γ * d.A0 ^ 2 * K0 ≤ (d.γ * Real.sin d.θY * d.P0) ^ 2 := by
    have h4 : 4 * d.drho_g * (d.drho_g * d.V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * d.V +
        2 * d.γ * d.A0 ^ 2 * K0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad
    nlinarith [sq_nonneg (2 * d.drho_g * d.V - d.γ * Real.sin d.θY * d.P0)]
  have hhyd : d.A0 / d.P0 ≤ Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0) := by
    have hsq_le : (d.A0 / d.P0) ^ 2 ≤ (Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0)) ^ 2 := by
      have hsq_lc : Real.sqrt lc2 ^ 2 = lc2 := Real.sq_sqrt hlc2_pos.le
      have hsq_8K : Real.sqrt (8 * K0) ^ 2 = 8 * K0 := Real.sq_sqrt (by positivity)
      have hP0_ne : d.P0 ≠ 0 := d.hP0.ne'
      have h8K_ne : (8 * K0) ≠ 0 := by positivity
      have hg_ne : d.drho_g ≠ 0 := hg_pos.ne'
      have hγ_ne : d.γ ≠ 0 := d.hγ.ne'
      have hR : (Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0)) ^ 2 =
          (lc2 * Real.sin d.θY ^ 2) / (8 * K0) := by
        rw [div_pow, mul_pow, hsq_lc, hsq_8K]
      rw [hR, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsimp : d.A0 ^ 2 * (8 * K0) ≤ lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2 := by
        have hmul := div_le_div_of_nonneg_right hdisc (by positivity : 0 ≤ d.drho_g * d.γ)
        have hL : 8 * d.drho_g * d.γ * d.A0 ^ 2 * K0 / (d.drho_g * d.γ) = d.A0 ^ 2 * (8 * K0) := by
          field_simp [hg_ne, hγ_ne]
        have hR' : (d.γ * Real.sin d.θY * d.P0) ^ 2 / (d.drho_g * d.γ) =
            lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2 := by
          simp only [lc2]; field_simp [hg_ne, hγ_ne]
        linarith
      exact hsimp
    have hR0 : 0 ≤ Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0) := by positivity
    have hL0 : 0 ≤ d.A0 / d.P0 := by positivity
    nlinarith [sq_nonneg (Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0) - d.A0 / d.P0)]
  set B := lc2 * Real.sin d.θY * d.P0
  have hB_pos : 0 < B := by positivity
  set D := 1 - 8 * d.A0 ^ 2 * K0 / (lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2)
  have hD_nonneg : 0 ≤ D := by
    have hden_pos : 0 < lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2 := by positivity
    rw [sub_nonneg, div_le_one hden_pos]
    have hmul := div_le_div_of_nonneg_right hdisc (by positivity : 0 ≤ d.drho_g * d.γ)
    have hg_ne : d.drho_g ≠ 0 := hg_pos.ne'
    have hγ_ne : d.γ ≠ 0 := d.hγ.ne'
    have hL : 8 * d.drho_g * d.γ * d.A0 ^ 2 * K0 / (d.drho_g * d.γ) = 8 * d.A0 ^ 2 * K0 := by
      field_simp [hg_ne, hγ_ne]
    have hR : (d.γ * Real.sin d.θY * d.P0) ^ 2 / (d.drho_g * d.γ) =
        lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2 := by
      simp only [lc2]; field_simp [hg_ne, hγ_ne]
    linarith
  have hD_lt1 : D < 1 := by
    have : 0 < 8 * d.A0 ^ 2 * K0 / (lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2) := by positivity
    linarith
  have hV_root : d.V ≤ (B / 2) * (1 + Real.sqrt D) := by
    have hsq_le : (2 * d.V - B) ^ 2 ≤ (B * Real.sqrt D) ^ 2 := by
      have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nonneg
      have h4 : 4 * (d.drho_g * d.V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * d.V +
          2 * d.γ * d.A0 ^ 2 * K0) / d.drho_g ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hquad) hg_pos.le
      have hB_sq : (B * Real.sqrt D) ^ 2 = B ^ 2 - 8 * lc2 * d.A0 ^ 2 * K0 := by
        rw [mul_pow, hsqD]
        simp only [B, D]
        have hlc_ne : lc2 ≠ 0 := hlc2_pos.ne'
        have hsin_ne : Real.sin d.θY ≠ 0 := hsin_pos.ne'
        have hP0_ne : d.P0 ≠ 0 := d.hP0.ne'
        field_simp [hlc_ne, hsin_ne, hP0_ne]
      have hrew : 4 * (d.drho_g * d.V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * d.V +
          2 * d.γ * d.A0 ^ 2 * K0) / d.drho_g =
          (2 * d.V - B) ^ 2 - (B ^ 2 - 8 * lc2 * d.A0 ^ 2 * K0) := by
        simp only [B, lc2]
        have hg_ne : d.drho_g ≠ 0 := hg_pos.ne'
        field_simp [hg_ne]; ring
      linarith
    have hBsq_nonneg : 0 ≤ B * Real.sqrt D := by positivity
    have hlin : 2 * d.V - B ≤ B * Real.sqrt D := by
      nlinarith [sq_nonneg (B * Real.sqrt D - (2 * d.V - B))]
    linarith
  have hV_lt : d.V < B := by
    have hsq_lt : Real.sqrt D < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hD_nonneg hD_lt1
    nlinarith
  exact ⟨hquad, hhyd, hV_root, hV_lt⟩

/-- Theorem 4C (Single-Global-Volume-Constraint 3D Stability Ceilings, Eqs. (26)--(27),
    `eq:thm4c_pinch`, `eq:thm4c_tilt`):
    Constructs the exact volume-preserving `H_0^1(M)` test functions `φ_pinch = z (z - c)`,
    `φ_x = (x - x̄) z`, and `φ_y = (y - ȳ) z` with `c = (∫_M z²) / (∫_M z) < 0` and
    `(x̄, ȳ) = (∫_M (x, y) z) / (∫_M z)`, proves `∫_M φ = 0` for all three, and derives
    both printed 3D stability ceilings Eqs. (26) and (27) with `(2 z - c)² (1 - ν_z²)` and
    both 3D Lebesgue volume integrals over `d.E`. -/
theorem theorem_4C_volume_constrained_ceilings (d : VolumeConstrainedPendant) :
    let c := (∫ x, (vZ x) ^ 2 ∂d.μM) / (∫ x, vZ x ∂d.μM)
    let xBar := (∫ x, x 0 * vZ x ∂d.μM) / (∫ x, vZ x ∂d.μM)
    let yBar := (∫ x, x 1 * vZ x ∂d.μM) / (∫ x, vZ x ∂d.μM)
    let invLc2 := d.drho_g / d.γ
    c < 0 ∧
      (∫ x, vZ x * (vZ x - c) ∂d.μM) = 0 ∧
      (∫ x, (x 0 - xBar) * vZ x ∂d.μM) = 0 ∧
      (∫ x, (x 1 - yBar) * vZ x ∂d.μM) = 0 ∧
      (∫ x, d.A_M_sq x * (vZ x * (vZ x - c)) ^ 2 ∂d.μM) -
          invLc2 * (∫ x in d.E, 2 * vZ x * (vZ x - c) * (2 * vZ x - c)) ≤
        ∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (d.νE x)) ^ 2) ∂d.μM ∧
      ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
          (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM)) +
        2 * invLc2 * (∫ x in d.E, ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * |vZ x|) ≤
        (∫ x, d.gradSq (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
          (∫ x, d.gradSq (fun p => (p 1 - yBar) * vZ p) x ∂d.μM) := by
  intro c xBar yBar invLc2
  have hz_ne : (∫ x, vZ x ∂d.μM) ≠ 0 := d.hz_neg.ne
  have hc_neg : c < 0 := div_neg_of_pos_of_neg d.hz2_pos d.hz_neg
  have hmean_pinch : (∫ x, vZ x * (vZ x - c) ∂d.μM) = 0 := by
    have hrew : (fun x => vZ x * (vZ x - c)) = fun x => (vZ x) ^ 2 - c * vZ x := by
      ext x; ring
    rw [hrew, integral_sub d.hz2_int (d.hz_int.const_mul c), integral_const_mul]
    simp only [c]
    field_simp [hz_ne]
    ring
  have hmean_x : (∫ x, (x 0 - xBar) * vZ x ∂d.μM) = 0 := by
    have hrew : (fun x => (x 0 - xBar) * vZ x) = fun x => x 0 * vZ x - xBar * vZ x := by
      ext x; ring
    rw [hrew, integral_sub d.hxz_int (d.hz_int.const_mul xBar), integral_const_mul]
    simp only [xBar]
    field_simp [hz_ne]
    ring
  have hmean_y : (∫ x, (x 1 - yBar) * vZ x ∂d.μM) = 0 := by
    have hrew : (fun x => (x 1 - yBar) * vZ x) = fun x => x 1 * vZ x - yBar * vZ x := by
      ext x; ring
    rw [hrew, integral_sub d.hyz_int (d.hz_int.const_mul yBar), integral_const_mul]
    simp only [yBar]
    field_simp [hz_ne]
    ring
  have hstab_pinch := d.h_stab (fun p => vZ p * (vZ p - c)) (d.hadm_pinch c) hmean_pinch
  have hstab_x := d.h_stab (fun p => (p 0 - xBar) * vZ p) (d.hadm_x xBar) hmean_x
  have hstab_y := d.h_stab (fun p => (p 1 - yBar) * vZ p) (d.hadm_y yBar) hmean_y
  rw [d.h_pinch_grad c, d.h_div_pinch c] at hstab_pinch
  set volP := ∫ x in d.E, 2 * vZ x * (vZ x - c) * (2 * vZ x - c)
  set volT := ∫ x in d.E, ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * |vZ x|
  have hpinch : (∫ x, d.A_M_sq x * (vZ x * (vZ x - c)) ^ 2 ∂d.μM) - invLc2 * volP ≤
      ∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (d.νE x)) ^ 2) ∂d.μM := by
    have hdiv := div_nonneg hstab_pinch (le_of_lt d.hγ)
    have hγne : d.γ ≠ 0 := ne_of_gt d.hγ
    have hsimp : (d.γ * ((∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (d.νE x)) ^ 2) ∂d.μM) -
          ∫ x, d.A_M_sq x * (vZ x * (vZ x - c)) ^ 2 ∂d.μM) + d.drho_g * volP) / d.γ =
        (∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (d.νE x)) ^ 2) ∂d.μM) -
          (∫ x, d.A_M_sq x * (vZ x * (vZ x - c)) ^ 2 ∂d.μM) + invLc2 * volP := by
      simp only [invLc2]
      field_simp [hγne]
    linarith
  have htilt : ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
          (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM)) +
        2 * invLc2 * volT ≤
        (∫ x, d.gradSq (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
          (∫ x, d.gradSq (fun p => (p 1 - yBar) * vZ p) x ∂d.μM) := by
    have hsum : 0 ≤ d.γ * (((∫ x, d.gradSq (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
            (∫ x, d.gradSq (fun p => (p 1 - yBar) * vZ p) x ∂d.μM)) -
          ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
            (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM))) +
        d.drho_g * (-2 * volT) := by
      have hadd := add_nonneg hstab_x hstab_y
      have hdiv_g := congrArg (d.drho_g * ·) (d.h_div_tilt xBar yBar)
      linarith
    have hdiv := div_nonneg hsum (le_of_lt d.hγ)
    have hγne : d.γ ≠ 0 := ne_of_gt d.hγ
    have hsimp : (d.γ * (((∫ x, d.gradSq (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
            (∫ x, d.gradSq (fun p => (p 1 - yBar) * vZ p) x ∂d.μM)) -
          ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
            (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM))) +
        d.drho_g * (-2 * volT)) / d.γ =
        ((∫ x, d.gradSq (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
            (∫ x, d.gradSq (fun p => (p 1 - yBar) * vZ p) x ∂d.μM)) -
          ((∫ x, d.A_M_sq x * ((x 0 - xBar) * vZ x) ^ 2 ∂d.μM) +
            (∫ x, d.A_M_sq x * ((x 1 - yBar) * vZ x) ^ 2 ∂d.μM)) -
          2 * invLc2 * volT := by
      simp only [invLc2]
      field_simp [hγne]
      ring
    linarith
  exact ⟨hc_neg, hmean_pinch, hmean_x, hmean_y, hpinch, htilt⟩

end CapillaryWetting.Pendant

end
