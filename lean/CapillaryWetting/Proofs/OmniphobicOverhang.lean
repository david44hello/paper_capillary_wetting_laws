-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import CapillaryWetting.Proofs.SessileEquipartition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

namespace CapillaryWetting.Omniphobic

open MeasureTheory CapillaryWetting.Sessile

/-! ## Theorem 1A: 3D Non-Graph Overhang Necessity -/

/-- Local contact-line angular inequality at an attained gas-pocket height maximum
    (Case 2 of Theorem 1A). From Gibbs' one-sided advancing inequality
    `⟪-cos φ_2 n_2 - sin φ_2 ν_2, n_2⟫ ≥ cos θ_2` and the Hopf bound `φ_2 ≤ ψ_2`
    (strict `φ_2 < ψ_2` when `p_top > 0`), we deduce `θ_2 + ψ_2 ≥ π` (strict `> π`
    when `p_top > 0`), hence `θ_Y^+(x_*) + ψ_+(x_*) ≥ π` (strict `> π` when `p_top > 0`). -/
lemma contactMax_overhang {SigmaS : Set Vec3} {θY_plus ψ_plus : Vec3 → ℝ} {p_top : ℝ}
    (c : ContactMaxData SigmaS θY_plus ψ_plus p_top)
    (hθ_lt : θY_plus c.xStar < Real.pi) :
    Real.pi - c.θ2 ≤ c.φ2 ∧
      Real.pi ≤ θY_plus c.xStar + ψ_plus c.xStar ∧
      (0 < p_top → Real.pi < θY_plus c.xStar + ψ_plus c.xStar) := by
  have hinner : inner ℝ (-Real.cos c.φ2 • c.n2 - Real.sin c.φ2 • c.ν2) c.n2 = -Real.cos c.φ2 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left]
    have hνn : inner ℝ c.ν2 c.n2 = 0 := by
      rw [real_inner_comm]
      exact c.hn_ν
    simp [hνn, c.hn_unit]
  have hcos_le : Real.cos c.φ2 ≤ Real.cos (Real.pi - c.θ2) := by
    rw [Real.cos_pi_sub]
    linarith [c.h_gibbs, hinner]
  have hφ_mem : c.φ2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨c.hφ2_0, le_trans c.hφ2_le c.hψ2_pi⟩
  have hθ_lt_pi : c.θ2 < Real.pi := lt_of_le_of_lt c.hθ2_le hθ_lt
  have hpi_sub_mem : Real.pi - c.θ2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [c.hθ2_0]⟩
  have hangle : Real.pi - c.θ2 ≤ c.φ2 := by
    by_contra hlt
    push Not at hlt
    have hstrict := Real.strictAntiOn_cos hφ_mem hpi_sub_mem hlt
    linarith
  refine ⟨hangle, ?_, ?_⟩
  · linarith [c.hφ2_le, c.hθ2_le, c.hψ2_le]
  · intro hp
    have hhopf := c.hφ2_hopf hp
    linarith [c.hθ2_le, c.hψ2_le]

/-- **Theorem 1A (3D Non-Graph Overhang Necessity, `p_top > 0`).**
    For any equilibrium Cassie--Baxter meniscus with positive top-pocket pressure `p_top > 0`,
    there exists a substrate point `x_* ∈ Σ` with `θ_Y^+(x_*) + ψ_+(x_*) > π`, and hence
    `sup_{x ∈ Σ} (θ_Y^+(x) + ψ_+(x)) > π`. -/
theorem theorem_1A_overhang_necessity (eq : OverhangEquilibrium) (hp : 0 < eq.p_top) :
    (∃ x ∈ eq.SigmaS, Real.pi < eq.θY_plus x + eq.ψ_plus x) ∧
      Real.pi < sSup ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) := by
  have hex : ∃ x ∈ eq.SigmaS, Real.pi < eq.θY_plus x + eq.ψ_plus x := by
    cases hloc : eq.hloc with
    | interiorM HM hYL hmax _ =>
      have hnonpos : eq.γ * HM ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt eq.hγ) hmax
      linarith
    | contactLine c =>
      have h := contactMax_overhang c (eq.hθ_lt c.xStar c.hxStar)
      exact ⟨c.xStar, c.hxStar, h.2.2 hp⟩
    | dryInterior xStar hxStar hclarke =>
      refine ⟨xStar, hxStar, ?_⟩
      have hθ := eq.hθ_pos xStar hxStar
      linarith
  refine ⟨hex, ?_⟩
  rcases hex with ⟨xStar, hxStar, hgt⟩
  have hbdd : BddAbove ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) := by
    refine ⟨2 * Real.pi, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have h1 := eq.hθ_lt x hx
    have h2 := (eq.hψ_bounds x hx).2
    linarith
  exact lt_csSup_of_lt hbdd ⟨xStar, hxStar, rfl⟩ hgt

/-- **Theorem 1A (Zero-Pressure Boundary Case, `p_top = 0`).**
    At `p_top = 0` (when every meniscus component meets `Σ`, so an interior maximum reduces to
    an admissible boundary contact point by the strong maximum principle),
    `∃ x ∈ Σ, θ_Y^+(x) + ψ_+(x) ≥ π` and `sup_{x ∈ Σ} (θ_Y^+(x) + ψ_+(x)) ≥ π`. -/
theorem theorem_1A_zero_pressure (eq : OverhangEquilibrium) (hp0 : eq.p_top = 0) :
    (∃ x ∈ eq.SigmaS, Real.pi ≤ eq.θY_plus x + eq.ψ_plus x) ∧
      Real.pi ≤ sSup ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) := by
  have hex : ∃ x ∈ eq.SigmaS, Real.pi ≤ eq.θY_plus x + eq.ψ_plus x := by
    cases hloc : eq.hloc with
    | interiorM HM _ _ hzero_reduces =>
      have c := hzero_reduces hp0
      have h := contactMax_overhang c (eq.hθ_lt c.xStar c.hxStar)
      exact ⟨c.xStar, c.hxStar, h.2.1⟩
    | contactLine c =>
      have h := contactMax_overhang c (eq.hθ_lt c.xStar c.hxStar)
      exact ⟨c.xStar, c.hxStar, h.2.1⟩
    | dryInterior xStar hxStar hclarke =>
      refine ⟨xStar, hxStar, ?_⟩
      have hθ := eq.hθ_pos xStar hxStar
      linarith
  refine ⟨hex, ?_⟩
  rcases hex with ⟨xStar, hxStar, hge⟩
  have hbdd : BddAbove ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) := by
    refine ⟨2 * Real.pi, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have h1 := eq.hθ_lt x hx
    have h2 := (eq.hψ_bounds x hx).2
    linarith
  exact le_csSup_of_le hbdd ⟨xStar, hxStar, rfl⟩ hge

/-- **Theorem 1A (Wetting-Liquid Non-Re-Entrant Impossibility).**
    For any wetting liquid (`θ_Y^+ ≤ π/2`) on any non-re-entrant 3D substrate (`ψ_+ ≤ π/2`),
    no positive pressure `p_top > 0` can be sustained: necessarily `p_top = 0`. -/
theorem theorem_1A_wetting_impossibility (eq : OverhangEquilibrium)
    (hwet : ∀ x ∈ eq.SigmaS, eq.θY_plus x ≤ Real.pi / 2)
    (hnonre : ∀ x ∈ eq.SigmaS, eq.ψ_plus x ≤ Real.pi / 2) :
    eq.p_top = 0 := by
  by_contra hne
  have hpos : 0 < eq.p_top := lt_of_le_of_ne eq.hp_top (Ne.symm hne)
  obtain ⟨⟨x, hx, hgt⟩, _⟩ := theorem_1A_overhang_necessity eq hpos
  linarith [hwet x hx, hnonre x hx]

/-- **Theorem 1A (Conical Pore Sharpness).**
    On a smooth circular conical pore with horizontal contact line (`n_S · e_z = -sin ψ`,
    `ν_S · e_z = cos ψ`), the vertical conormal traction equals
    `m_M · e_z = cos θ_Y (-sin ψ) - sin θ_Y cos ψ = -sin(θ_Y + ψ)`, which is strictly
    positive iff `θ_Y + ψ > π` (for `θ_Y ∈ (0, π)` and `ψ ∈ [0, π]`). -/
theorem theorem_1A_conical_pore_sharpness {θY ψ : ℝ}
    (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi) :
    Real.cos θY * (-Real.sin ψ) - Real.sin θY * Real.cos ψ = -Real.sin (θY + ψ) ∧
      (0 < -Real.sin (θY + ψ) ↔ Real.pi < θY + ψ) := by
  have htrig : Real.cos θY * (-Real.sin ψ) - Real.sin θY * Real.cos ψ = -Real.sin (θY + ψ) := by
    rw [Real.sin_add]
    ring
  refine ⟨htrig, ?_⟩
  constructor
  · intro hpos
    by_contra hle
    push Not at hle
    have hsin_nonneg : 0 ≤ Real.sin (θY + ψ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
    linarith
  · intro hgt
    have hsin_neg : Real.sin (θY + ψ) < 0 := by
      have h1 : 0 < θY + ψ - Real.pi := by linarith
      have h2 : θY + ψ - Real.pi < Real.pi := by linarith
      have hpos := Real.sin_pos_of_pos_of_lt_pi h1 h2
      have hsub : Real.sin (θY + ψ - Real.pi) = -Real.sin (θY + ψ) := by
        rw [Real.sin_sub_pi]
      linarith
    linarith

/-! ## Theorem 1B: Universal Horizontal-Projection Ceiling and Three-Tier Classification -/

/-- Two-vector Bessel inequality in `ℝ³`: if `m` and `t` are orthogonal unit vectors,
    then `(m · e_z)² + (t · e_z)² ≤ 1`, and hence `|m · e_z| ≤ √(1 - (t · e_z)²)`. -/
lemma bessel_orth_unit_vec3 {m t : Vec3} (hm : ‖m‖ = 1) (ht : ‖t‖ = 1)
    (horth : inner ℝ m t = 0) :
    (vZ m) ^ 2 + (vZ t) ^ 2 ≤ 1 ∧ |vZ m| ≤ Real.sqrt (1 - (vZ t) ^ 2) := by
  set a := vZ m
  set b := vZ t
  have hres : 0 ≤ ‖ez - a • m - b • t‖ ^ 2 := sq_nonneg _
  have hez : ‖ez‖ = 1 := by simp [ez]
  have hmm : inner ℝ m m = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have htt : inner ℝ t t = 1 := by rw [real_inner_self_eq_norm_sq, ht]; norm_num
  have htm : inner ℝ t m = 0 := by rw [real_inner_comm]; exact horth
  have hme : inner ℝ ez m = a := by rw [real_inner_comm]; rfl
  have hte : inner ℝ ez t = b := by rw [real_inner_comm]; rfl
  have hee : inner ℝ ez ez = 1 := by rw [real_inner_self_eq_norm_sq, hez]; norm_num
  have hexp : ‖ez - a • m - b • t‖ ^ 2 = 1 - a ^ 2 - b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, hee, hme, hte, hmm, htt, horth, htm, a, b, vZ]
    ring
  have hsq : a ^ 2 + b ^ 2 ≤ 1 := by linarith
  refine ⟨hsq, ?_⟩
  have h1 : a ^ 2 ≤ 1 - b ^ 2 := by linarith
  have h2 : |a| = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
  rw [h2]
  exact Real.sqrt_le_sqrt h1

/-- Smooth-frame Pythagorean identity from Eq. (8) (`eq:thm1b_proj`):
    `(sin ψ sin φ)² + (cos² ψ + sin² ψ cos² φ) = 1`. -/
lemma smooth_frame_trig_identity (ψ φ : ℝ) :
    (Real.sin ψ * Real.sin φ) ^ 2 + ((Real.cos ψ) ^ 2 + (Real.sin ψ * Real.cos φ) ^ 2) = 1 := by
  have h1 : (Real.sin φ) ^ 2 + (Real.cos φ) ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have h2 : (Real.sin ψ) ^ 2 + (Real.cos ψ) ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
  nlinarith

/-- **Theorem 1B (Universal Horizontal-Projection Ceiling, Eqs. (7)--(8), `eq:thm1b_force`, `eq:thm1b_proj`).**
    Purely from `m_M ⊥ t_Γ`, `|m_M · e_z| ≤ √(1 - (t_Γ · e_z)²)` holds a.e. along `Γ`,
    and hence `|Δp · A_proj(M)| ≤ γ ∫_Γ dσ_{xy}` (giving `Δp ≤ (γ / A_proj(M)) ∫_Γ dσ_{xy}`
    whenever `A_proj(M) > 0`). -/
theorem theorem_1B_universal_proj_bound (d : ProjectedForceData) :
    d.Δp * signedProjArea d.μM d.νE = d.γ * ∫ s, vZ (d.mM s) ∂d.μΓ ∧
      (∀ᵐ s ∂d.μΓ, |vZ (d.mM s)| ≤ projArcDensity d.tΓ s) ∧
      |d.Δp * signedProjArea d.μM d.νE| ≤ d.γ * ∫ s, projArcDensity d.tΓ s ∂d.μΓ ∧
      (0 < signedProjArea d.μM d.νE →
        d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) * ∫ s, projArcDensity d.tΓ s ∂d.μΓ) := by
  have : IsFiniteMeasure d.μΓ := d.hfinΓ
  have hpt : ∀ᵐ s ∂d.μΓ, |vZ (d.mM s)| ≤ projArcDensity d.tΓ s := by
    filter_upwards [d.hm_unit, d.ht_unit, d.horth] with s hm ht ho
    exact (bessel_orth_unit_vec3 hm ht ho).2
  have hint_m : Integrable (fun s => vZ (d.mM s)) d.μΓ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) d.hm_meas ?_
    filter_upwards [d.hm_unit] with s hm
    rw [Real.norm_eq_abs]
    have := abs_vZ_le_norm (d.mM s)
    linarith
  have hint_proj : Integrable (projArcDensity d.tΓ) d.μΓ := by
    have hmeas_p : AEStronglyMeasurable (projArcDensity d.tΓ) d.μΓ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub (d.ht_meas.pow 2))
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas_p ?_
    filter_upwards [d.ht_unit] with s ht
    simp only [projArcDensity]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : 1 - (vZ (d.tΓ s)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (vZ (d.tΓ s))]
    calc Real.sqrt (1 - (vZ (d.tΓ s)) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  have habs_int : |∫ s, vZ (d.mM s) ∂d.μΓ| ≤ ∫ s, projArcDensity d.tΓ s ∂d.μΓ := by
    calc |∫ s, vZ (d.mM s) ∂d.μΓ|
        ≤ ∫ s, |vZ (d.mM s)| ∂d.μΓ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s => vZ (d.mM s))
      _ ≤ ∫ s, projArcDensity d.tΓ s ∂d.μΓ :=
          integral_mono_ae hint_m.abs hint_proj hpt
  have habs_bal : |d.Δp * signedProjArea d.μM d.νE| ≤ d.γ * ∫ s, projArcDensity d.tΓ s ∂d.μΓ := by
    rw [signedProjArea, d.h_force_bal, abs_mul, abs_of_pos d.hγ]
    exact mul_le_mul_of_nonneg_left habs_int (le_of_lt d.hγ)
  refine ⟨d.h_force_bal, hpt, habs_bal, ?_⟩
  intro hA
  have hle : d.Δp * signedProjArea d.μM d.νE ≤ d.γ * ∫ s, projArcDensity d.tΓ s ∂d.μΓ :=
    le_trans (le_abs_self _) habs_bal
  have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hA)
  have h1 : d.Δp * signedProjArea d.μM d.νE / signedProjArea d.μM d.νE = d.Δp :=
    mul_div_cancel_right₀ d.Δp (ne_of_gt hA)
  have h2 : d.γ * (∫ s, projArcDensity d.tΓ s ∂d.μΓ) / signedProjArea d.μM d.νE =
      d.γ / signedProjArea d.μM d.νE * ∫ s, projArcDensity d.tΓ s ∂d.μΓ := by ring
  linarith

/-- **Theorem 1B (Local Tier II Smooth-Facet Bound & Strict Monotonicity).**
    For wetting liquids `θ_Y ∈ (0, π/2)`, `c = -cos ψ > 0`, and `u = -n_S · e_z ≥ 0`:
    1. `c sin θ_Y - u cos θ_Y ≤ sin θ_Y √(c² + u²)`, with equality iff `u = 0`.
    2. `(c sin θ_Y - u cos θ_Y) / √(c² + u²) ≤ sin θ_Y`, strictly decreasing in `u ≥ 0`. -/
theorem theorem_1B_tier2_pointwise {θY c u : ℝ}
    (hθ0 : 0 < θY) (hθhalf : θY < Real.pi / 2) (hc : 0 < c) (hu : 0 ≤ u) :
    0 < Real.sqrt (c ^ 2 + u ^ 2) ∧
      c * Real.sin θY - u * Real.cos θY ≤ Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) ∧
      (c * Real.sin θY - u * Real.cos θY = Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) ↔ u = 0) ∧
      (c * Real.sin θY - u * Real.cos θY) / Real.sqrt (c ^ 2 + u ^ 2) ≤ Real.sin θY := by
  have hsin : 0 < Real.sin θY := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcos : 0 < Real.cos θY := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθhalf⟩
  have hsq_pos : 0 < c ^ 2 + u ^ 2 := by positivity
  have hrt_pos : 0 < Real.sqrt (c ^ 2 + u ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hc_le_rt : c ≤ Real.sqrt (c ^ 2 + u ^ 2) := by
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq (le_of_lt hc)).symm
      _ ≤ Real.sqrt (c ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hle : c * Real.sin θY - u * Real.cos θY ≤ Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) := by
    have h1 : c * Real.sin θY ≤ Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) := by
      nlinarith
    nlinarith
  have heq : c * Real.sin θY - u * Real.cos θY = Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) ↔ u = 0 := by
    constructor
    · intro h
      have h1 : c * Real.sin θY ≤ Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) := by nlinarith
      have h2 : u * Real.cos θY ≤ 0 := by linarith
      have hu0 : u ≤ 0 := nonpos_of_mul_nonpos_left h2 hcos
      linarith
    · intro hu0
      subst hu0
      simp [Real.sqrt_sq (le_of_lt hc)]
      ring
  have hdiv : (c * Real.sin θY - u * Real.cos θY) / Real.sqrt (c ^ 2 + u ^ 2) ≤ Real.sin θY := by
    rw [div_le_iff₀ hrt_pos]
    exact hle
  exact ⟨hrt_pos, hle, heq, hdiv⟩

/-- **Theorem 1B (Integrated Tier II Bound).**
    Whenever `A_proj(M) > 0` and every segment of `Γ` satisfies the Tier II pointwise ceiling
    `m_M · e_z ≤ sin(θ_Y) dσ_{xy}/ds`, we have
    `Δp ≤ (γ / A_proj(M)) ∫_Γ sin(θ_Y(s)) dσ_{xy}`. -/
theorem theorem_1B_tier2_integrated (d : ProjectedForceData) (θY : Vec3 → ℝ)
    (hA : 0 < signedProjArea d.μM d.νE)
    (hsin_int : Integrable (fun s => Real.sin (θY s) * projArcDensity d.tΓ s) d.μΓ)
    (htier2 : ∀ᵐ s ∂d.μΓ, vZ (d.mM s) ≤ Real.sin (θY s) * projArcDensity d.tΓ s) :
    d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) *
      ∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ := by
  have : IsFiniteMeasure d.μΓ := d.hfinΓ
  have hint_m : Integrable (fun s => vZ (d.mM s)) d.μΓ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) d.hm_meas ?_
    filter_upwards [d.hm_unit] with s hm
    rw [Real.norm_eq_abs]
    have := abs_vZ_le_norm (d.mM s)
    linarith
  have hint_le : (∫ s, vZ (d.mM s) ∂d.μΓ) ≤ ∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ :=
    integral_mono_ae hint_m hsin_int htier2
  have hbal : d.Δp * signedProjArea d.μM d.νE ≤
      d.γ * ∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ := by
    rw [signedProjArea, d.h_force_bal]
    exact mul_le_mul_of_nonneg_left hint_le (le_of_lt d.hγ)
  have hdiv := div_le_div_of_nonneg_right hbal (le_of_lt hA)
  have h1 : d.Δp * signedProjArea d.μM d.νE / signedProjArea d.μM d.νE = d.Δp :=
    mul_div_cancel_right₀ d.Δp (ne_of_gt hA)
  have h2 : d.γ * (∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ) / signedProjArea d.μM d.νE =
      d.γ / signedProjArea d.μM d.νE * ∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ := by
    ring
  linarith

/-- **Theorem 1B (Local Tier III Smooth-Lip Bound & Exact Attainment).**
    For `θ_Y ∈ (0, π/2)`, `c ≥ 0`, `v ≥ 0`:
    1. `c sin θ_Y + v cos θ_Y ≤ √(c² + v²)` unconditionally (with `0 = 0` when `c = v = 0`).
    2. When `c² + v² > 0`, `(c sin θ_Y + v cos θ_Y) / √(c² + v²) ≤ 1`, with equality iff
       `c cos θ_Y = v sin θ_Y`, and equal to `cos θ_Y` at `c = 0, v = 1`. -/
theorem theorem_1B_tier3_pointwise {θY c v : ℝ}
    (hθ0 : 0 < θY) (hθhalf : θY < Real.pi / 2) (hc : 0 ≤ c) (hv : 0 ≤ v) :
    c * Real.sin θY + v * Real.cos θY ≤ Real.sqrt (c ^ 2 + v ^ 2) ∧
      (0 < c ^ 2 + v ^ 2 →
        (c * Real.sin θY + v * Real.cos θY) / Real.sqrt (c ^ 2 + v ^ 2) ≤ 1 ∧
        ((c * Real.sin θY + v * Real.cos θY) / Real.sqrt (c ^ 2 + v ^ 2) = 1 ↔
          c * Real.cos θY = v * Real.sin θY)) := by
  have hsin : 0 < Real.sin θY := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcos : 0 < Real.cos θY := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθhalf⟩
  have hcs_id : (c ^ 2 + v ^ 2) - (c * Real.sin θY + v * Real.cos θY) ^ 2 =
      (c * Real.cos θY - v * Real.sin θY) ^ 2 := by
    have htrig : (Real.sin θY) ^ 2 + (Real.cos θY) ^ 2 = 1 := Real.sin_sq_add_cos_sq θY
    nlinarith
  have hnonneg : 0 ≤ c * Real.sin θY + v * Real.cos θY := by positivity
  have hsq_le : (c * Real.sin θY + v * Real.cos θY) ^ 2 ≤ c ^ 2 + v ^ 2 := by
    nlinarith [sq_nonneg (c * Real.cos θY - v * Real.sin θY)]
  have hle : c * Real.sin θY + v * Real.cos θY ≤ Real.sqrt (c ^ 2 + v ^ 2) := by
    calc c * Real.sin θY + v * Real.cos θY
        = Real.sqrt ((c * Real.sin θY + v * Real.cos θY) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (c ^ 2 + v ^ 2) := Real.sqrt_le_sqrt hsq_le
  refine ⟨hle, ?_⟩
  intro hpos
  have hrt_pos : 0 < Real.sqrt (c ^ 2 + v ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨(div_le_one hrt_pos).mpr hle, ?_⟩
  rw [div_eq_one_iff_eq (ne_of_gt hrt_pos)]
  constructor
  · intro heq
    have hsq_eq : (c * Real.sin θY + v * Real.cos θY) ^ 2 = c ^ 2 + v ^ 2 := by
      rw [heq, Real.sq_sqrt (le_of_lt hpos)]
    have hzero : (c * Real.cos θY - v * Real.sin θY) ^ 2 = 0 := by linarith
    have hdiff : c * Real.cos θY - v * Real.sin θY = 0 := sq_eq_zero_iff.mp hzero
    linarith
  · intro hbal
    have hsq_eq : (c * Real.sin θY + v * Real.cos θY) ^ 2 = c ^ 2 + v ^ 2 := by
      have : c * Real.cos θY - v * Real.sin θY = 0 := by linarith
      nlinarith
    rw [← hsq_eq, Real.sqrt_sq hnonneg]

/-! ## Theorem 1C: Rigid-Transport First Contact, Pore-Throat Invariant, Sharpness & Quotient -/

/-- **Theorem 1C (Compact Rigid-Transport First-Contact Topology).**
    For any compact comparison body `K` transported continuously in `SE(3)` from `interior E`
    to `V_air` inside `U`, where `Disjoint (interior E) V_air`, the first-contact time
    `t_* := inf {t ∈ [0, 1] : R_t(K) ∩ closure V_air ≠ ∅}` satisfies `0 < t_* ≤ 1`,
    is attained (`R_{t_*}(K) ∩ closure V_air ≠ ∅`), and every `t ∈ [0, t_*)` has
    `R_t(K)` disjoint from `closure V_air`. -/
theorem first_contact_time_exists {U E V_air K : Set Vec3}
    (htrans : RigidTransportable U E V_air K)
    (hdisj : Disjoint (interior E) V_air) :
    ∃ R : ℝ → (Vec3 ≃ᵢ Vec3),
      Continuous (fun p : ℝ × Vec3 => R p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, R t '' K ⊆ U) ∧
      R 0 '' K ⊆ interior E ∧
      (R 1 '' K ∩ V_air).Nonempty ∧
      ∃ tStar : ℝ, 0 < tStar ∧ tStar ≤ 1 ∧
        (R tStar '' K ∩ closure V_air).Nonempty ∧
        (∀ t ∈ Set.Ico (0 : ℝ) tStar, Disjoint (R t '' K) (closure V_air)) := by
  rcases htrans with ⟨hK_comp, _hK_ne, R, hR_cont, hR_U, hR0, hR1⟩
  have hdisj_cl : Disjoint (interior E) (closure V_air) :=
    hdisj.closure_right isOpen_interior
  let A : Set (ℝ × Vec3) := (Set.Icc (0 : ℝ) 1 ×ˢ K) ∩ {p | R p.1 p.2 ∈ closure V_air}
  let S_hit : Set ℝ := Prod.fst '' A
  have hA_comp : IsCompact A := by
    have hprod : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK_comp
    have hcl : IsClosed {p : ℝ × Vec3 | R p.1 p.2 ∈ closure V_air} :=
      isClosed_closure.preimage hR_cont
    exact hprod.inter_right hcl
  have hS_comp : IsCompact S_hit := hA_comp.image continuous_fst
  have hS_cl : IsClosed S_hit := hS_comp.isClosed
  have h1_mem : (1 : ℝ) ∈ S_hit := by
    rcases hR1 with ⟨y, ⟨x, hxK, rfl⟩, hyV⟩
    exact ⟨(1, x), ⟨⟨⟨by norm_num, le_rfl⟩, hxK⟩, subset_closure hyV⟩, rfl⟩
  have hS_ne : S_hit.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddBelow S_hit := by
    refine ⟨0, ?_⟩
    rintro t ⟨⟨t', x⟩, ⟨⟨ht', _⟩, _⟩, rfl⟩
    exact ht'.1
  let tStar := sInf S_hit
  have htStar_mem : tStar ∈ S_hit := hS_cl.csInf_mem hS_ne hS_bdd
  have htStar_ge0 : 0 ≤ tStar := le_csInf hS_ne (fun t ht => by
    rcases ht with ⟨⟨t', x⟩, ⟨⟨ht', _⟩, _⟩, rfl⟩; exact ht'.1)
  have htStar_le1 : tStar ≤ 1 := csInf_le hS_bdd h1_mem
  have h0_not_mem : (0 : ℝ) ∉ S_hit := by
    rintro ⟨⟨t', x⟩, ⟨⟨_, hxK⟩, hxcl⟩, ht0⟩
    have ht0' : t' = 0 := ht0
    subst ht0'
    have hxE : R 0 x ∈ interior E := hR0 ⟨x, hxK, rfl⟩
    exact Set.disjoint_left.mp hdisj_cl hxE hxcl
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_ge0 (fun h => h0_not_mem (h ▸ htStar_mem))
  have hhit : (R tStar '' K ∩ closure V_air).Nonempty := by
    rcases htStar_mem with ⟨⟨t', x⟩, ⟨⟨_, hxK⟩, hxcl⟩, ht'⟩
    have ht'' : t' = tStar := ht'
    subst ht''
    exact ⟨R tStar x, ⟨x, hxK, rfl⟩, hxcl⟩
  have hbefore : ∀ t ∈ Set.Ico (0 : ℝ) tStar, Disjoint (R t '' K) (closure V_air) := by
    intro t ht
    rw [Set.disjoint_left]
    rintro y ⟨x, hxK, rfl⟩ hycl
    have ht_mem : t ∈ S_hit :=
      ⟨(t, x), ⟨⟨⟨ht.1, le_trans (le_of_lt ht.2) htStar_le1⟩, hxK⟩, hycl⟩, rfl⟩
    have := csInf_le hS_bdd ht_mem
    linarith [ht.2]
  exact ⟨R, hR_cont, hR_U, hR0, hR1, tStar, htStar_pos, htStar_le1, hhit, hbefore⟩

/-- Inclusion of transport families `T_throat ⊆ T` whenever `R_L ⊆ interior E` and `R_G ⊆ V_air`. -/
lemma throat_subset_touch {U E V_air R_L R_G K : Set Vec3}
    (hRL : R_L ⊆ interior E) (hRG : R_G ⊆ V_air)
    (hth : ThroatTransportable U R_L R_G K) :
    RigidTransportable U E V_air K := by
  rcases hth with ⟨hcomp, hne, R, hcont, hU, h0, h1⟩
  refine ⟨hcomp, hne, R, hcont, hU, Set.Subset.trans h0 hRL, ?_⟩
  rcases hne with ⟨x0, hx0⟩
  exact ⟨R 1 x0, ⟨x0, hx0, rfl⟩, hRG (h1 ⟨x0, hx0, rfl⟩)⟩

/-- Monotonicity of throat and touch radii: `R_throat ≤ R_touch` whenever touchable ball radii
    are bounded above (and the throat family is nonempty, or trivially `0 ≤ R_touch` when empty). -/
theorem R_throat_le_R_touch {U E V_air R_L R_G : Set Vec3}
    (hRL : R_L ⊆ interior E) (hRG : R_G ⊆ V_air)
    (hbdd : BddAbove {r : ℝ | 0 < r ∧ RigidTransportable U E V_air (Metric.closedBall (0 : Vec3) r)}) :
    R_throat_inv U R_L R_G ≤ R_touch U E V_air := by
  set S_th := {r : ℝ | 0 < r ∧ ThroatTransportable U R_L R_G (Metric.closedBall (0 : Vec3) r)}
  set S_to := {r : ℝ | 0 < r ∧ RigidTransportable U E V_air (Metric.closedBall (0 : Vec3) r)}
  have hsub : S_th ⊆ S_to := fun r ⟨hr, hth⟩ => ⟨hr, throat_subset_touch hRL hRG hth⟩
  by_cases hne : S_th.Nonempty
  · exact csSup_le_csSup hbdd hne hsub
  · have hth0 : R_throat_inv U R_L R_G = 0 := by
      simp [R_throat_inv, S_th, Set.not_nonempty_iff_eq_empty.mp hne]
    rw [hth0]
    by_cases hne2 : S_to.Nonempty
    · rcases hne2 with ⟨r, hr⟩
      exact le_trans (le_of_lt hr.1) (le_csSup hbdd hr)
    · simp [R_touch, S_to, Set.not_nonempty_iff_eq_empty.mp hne2]

/-- **Theorem 1C (Ball Pore-Throat Pressure Ceiling, Eq. (9), `eq:thm1c`).**
    From the geometric mean-curvature comparison principle (`EXT-4`) applied to every
    rigidly transportable ball `B_r` (with constant mean curvature `H_{∂B_r} = 2 / r`),
    we obtain `Δp ≤ 2 γ / R_touch` and `Δp ≤ 2 γ / R_throat`. -/
theorem theorem_1C_pressure_ceiling {U E V_air R_L R_G : Set Vec3} {γ Δp : ℝ}
    (hγ : 0 < γ)
    (hRL : R_L ⊆ interior E) (hRG : R_G ⊆ V_air)
    (hball_comp : ∀ r : ℝ, 0 < r →
      RigidTransportable U E V_air (Metric.closedBall (0 : Vec3) r) →
      Δp / γ ≤ 2 / r)
    (hbdd : BddAbove {r : ℝ | 0 < r ∧ RigidTransportable U E V_air (Metric.closedBall (0 : Vec3) r)}) :
    R_throat_inv U R_L R_G ≤ R_touch U E V_air ∧
      (0 < R_touch U E V_air → Δp ≤ 2 * γ / R_touch U E V_air) ∧
      (0 < R_throat_inv U R_L R_G → Δp ≤ 2 * γ / R_throat_inv U R_L R_G) := by
  have hle_R := R_throat_le_R_touch hRL hRG hbdd
  have htouch : 0 < R_touch U E V_air → Δp ≤ 2 * γ / R_touch U E V_air := by
    intro hRt
    set S_to := {r : ℝ | 0 < r ∧ RigidTransportable U E V_air (Metric.closedBall (0 : Vec3) r)}
    have hne : S_to.Nonempty := by
      by_contra hempty
      have : R_touch U E V_air = 0 := by
        simp [R_touch, S_to, Set.not_nonempty_iff_eq_empty.mp hempty]
      linarith
    have hmul_le : Δp * R_touch U E V_air ≤ 2 * γ := by
      by_cases hΔp : Δp ≤ 0
      · have : Δp * R_touch U E V_air ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hΔp (le_of_lt hRt)
        linarith
      · push Not at hΔp
        have hsup_le : R_touch U E V_air ≤ 2 * γ / Δp := by
          refine csSup_le hne ?_
          rintro r ⟨hr, htr⟩
          have h1 := hball_comp r hr htr
          have h2 : Δp * r ≤ 2 * γ := by
            have h3 := (div_le_div_iff₀ hγ hr).mp h1
            linarith
          exact (le_div_iff₀ hΔp).mpr (by linarith)
        exact (le_div_iff₀ hΔp).mp hsup_le |> fun h => by linarith
    exact (le_div_iff₀ hRt).mpr hmul_le
  refine ⟨hle_R, htouch, ?_⟩
  intro hRth
  have hRt : 0 < R_touch U E V_air := lt_of_lt_of_le hRth hle_R
  have h1 := htouch hRt
  have h2 : 2 * γ / R_touch U E V_air ≤ 2 * γ / R_throat_inv U R_L R_G :=
    div_le_div_of_nonneg_left (by positivity) hRth hle_R
  exact le_trans h1 h2

/-- **Theorem 1C (Full Arbitrary-Body Comparison Infimum Chain, Eq. (9), `eq:thm1c`).**
    For any smooth comparison-body curvature functional `Hmax : Set Vec3 → ℝ` satisfying
    `Hmax (closedBall 0 r) = 2 / r` for `r > 0` and first-contact comparison
    `RigidTransportable U E V_air K → 0 < Hmax K → Δp ≤ γ * Hmax K`, proves the complete
    four-term inequality chain of Eq. (9):
    `Δp ≤ γ inf_{T} Hmax ≤ γ inf_{T_throat} Hmax ≤ 2 γ / R_throat` (and `Δp ≤ 2 γ / R_touch`). -/
theorem theorem_1C_general_body_ceiling {U E V_air R_L R_G : Set Vec3} {γ Δp : ℝ}
    {Hmax : Set Vec3 → ℝ}
    (hγ : 0 < γ)
    (hRL : R_L ⊆ interior E) (hRG : R_G ⊆ V_air)
    (hball_Hmax : ∀ r : ℝ, 0 < r → Hmax (Metric.closedBall (0 : Vec3) r) = 2 / r)
    (hbody_comp : ∀ K : Set Vec3, RigidTransportable U E V_air K → 0 < Hmax K → Δp ≤ γ * Hmax K)
    (hbdd : BddAbove {r : ℝ | 0 < r ∧ RigidTransportable U E V_air (Metric.closedBall (0 : Vec3) r)})
    (hRth_pos : 0 < R_throat_inv U R_L R_G) :
    let S_touch := {h : ℝ | ∃ K, RigidTransportable U E V_air K ∧ 0 < Hmax K ∧ h = Hmax K}
    let S_throat := {h : ℝ | ∃ K, ThroatTransportable U R_L R_G K ∧ 0 < Hmax K ∧ h = Hmax K}
    Δp ≤ γ * sInf S_touch ∧
      γ * sInf S_touch ≤ γ * sInf S_throat ∧
      γ * sInf S_throat ≤ 2 * γ / R_throat_inv U R_L R_G ∧
      Δp ≤ 2 * γ / R_touch U E V_air := by
  intro S_touch S_throat
  have hSth_ball_ne : {r : ℝ | 0 < r ∧ ThroatTransportable U R_L R_G (Metric.closedBall (0 : Vec3) r)}.Nonempty := by
    by_contra hempty
    have : R_throat_inv U R_L R_G = 0 := by
      simp [R_throat_inv, Set.not_nonempty_iff_eq_empty.mp hempty]
    linarith
  have hSth_ne : S_throat.Nonempty := by
    rcases hSth_ball_ne with ⟨r, hr, htr⟩
    refine ⟨2 / r, Metric.closedBall (0 : Vec3) r, htr, ?_, (hball_Hmax r hr).symm⟩
    rw [hball_Hmax r hr]; positivity
  have hsub : S_throat ⊆ S_touch := by
    rintro h ⟨K, hK, hpos, rfl⟩
    exact ⟨K, throat_subset_touch hRL hRG hK, hpos, rfl⟩
  have hSto_ne : S_touch.Nonempty := hSth_ne.mono hsub
  have hSto_bdd : BddBelow S_touch := by
    refine ⟨0, ?_⟩
    rintro h ⟨K, _, hpos, rfl⟩
    exact le_of_lt hpos
  have h1 : Δp ≤ γ * sInf S_touch := by
    have hdiv : Δp / γ ≤ sInf S_touch := by
      refine le_csInf hSto_ne ?_
      rintro h ⟨K, hK, hpos, rfl⟩
      exact (div_le_iff₀ hγ).mpr (by linarith [hbody_comp K hK hpos])
    have := mul_le_mul_of_nonneg_left hdiv (le_of_lt hγ)
    rwa [mul_div_cancel₀ _ (ne_of_gt hγ)] at this
  have h2 : γ * sInf S_touch ≤ γ * sInf S_throat :=
    mul_le_mul_of_nonneg_left (csInf_le_csInf hSto_bdd hSth_ne hsub) (le_of_lt hγ)
  have h3 : γ * sInf S_throat ≤ 2 * γ / R_throat_inv U R_L R_G := by
    have hSth_bdd : BddBelow S_throat := hSto_bdd.mono hsub
    have hinf_nonneg : 0 ≤ sInf S_throat :=
      le_csInf hSth_ne (fun h ⟨_, _, hpos, heq⟩ => heq ▸ le_of_lt hpos)
    have hmul : sInf S_throat * R_throat_inv U R_L R_G ≤ 2 := by
      by_cases hinf0 : sInf S_throat = 0
      · rw [hinf0, zero_mul]; norm_num
      · have hinf_pos : 0 < sInf S_throat := lt_of_le_of_ne hinf_nonneg (Ne.symm hinf0)
        have hRle : R_throat_inv U R_L R_G ≤ 2 / sInf S_throat := by
          refine csSup_le hSth_ball_ne ?_
          rintro r ⟨hr, htr⟩
          have hmem : 2 / r ∈ S_throat :=
            ⟨Metric.closedBall (0 : Vec3) r, htr, by rw [hball_Hmax r hr]; positivity,
              (hball_Hmax r hr).symm⟩
          have hle : sInf S_throat ≤ 2 / r := csInf_le hSth_bdd hmem
          have hmul_r : sInf S_throat * r ≤ 2 := (le_div_iff₀ hr).mp hle
          exact (le_div_iff₀ hinf_pos).mpr (by linarith)
        exact (le_div_iff₀ hinf_pos).mp hRle |> fun h => by linarith
    have hinf_le : sInf S_throat ≤ 2 / R_throat_inv U R_L R_G := (le_div_iff₀ hRth_pos).mpr hmul
    have := mul_le_mul_of_nonneg_left hinf_le (le_of_lt hγ)
    calc γ * sInf S_throat ≤ γ * (2 / R_throat_inv U R_L R_G) := this
      _ = 2 * γ / R_throat_inv U R_L R_G := by ring
  have hball_comp : ∀ r : ℝ, 0 < r →
      RigidTransportable U E V_air (Metric.closedBall (0 : Vec3) r) → Δp / γ ≤ 2 / r := by
    intro r hr htr
    have hH := hball_Hmax r hr
    have hcomp := hbody_comp (Metric.closedBall (0 : Vec3) r) htr (by rw [hH]; positivity)
    rw [hH] at hcomp
    exact (div_le_iff₀ hγ).mpr (by linarith)
  have hceil := theorem_1C_pressure_ceiling hγ hRL hRG hball_comp hbdd
  have hRt_pos : 0 < R_touch U E V_air := lt_of_lt_of_le hRth_pos hceil.1
  exact ⟨h1, h2, h3, hceil.2.1 hRt_pos⟩

/-- **Theorem 1C (Concrete Sharpness on the Unbounded Bevelled-Ridge Plate `S_DR`).**
    For every `R_th > 0`, `t > 0`, and bevel angle `0 < β ≤ π/2` in `U = S_DRᶜ` with
    `R_L = {z > 0}` and `R_G = {z < -t - R_th}`:
    1. Every ball `B_a` with `0 < a < R_th` is rigidly throat-transportable in `U`.
    2. No ball `B_a` with `a ≥ R_th` is rigidly throat-transportable in `U` (via IVT across `{z = -t/4}`).
    3. Hence `R_throat_inv U R_L R_G = R_th` identically.
    4. For every `θ_Y ∈ (0, π)` and `0 < β ≤ min(θ_Y, π/2)`, the sharp lower ridge has
       strictly positive receding margin `1 + cos θ_Y > 0` and nonnegative advancing margin
       `cos β - cos θ_Y ≥ 0` (strict if `β < θ_Y`). -/
theorem theorem_1C_bevelled_ridge_sharpness {R_th t β θY : ℝ}
    (hR : 0 < R_th) (ht : 0 < t) (hβ0 : 0 < β) (hβhalf : β ≤ Real.pi / 2)
    (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hβθ : β ≤ θY) :
    let U : Set Vec3 := (bevelledRidgePlate R_th t β)ᶜ
    let R_L : Set Vec3 := {x : Vec3 | 0 < x 2}
    let R_G : Set Vec3 := {x : Vec3 | x 2 < -t - R_th}
    (∀ a : ℝ, 0 < a → a < R_th → ThroatTransportable U R_L R_G (Metric.closedBall (0 : Vec3) a)) ∧
      (∀ a : ℝ, R_th ≤ a → ¬ThroatTransportable U R_L R_G (Metric.closedBall (0 : Vec3) a)) ∧
      R_throat_inv U R_L R_G = R_th ∧
      0 < 1 + Real.cos θY ∧
      0 ≤ Real.cos β - Real.cos θY ∧
      (β < θY → 0 < Real.cos β - Real.cos θY) := by
  intro U R_L R_G
  have hpass : ∀ a : ℝ, 0 < a → a < R_th →
      ThroatTransportable U R_L R_G (Metric.closedBall (0 : Vec3) a) := by
    intro a ha haR
    refine ⟨isCompact_closedBall 0 a, ⟨0, Metric.mem_closedBall_self (le_of_lt ha)⟩, ?_⟩
    let z0 : ℝ := a + 1
    let z1 : ℝ := -t - R_th - a - 1
    let shift : ℝ → Vec3 := fun s => (z0 + s * (z1 - z0)) • ez
    let R : ℝ → (Vec3 ≃ᵢ Vec3) := fun s => IsometryEquiv.addRight (shift s)
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · have hshift : Continuous shift :=
        (continuous_const.add (continuous_id.mul continuous_const)).smul continuous_const
      exact continuous_snd.add (hshift.comp continuous_fst)
    · intro s _hs
      rintro y ⟨x, hx, rfl⟩
      show R s x ∉ bevelledRidgePlate R_th t β
      intro hmem
      have hrad_ge : R_th ≤ radXY (R s x) := hmem.1
      have hx0 : (R s x) 0 = x 0 := by simp [R, shift, ez]
      have hx1 : (R s x) 1 = x 1 := by simp [R, shift, ez]
      have hrad_eq : radXY (R s x) = radXY x := by simp [radXY, hx0, hx1]
      have hxnorm : ‖x‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three]
        positivity
      have hrad_le : radXY x ≤ a := by
        calc radXY x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := rfl
          _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
          _ ≤ a := hxnorm
      linarith
    · rintro y ⟨x, hx, rfl⟩
      show 0 < (R 0 x) 2
      have h2 : (R 0 x) 2 = x 2 + z0 := by simp [R, shift, ez]
      have hxnorm : ‖x‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxz : |x 2| ≤ ‖x‖ := by
        have h1 : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; positivity
        have h2 : |x 2| = Real.sqrt (x 2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        rw [h2]
        calc Real.sqrt (x 2 ^ 2) ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt h1
          _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
      have hxz_ge : -a ≤ x 2 := by linarith [(abs_le.mp hxz).1]
      linarith [h2]
    · rintro y ⟨x, hx, rfl⟩
      show (R 1 x) 2 < -t - R_th
      have h2 : (R 1 x) 2 = x 2 + z1 := by simp [R, shift, ez]
      have hxnorm : ‖x‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxz : |x 2| ≤ ‖x‖ := by
        have h1 : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; positivity
        have h2 : |x 2| = Real.sqrt (x 2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        rw [h2]
        calc Real.sqrt (x 2 ^ 2) ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt h1
          _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
      have hxz_le : x 2 ≤ a := by linarith [(abs_le.mp hxz).2]
      linarith [h2]
  have hblock : ∀ a : ℝ, R_th ≤ a →
      ¬ThroatTransportable U R_L R_G (Metric.closedBall (0 : Vec3) a) := by
    intro a ha hth
    rcases hth with ⟨_, _, R, hcont, hU, h0, h1⟩
    let c : ℝ → Vec3 := fun s => R s 0
    have hc_cont : Continuous (fun s => (c s) 2) := by
      have h1' : Continuous c := hcont.comp (continuous_id.prodMk continuous_const)
      exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp h1'
    have h0_mem : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) a :=
      Metric.mem_closedBall_self (le_trans (le_of_lt hR) ha)
    have hc0 : 0 < (c 0) 2 := h0 ⟨0, h0_mem, rfl⟩
    have hc1 : (c 1) 2 < -t - R_th := h1 ⟨0, h0_mem, rfl⟩
    have htarget_mem : (-t / 4 : ℝ) ∈ Set.Icc ((c 1) 2) ((c 0) 2) := ⟨by linarith, by linarith⟩
    have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc_cont.continuousOn htarget_mem
    rcases hivt with ⟨sStar, hsStar, hcz⟩
    let δ : ℝ := if 0 ≤ (c sStar) 0 then R_th else -R_th
    let e0 : Vec3 := EuclideanSpace.single 0 (1 : ℝ)
    let xPt : Vec3 := c sStar + δ • e0
    have hδ_abs : |δ| = R_th := by
      by_cases h0c : 0 ≤ (c sStar) 0
      · simp [δ, h0c, abs_of_pos hR]
      · simp [δ, h0c, abs_of_pos hR]
    have hdist : dist xPt (c sStar) = R_th := by
      rw [dist_eq_norm]
      have hsub : xPt - c sStar = δ • e0 := by simp [xPt]
      rw [hsub, norm_smul, Real.norm_eq_abs, hδ_abs]
      have he0 : ‖e0‖ = 1 := by simp [e0]
      rw [he0, mul_one]
    let pre : Vec3 := (R sStar).symm xPt
    have hpre_mem : pre ∈ Metric.closedBall (0 : Vec3) a := by
      rw [Metric.mem_closedBall, ← (R sStar).dist_eq pre 0]
      have hRpre : R sStar pre = xPt := (R sStar).apply_symm_apply xPt
      rw [hRpre]
      change dist xPt (c sStar) ≤ a
      linarith
    have hxPt_U : xPt ∈ U := hU sStar hsStar ⟨pre, hpre_mem, (R sStar).apply_symm_apply xPt⟩
    have hxPt_S : xPt ∈ bevelledRidgePlate R_th t β := by
      refine ⟨?_, ?_, ?_⟩
      · have hx0 : xPt 0 = (c sStar) 0 + δ := by simp [xPt, e0]
        have hsq : R_th ^ 2 ≤ xPt 0 ^ 2 + xPt 1 ^ 2 := by
          rw [hx0]
          by_cases h0c : 0 ≤ (c sStar) 0
          · simp only [δ, h0c, ↓reduceIte]
            nlinarith [sq_nonneg ((c sStar) 0), sq_nonneg (xPt 1)]
          · push Not at h0c
            simp only [δ, not_le.mpr h0c, ↓reduceIte]
            nlinarith [sq_nonneg ((c sStar) 0), sq_nonneg (xPt 1)]
        calc R_th = Real.sqrt (R_th ^ 2) := (Real.sqrt_sq (le_of_lt hR)).symm
          _ ≤ Real.sqrt (xPt 0 ^ 2 + xPt 1 ^ 2) := Real.sqrt_le_sqrt hsq
      · have hx2 : xPt 2 = -t / 4 := by
          have : xPt 2 = (c sStar) 2 := by simp [xPt, e0]
          linarith
        have hmin : min ((radXY xPt - R_th) * (Real.cos β / Real.sin β)) (t / 2) ≤ t / 2 :=
          min_le_right _ _
        linarith
      · have hx2 : xPt 2 = -t / 4 := by
          have : xPt 2 = (c sStar) 2 := by simp [xPt, e0]
          linarith
        linarith
    exact hxPt_U hxPt_S
  have hsup_eq : R_throat_inv U R_L R_G = R_th := by
    set S_th := {r : ℝ | 0 < r ∧ ThroatTransportable U R_L R_G (Metric.closedBall (0 : Vec3) r)}
    have hne : S_th.Nonempty := ⟨R_th / 2, by linarith, hpass (R_th / 2) (by linarith) (by linarith)⟩
    have hbdd : BddAbove S_th := by
      refine ⟨R_th, ?_⟩
      rintro r ⟨_, htr⟩
      by_contra hgt
      push Not at hgt
      exact hblock r (le_of_lt hgt) htr
    apply le_antisymm
    · exact csSup_le hne (fun r ⟨_, htr⟩ => by
        by_contra hgt
        push Not at hgt
        exact hblock r (le_of_lt hgt) htr)
    · by_contra hlt
      push Not at hlt
      have hRt_nonneg : 0 ≤ R_throat_inv U R_L R_G :=
        le_trans (by linarith : (0 : ℝ) ≤ R_th / 2)
          (le_csSup hbdd ⟨by linarith, hpass (R_th / 2) (by linarith) (by linarith)⟩)
      have hm_mem : (R_throat_inv U R_L R_G + R_th) / 2 ∈ S_th :=
        ⟨by linarith, hpass ((R_throat_inv U R_L R_G + R_th) / 2) (by linarith) (by linarith)⟩
      have hm_le : (R_throat_inv U R_L R_G + R_th) / 2 ≤ R_throat_inv U R_L R_G :=
        le_csSup hbdd hm_mem
      linarith
  have hrec : 0 < 1 + Real.cos θY := by
    have hgt : -1 < Real.cos θY := by
      have := Real.strictAntiOn_cos ⟨le_of_lt hθ0, le_of_lt hθpi⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hθpi
      simpa [Real.cos_pi] using this
    linarith
  have hadv : 0 ≤ Real.cos β - Real.cos θY := by
    have hle := Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hβ0, by linarith⟩
      ⟨le_of_lt hθ0, le_of_lt hθpi⟩ hβθ
    linarith
  have hadv_strict : β < θY → 0 < Real.cos β - Real.cos θY := by
    intro hlt
    have := Real.strictAntiOn_cos ⟨le_of_lt hβ0, by linarith⟩
      ⟨le_of_lt hθ0, le_of_lt hθpi⟩ hlt
    linarith
  exact ⟨hpass, hblock, hsup_eq, hrec, hadv, hadv_strict⟩

/-- **Theorem 1C (Weighted Equilibrium Quotient & Competitor Trichotomy).**
    For any admissible air pocket `A` with positive volume `volA > 0`:
    1. `ΔG_A ≤ 0 ↔ Δp ≤ Q(A)` and `ΔG_A < 0 ↔ Δp < Q(A)`.
    2. With `Δp_eq := sSup (Q '' Adm)` (for a nonempty bounded-above family of admissible
       pockets), an energetically preferred competitor (`ΔG_A < 0`) exists whenever `Δp < Δp_eq`,
       every competitor has `ΔG_A > 0` whenever `Δp > Δp_eq`, and at `Δp = Δp_eq` a
       zero-excess competitor exists iff the supremum is attained. -/
theorem theorem_1C_weighted_quotient {ι : Type*} (vol Q : ι → ℝ) (Adm : Set ι)
    (hvol : ∀ a ∈ Adm, 0 < vol a) (hne : Adm.Nonempty) (hbdd : BddAbove (Q '' Adm)) (Δp : ℝ) :
    let Δp_eq := sSup (Q '' Adm)
    (∀ a ∈ Adm, (airPocketExcess Δp (vol a) (Q a) ≤ 0 ↔ Δp ≤ Q a) ∧
      (airPocketExcess Δp (vol a) (Q a) < 0 ↔ Δp < Q a)) ∧
    (Δp < Δp_eq → ∃ a ∈ Adm, airPocketExcess Δp (vol a) (Q a) < 0) ∧
    (Δp_eq < Δp → ∀ a ∈ Adm, 0 < airPocketExcess Δp (vol a) (Q a)) ∧
    (Δp = Δp_eq →
      ((∃ a ∈ Adm, airPocketExcess Δp (vol a) (Q a) = 0) ↔ ∃ a ∈ Adm, Q a = Δp_eq)) := by
  intro Δp_eq
  have hiff : ∀ a ∈ Adm, (airPocketExcess Δp (vol a) (Q a) ≤ 0 ↔ Δp ≤ Q a) ∧
      (airPocketExcess Δp (vol a) (Q a) < 0 ↔ Δp < Q a) := by
    intro a ha
    have hv := hvol a ha
    constructor
    · simp only [airPocketExcess]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    · simp only [airPocketExcess]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
  refine ⟨hiff, ?_, ?_, ?_⟩
  · intro hlt
    obtain ⟨q, ⟨a, ha, rfl⟩, hqa⟩ := exists_lt_of_lt_csSup (hne.image Q) hlt
    exact ⟨a, ha, (hiff a ha).2.mpr hqa⟩
  · intro hgt a ha
    have hqa : Q a ≤ Δp_eq := le_csSup hbdd ⟨a, ha, rfl⟩
    have hv := hvol a ha
    simp only [airPocketExcess]
    nlinarith
  · intro heq
    constructor
    · rintro ⟨a, ha, hz⟩
      have hv := ne_of_gt (hvol a ha)
      have : Δp - Q a = 0 := (mul_eq_zero.mp hz).resolve_left hv
      exact ⟨a, ha, by linarith⟩
    · rintro ⟨a, ha, hqa⟩
      exact ⟨a, ha, by simp [airPocketExcess, heq, hqa]⟩

end CapillaryWetting.Omniphobic

end
