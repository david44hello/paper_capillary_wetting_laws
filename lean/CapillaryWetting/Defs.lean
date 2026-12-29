-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace CapillaryWetting

/-!
# Standing Geometric Objects, Functionals, and Published External Inputs

This module defines the real 3D and 2D objects of the Gauss--Capillary variational framework
and packages the published textbook/literature inputs (`EXT-1`..`EXT-9`) and named intermediate
paper-proof steps as typed hypotheses (never as axioms; documented in `WHAT_TO_READ.md`).
-/

/-- Three-dimensional Euclidean space `ℝ³` with standard inner product. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional Euclidean space `ℝ²` with standard inner product. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Upward vertical unit vector `e_z = (0, 0, 1) ∈ ℝ³`. -/
noncomputable def ez : Vec3 := EuclideanSpace.single 2 (1 : ℝ)

/-- Vertical component `v · e_z` of a vector `v ∈ ℝ³`. -/
noncomputable def vZ (v : Vec3) : ℝ := inner ℝ v ez

/-- Horizontal radial norm `r(x) = √(x₀² + x₁²)` in `ℝ³`. -/
noncomputable def radXY (x : Vec3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Surface area `|M| = ∫ 1 dμ_M` of a free interface equipped with surface measure `μ_M`. -/
noncomputable def surfaceArea (μM : MeasureTheory.Measure Vec3) : ℝ :=
  ∫ _, (1 : ℝ) ∂μM

/-- Vertical normal-squared integral `I_z = ∫_M ν_z² dμ_M`. -/
noncomputable def normalZSqIntegral (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) : ℝ :=
  ∫ x, (vZ (νE x)) ^ 2 ∂μM

/-- Transverse normal-squared integral `I_⊥ = ∫_M (1 - ν_z²) dμ_M`. -/
noncomputable def normalPerpSqIntegral (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) : ℝ :=
  ∫ x, (1 - (vZ (νE x)) ^ 2) ∂μM

/-- Capillary free energy `F_cap = γ (|M| - W_wet)` where `W_wet = ∫_W cos θ_Y dH²`. -/
noncomputable def Fcap (γ : ℝ) (μM : MeasureTheory.Measure Vec3) (W_wet : ℝ) : ℝ :=
  γ * (surfaceArea μM - W_wet)

/-- Vertical scaling deformation of free-surface area `|M_λ| = ∫_M √(λ²(1 - ν_z²) + ν_z²) dμ_M`. -/
noncomputable def areaVertScale (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  ∫ x, Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + (vZ (νE x)) ^ 2) ∂μM

/-- Horizontal scaling deformation of free-surface area `|M_λ| = ∫_M √(λ²(1 - ν_z²) + λ⁴ ν_z²) dμ_M`. -/
noncomputable def areaHorizScale (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  ∫ x, Real.sqrt (lam ^ 2 * (1 - (vZ (νE x)) ^ 2) + lam ^ 4 * (vZ (νE x)) ^ 2) ∂μM

/-! ## Theorem 1: 3D Omniphobic Overhangs, Projection Elimination, and Pore-Throat Ceilings -/

/-- Local contact-line geometry at an attained height maximum `x_* ∈ Γ` (Case 2 of Theorem 1A).
    Published inputs:
    - `EXT-4` (Hopf boundary-point comparison lemma, Gilbarg--Trudinger 2001 / Finn 1986):
      `0 ≤ φ2`, `φ2 ≤ ψ2`, and `p_top > 0 → φ2 < ψ2`.
    - Gibbs one-sided advancing inequality (Finn 1986 / Maggi 2012): `⟪mM, n2⟫ ≥ cos θ2`. -/
structure ContactMaxData (SigmaS : Set Vec3) (θY_plus ψ_plus : Vec3 → ℝ) (p_top : ℝ) where
  xStar : Vec3
  hxStar : xStar ∈ SigmaS
  tΓ : Vec3
  n2 : Vec3
  ν2 : Vec3
  ht_unit : ‖tΓ‖ = 1
  hn_unit : ‖n2‖ = 1
  hν_unit : ‖ν2‖ = 1
  ht_n : inner ℝ tΓ n2 = 0
  ht_ν : inner ℝ tΓ ν2 = 0
  hn_ν : inner ℝ n2 ν2 = 0
  ht_horiz : inner ℝ tΓ ez = 0
  hn_down : inner ℝ n2 ez ≤ 0
  ψ2 : ℝ
  hψ2_0 : 0 ≤ ψ2
  hψ2_pi : ψ2 ≤ Real.pi
  hν2_z : inner ℝ ν2 ez = Real.cos ψ2
  hψ2_le : ψ2 ≤ ψ_plus xStar
  θ2 : ℝ
  hθ2_0 : 0 < θ2
  hθ2_le : θ2 ≤ θY_plus xStar
  φ2 : ℝ
  hφ2_0 : 0 ≤ φ2
  hφ2_le : φ2 ≤ ψ2
  hφ2_hopf : 0 < p_top → φ2 < ψ2
  h_gibbs : inner ℝ (-Real.cos φ2 • n2 - Real.sin φ2 • ν2) n2 ≥ Real.cos θ2

/-- Three exhaustive locations for the attained upper gas-pocket maximum `z_max` in Theorem 1A:
    1. `interiorM`: `x_* ∈ M` with `γ H_M ≥ p_top` and `H_M ≤ 0` (`EXT-4` interior maximum);
       at `p_top = 0`, strong elliptic maximum principle (`EXT-4`) hands an admissible boundary point.
    2. `contactLine`: `x_* ∈ Γ` satisfying smooth-facet Young or two-facet-ridge Gibbs/Hopf data.
    3. `dryInterior`: `x_* ∈ int_Σ(D)` with `ψ_+(x_*) = π` by Clarke's Fermat rule. -/
inductive MaxLocationData (SigmaS : Set Vec3) (θY_plus ψ_plus : Vec3 → ℝ) (γ p_top : ℝ) where
  | interiorM (HM : ℝ) (hYL : p_top ≤ γ * HM) (hmax : HM ≤ 0)
      (hzero_reduces : p_top = 0 → ContactMaxData SigmaS θY_plus ψ_plus 0)
  | contactLine (c : ContactMaxData SigmaS θY_plus ψ_plus p_top)
  | dryInterior (xStar : Vec3) (hxStar : xStar ∈ SigmaS) (hclarke : ψ_plus xStar = Real.pi)

/-- Equilibrium Cassie--Baxter meniscus data for Theorem 1A. -/
structure OverhangEquilibrium where
  SigmaS : Set Vec3
  θY_plus : Vec3 → ℝ
  ψ_plus : Vec3 → ℝ
  γ : ℝ
  p_top : ℝ
  hγ : 0 < γ
  hp_top : 0 ≤ p_top
  hθ_pos : ∀ x ∈ SigmaS, 0 < θY_plus x
  hθ_lt : ∀ x ∈ SigmaS, θY_plus x < Real.pi
  hψ_bounds : ∀ x ∈ SigmaS, 0 ≤ ψ_plus x ∧ ψ_plus x ≤ Real.pi
  hloc : MaxLocationData SigmaS θY_plus ψ_plus γ p_top

/-- Global vertical force balance and contact-line geometry for Theorem 1B (`g = 0`).
    Published input (`EXT-1`, surface divergence theorem Simon 1983 / Maggi 2012 on `X = e_z`
    combined with Young--Laplace `γ H_M = Δp`): `Δp * A_proj = γ * ∫_Γ (m_M · e_z) dμ_Γ`. -/
structure ProjectedForceData where
  γ : ℝ
  Δp : ℝ
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  μΓ : MeasureTheory.Measure Vec3
  tΓ : Vec3 → Vec3
  mM : Vec3 → Vec3
  hγ : 0 < γ
  hInt_proj : MeasureTheory.Integrable (fun x => vZ (νE x)) μM
  hfinΓ : MeasureTheory.IsFiniteMeasure μΓ
  ht_meas : MeasureTheory.AEStronglyMeasurable (fun s => vZ (tΓ s)) μΓ
  hm_meas : MeasureTheory.AEStronglyMeasurable (fun s => vZ (mM s)) μΓ
  ht_unit : ∀ᵐ s ∂μΓ, ‖tΓ s‖ = 1
  hm_unit : ∀ᵐ s ∂μΓ, ‖mM s‖ = 1
  horth : ∀ᵐ s ∂μΓ, inner ℝ (mM s) (tΓ s) = 0
  h_force_bal : Δp * (-∫ x, vZ (νE x) ∂μM) = γ * ∫ s, vZ (mM s) ∂μΓ

/-- Signed horizontal projected area `A_proj(M) = -∫_M (ν_E · e_z) dμ_M`. -/
noncomputable def signedProjArea (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) : ℝ :=
  -∫ x, vZ (νE x) ∂μM

/-- Horizontal projected arc-length density `√(1 - (t_Γ · e_z)²)`. -/
noncomputable def projArcDensity (tΓ : Vec3 → Vec3) (s : Vec3) : ℝ :=
  Real.sqrt (1 - (vZ (tΓ s)) ^ 2)

/-- Rigid transportability of a nonempty compact comparison body `K ⊂ ℝ³` inside `U` from `interior E`
    to `V_air` via a continuous family of Euclidean isometries `{R_t}_{t ∈ [0,1]}` (`Vec3 ≃ᵢ Vec3`,
    including reflections) (Theorem 1C, compact case (a)). -/
def RigidTransportable (U E V_air K : Set Vec3) : Prop :=
  IsCompact K ∧ K.Nonempty ∧
    ∃ R : ℝ → (Vec3 ≃ᵢ Vec3),
      Continuous (fun p : ℝ × Vec3 => R p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, R t '' K ⊆ U) ∧
      R 0 '' K ⊆ interior E ∧
      (R 1 '' K ∩ V_air).Nonempty

/-- Purely geometric throat transportability of a nonempty compact body `K ⊂ ℝ³` inside `U` from
    liquid reservoir `R_L` to gas reservoir `R_G` via continuous Euclidean isometries (Theorem 1C). -/
def ThroatTransportable (U R_L R_G K : Set Vec3) : Prop :=
  IsCompact K ∧ K.Nonempty ∧
    ∃ R : ℝ → (Vec3 ≃ᵢ Vec3),
      Continuous (fun p : ℝ × Vec3 => R p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, R t '' K ⊆ U) ∧
      R 0 '' K ⊆ R_L ∧
      R 1 '' K ⊆ R_G

/-- Touching ball radius `R_touch(U; E, V_air) = sup {R > 0 : B_R ∈ T(U; E, V_air)}`. -/
noncomputable def R_touch (U E V_air : Set Vec3) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ RigidTransportable U E V_air (Metric.closedBall (0 : Vec3) r)}

/-- Pure pore-throat invariant radius `R_throat(U; R_L, R_G) = sup {R > 0 : B_R ∈ T_throat}`. -/
noncomputable def R_throat_inv (U R_L R_G : Set Vec3) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ThroatTransportable U R_L R_G (Metric.closedBall (0 : Vec3) r)}

/-- Unbounded separating doubly re-entrant bevelled-ridge plate `S_DR` having exact throat radius
    `R_throat = R_th` and bilateral Gibbs pinning margins (Theorem 1C). -/
def bevelledRidgePlate (R_th t β : ℝ) : Set Vec3 :=
  {x : Vec3 | R_th ≤ radXY x ∧
    -t + min ((radXY x - R_th) * (Real.cos β / Real.sin β)) (t / 2) ≤ x 2 ∧
    x 2 ≤ 0}

/-- Renormalized grand-potential excess `ΔG_A = |A| (Δp - Q(A))` of an admissible air pocket `A`
    with individual equilibrium quotient `Q(A)` (Theorem 1C). -/
def airPocketExcess (Δp volA Q_A : ℝ) : ℝ := volA * (Δp - Q_A)

/-! ## Theorem 2: Path-Independent 3D Cassie-to-Wenzel Nucleation Barrier -/

/-- Explicit 3D two-wedge set `E_t` on `(0, L) × (0, 1) × (-H, 0)` associated with the
    hydrophilic-floor (`θ_b < π/2`) counterexample in Theorem 2A. -/
def twoWedgeSet (L H t : ℝ) : Set Vec3 :=
  {x : Vec3 | 0 < x 0 ∧ x 0 < L ∧ 0 < x 1 ∧ x 1 < 1 ∧
    ((-t * x 0 < x 2 ∧ x 2 < 0) ∨ (-H < x 2 ∧ x 2 < -H + t * x 0))}

/-- Pointwise 2D Bregman area excess
    `B_{q}(p) = √(1 + ‖p‖²) - √(1 + ‖q‖²) - ⟪q / √(1 + ‖q‖²), p - q⟫`. -/
noncomputable def bregmanDensity (p q : Vec2) : ℝ :=
  Real.sqrt (1 + ‖p‖ ^ 2) - Real.sqrt (1 + ‖q‖ ^ 2) -
    inner ℝ ((1 / Real.sqrt (1 + ‖q‖ ^ 2)) • q) (p - q)

/-- Cylindrical pore parameters and intrusion data for Theorem 2A (`EXT-5`: Alberti--DeSimone
    2011 Prop. 5.10(iv) / Vol'pert 1D slicing perimeter & boundary-trace relations). -/
structure CylindricalIntrusion where
  γ : ℝ
  Δp : ℝ
  H : ℝ
  θw : ℝ
  θb : ℝ
  μD0 : MeasureTheory.Measure Vec2
  h : Vec2 → ℝ
  gradH : Vec2 → Vec2
  mSlice : Vec2 → ℝ
  Ds_h : ℝ
  wallH : ℝ
  a_bot_E : ℝ
  P_ext_E : ℝ
  vol_E : ℝ
  hγ : 0 < γ
  hΔp : 0 ≤ Δp
  hH : 0 < H
  hθw : 0 < θw ∧ θw ≤ Real.pi
  hθb : Real.pi / 2 ≤ θb ∧ θb ≤ Real.pi
  hfin : MeasureTheory.IsFiniteMeasure μD0
  hDs : 0 ≤ Ds_h
  hh_bounds : ∀ᵐ x ∂μD0, 0 ≤ h x ∧ h x ≤ H
  hh_meas : MeasureTheory.AEStronglyMeasurable h μD0
  hgrad_meas : MeasureTheory.AEStronglyMeasurable (fun x => ‖gradH x‖) μD0
  hm_meas : MeasureTheory.AEStronglyMeasurable mSlice μD0
  hgrad_int : MeasureTheory.Integrable (fun x => Real.sqrt (1 + ‖gradH x‖ ^ 2) - 1) μD0
  hm_int : MeasureTheory.Integrable (fun x => Real.sqrt (‖gradH x‖ ^ 2 + (mSlice x) ^ 2)) μD0
  -- Published input EXT-5 (Vol'pert slicing & Alberti-DeSimone 2011 Prop. 5.10(iv)):
  hvol_fubini : vol_E = ∫ x, h x ∂μD0
  hm_ge_one : ∀ᵐ x ∂μD0, h x < H → 1 ≤ mSlice x
  hm_nonneg : ∀ᵐ x ∂μD0, 0 ≤ mSlice x
  hgrad_zero_bdry : ∀ᵐ x ∂μD0, (h x = 0 ∨ h x = H) → ‖gradH x‖ = 0
  hfloor_trace : (μD0 {x | h x = H}).toReal ≤ a_bot_E
  hproj_perim : (∫ x, Real.sqrt (‖gradH x‖ ^ 2 + (mSlice x) ^ 2) ∂μD0) + Ds_h ≤ P_ext_E

/-- Rearranged floor-contact area `a_B = |{h = H}|` of a cylindrical intrusion. -/
noncomputable def floorArea (d : CylindricalIntrusion) : ℝ :=
  (d.μD0 {x | d.h x = d.H}).toReal

/-- Excess grand-canonical energy `ΔG(E)` of a 3D intrusion `E` in a cylindrical pore (Eq. (10), `eq:deltaG`),
    using `P_ext_E = H²(∂*E ∩ U) + |D_0| - H²(∂*E ∩ Γ_top)` and sidewall trace `wallH`. -/
noncomputable def deltaG (d : CylindricalIntrusion) : ℝ :=
  d.γ * (d.P_ext_E - (d.μD0 Set.univ).toReal + (-Real.cos d.θw) * d.wallH +
    (-Real.cos d.θb) * d.a_bot_E) - d.Δp * d.vol_E

/-- Rearranged 2D energy `ΔG(E*)` (RHS of Eq. (11), `eq:thm2a`). -/
noncomputable def deltaGRearranged (d : CylindricalIntrusion) : ℝ :=
  d.γ * ((∫ x, (Real.sqrt (1 + ‖d.gradH x‖ ^ 2) - 1) ∂d.μD0) + d.Ds_h +
    (-Real.cos d.θw) * d.wallH) -
    d.γ * (1 - (-Real.cos d.θb)) * floorArea d - d.Δp * ∫ x, d.h x ∂d.μD0

/-- Floor-free nonparametric functional `J(h) = ΔG(E*) + γ(1 - β_b) a_B`. -/
noncomputable def Jfunc (γ Δp βw : ℝ) (μD0 : MeasureTheory.Measure Vec2)
    (h : Vec2 → ℝ) (gradH : Vec2 → Vec2) (Ds_h wallH : ℝ) : ℝ :=
  γ * ((∫ x, (Real.sqrt (1 + ‖gradH x‖ ^ 2) - 1) ∂μD0) + Ds_h + βw * wallH) -
    Δp * ∫ x, h x ∂μD0

/-- Regular pinned Cassie equilibrium data and Anzellotti BV Gauss--Green pairing (`EXT-Anzellotti`,
    Anzellotti 1983 / Ambrosio--Fusco--Pallara 2000) for Theorem 2B. -/
structure BregmanCalibrationData (d : CylindricalIntrusion) where
  hC : Vec2 → ℝ
  gradHC : Vec2 → Vec2
  d_max : ℝ
  μBdry : MeasureTheory.Measure Vec2
  hTrace : Vec2 → ℝ
  qnTrace : Vec2 → ℝ
  singPairing : ℝ
  hθw_strict : Real.pi / 2 < d.θw
  hdmax : d_max < d.H
  hhC_le : ∀ᵐ x ∂d.μD0, 0 ≤ hC x ∧ hC x ≤ d_max
  hhC_int : MeasureTheory.Integrable hC d.μD0
  hgradHC_int : MeasureTheory.Integrable (fun x => Real.sqrt (1 + ‖gradHC x‖ ^ 2) - 1) d.μD0
  hbreg_int : MeasureTheory.Integrable (fun x => bregmanDensity (d.gradH x) (gradHC x)) d.μD0
  hdot_int : MeasureTheory.Integrable
    (fun x => inner ℝ ((1 / Real.sqrt (1 + ‖gradHC x‖ ^ 2)) • gradHC x) (d.gradH x - gradHC x)) d.μD0
  hfinBdry : MeasureTheory.IsFiniteMeasure μBdry
  hTrace_nonneg : ∀ᵐ x ∂μBdry, 0 ≤ hTrace x
  hTrace_int : MeasureTheory.Integrable hTrace μBdry
  hwall_eq : d.wallH = ∫ x, hTrace x ∂μBdry
  hqn_int : MeasureTheory.Integrable qnTrace μBdry
  hprod_int : MeasureTheory.Integrable (fun x => hTrace x * qnTrace x) μBdry
  -- Gibbs pinning margin δ_pin = β_w + q_C · n ≥ 0 a.e. on ∂D_0:
  hδ_pin : ∀ᵐ x ∂μBdry, 0 ≤ (-Real.cos d.θw) + qnTrace x
  -- Divergence of q_C = -Δp/γ integrated over D_0:
  hdiv_qC : ∫ x, qnTrace x ∂μBdry = -(d.Δp / d.γ) * (d.μD0 Set.univ).toReal
  -- Singular pairing bound |q_C · ν_s| < 1:
  hsing_le : singPairing ≤ d.Ds_h
  hsing_strict : 0 < d.Ds_h → singPairing < d.Ds_h
  -- Published input (Anzellotti 1983 BV Gauss-Green pairing for (h - h_C) q_C):
  h_anzellotti :
    -(d.Δp / d.γ) * (∫ x, (d.h x - hC x) ∂d.μD0) =
      (∫ x, hTrace x * qnTrace x ∂μBdry) -
      (∫ x, inner ℝ ((1 / Real.sqrt (1 + ‖gradHC x‖ ^ 2)) • gradHC x) (d.gradH x - gradHC x) ∂d.μD0) -
      singPairing

/-- 1D Beltrami energy functional `J_1D[a]` (Eq. (14), `eq:thm2c_1d`). -/
noncomputable def J1D (γ Δp βb H : ℝ) (Φ : ℝ → ℝ) (a a' : ℝ → ℝ) (aH : ℝ) : ℝ :=
  γ * (∫ s in (0 : ℝ)..H, (Real.sqrt ((a' s) ^ 2 + (Φ (a s)) ^ 2) + a' s)) -
    Δp * (∫ s in (0 : ℝ)..H, a s) - γ * (1 - βb) * aH

/-! ## Theorem 3: 3D Sessile-Drop Equipartition and All-Bond-Number Bounds -/

/-- Grand-canonical energy along vertical scaling `Φ_λ(x, y, z) = (x, y, λ z)` for a sessile drop. -/
noncomputable def sessileGVert (γ p0 V W_wet Ugrav : ℝ)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaVertScale μM νE lam - γ * W_wet + lam ^ 2 * Ugrav - lam * (p0 * V)

/-- Grand-canonical energy along horizontal dilation `Ψ_λ(x, y, z) = (λ x, λ y, z)` for a sessile drop. -/
noncomputable def sessileGHoriz (γ p0 V θY A0 Ugrav : ℝ)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaHorizScale μM νE lam - lam ^ 2 * (γ * Real.cos θY * A0) +
    lam ^ 2 * Ugrav - lam ^ 2 * (p0 * V)

/-- Exact 3D Winterbottom constant `c_cap(θ_Y) = (9 π (2 - 3 cos θ_Y + cos³ θ_Y))^(1/3)`. -/
noncomputable def winterbottomConst (θY : ℝ) : ℝ :=
  (9 * Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3)) ^ ((1 : ℝ) / 3)

/-- Langmuir--de Gennes asymptotic puddle thickness `h_∞ = 2 √(γ / (Δρ g)) sin(θ_Y / 2)`. -/
noncomputable def puddleThickness (γ drho_g θY : ℝ) : ℝ :=
  2 * Real.sqrt (γ / drho_g) * Real.sin (θY / 2)

/-- Volume-based Bond number `Bo = Δρ g V^(2/3) / γ`. -/
noncomputable def bondNumber (γ drho_g V : ℝ) : ℝ :=
  drho_g * V ^ ((2 : ℝ) / 3) / γ

/-- Puddle energy lower bound `F_pud = √(2 γ Δρ g (1 - cos θ_Y)) V`. -/
noncomputable def puddleEnergy (γ drho_g θY V : ℝ) : ℝ :=
  Real.sqrt (2 * γ * drho_g * (1 - Real.cos θY)) * V

/-- Equilibrium 3D sessile drop on `{z = 0}` under vertical scaling stationarity (Theorem 3A).
    Published input (`EXT-2`, Finn 1986 / Maggi 2012 / Alberti--DeSimone 2011):
    `h_vert_stat` is first-variation stationarity `d/dλ|_{λ=1} G_{p_0}(Φ_λ(E)) = 0`. -/
structure SessileDrop where
  γ : ℝ
  p0 : ℝ
  V : ℝ
  A0 : ℝ
  W_wet : ℝ
  Ugrav : ℝ
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  hγ : 0 < γ
  hV : 0 < V
  hA0 : 0 ≤ A0
  hUgrav : 0 ≤ Ugrav
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  h_vert_stat : deriv (sessileGVert γ p0 V W_wet Ugrav μM νE) 1 = 0

/-- Homogeneous free-contact-line 3D sessile equilibrium on `{z = 0}` (Theorem 3B).
    Published input (`EXT-2`, Finn 1986 / Maggi 2012):
    `h_horiz_stat` is first-variation stationarity `d/dλ|_{λ=1} G_{p_0}(Ψ_λ(E)) = 0`. -/
structure HomogeneousSessileDrop extends SessileDrop where
  θY : ℝ
  hθ0 : 0 < θY
  hθpi : θY < Real.pi
  hW_wet : W_wet = Real.cos θY * A0
  h_horiz_stat : deriv (sessileGHoriz γ p0 V θY A0 Ugrav μM νE) 1 = 0

/-- Global energy minimizer of a sessile drop at volume `V > 0` and gravity `drho_g > 0`
    (Theorem 3B energy sandwich & `Bo → ∞` asymptotics).
    Published inputs:
    - `EXT-8` (Winterbottom 1967 / Maggi 2012): `F_cap ≥ γ c_cap(θ_Y) V^(2/3)`.
    - Vertical fiber rearrangement + Cauchy--Schwarz: `U_grav ≥ drho_g V² / (2 A_proj)`.
    - Vertical slicing: `F_cap ≥ γ (1 - cos θ_Y) A_proj`. -/
structure GlobalSessileMinimizer where
  γ : ℝ
  drho_g : ℝ
  θY : ℝ
  V : ℝ
  Fcap_val : ℝ
  Ugrav_val : ℝ
  A_proj : ℝ
  F_cap_trial : ℝ
  hγ : 0 < γ
  hg : 0 < drho_g
  hθ0 : 0 < θY
  hθpi : θY < Real.pi
  hV : 0 < V
  hA_proj : 0 < A_proj
  hUgrav : 0 ≤ Ugrav_val
  h_winterbottom : γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) ≤ Fcap_val
  h_slicing : γ * (1 - Real.cos θY) * A_proj ≤ Fcap_val
  h_fiber : drho_g * V ^ 2 / (2 * A_proj) ≤ Ugrav_val
  h_le_cap : Fcap_val + Ugrav_val ≤ F_cap_trial
  h_le_cyl : Fcap_val + Ugrav_val ≤
    puddleEnergy γ drho_g θY V +
      2 * Real.pi * γ * Real.sqrt (V / (Real.pi * puddleThickness γ drho_g θY)) *
        puddleThickness γ drho_g θY

/-! ## Theorem 4: 3D Pendant-Drop Stability--Virial Duality and Strict Tate Improvement -/

/-- Grand-canonical energy along vertical scaling for a pendant drop (`U_grav = -U_p ≤ 0`). -/
noncomputable def pendantGVert (γ p0 V W_wet Up : ℝ)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaVertScale μM νE lam - γ * W_wet - lam ^ 2 * Up - lam * (p0 * V)

/-- Grand-canonical energy along horizontal dilation for a homogeneous free-CL pendant drop. -/
noncomputable def pendantGHoriz (γ p0 V θY A0 Up : ℝ)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaHorizScale μM νE lam - lam ^ 2 * (γ * Real.cos θY * A0) -
    lam ^ 2 * Up - lam ^ 2 * (p0 * V)

/-- Equilibrium 3D pendant drop hanging from `{z = 0}` into `{z < 0}` (Theorem 4A).
    Published inputs:
    - `EXT-1` (3D divergence theorem on `e_z` and `(0,0,z²)`): vertical force balance
      `drho_g V = γ S_Γ - p_0 A_0`, footprint projection `∫_M (-ν_z) dμ_M = A_0`, and
      `∫_M (-ν_z) z² dμ_M = 2 V h̄`.
    - `EXT-2` (first-variation vertical scaling): `deriv (pendantGVert ...) 1 = 0`.
    - `EXT-3` (second-variation Dirichlet Jacobi stability, Sternberg--Zumbrun 1998 / Ros--Souam 1997):
      `δ²G_{p_0}[z] = γ ∫_M ((1 - ν_z²) - |A_M|² z²) + drho_g ∫_M ν_z z² ≥ 0`. -/
structure PendantDrop where
  γ : ℝ
  drho_g : ℝ
  p0 : ℝ
  V : ℝ
  A0 : ℝ
  P0 : ℝ
  W_wet : ℝ
  hBar : ℝ
  S_Gamma : ℝ
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  A_M_sq : Vec3 → ℝ
  hγ : 0 < γ
  hg : 0 ≤ drho_g
  hV : 0 < V
  hA0 : 0 < A0
  hP0 : 0 < P0
  hhBar : 0 < hBar
  hM_pos : 0 < surfaceArea μM
  hS_le : S_Gamma ≤ P0
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  hA_sq_int : MeasureTheory.Integrable (fun x => A_M_sq x * (vZ x) ^ 2) μM
  hQ_pos : 0 < ∫ x, A_M_sq x * (vZ x) ^ 2 ∂μM
  -- EXT-1:
  h_tate_bal : drho_g * V = γ * S_Gamma - p0 * A0
  h_proj_A0 : ∫ x, (-vZ (νE x)) ∂μM = A0
  h_div_z2 : ∫ x, (-vZ (νE x)) * (vZ x) ^ 2 ∂μM = 2 * V * hBar
  -- EXT-2:
  h_vert_stat : deriv (pendantGVert γ p0 V W_wet (drho_g * V * hBar) μM νE) 1 = 0
  -- EXT-3 (Dirichlet pressure stability tested on φ = z ∈ H_0^1(M)):
  h_jacobi_z :
    0 ≤ γ * (normalPerpSqIntegral μM νE - ∫ x, A_M_sq x * (vZ x) ^ 2 ∂μM) +
      drho_g * ∫ x, vZ (νE x) * (vZ x) ^ 2 ∂μM

/-- Homogeneous free-contact-line 3D pendant equilibrium (Theorem 4B; does NOT assume
    Dirichlet pressure stability so it covers both pressure-stable and general hydrophobic drops). -/
structure HomogeneousPendantDrop where
  γ : ℝ
  drho_g : ℝ
  θY : ℝ
  p0 : ℝ
  V : ℝ
  A0 : ℝ
  P0 : ℝ
  Up : ℝ
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  hγ : 0 < γ
  hg : 0 ≤ drho_g
  hθ0 : 0 < θY
  hθpi : θY < Real.pi
  hV : 0 < V
  hA0 : 0 < A0
  hP0 : 0 < P0
  hUp : 0 ≤ Up
  hM_pos : 0 < surfaceArea μM
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  h_proj_A0 : ∫ x, (-vZ (νE x)) ∂μM = A0
  h_tate_bal : drho_g * V = γ * Real.sin θY * P0 - p0 * A0
  h_vert_stat : deriv (pendantGVert γ p0 V (Real.cos θY * A0) Up μM νE) 1 = 0
  h_horiz_stat : deriv (pendantGHoriz γ p0 V θY A0 Up μM νE) 1 = 0

/-- Single-global-volume-constraint Dirichlet stability data for a 3D pendant drop (Theorem 4C, Eqs. (26)--(27)).
    Published inputs (`EXT-1`, `EXT-3`):
    - `E`: the 3D drop domain `E ⊂ {z < 0}`.
    - `isAdmissibleH01`: the `H_0^1(M)` subspace of boundary-vanishing normal variations
      (restricting `h_stab` to admissible mean-zero `H_0^1(M)` tests, never arbitrary functions).
    - `h_pinch_grad`: surface gradient identity `|∇_M(z(z-c))|² = (2z - c)² (1 - ν_z²)`.
    - `h_div_pinch`, `h_div_tilt`: 3D divergence theorem (`EXT-1`, Step 4.4) converting the surface
      gravity integrals `∫_M ν_z z²(z-c)²` and `∫_M ν_z r_⊥² z²` to the actual Lebesgue volume
      integrals `∫_E 2 z (z - c)(2 z - c) dV` and `-2 ∫_E r_⊥² |z| dV`. -/
structure VolumeConstrainedPendant where
  γ : ℝ
  drho_g : ℝ
  E : Set Vec3
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  A_M_sq : Vec3 → ℝ
  hγ : 0 < γ
  hg : 0 ≤ drho_g
  hE_meas : MeasureTheory.NullMeasurableSet E MeasureTheory.volume
  hfin : MeasureTheory.IsFiniteMeasure μM
  hz_int : MeasureTheory.Integrable (fun x => vZ x) μM
  hz2_int : MeasureTheory.Integrable (fun x => (vZ x) ^ 2) μM
  hxz_int : MeasureTheory.Integrable (fun x => x 0 * vZ x) μM
  hyz_int : MeasureTheory.Integrable (fun x => x 1 * vZ x) μM
  hz_neg : ∫ x, vZ x ∂μM < 0
  hz2_pos : 0 < ∫ x, (vZ x) ^ 2 ∂μM
  isAdmissibleH01 : (Vec3 → ℝ) → Prop
  gradSq : (Vec3 → ℝ) → Vec3 → ℝ
  -- The explicit boundary-vanishing H_0^1(M) test functions belong to the admissible subspace:
  hadm_pinch : ∀ c : ℝ, isAdmissibleH01 (fun p => vZ p * (vZ p - c))
  hadm_x : ∀ xBar : ℝ, isAdmissibleH01 (fun p => (p 0 - xBar) * vZ p)
  hadm_y : ∀ yBar : ℝ, isAdmissibleH01 (fun p => (p 1 - yBar) * vZ p)
  -- Integrability of curvature, gradient, and 3D volume integrands (excluding Bochner default 0):
  h_curv_int : ∀ φ : Vec3 → ℝ, isAdmissibleH01 φ →
    MeasureTheory.Integrable (fun x => A_M_sq x * (φ x) ^ 2) μM
  h_grad_int : ∀ φ : Vec3 → ℝ, isAdmissibleH01 φ → MeasureTheory.Integrable (gradSq φ) μM
  h_grav_int : ∀ φ : Vec3 → ℝ, isAdmissibleH01 φ →
    MeasureTheory.Integrable (fun x => vZ (νE x) * (φ x) ^ 2) μM
  h_pinch_rhs_int : ∀ c : ℝ,
    MeasureTheory.Integrable (fun x => (2 * vZ x - c) ^ 2 * (1 - (vZ (νE x)) ^ 2)) μM
  h_vol_pinch_int : ∀ c : ℝ,
    MeasureTheory.IntegrableOn (fun x => 2 * vZ x * (vZ x - c) * (2 * vZ x - c)) E
  h_vol_tilt_int : ∀ xBar yBar : ℝ,
    MeasureTheory.IntegrableOn (fun x => ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * |vZ x|) E
  -- Surface gradient identity for φ_pinch = z(z - c):
  h_pinch_grad : ∀ c : ℝ,
    (∫ x, gradSq (fun p => vZ p * (vZ p - c)) x ∂μM) =
      ∫ x, (2 * vZ x - c) ^ 2 * (1 - (vZ (νE x)) ^ 2) ∂μM
  -- 3D divergence theorem on E ⊂ {z < 0} for (0,0,z²(z-c)²) and (0,0,r_⊥² z²) (Step 4.4, EXT-1):
  h_div_pinch : ∀ c : ℝ,
    (∫ x, vZ (νE x) * (vZ x * (vZ x - c)) ^ 2 ∂μM) =
      ∫ x in E, 2 * vZ x * (vZ x - c) * (2 * vZ x - c)
  h_div_tilt : ∀ xBar yBar : ℝ,
    (∫ x, vZ (νE x) * ((x 0 - xBar) * vZ x) ^ 2 ∂μM) +
      (∫ x, vZ (νE x) * ((x 1 - yBar) * vZ x) ^ 2 ∂μM) =
      -2 * ∫ x in E, ((x 0 - xBar) ^ 2 + (x 1 - yBar) ^ 2) * |vZ x|
  -- Volume-constrained second variation δ²F[φ] ≥ 0 for admissible φ ∈ H_0^1(M) with ∫ φ = 0:
  h_stab : ∀ φ : Vec3 → ℝ,
    isAdmissibleH01 φ →
    (∫ x, φ x ∂μM = 0) →
    0 ≤ γ * ((∫ x, gradSq φ x ∂μM) - ∫ x, A_M_sq x * (φ x) ^ 2 ∂μM) +
      drho_g * ∫ x, vZ (νE x) * (φ x) ^ 2 ∂μM

/-! ## Theorem 5: Capillary Bridges, Rayleigh Ceilings, Furmidge Pinning & Homogenization -/

/-- Gravity-included 3D capillary bridge between `{z = 0}` and `{z = H}` (Theorem 5A).
    Published inputs (`EXT-1`, `EXT-2`): vertical and horizontal bridge virials from
    surface divergence on `(0,0,z)` and `(x,y,0)` plus weight balance `F_top - F_bot = Δρ g V`. -/
structure CapillaryBridge where
  γ : ℝ
  drho_g : ℝ
  p0 : ℝ
  H : ℝ
  V : ℝ
  zBar : ℝ
  B0 : ℝ
  BH : ℝ
  F_top : ℝ
  F_bot : ℝ
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  hγ : 0 < γ
  hg : 0 ≤ drho_g
  hH : 0 < H
  hV : 0 < V
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  h_bal : F_top - F_bot = drho_g * V
  h_vert_virial : H * F_top = γ * normalPerpSqIntegral μM νE + 2 * (drho_g * V * zBar) - p0 * V
  h_horiz_virial : 2 * p0 * V - 2 * (drho_g * V * zBar) =
    γ * (surfaceArea μM + normalZSqIntegral μM νE) - 2 * (B0 + BH)

/-- Zero-gravity 3D capillary bridge with Dirichlet single-global-volume-constraint stability
    and first two orthonormal Dirichlet eigenfunctions `u_1, u_2` of `-Δ_M` (Theorem 5B, Eq. (29), `eq:thm5b`).
    Published input (`EXT-3`, Vogel 1987 / Ros--Souam 1997): spectral Rayleigh quotient
    `∫_M |∇_M(c_1 u_1 + c_2 u_2)|² = c_1² λ_1 + c_2² λ_2`, `L^2` orthonormality
    `∫_M (c_1 u_1 + c_2 u_2)² = c_1² + c_2²`, and integral stability
    `∫_M (κ_1² + κ_2²) φ² ≤ c_1² λ_1 + c_2² λ_2` for mean-zero `φ = c_1 u_1 + c_2 u_2`. -/
structure BridgeDirichletStability where
  γ : ℝ
  p0 : ℝ
  Mset : Set Vec3
  μM : MeasureTheory.Measure Vec3
  κ1 : Vec3 → ℝ
  κ2 : Vec3 → ℝ
  lam1 : ℝ
  lam2 : ℝ
  u1 : Vec3 → ℝ
  u2 : Vec3 → ℝ
  hγ : 0 < γ
  hfin : MeasureTheory.IsFiniteMeasure μM
  hM_pos : 0 < surfaceArea μM
  hM_ne : Mset.Nonempty
  hM_supp : ∀ᵐ x ∂μM, x ∈ Mset
  hYL : ∀ x ∈ Mset, κ1 x + κ2 x = p0 / γ
  hlam_le : lam1 ≤ lam2
  hu1_int : MeasureTheory.Integrable u1 μM
  hu2_int : MeasureTheory.Integrable u2 μM
  h_l2_int : ∀ c1 c2 : ℝ, MeasureTheory.Integrable (fun x => (c1 * u1 x + c2 * u2 x) ^ 2) μM
  h_curv_int : ∀ c1 c2 : ℝ,
    MeasureTheory.Integrable (fun x => ((κ1 x) ^ 2 + (κ2 x) ^ 2) * (c1 * u1 x + c2 * u2 x) ^ 2) μM
  h_l2_norm : ∀ c1 c2 : ℝ, (∫ x, (c1 * u1 x + c2 * u2 x) ^ 2 ∂μM) = c1 ^ 2 + c2 ^ 2
  h_dir_stab : ∀ c1 c2 : ℝ,
    (∫ x, (c1 * u1 x + c2 * u2 x) ∂μM = 0) →
    (∫ x, ((κ1 x) ^ 2 + (κ2 x) ^ 2) * (c1 * u1 x + c2 * u2 x) ^ 2 ∂μM) ≤
      c1 ^ 2 * lam1 + c2 ^ 2 * lam2

/-- Zero-gravity 3D capillary bridge with boundary-free neutral-plate Neumann single-global-volume
    stability (Theorem 5B, Eq. (30), `eq:thm5b_neu`).
    Published input (`EXT-3`, Vogel 1987 / Ros--Souam 1997): vanishing Robin boundary terms for
    `C^1` adhesion with `θ_Y = π/2` and `∂_{n_W}(-cos θ_Y) = 0`, so `φ = cos(π z / H) - c` lies in
    the admissible space `isAdmissibleNeumann`, has surface gradient squared
    `|∇_M(cos(π z/H) - c)|² = (π/H)² sin²(π z/H)(1 - ν_z²)`, and obeys volume-constrained Neumann
    stability `∫_M |A_M|² φ² ≤ ∫_M |∇_M φ|²` for every mean-zero admissible `φ`. -/
structure BridgeNeumannStability where
  H : ℝ
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  A_M_sq : Vec3 → ℝ
  hH : 0 < H
  hfin : MeasureTheory.IsFiniteMeasure μM
  hM_pos : 0 < surfaceArea μM
  hcos_int : MeasureTheory.Integrable (fun x => Real.cos (Real.pi * vZ x / H)) μM
  isAdmissibleNeumann : (Vec3 → ℝ) → Prop
  gradSq : (Vec3 → ℝ) → Vec3 → ℝ
  hadm_cos : ∀ c : ℝ, isAdmissibleNeumann (fun x => Real.cos (Real.pi * vZ x / H) - c)
  h_curv_int : ∀ c : ℝ,
    MeasureTheory.Integrable (fun x => A_M_sq x * (Real.cos (Real.pi * vZ x / H) - c) ^ 2) μM
  h_grad_int : ∀ c : ℝ,
    MeasureTheory.Integrable (gradSq (fun p => Real.cos (Real.pi * vZ p / H) - c)) μM
  h_sin_int :
    MeasureTheory.Integrable (fun x => (Real.sin (Real.pi * vZ x / H)) ^ 2 * (1 - (vZ (νE x)) ^ 2)) μM
  h_cos_grad : ∀ c : ℝ,
    (∫ x, gradSq (fun p => Real.cos (Real.pi * vZ p / H) - c) x ∂μM) =
      (Real.pi / H) ^ 2 *
        ∫ x, (Real.sin (Real.pi * vZ x / H)) ^ 2 * (1 - (vZ (νE x)) ^ 2) ∂μM
  h_neu_stab : ∀ φ : Vec3 → ℝ,
    isAdmissibleNeumann φ →
    (∫ x, φ x ∂μM = 0) →
    (∫ x, A_M_sq x * (φ x) ^ 2 ∂μM) ≤ ∫ x, gradSq φ x ∂μM

/-- Dimensionless concave parabola `u_B(ξ) = sin θ_R (1/2 - ξ) - sin θ_A (1/2 + ξ) + (B/2)(1/4 - ξ²)`
    governing the 2D narrow-stripe rivulet escape in Theorem 5C. -/
noncomputable def rivuletSlope (θR θA B ξ : ℝ) : ℝ :=
  Real.sin θR * (1 / 2 - ξ) - Real.sin θA * (1 / 2 + ξ) + (B / 2) * (1 / 4 - ξ ^ 2)

/-- Height-closure integral `I(B) = ∫_{-1/2}^{1/2} u_B(ξ) / √(1 - u_B(ξ)²) dξ` for the
    2D narrow-stripe rivulet in Theorem 5C. -/
noncomputable def rivuletClosureIntegral (θR θA B : ℝ) : ℝ :=
  ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    rivuletSlope θR θA B ξ / Real.sqrt (1 - (rivuletSlope θR θA B ξ) ^ 2)

/-- Explicit closed-form upper threshold `B_max` for the 2D narrow-stripe rivulet closure integral
    in Theorem 5C (used for `0 < θ_R < θ_A < π/2`). -/
noncomputable def rivuletBMax (θR θA : ℝ) : ℝ :=
  2 * ((2 - (Real.sin θR - Real.sin θA)) +
    Real.sqrt ((2 - (Real.sin θR - Real.sin θA)) ^ 2 - (Real.sin θR + Real.sin θA) ^ 2))

/-- Non-asymptotic finite-drop `Y`-periodic chemical homogenization data (Theorem 5D, Eq. (32), `eq:thm5d`).
    Published inputs (`EXT-9`): Calderón--Zygmund periodic Poisson field `w ∈ L^∞(Y; ℝ²)` solving
    `div w = cos θ_Y - cos θ_CB` and 2D Gauss--Green on bounded finite-perimeter footprint `W`. -/
structure PeriodicHomogenizationData where
  γ : ℝ
  freeArea : ℝ
  Ugrav : ℝ
  cosθ_CB : ℝ
  μW : MeasureTheory.Measure Vec2
  μBdryW : MeasureTheory.Measure Vec2
  cosθ_Y : Vec2 → ℝ
  wField : Vec2 → Vec2
  nOut : Vec2 → Vec2
  wInf : ℝ
  hγ : 0 < γ
  hwInf : 0 ≤ wInf
  hfinW : MeasureTheory.IsFiniteMeasure μW
  hfinBdry : MeasureTheory.IsFiniteMeasure μBdryW
  hcos_int : MeasureTheory.Integrable cosθ_Y μW
  hflux_meas : MeasureTheory.AEStronglyMeasurable (fun s => inner ℝ (wField s) (nOut s)) μBdryW
  hw_bound : ∀ᵐ s ∂μBdryW, ‖wField s‖ ≤ wInf
  hn_unit : ∀ᵐ s ∂μBdryW, ‖nOut s‖ = 1
  -- Published input EXT-9 (2D Gauss-Green on W for div w = cos θ_Y - cos θ_CB):
  h_gauss_green :
    (∫ x, (cosθ_Y x - cosθ_CB) ∂μW) = ∫ s, inner ℝ (wField s) (nOut s) ∂μBdryW

/-- Capillary + gravitational free energy `F(E)` on a chemically patterned flat plate. -/
noncomputable def patternedEnergy (d : PeriodicHomogenizationData) : ℝ :=
  d.γ * (d.freeArea - ∫ x, d.cosθ_Y x ∂d.μW) + d.Ugrav

/-- Homogenized Cassie--Baxter energy `F_CB(E)` on the same drop `E`. -/
noncomputable def homogenizedCBEnergy (d : PeriodicHomogenizationData) : ℝ :=
  d.γ * (d.freeArea - d.cosθ_CB * (d.μW Set.univ).toReal) + d.Ugrav

end CapillaryWetting

end
