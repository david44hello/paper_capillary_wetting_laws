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

open MeasureTheory

namespace CapillaryWetting.Paper

/-- **Theorem 1(1A) (Overhang Necessity, Eq. (6), `eq:thm1a`).**
    Hypotheses: `eq : OverhangEquilibrium` (packaging the substrate `SigmaS`, Young-angle upper
    trace `θY_plus ∈ (0, π)`, overhang bound `ψ_plus ∈ [0, π]`, surface tension `γ > 0`, and
    the three-case attained-maximum location `MaxLocationData` from Hopf/Gibbs/Clarke inputs)
    together with `hp : 0 < eq.p_top`.
    Conclusion: `∃ x ∈ eq.SigmaS, π < θY_plus x + ψ_plus x` and `π < sSup_{x ∈ SigmaS} (θY_plus x + ψ_plus x)`. -/
theorem main_theorem_1A_overhang_necessity (eq : OverhangEquilibrium) (hp : 0 < eq.p_top) :
    (∃ x ∈ eq.SigmaS, Real.pi < eq.θY_plus x + eq.ψ_plus x) ∧
      Real.pi < sSup ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) := by sorry

/-- **Theorem 1(1A) (Zero-Pressure Marginal Case `p_top = 0`).**
    Hypotheses: `eq : OverhangEquilibrium` and `hp0 : eq.p_top = 0` (with strong maximum principle
    reduction to a boundary contact point in `MaxLocationData.interiorM`).
    Conclusion: `∃ x ∈ eq.SigmaS, π ≤ θY_plus x + ψ_plus x` and `π ≤ sSup_{x ∈ SigmaS} (θY_plus x + ψ_plus x)`. -/
theorem main_theorem_1A_zero_pressure (eq : OverhangEquilibrium) (hp0 : eq.p_top = 0) :
    (∃ x ∈ eq.SigmaS, Real.pi ≤ eq.θY_plus x + eq.ψ_plus x) ∧
      Real.pi ≤ sSup ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) := by sorry

/-- **Theorem 1(1A) (Wetting Non-Re-Entrant Impossibility Corollary).**
    Hypotheses: `eq : OverhangEquilibrium` (including `0 ≤ eq.p_top`), wetting substrate
    `∀ x ∈ eq.SigmaS, θY_plus x ≤ π / 2`, and non-re-entrant substrate `∀ x ∈ eq.SigmaS, ψ_plus x ≤ π / 2`.
    Conclusion: `eq.p_top = 0`. -/
theorem main_theorem_1A_wetting_impossibility (eq : OverhangEquilibrium)
    (hwet : ∀ x ∈ eq.SigmaS, eq.θY_plus x ≤ Real.pi / 2)
    (hnonre : ∀ x ∈ eq.SigmaS, eq.ψ_plus x ≤ Real.pi / 2) :
    eq.p_top = 0 := by sorry

/-- **Theorem 1(1A) (Conical-Pore Trigonometric Identity & Sign Equivalence).**
    Hypotheses: `θY ∈ (0, π)`, `ψ ∈ [0, π]`.
    Conclusion: `cos θ_Y (-sin ψ) - sin θ_Y cos ψ = -sin(θ_Y + ψ)` and
    `0 < -sin(θ_Y + ψ) ↔ π < θ_Y + ψ`. -/
theorem main_theorem_1A_conical_pore_sharpness {θY ψ : ℝ}
    (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi) :
    Real.cos θY * (-Real.sin ψ) - Real.sin θY * Real.cos ψ = -Real.sin (θY + ψ) ∧
      (0 < -Real.sin (θY + ψ) ↔ Real.pi < θY + ψ) := by sorry

/-- **Theorem 1(1B) (Universal Horizontal-Projection Ceiling, Eqs. (7)--(8), `eq:thm1b_force`, `eq:thm1b_proj`).**
    Hypotheses: `d : ProjectedForceData` (packaging `γ > 0`, `Δp`, finite contact-line measure `μΓ`,
    a.e. unit tangent `tΓ` and orthogonal conormal `mM`, and global force balance `h_force_bal`).
    Conclusion: Eq. (7) identity, pointwise `|m_M · e_z| ≤ √(1 - (t_Γ · e_z)²)` a.e., integrated
    bound `|Δp A_proj| ≤ γ ∫ dσ_xy`, and pressure bound when `A_proj > 0`. -/
theorem main_theorem_1B_universal_proj_bound (d : ProjectedForceData) :
    d.Δp * signedProjArea d.μM d.νE = d.γ * ∫ s, vZ (d.mM s) ∂d.μΓ ∧
      (∀ᵐ s ∂d.μΓ, |vZ (d.mM s)| ≤ projArcDensity d.tΓ s) ∧
      |d.Δp * signedProjArea d.μM d.νE| ≤ d.γ * ∫ s, projArcDensity d.tΓ s ∂d.μΓ ∧
      (0 < signedProjArea d.μM d.νE →
        d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) * ∫ s, projArcDensity d.tΓ s ∂d.μΓ) := by sorry

/-- **Theorem 1(1B) (Smooth-Facet Local Tier II Pointwise & Integrated Bounds).**
    Hypotheses: `θY ∈ (0, π/2)`, `c > 0`, `u ≥ 0` for pointwise bound; and for integrated bound,
    `d : ProjectedForceData`, `θY : Vec3 → ℝ`, `0 < signedProjArea d.μM d.νE`, integrability of
    `sin(θY) dσ_xy`, and pointwise a.e. Tier II bound `vZ (mM s) ≤ sin(θY s) projArcDensity tΓ s`.
    Conclusion: `c sin θY - u cos θY ≤ sin θY √(c² + u²)` (equality iff `u = 0`) and global
    integrated ceiling `Δp ≤ (γ / A_proj) ∫ sin θ_Y dσ_xy`. -/
theorem main_theorem_1B_tier2_pointwise {θY c u : ℝ}
    (hθ0 : 0 < θY) (hθhalf : θY < Real.pi / 2) (hc : 0 < c) (hu : 0 ≤ u) :
    0 < Real.sqrt (c ^ 2 + u ^ 2) ∧
      c * Real.sin θY - u * Real.cos θY ≤ Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) ∧
      (c * Real.sin θY - u * Real.cos θY = Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) ↔ u = 0) ∧
      (c * Real.sin θY - u * Real.cos θY) / Real.sqrt (c ^ 2 + u ^ 2) ≤ Real.sin θY := by sorry

/-- **Theorem 1(1B) (Smooth-Facet Global Tier II Integrated Pressure Ceiling).**
    Hypotheses: `d : ProjectedForceData`, `θY : Vec3 → ℝ`, positive projected area `hA`,
    integrability `hsin_int`, and a.e. local Tier II traction inequality `htier2`.
    Conclusion: `d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) * ∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ`. -/
theorem main_theorem_1B_tier2_integrated (d : ProjectedForceData) (θY : Vec3 → ℝ)
    (hA : 0 < signedProjArea d.μM d.νE)
    (hsin_int : Integrable (fun s => Real.sin (θY s) * projArcDensity d.tΓ s) d.μΓ)
    (htier2 : ∀ᵐ s ∂d.μΓ, vZ (d.mM s) ≤ Real.sin (θY s) * projArcDensity d.tΓ s) :
    d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) *
      ∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ := by sorry

/-- **Theorem 1(1B) (Smooth-Facet Local Tier III Doubly Re-Entrant Bound & Equality).**
    Hypotheses: `θY ∈ (0, π/2)`, `c ≥ 0`, `v ≥ 0`.
    Conclusion: unnormalized `c sin θY + v cos θY ≤ √(c² + v²)`, and when `c² + v² > 0`,
    normalized bound `≤ 1` with equality iff `c cos θY = v sin θY`. -/
theorem main_theorem_1B_tier3_pointwise {θY c v : ℝ}
    (hθ0 : 0 < θY) (hθhalf : θY < Real.pi / 2) (hc : 0 ≤ c) (hv : 0 ≤ v) :
    c * Real.sin θY + v * Real.cos θY ≤ Real.sqrt (c ^ 2 + v ^ 2) ∧
      (0 < c ^ 2 + v ^ 2 →
        (c * Real.sin θY + v * Real.cos θY) / Real.sqrt (c ^ 2 + v ^ 2) ≤ 1 ∧
        ((c * Real.sin θY + v * Real.cos θY) / Real.sqrt (c ^ 2 + v ^ 2) = 1 ↔
          c * Real.cos θY = v * Real.sin θY)) := by sorry

/-- **Theorem 1(1C) (Compact `SE(3)` Rigid-Transport First-Contact Topology).**
    Hypotheses: `htrans : RigidTransportable U E V_air K` (including `K` compact and nonempty)
    and `hdisj : Disjoint (interior E) V_air`.
    Conclusion: existence of a continuous isometry family `R` inside `U` starting in `interior E`
    and reaching `V_air`, together with an attained first-contact time `t_* ∈ (0, 1]` with
    `R_{t_*}(K) ∩ closure V_air ≠ ∅` and strict disjointness for all `t ∈ [0, t_*)`. -/
theorem main_theorem_1C_first_contact_time {U E V_air K : Set Vec3}
    (htrans : RigidTransportable U E V_air K)
    (hdisj : Disjoint (interior E) V_air) :
    ∃ R : ℝ → (Vec3 ≃ᵢ Vec3),
      Continuous (fun p : ℝ × Vec3 => R p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, R t '' K ⊆ U) ∧
      R 0 '' K ⊆ interior E ∧
      (R 1 '' K ∩ V_air).Nonempty ∧
      ∃ tStar : ℝ, 0 < tStar ∧ tStar ≤ 1 ∧
        (R tStar '' K ∩ closure V_air).Nonempty ∧
        (∀ t ∈ Set.Ico (0 : ℝ) tStar, Disjoint (R t '' K) (closure V_air)) := by sorry

/-- **Theorem 1(1C) (Full Arbitrary-Body Comparison Infimum Chain & Pore-Throat Ceiling, Eq. (9), `eq:thm1c`).**
    Hypotheses: `γ > 0`, `R_L ⊆ interior E`, `R_G ⊆ V_air`, curvature functional `Hmax` with
    `Hmax (closedBall 0 r) = 2 / r` for `r > 0`, first-contact comparison `hbody_comp`, upper
    boundedness of touching ball radii `hbdd`, and positive throat radius `0 < R_throat_inv U R_L R_G`.
    Conclusion: infimum chain over transportable bodies with `0 < Hmax K`:
    `Δp ≤ γ inf_{S_touch} ≤ γ inf_{S_throat} ≤ 2 γ / R_throat` and `Δp ≤ 2 γ / R_touch`. -/
theorem main_theorem_1C_general_body_ceiling {U E V_air R_L R_G : Set Vec3} {γ Δp : ℝ}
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
      Δp ≤ 2 * γ / R_touch U E V_air := by sorry

/-- **Theorem 1(1C) (Concrete Throat Radius and Gibbs Margins on the Unbounded Bevelled-Ridge Plate `S_DR`).**
    Hypotheses: `R_th > 0`, `t > 0`, `0 < β ≤ π/2`, `θY ∈ (0, π)`, `β ≤ θY`.
    Conclusion: exact `R_throat_inv U R_L R_G = R_th` (every ball `0 < a < R_th` passes, no ball
    `a ≥ R_th` passes) and bilateral Gibbs pinning margins `1 + cos θY > 0` and `cos β - cos θY ≥ 0`
    (strict when `β < θY`). -/
theorem main_theorem_1C_bevelled_ridge_sharpness {R_th t β θY : ℝ}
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
      (β < θY → 0 < Real.cos β - Real.cos θY) := by sorry

/-- **Theorem 1(1C) (Weighted Equilibrium Quotient `Δp_eq` Dichotomy).**
    Hypotheses: nonempty admissible competitor family `Adm` with positive volumes `vol a > 0`,
    bounded-above quotients `Q '' Adm`, and pressure `Δp`.
    Conclusion: pointwise equivalence `ΔG_A ≤ 0 ↔ Δp ≤ Q(A)`, strict preference below `Δp_eq`,
    Wenzel dominance above `Δp_eq`, and zero-excess attainment characterization at `Δp = Δp_eq`. -/
theorem main_theorem_1C_weighted_quotient {ι : Type*} (vol Q : ι → ℝ) (Adm : Set ι)
    (hvol : ∀ a ∈ Adm, 0 < vol a) (hne : Adm.Nonempty) (hbdd : BddAbove (Q '' Adm)) (Δp : ℝ) :
    let Δp_eq := sSup (Q '' Adm)
    (∀ a ∈ Adm, (airPocketExcess Δp (vol a) (Q a) ≤ 0 ↔ Δp ≤ Q a) ∧
      (airPocketExcess Δp (vol a) (Q a) < 0 ↔ Δp < Q a)) ∧
    (Δp < Δp_eq → ∃ a ∈ Adm, airPocketExcess Δp (vol a) (Q a) < 0) ∧
    (Δp_eq < Δp → ∀ a ∈ Adm, 0 < airPocketExcess Δp (vol a) (Q a)) ∧
    (Δp = Δp_eq →
      ((∃ a ∈ Adm, airPocketExcess Δp (vol a) (Q a) = 0) ↔ ∃ a ∈ Adm, Q a = Δp_eq)) := by sorry

/-- **Theorem 2(2A) (3D-to-2D BV Vertical Rearrangement Inequality & Rigidity, Eq. (11), `eq:thm2a`).**
    Hypotheses: `d : CylindricalIntrusion` (packaging `γ > 0`, `Δp ≥ 0`, `H > 0`, `θ_w ∈ (0, π]`,
    hydrophobic floor `θ_b ∈ [π/2, π]`, finite cross-section measure `μD0`, Vol'pert slicing and
    multiplicity-weighted projection inequality `hproj_perim` from Eq. (33)).
    Conclusion: `ΔG(E*) ≤ ΔG(E)` and equality rigidity `mSlice = 1` a.e. on `{h < H}`. -/
theorem main_theorem_2A_vertical_rearrangement (d : CylindricalIntrusion) :
    deltaGRearranged d ≤ deltaG d ∧
      (deltaG d = deltaGRearranged d →
        ∀ᵐ x ∂d.μD0, d.h x < d.H → d.mSlice x = 1) := by sorry

/-- **Theorem 2(2A) (Two-Wedge Disjointness & Negative Scalar Energy-Difference Expression).**
    Hypotheses: hydrophilic floor `θ_b ∈ [0, π/2)`, `L > 0`, `t > 0`.
    Conclusion: disjointness of the two wedges in `twoWedgeSet L H t` when `2 t L < H`, exact
    rationalized identity for the normalized energy-difference coefficient (prefactor `γ L` removed),
    strict negativity for `t > 3 / (4 cos θ_b)`, and explicit numerical witness `2√2 - √5 - 1 < 0`. -/
theorem main_theorem_2A_two_wedge_counterexample {θb L H t : ℝ}
    (hθb0 : 0 ≤ θb) (hθbh : θb < Real.pi / 2) (hL : 0 < L) (ht : 0 < t) :
    (2 * t * L < H → ∀ x : Vec3, x ∈ twoWedgeSet L H t →
      ¬((-t * x 0 < x 2 ∧ x 2 < 0) ∧ (-H < x 2 ∧ x 2 < -H + t * x 0))) ∧
    (2 * Real.sqrt (1 + t ^ 2) - Real.sqrt (1 + 4 * t ^ 2) - Real.cos θb =
      3 / (2 * Real.sqrt (1 + t ^ 2) + Real.sqrt (1 + 4 * t ^ 2)) - Real.cos θb) ∧
    (3 / (4 * Real.cos θb) < t →
      2 * Real.sqrt (1 + t ^ 2) - Real.sqrt (1 + 4 * t ^ 2) - Real.cos θb < 0) ∧
    (2 * Real.sqrt 2 - Real.sqrt 5 - 1 < 0) := by sorry

/-- **Theorem 2(2B) (Exact Bregman Calibration, Floor-Free Uniqueness & `κ_C` Bound, Eqs. (12)--(13)).**
    Hypotheses: `d : CylindricalIntrusion` and `bc : BregmanCalibrationData d` (packaging hydrophobic
    sidewalls `θ_w ∈ (π/2, π]`, regular pinned equilibrium `h_C` with `d_max < H`, Gibbs margin
    `δ_pin ≥ 0`, and Anzellotti BV Gauss--Green pairing).
    Conclusion: exact Eq. (12) rearranged identity and 3D lower bound, nonnegativity of `B_{h_C}`
    and boundary pinning integral, exact boundary-margin integral identity, floor-free equal-energy
    uniqueness conditions (`floorArea d = 0` and `deltaG d = J_hC` imply `∇h = ∇h_C` a.e.,
    `D^s h = 0`, `δ_pin h = 0` a.e., `mSlice = 1` a.e. on `{h < H}`), and Eq. (13) global
    `κ_C = (2(1 + M_C²)^(3/2))⁻¹` area lower bound (both AC and full AC + singular `d.Ds_h`
    under `bc.singPairing ≤ (M_C / √(1 + M_C²)) d.Ds_h`) whenever `0 ≤ M_C`, `‖∇h_C‖ ≤ M_C` a.e.,
    and `√(1 + ‖∇h - ∇h_C‖²) - 1` is integrable. -/
theorem main_theorem_2B_bregman_calibration (d : CylindricalIntrusion)
    (bc : BregmanCalibrationData d) :
    let βw := -Real.cos d.θw
    let βb := -Real.cos d.θb
    let J_hC := Jfunc d.γ d.Δp βw d.μD0 bc.hC bc.gradHC 0 0
    let B_total := (∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0) + (d.Ds_h - bc.singPairing)
    let pinInt := ∫ x, (βw + bc.qnTrace x) * bc.hTrace x ∂bc.μBdry
    (deltaGRearranged d - J_hC =
      d.γ * B_total + d.γ * pinInt - d.γ * (1 - βb) * floorArea d) ∧
    (d.γ * B_total + d.γ * pinInt - d.γ * (1 - βb) * floorArea d ≤ deltaG d - J_hC) ∧
    (0 ≤ B_total ∧ 0 ≤ pinInt) ∧
    ((∫ x, (βw + bc.qnTrace x) ∂bc.μBdry) =
      (d.γ * βw * (bc.μBdry Set.univ).toReal / (d.μD0 Set.univ).toReal - d.Δp) *
        (d.μD0 Set.univ).toReal / d.γ ∨ (d.μD0 Set.univ).toReal = 0) ∧
    (floorArea d = 0 → deltaG d = J_hC →
      (∀ᵐ x ∂d.μD0, d.gradH x = bc.gradHC x) ∧
      d.Ds_h = 0 ∧
      (∀ᵐ x ∂bc.μBdry, (βw + bc.qnTrace x) * bc.hTrace x = 0) ∧
      (∀ᵐ x ∂d.μD0, d.h x < d.H → d.mSlice x = 1)) ∧
    (∀ M_C : ℝ, 0 ≤ M_C → (∀ᵐ x ∂d.μD0, ‖bc.gradHC x‖ ≤ M_C) →
      Integrable (fun x => Real.sqrt (1 + ‖d.gradH x - bc.gradHC x‖ ^ 2) - 1) d.μD0 →
      (2 * (1 + M_C ^ 2) ^ ((3 : ℝ) / 2))⁻¹ *
        (∫ x, (Real.sqrt (1 + ‖d.gradH x - bc.gradHC x‖ ^ 2) - 1) ∂d.μD0) ≤
        ∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0 ∧
      (bc.singPairing ≤ (M_C / Real.sqrt (1 + M_C ^ 2)) * d.Ds_h →
        (2 * (1 + M_C ^ 2) ^ ((3 : ℝ) / 2))⁻¹ *
          ((∫ x, (Real.sqrt (1 + ‖d.gradH x - bc.gradHC x‖ ^ 2) - 1) ∂d.μD0) + d.Ds_h) ≤
          B_total)) := by sorry

/-- **Theorem 2(2C) (1D Coarea Beltrami Reduction, Eq. (14), `eq:thm2c_1d`).**
    Hypotheses: `γ > 0`, `H > 0`, `β_w ≥ 0`, nonpositive `a' ≤ 0`, slice bounds `0 ≤ A_ac ≤ -a'`,
    nonnegative `L_ac, L_s, L_w`, isoperimetric slice bound `0 ≤ Φ(a) ≤ L_ac + L_s + β_w L_w`,
    interval integrability `ha_int, hint1, hint2`, and coarea-Jensen lower bound `hcoarea_jensen`.
    Conclusion: `J1D γ Δp βb H Φ a a' aH ≤ ΔG_E`. -/
theorem main_theorem_2C_1D_beltrami_reduction
    {γ Δp βw βb H aH : ℝ} {Φ a a' A_ac L_ac L_s L_w : ℝ → ℝ}
    (hγ : 0 < γ) (hH : 0 < H) (hβw : 0 ≤ βw)
    (ha'_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) H, a' s ≤ 0)
    (hAac_bounds : ∀ s ∈ Set.Icc (0 : ℝ) H, 0 ≤ A_ac s ∧ A_ac s ≤ -a' s)
    (hL_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) H, 0 ≤ L_ac s ∧ 0 ≤ L_s s ∧ 0 ≤ L_w s)
    (hΦ_bounds : ∀ s ∈ Set.Icc (0 : ℝ) H, 0 ≤ Φ (a s) ∧ Φ (a s) ≤ L_ac s + L_s s + βw * L_w s)
    (ha_int : IntervalIntegrable a volume 0 H)
    (hint1 : IntervalIntegrable (fun s => Real.sqrt ((a' s) ^ 2 + (Φ (a s)) ^ 2) + a' s) volume 0 H)
    (hint2 : IntervalIntegrable (fun s => (Real.sqrt ((A_ac s) ^ 2 + (L_ac s) ^ 2) - A_ac s) +
      L_s s + βw * L_w s) volume 0 H)
    {ΔG_E : ℝ}
    (hcoarea_jensen :
      γ * (∫ s in (0 : ℝ)..H, ((Real.sqrt ((A_ac s) ^ 2 + (L_ac s) ^ 2) - A_ac s) +
        L_s s + βw * L_w s)) - Δp * (∫ s in (0 : ℝ)..H, a s) - γ * (1 - βb) * aH ≤ ΔG_E) :
    J1D γ Δp βb H Φ a a' aH ≤ ΔG_E := by sorry

/-- **Theorem 2(2C) (Arbitrary-Reference 1D Beltrami Minimax Floor, Eq. (15), `eq:thm2c_minimax`).**
    Hypotheses: `vC ≤ VU`, continuous volume path `v` on `[0, 1]` from `vC` to `VU`, pointwise
    1D floor `floor1D (v t) ≤ E_path t`, and bounded-above path excess `hbdd_path`.
    Conclusion: for every intermediate volume `v0 ∈ [vC, VU]`, `floor1D v0 - E_C ≤ sup_t (E_path t - E_C)`. -/
theorem main_theorem_2C_minimax_floor {v E_path floor1D : ℝ → ℝ} {vC VU E_C : ℝ}
    (hv_le : vC ≤ VU)
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hv0 : v 0 = vC) (hv1 : v 1 = VU)
    (hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, floor1D (v t) ≤ E_path t)
    (hbdd_path : BddAbove ((fun t => E_path t - E_C) '' Set.Icc 0 1)) :
    ∀ v0 ∈ Set.Icc vC VU,
      floor1D v0 - E_C ≤ sSup ((fun t => E_path t - E_C) '' Set.Icc 0 1) := by sorry

/-- **Theorem 2(2C) (`|D_0|`-Independent Fingering Dominance, Eq. (16), `eq:thm2c_fing`).**
    Hypotheses: `γ, δ_0, c_rel, κ_C > 0`, `β_b ≤ 1`, `a_B ≥ 0`, `pinInt ≥ 0`, radius caps `hρ_2`
    and `hρ_3` (handling both `β_b < 1` and `β_b = 1`), Markov bounds `haB_markov` and `hT_markov`,
    nonpositive `t' ≤ 0`, integrability `ht'_int` and `hsqrt_int`, and coarea Bregman input `hB_ge`.
    Conclusion: `((√2 - 1)/2) κ_C c_rel δ_0 √a_B ≤ B_val`, `2(1 - β_b) a_B ≤ ((√2 - 1)/2) κ_C c_rel δ_0 √a_B`,
    and `(1/2)(γ B_val + γ pinInt) ≤ γ B_val + γ pinInt - γ(1 - β_b) a_B`. -/
theorem main_theorem_2C_fingering_dominance
    {γ δ0 c_rel κ_C βb ρ_star aB B_val pinInt : ℝ} {t' : ℝ → ℝ}
    (hγ : 0 < γ) (hδ0 : 0 < δ0) (hc : 0 < c_rel) (hκ : 0 < κ_C)
    (hβb_le1 : βb ≤ 1) (haB : 0 ≤ aB) (hpin : 0 ≤ pinInt)
    (hρ_2 : ρ_star ≤ c_rel ^ 2 * δ0 ^ 3 / 32)
    (hρ_3 : βb < 1 → ρ_star ≤ ((Real.sqrt 2 - 1) ^ 2 * κ_C ^ 2 * c_rel ^ 2 * δ0 ^ 3) /
      (16 * (1 - βb) ^ 2))
    (haB_markov : aB ≤ ρ_star / δ0)
    (ht'_nonpos : ∀ s ∈ Set.Icc (δ0 / 2) δ0, t' s ≤ 0)
    (ht'_int : IntervalIntegrable t' volume (δ0 / 2) δ0)
    (hsqrt_int : IntervalIntegrable (fun s => Real.sqrt (4 * (t' s) ^ 2 + c_rel ^ 2)) volume (δ0 / 2) δ0)
    (hT_markov : (∫ s in (δ0 / 2)..δ0, (-t' s)) ≤ Real.sqrt (2 * ρ_star / δ0))
    (hB_ge : κ_C * Real.sqrt aB *
      (∫ s in (δ0 / 2)..δ0, (Real.sqrt (4 * (t' s) ^ 2 + c_rel ^ 2) + 2 * t' s)) ≤ B_val) :
    ((Real.sqrt 2 - 1) / 2) * κ_C * c_rel * δ0 * Real.sqrt aB ≤ B_val ∧
      2 * (1 - βb) * aB ≤ ((Real.sqrt 2 - 1) / 2) * κ_C * c_rel * δ0 * Real.sqrt aB ∧
      (1 / 2 : ℝ) * (γ * B_val + γ * pinInt) ≤
        γ * B_val + γ * pinInt - γ * (1 - βb) * aB := by sorry

/-- **Theorem 2(2C) (Single-Path Sphere Crossing Lower Bound `m_star / 2 > 0`).**
    Hypotheses: positive sphere radius `ρ_star > 0` and positive lower bound `m_star > 0`,
    continuous function `dist` on `[0, 1]` from `0` to `≥ ρ_star`, crossing-time dominance `hdom`,
    and lower bound `hsphere_min` at crossing times where `dist t = ρ_star`.
    Conclusion: existence of crossing time `t_star ∈ [0, 1]` with `dist t_star = ρ_star` and
    `ΔG_excess t_star ≥ m_star / 2 > 0`. -/
theorem main_theorem_2C_strict_barrier_positivity
    {ρ_star m_star : ℝ} (hρ_pos : 0 < ρ_star) (hm_pos : 0 < m_star)
    {dist ΔG_excess J_excess : ℝ → ℝ}
    (hdist_cont : ContinuousOn dist (Set.Icc 0 1))
    (hdist0 : dist 0 = 0) (hdist1 : ρ_star ≤ dist 1)
    (hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist t = ρ_star →
      (1 / 2 : ℝ) * J_excess t ≤ ΔG_excess t)
    (hsphere_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist t = ρ_star → m_star ≤ J_excess t) :
    ∃ t_star ∈ Set.Icc (0 : ℝ) 1,
      dist t_star = ρ_star ∧ 0 < m_star / 2 ∧ m_star / 2 ≤ ΔG_excess t_star := by sorry

/-- **Theorem 2(2C) (Uniform Vertical Shift Depinning Identity).**
    Hypotheses: `d : CylindricalIntrusion`, `bc : BregmanCalibrationData d`, shift `Δz`,
    `∇h = ∇h_C` a.e., `D^s h = 0`, `singPairing = 0`, constant trace `hTrace = Δz` a.e.,
    `floorArea d = 0`, and `|D_0| > 0`.
    Conclusion: `B_{h_C}(h) = 0` and exact depinning cost `(Δp_crit_mean - Δp) |D_0| Δz`. -/
theorem main_theorem_2C_uniform_shift_depinning (d : CylindricalIntrusion)
    (bc : BregmanCalibrationData d) (Δz : ℝ)
    (hgrad_eq : ∀ᵐ x ∂d.μD0, d.gradH x = bc.gradHC x)
    (hDs0 : d.Ds_h = 0) (hsing0 : bc.singPairing = 0)
    (htrace_const : ∀ᵐ x ∂bc.μBdry, bc.hTrace x = Δz)
    (haB0 : floorArea d = 0) (hD0_pos : 0 < (d.μD0 Set.univ).toReal) :
    let βw := -Real.cos d.θw
    let Δp_crit_mean := d.γ * βw * (bc.μBdry Set.univ).toReal / (d.μD0 Set.univ).toReal
    (∫ x, bregmanDensity (d.gradH x) (bc.gradHC x) ∂d.μD0) = 0 ∧
      deltaGRearranged d - Jfunc d.γ d.Δp βw d.μD0 bc.hC bc.gradHC 0 0 =
        (Δp_crit_mean - d.Δp) * (d.μD0 Set.univ).toReal * Δz := by sorry

/-- **Theorem 2(2C) (Radial Logarithmic-Dimple Excess-Area Upper Bound).**
    Hypotheses: `δ_0 > 0`, `0 < r_p < 1`.
    Conclusion: `0 < log(1 / r_p)` and radial dimple excess area `≤ π δ_0² / log(1 / r_p)`. -/
theorem main_theorem_2C_log_dimple_upper_bound {δ0 rp : ℝ}
    (hδ0 : 0 < δ0) (hrp0 : 0 < rp) (hrp1 : rp < 1) :
    let L := Real.log (1 / rp)
    0 < L ∧
      (∫ r in rp..(1 : ℝ), (Real.sqrt (1 + (δ0 / (r * L)) ^ 2) - 1) * (2 * Real.pi * r)) ≤
        Real.pi * δ0 ^ 2 / L := by sorry

/-- **Theorem 3(3A) (Substrate-Independent Vertical Virial, Eq. (17), `eq:thm3a`).**
    Hypotheses: `d : SessileDrop` (packaging `γ > 0`, `V > 0`, `A_0 ≥ 0`, `U_grav ≥ 0`, finite
    surface measure `μM`, a.e. unit normal `νE`, and vertical scaling stationarity `h_vert_stat`).
    Conclusion: `p_0 V = γ ∫_M (1 - ν_z²) dμ_M + 2 U_grav`. -/
theorem main_theorem_3A_vertical_virial (d : SessileDrop) :
    d.p0 * d.V = d.γ * normalPerpSqIntegral d.μM d.νE + 2 * d.Ugrav := by sorry

/-- **Theorem 3(3B) (Exact All-Bond-Number Equipartition, Eq. (18), `eq:thm3b`).**
    Hypotheses: `d : HomogeneousSessileDrop` (extending `SessileDrop` with constant `θ_Y ∈ (0, π)`,
    `W_wet = cos θ_Y A_0`, and horizontal scaling stationarity `h_horiz_stat`).
    Conclusion: `p_0 V = 2 γ (I_z - cos θ_Y A_0)`, `U_grav = F_cap - (3/2) γ I_⊥`, and
    `U_grav < F_cap` whenever `I_⊥ > 0`. -/
theorem main_theorem_3B_equipartition (d : HomogeneousSessileDrop) :
    d.p0 * d.V = 2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * d.A0) ∧
      d.Ugrav = Fcap d.γ d.μM d.W_wet - (3 / 2 : ℝ) * d.γ * normalPerpSqIntegral d.μM d.νE ∧
      (0 < normalPerpSqIntegral d.μM d.νE → d.Ugrav < Fcap d.γ d.μM d.W_wet) := by sorry

/-- **Theorem 3(3B) (Zero-Gravity Spherical-Cap Integral & Winterbottom Exact Equality).**
    Hypotheses: arbitrary `γ, R, θY` for the exact cap integral identity; positive volume `hV : 0 < V`;
    and for `g = 0` Winterbottom equality, `γ c_cap(θ_Y) V^(2/3) ≤ F_min ≤ F_cap = γ c_cap(θ_Y) V^(2/3)`.
    Conclusion: exact spherical-cap identity `F_cap = (3/2) γ I_⊥` and exact `g = 0` equality
    `F_min = F_cap = γ c_cap(θ_Y) V^(2/3)`. -/
theorem main_theorem_3B_spherical_cap_and_zero_gravity
    (γ R θY V F_min F_cap : ℝ)
    (hV : 0 < V)
    (h_wb : γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) ≤ F_min)
    (h_le_cap : F_min ≤ F_cap)
    (h_cap_eq : F_cap = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3)) :
    ((3 / 2 : ℝ) * γ * (2 * Real.pi * R ^ 2 * ∫ u in Real.cos θY..(1 : ℝ), (1 - u ^ 2)) =
      γ * (2 * Real.pi * R ^ 2 * (1 - Real.cos θY) -
        Real.cos θY * (Real.pi * R ^ 2 * Real.sin θY ^ 2))) ∧
      F_min = F_cap ∧ F_min = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by sorry

/-- **Theorem 3(3B) (All-Bond-Number Global Energy Sandwich, Eq. (19), `eq:thm3b_sandwich`).**
    Hypotheses: `m : GlobalSessileMinimizer` (packaging `γ, drho_g, V, A_proj > 0`, `θ_Y ∈ (0, π)`,
    `U_grav ≥ 0`, Winterbottom lower bound, vertical slicing, fiber gravity bound, and trial
    comparisons against spherical cap and puddle cylinder).
    Conclusion: `max(γ c_cap(θ_Y) V^(2/3), F_pud) ≤ F(E_min) ≤ min(F(E_cap), F(E_cyl))`. -/
theorem main_theorem_3B_all_bond_sandwich (m : GlobalSessileMinimizer) :
    max (m.γ * winterbottomConst m.θY * m.V ^ ((2 : ℝ) / 3))
        (puddleEnergy m.γ m.drho_g m.θY m.V) ≤ m.Fcap_val + m.Ugrav_val ∧
      m.Fcap_val + m.Ugrav_val ≤
        min m.F_cap_trial
          (puddleEnergy m.γ m.drho_g m.θY m.V +
            2 * Real.pi * m.γ *
              Real.sqrt (m.V / (Real.pi * puddleThickness m.γ m.drho_g m.θY)) *
              puddleThickness m.γ m.drho_g m.θY) := by sorry

/-- **Theorem 3(3B) (High-Bond-Number Equipartition, Puddle Thickness & `Bo^{-3/4}` Sidewall Rate).**
    Hypotheses: `m : GlobalSessileMinimizer`, `ε ≥ 0`, and `F(E_min) ≤ (1 + ε) F_pud`.
    Conclusion: `(√F_cap - √U_grav)² ≤ ε F_pud`, `(1/2)(x + x⁻¹) ≤ 1 + ε`, `(x - 1)² ≤ 2 ε x`
    for `x = h_eff / h_∞`, and exact cylinder sidewall excess ratio `√(2π / sin(θ_Y/2)) Bo^{-3/4}`. -/
theorem main_theorem_3B_high_bond_asymptotics (m : GlobalSessileMinimizer) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hup : m.Fcap_val + m.Ugrav_val ≤ (1 + ε) * puddleEnergy m.γ m.drho_g m.θY m.V) :
    (Real.sqrt m.Fcap_val - Real.sqrt m.Ugrav_val) ^ 2 ≤
        ε * puddleEnergy m.γ m.drho_g m.θY m.V ∧
      (let x := m.V / (puddleThickness m.γ m.drho_g m.θY * m.A_proj)
       (1 / 2 : ℝ) * (x + x⁻¹) ≤ 1 + ε ∧ (x - 1) ^ 2 ≤ 2 * ε * x) ∧
      (let h_inf := puddleThickness m.γ m.drho_g m.θY
       let R := Real.sqrt (m.V / (Real.pi * h_inf))
       (2 * Real.pi * m.γ * R * h_inf) / puddleEnergy m.γ m.drho_g m.θY m.V =
         Real.sqrt (2 * Real.pi / Real.sin (m.θY / 2)) *
           (bondNumber m.γ m.drho_g m.V) ^ (-(3 : ℝ) / 4)) := by sorry

/-- **Theorem 4(4A) (Universal Dirichlet Pressure-Stability Law & Strict Tate Improvement, Eqs. (20)--(22)).**
    Hypotheses: `d : PendantDrop` (packaging `γ, V, A_0, P_0, hBar, |M|, Q > 0`, `drho_g ≥ 0`,
    `S_Gamma ≤ P_0`, divergence identities `EXT-1`, vertical scaling stationarity `EXT-2`, and
    Dirichlet pressure stability tested on `φ = z ∈ H_0^1(M)` `EXT-3`).
    Conclusion: Eq. (20) curvature-gravity ceiling, Eq. (21) `p_0 V ≥ γ Q > 0` (zero ceiling
    suction `p_0 > 0`), and Eq. (22) strict 3D Tate improvement `Δρ g V < γ P_0`. -/
theorem main_theorem_4A_dirichlet_pressure_stability (d : PendantDrop) :
    (2 * d.drho_g * d.V * d.hBar) / d.γ + (∫ x, d.A_M_sq x * (vZ x) ^ 2 ∂d.μM) ≤
        normalPerpSqIntegral d.μM d.νE ∧
      normalPerpSqIntegral d.μM d.νE ≤ surfaceArea d.μM - d.A0 ^ 2 / surfaceArea d.μM ∧
      d.γ * (∫ x, d.A_M_sq x * (vZ x) ^ 2 ∂d.μM) ≤ d.p0 * d.V ∧
      0 < d.p0 ∧
      d.drho_g * d.V ≤
        d.γ * d.S_Gamma - (d.γ * d.A0 / d.V) * (∫ x, d.A_M_sq x * (vZ x) ^ 2 ∂d.μM) ∧
      d.drho_g * d.V < d.γ * d.P0 := by sorry

/-- **Theorem 4(4A) (Zero-Gravity Hemisphere Integral Identity Corresponding to Eq. (21)).**
    Hypotheses: `γ : ℝ`, `R : ℝ`, `hR : R ≠ 0`.
    Conclusion: `(2 γ / R) ((2/3) π R³) = γ (2 π R² ∫_0^1 (2/R²) (R u)² du)`. -/
theorem main_theorem_4A_hemisphere_sharpness (γ R : ℝ) (hR : R ≠ 0) :
    (2 * γ / R) * ((2 / 3 : ℝ) * Real.pi * R ^ 3) =
      γ * (2 * Real.pi * R ^ 2 * ∫ u in (0 : ℝ)..(1 : ℝ), (2 / R ^ 2) * (R * u) ^ 2) := by sorry

/-- **Theorem 4(4B) (Exact 2-to-1 Duality & Hydrophobic Quadratic Ceilings, Eqs. (23)--(25)).**
    Hypotheses: `d : HomogeneousPendantDrop` (homogeneous ceiling `θ_Y ∈ (0, π)` with free contact
    line, vertical & horizontal scaling stationarity, Tate balance, and footprint projection).
    Conclusion: Eq. (23) duality `p_0 V = 2 γ (I_z - cos θ_Y A_0)` and `|U_grav| = (1/2) F_cap - (3/4) p_0 V`,
    equivalence `|U_grav| < (1/2) F_cap ↔ p_0 > 0`, hydrophobic strict positivity for `θ_Y ≥ π/2`,
    and Eqs. (24)--(25) quadratic volume and `A_0 / P_0` ceilings for `θ_Y ≥ π/2` and `drho_g > 0`. -/
theorem main_theorem_4B_duality_and_hydrophobic_ceilings (d : HomogeneousPendantDrop) :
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
          d.V < lc2 * Real.sin d.θY * d.P0) := by sorry

/-- **Theorem 4(4C) (Single-Global-Volume-Constraint 3D Stability Ceilings, Eqs. (26)--(27)).**
    Hypotheses: `d : VolumeConstrainedPendant` (packaging `E : Set Vec3`, `γ > 0`, `drho_g ≥ 0`,
    admissible `H_0^1(M)` subspace `isAdmissibleH01` containing `z(z - c)`, `(x - x̄)z`, `(y - ȳ)z`,
    surface gradient identity `h_pinch_grad`, Step 4.4 3D divergence identities `h_div_pinch` and
    `h_div_tilt` over `d.E`, and mean-zero `H_0^1(M)` stability `h_stab`).
    Conclusion: `c < 0`, zero-mean admissibility of all three tests, and Eqs. (26) and (27). -/
theorem main_theorem_4C_volume_constrained_ceilings (d : VolumeConstrainedPendant) :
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
          (∫ x, d.gradSq (fun p => (p 1 - yBar) * vZ p) x ∂d.μM) := by sorry

/-- **Theorem 5(5A) (Gravity-Included 3D Capillary-Bridge Pull-Off Identity, Eq. (28), `eq:thm5a`).**
    Hypotheses: `b : CapillaryBridge` (packaging vertical & horizontal bridge virials and weight
    balance `F_top - F_bot = drho_g V`).
    Conclusion: Eq. (28) identities for `H F_top` and `H (F_top + F_bot) / 2`. -/
theorem main_theorem_5A_bridge_pull_off_virial (b : CapillaryBridge) :
    b.H * b.F_top =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * b.V * b.zBar ∧
    b.H * ((b.F_top + b.F_bot) / 2) =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * b.V * (b.zBar - b.H / 2) := by sorry

/-- **Theorem 5(5A) (Horizontal Origin-Shift Invariance of `B_0 + B_H`).**
    Hypotheses: finite contact-line measures `μ0, μH`, integrability of boundary virial & vector
    integrals, and horizontal force balance `(∫ cos θ_0 n_0) + (∫ cos θ_H n_H) = 0`.
    Conclusion: shifting `x ↦ x + c` leaves `B_0 + B_H` invariant. -/
theorem main_theorem_5A_origin_shift_invariance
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
      (γ / 2) * (∫ x, cosθH x * inner ℝ x (nH x) ∂μH) := by sorry

/-- **Theorem 5(5A) (Homogeneous-Plate Zero-Gravity Repulsion, Attraction & Cylinder Pull-Off).**
    Hypotheses: `b : CapillaryBridge`, `θ0, θH`, `A0, AH ≥ 0`, `b.drho_g = 0`, and homogeneous
    boundary sum `b.B0 + b.BH = b.γ * (cos θ0 * A0 + cos θH * AH)`.
    Conclusion: strict repulsion `F_top < 0` for `θ0, θH ∈ [π/2, π)` when `|M| < 2(|cos θ_0| A_0 + |cos θ_H| A_H)`,
    nonnegative attraction bound when `θ_0, θ_H ∈ (0, π/2]` and `|ν_z| ≤ 1/√3`, and exact cylinder
    force `F_top = π R γ` on neutral plates (`θ0 = θH = π/2`) when `ν_z = 0` a.e. and `|M| = 2 π R H`. -/
theorem main_theorem_5A_homogeneous_repulsion_and_attraction (b : CapillaryBridge)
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
      b.F_top = Real.pi * R * b.γ) := by sorry

/-- **Theorem 5(5B) (Dirichlet Rayleigh--Plateau Ceiling, Eq. (29), `eq:thm5b`).**
    Hypotheses: `b : BridgeDirichletStability` (packaging nonempty `Mset` carrying `μM`, Young--Laplace
    `κ_1 + κ_2 = p_0 / γ` on `Mset`, orthonormal `u_1, u_2`, and integral Dirichlet stability on
    mean-zero `c_1 u_1 + c_2 u_2`).
    Conclusion: full chain `p_0²/(2γ²) ≤ qInf ≤ λ_2^Dir` with genuine infimum
    `qInf := sInf ((fun x => κ_1² + κ_2²) '' b.Mset)`, sharpened to `p_0²/γ² ≤ qInf ≤ λ_2^Dir`
    when `K_M ≤ 0`, plus for `R, H > 0` the algebraic cylinder-eigenvalue equivalence
    `min(4π²/H², π²/H² + 1/R²) ≥ 1/R² ↔ H ≤ 2πR`. -/
theorem main_theorem_5B_dirichlet_rayleigh_ceiling (b : BridgeDirichletStability) :
    let qInf := sInf ((fun x => (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) '' b.Mset)
    b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ qInf ∧
      qInf ≤ b.lam2 ∧
      b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ b.lam2 ∧
      ((∀ x ∈ b.Mset, b.κ1 x * b.κ2 x ≤ 0) →
        b.p0 ^ 2 / b.γ ^ 2 ≤ qInf ∧ b.p0 ^ 2 / b.γ ^ 2 ≤ b.lam2) ∧
      (∀ R H : ℝ, 0 < R → 0 < H →
        (min (4 * Real.pi ^ 2 / H ^ 2) (Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2) ≥ 1 / R ^ 2 ↔
          H ≤ 2 * Real.pi * R)) := by sorry

/-- **Theorem 5(5B) (Neutral Flat-Plate Neumann Ceiling, Cosine Integrals & Cylinder Test Equivalence, Eq. (30), `eq:thm5b_neu`).**
    Hypotheses: `b : BridgeNeumannStability` (general Neumann volume-constrained stability on
    `isAdmissibleNeumann` containing `cos(π z / H) - c` with surface gradient identity `h_cos_grad`),
    and positive `R, H > 0` for exact cylinder sharpness.
    Conclusion: Eq. (30) integral inequality, exact cosine/sine cylinder integrals on `[0, H]`,
    and for `R, H > 0` the algebraic cylinder-test equivalence `(1/R²)(H/2) ≤ (π/H)²(H/2) ↔ H ≤ πR`. -/
theorem main_theorem_5B_neumann_rayleigh_ceiling (b : BridgeNeumannStability)
    {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (let c := (∫ x, Real.cos (Real.pi * vZ x / b.H) ∂b.μM) / surfaceArea b.μM
     (∫ x, b.A_M_sq x * (Real.cos (Real.pi * vZ x / b.H) - c) ^ 2 ∂b.μM) ≤
       (Real.pi / b.H) ^ 2 *
         ∫ x, (Real.sin (Real.pi * vZ x / b.H)) ^ 2 * (1 - (vZ (b.νE x)) ^ 2) ∂b.μM) ∧
    (∫ z in (0 : ℝ)..H, Real.cos (Real.pi * z / H)) = 0 ∧
    (∫ z in (0 : ℝ)..H, (Real.cos (Real.pi * z / H)) ^ 2) = H / 2 ∧
    (∫ z in (0 : ℝ)..H, (Real.sin (Real.pi * z / H)) ^ 2) = H / 2 ∧
    ((1 / R ^ 2) * (H / 2) ≤ (Real.pi / H) ^ 2 * (H / 2) ↔ H ≤ Real.pi * R) := by sorry

/-- **Theorem 5(5C) (Integrated Smooth Lateral Decomposition Eq. (31) & Flat-Plate Furmidge Chord Bound).**
    Hypotheses: pointwise vectors `θ, nS, νS, e`; for integrated Eq. (31), measures `μΓ, μW`,
    fields `mM_f, nS_f, νS_f, θ_loc, p_wall`, lateral force `F_lat`, integrability `hm_int, hp_int`,
    global lateral force balance `h_eq31_gen`, and smooth decomposition `hm_smooth` a.e. on `μΓ`;
    and for the flat-plate Furmidge bound, `γ, w > 0`, `0 ≤ θR < θA ≤ π`, integrable `S, N` on
    `[0, w]`, `F_par = γ ∫_0^w S`, and chord bound `S(y) ≤ (cos θ_R - cos θ_A) N(y)`.
    Conclusion: pointwise smooth decomposition of `m_M · e`, integrated Eq. (31) smooth lateral
    force decomposition with wall traction, chord-multiplicity bound `F_par ≤ γ (cos θ_R - cos θ_A) ∫ N`,
    `k ≤ 1` on `e`-convex footprints (`N ≡ 1`), and exact step sharpness `k = 1` when `S ≡ cos θ_R - cos θ_A`. -/
theorem main_theorem_5C_lateral_and_furmidge (θ : ℝ) (nS νS e : Vec3)
    {γ w θR θA F_par F_lat : ℝ} {S N : ℝ → ℝ}
    {μΓ μW : Measure Vec3} {mM_f nS_f νS_f : Vec3 → Vec3} {θ_loc p_wall : Vec3 → ℝ}
    (hm_int : Integrable (fun s => inner ℝ (mM_f s) e) μΓ)
    (hp_int : Integrable (fun x => p_wall x * inner ℝ (νS_f x) e) μW)
    (h_eq31_gen : F_lat = -γ * (∫ s, inner ℝ (mM_f s) e ∂μΓ) -
      ∫ x, p_wall x * inner ℝ (νS_f x) e ∂μW)
    (hm_smooth : ∀ᵐ s ∂μΓ, mM_f s = Real.cos (θ_loc s) • nS_f s - Real.sin (θ_loc s) • νS_f s)
    (hγ : 0 < γ) (hw : 0 < w)
    (hθR0 : 0 ≤ θR) (hθ : θR < θA) (hθApi : θA ≤ Real.pi)
    (hS_int : IntervalIntegrable S volume 0 w)
    (hN_int : IntervalIntegrable N volume 0 w)
    (hF_eq : F_par = γ * ∫ y in (0 : ℝ)..w, S y)
    (hchord : ∀ y ∈ Set.Icc (0 : ℝ) w, S y ≤ (Real.cos θR - Real.cos θA) * N y) :
    inner ℝ (Real.cos θ • nS - Real.sin θ • νS) e =
        Real.cos θ * inner ℝ nS e - Real.sin θ * inner ℝ νS e ∧
      F_lat = -γ * (∫ s, (Real.cos (θ_loc s) * inner ℝ (nS_f s) e -
          Real.sin (θ_loc s) * inner ℝ (νS_f s) e) ∂μΓ) -
        ∫ x, p_wall x * inner ℝ (νS_f x) e ∂μW ∧
      0 < Real.cos θR - Real.cos θA ∧
      F_par ≤ γ * (Real.cos θR - Real.cos θA) * ∫ y in (0 : ℝ)..w, N y ∧
      ((∀ y ∈ Set.Icc (0 : ℝ) w, N y = 1) →
        F_par / (γ * w * (Real.cos θR - Real.cos θA)) ≤ 1) ∧
      ((∀ y ∈ Set.Icc (0 : ℝ) w, S y = Real.cos θR - Real.cos θA) →
        F_par / (γ * w * (Real.cos θR - Real.cos θA)) = 1) := by sorry

/-- **Theorem 5(5C) (Affine-in-`x` Cosine Profile Bound & Maximal-Slope Equality `k = A_0 / (w L)`).**
    Hypotheses: `γ, w, L > 0`, `0 ≤ θR < θA ≤ π`, `b ≤ (cos θ_R - cos θ_A) / L`, chord bounds
    `xMin y ≤ xMax y` on `[0, w]`, and integrability of `xMin, xMax`.
    Conclusion: chord integration yields `F_par = γ b A_0`, `k = b A_0 / (w (cos θ_R - cos θ_A)) ≤ A_0/(w L)`,
    equality `k = A_0 / (w L)` when `b = (cos θ_R - cos θ_A) / L`, and exact area ratios `π/4` and `1/2`. -/
theorem main_theorem_5C_affine_profile_identity {γ w L a b θR θA : ℝ}
    {xMin xMax : ℝ → ℝ}
    (hγ : 0 < γ) (hw : 0 < w) (hL : 0 < L)
    (hθR0 : 0 ≤ θR) (hθ : θR < θA) (hθApi : θA ≤ Real.pi)
    (hb : b ≤ (Real.cos θR - Real.cos θA) / L)
    (hx_le : ∀ y ∈ Set.Icc (0 : ℝ) w, xMin y ≤ xMax y)
    (hxMin_int : IntervalIntegrable xMin volume 0 w)
    (hxMax_int : IntervalIntegrable xMax volume 0 w) :
    let cosProf := fun x : ℝ => a - b * x
    let A0 := ∫ y in (0 : ℝ)..w, (xMax y - xMin y)
    let F_par := γ * ∫ y in (0 : ℝ)..w, (cosProf (xMin y) - cosProf (xMax y))
    let k := F_par / (γ * w * (Real.cos θR - Real.cos θA))
    F_par = γ * b * A0 ∧
      k = b * A0 / (w * (Real.cos θR - Real.cos θA)) ∧
      k ≤ A0 / (w * L) ∧
      (b = (Real.cos θR - Real.cos θA) / L → k = A0 / (w * L)) ∧
      (Real.pi * (w / 2) * (L / 2)) / (w * L) = Real.pi / 4 ∧
      (w * L / 2) / (w * L) = 1 / 2 := by sorry

/-- **Theorem 5(5C) (Dimensionless Ratio Unboundedness & 2D Rivulet Closure Root).**
    Hypotheses: `γ, drho, V > 0`, `0 < θR < θA < π/2`, `M : ℝ`.
    Conclusion: unbounded `Δρ V g_∥ / (γ V^(1/3)) > M` as `g_par` varies; and for the 2D narrow-stripe
    closure integral, `2(sin θ_R + sin θ_A) < B_max`, exact `I(0) = (cos θ_A - cos θ_R)/(sin θ_R + sin θ_A)`,
    unique root `B_* ∈ (0, B_max)` solving `I(B_*) = 0`, and unboundedness of `B_*/a²` and the
    corresponding inverse-square load ratio as `a → 0⁺` for any `B_* > 0, V_0 > 0`. -/
theorem main_theorem_5C_escape_mechanisms {γ drho V θR θA : ℝ}
    (hγ : 0 < γ) (hρ : 0 < drho) (hV : 0 < V)
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2) (M : ℝ) :
    (∃ g_par : ℝ, 0 < g_par ∧ M < drho * V * g_par / (γ * V ^ ((1 : ℝ) / 3))) ∧
      (let Bmax := rivuletBMax θR θA
       2 * (Real.sin θR + Real.sin θA) < Bmax ∧
         rivuletClosureIntegral θR θA 0 =
           (Real.cos θA - Real.cos θR) / (Real.sin θR + Real.sin θA) ∧
         (∃! BStar : ℝ, BStar ∈ Set.Ioo 0 Bmax ∧ rivuletClosureIntegral θR θA BStar = 0) ∧
         (∀ BStar : ℝ, 0 < BStar → ∀ V0 M0 : ℝ, 0 < V0 →
           ∃ a : ℝ, 0 < a ∧ M0 < BStar / a ^ 2 ∧
             M0 < (Real.cos θR - Real.cos θA) * V0 ^ ((2 : ℝ) / 3) /
               (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2))) := by sorry

/-- **Theorem 5(5D) (Finite-Drop Periodic Chemical Homogenization Sandwich, Eq. (32), `eq:thm5d`).**
    Hypotheses: `d : PeriodicHomogenizationData` (packaging `γ > 0`, `wInf ≥ 0`, finite footprint
    and boundary measures `μW, μBdryW`, a.e. `‖wField‖ ≤ wInf` and `‖nOut‖ = 1`, and 2D Gauss--Green
    `h_gauss_green` from periodic Poisson potential `EXT-9`).
    Conclusion: exact boundary-flux identity `F(E) - F_CB(E) = -γ ∮ w · n ds` and sandwich bound
    `|F(E) - F_CB(E)| ≤ γ ‖w‖_∞ H¹(∂*W)`. -/
theorem main_theorem_5D_periodic_homogenization (d : PeriodicHomogenizationData) :
    patternedEnergy d - homogenizedCBEnergy d =
      -d.γ * ∫ s, inner ℝ (d.wField s) (d.nOut s) ∂d.μBdryW ∧
    |patternedEnergy d - homogenizedCBEnergy d| ≤
      d.γ * d.wInf * (d.μBdryW Set.univ).toReal := by sorry

/-- **Theorem 5(5D) (Periodic Lipschitz Rough-Graph Wenzel Boundary Identity & Sandwich).**
    Hypotheses: finite projected domain and boundary measures `μD, μBdryD`, integrable `areaDens`,
    `wrInf ≥ 0`, a.e. strongly measurable flux `hflux_meas`, a.e. `‖wrField‖ ≤ wrInf` and
    `‖nOut‖ = 1`, and 2D Gauss--Green `h_gauss_green`.
    Conclusion: `∫_D areaDens - r_0 |D| = ∮ w_r · n ds` and `|...| ≤ wrInf H¹(∂*D)`. -/
theorem main_theorem_5D_rough_graph_wenzel
    {μD μBdryD : Measure Vec2} [IsFiniteMeasure μD] [IsFiniteMeasure μBdryD]
    {areaDens : Vec2 → ℝ} {r0 wrInf : ℝ} {wrField nOut : Vec2 → Vec2}
    (hwrInf : 0 ≤ wrInf)
    (harea_int : Integrable areaDens μD)
    (hflux_meas : AEStronglyMeasurable (fun s => inner ℝ (wrField s) (nOut s)) μBdryD)
    (hwr_bound : ∀ᵐ s ∂μBdryD, ‖wrField s‖ ≤ wrInf)
    (hn_unit : ∀ᵐ s ∂μBdryD, ‖nOut s‖ = 1)
    (h_gauss_green : (∫ x, (areaDens x - r0) ∂μD) = ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD) :
    (∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal =
      ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD ∧
    |(∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal| ≤
      wrInf * (μBdryD Set.univ).toReal := by sorry

end CapillaryWetting.Paper

end
