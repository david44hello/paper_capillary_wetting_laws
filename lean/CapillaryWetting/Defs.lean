-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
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

/-- Pack `(xy, z) ∈ ℝ² × ℝ` into `Vec3`. -/
noncomputable def vec3Pack (xy : Vec2) (z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![xy 0, xy 1, z]

/-- Vertical scaling diffeomorphism `Φ_λ(x, y, z) = (x, y, λ z)` on `ℝ³`. -/
noncomputable def vertScale (lam : ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![x 0, x 1, lam * x 2]

/-- Horizontal dilation diffeomorphism `Ψ_λ(x, y, z) = (λ x, λ y, z)` on `ℝ³`. -/
noncomputable def horizScale (lam : ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![lam * x 0, lam * x 1, x 2]

/-- 2D horizontal dilation `(x, y) ↦ (λ x, λ y)` on `ℝ²`. -/
noncomputable def horizScale2D (lam : ℝ) (p : Vec2) : Vec2 :=
  WithLp.toLp 2 ![lam * p 0, lam * p 1]

/-- Standard 3D vector cross product `u × v` in `ℝ³`. -/
noncomputable def vecCross (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Squared surface gradient `|∇_M f(x)|² = ‖∇f(x) - (∇f(x) · ν_E(x)) ν_E(x)‖²` computed
    directly from the ambient Fréchet derivative `fderiv ℝ f x`. -/
noncomputable def surfGradSq (νE : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  let g : Vec3 := (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ f x)
  ‖g - (inner ℝ g (νE x)) • νE x‖ ^ 2

/-- Vertical fiber height `h(x, y) = |{z : (x, y, z) ∈ E}|` of a 3D set `E ⊂ ℝ³`. -/
noncomputable def fiberHeight (E : Set Vec3) (xy : Vec2) : ℝ :=
  (MeasureTheory.volume {z : ℝ | vec3Pack xy z ∈ E}).toReal

/-- Projected horizontal support `S_proj(E) = {(x, y) ∈ ℝ² : h(x, y) > 0}`. -/
def projectedSupport (E : Set Vec3) : Set Vec2 :=
  {xy : Vec2 | 0 < fiberHeight E xy}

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
    Published input (`EXT-1`, surface divergence theorem Simon 1983 / Maggi 2012 on `X = e_z`):
    `∫_M H_M (ν_E · e_z) dμ_M = -∫_Γ (m_M · e_z) dμ_Γ`, combined with Young--Laplace
    `γ H_M = Δp` to derive Eq. (7) `Δp * A_proj = γ * ∫_Γ (m_M · e_z) dμ_Γ` in Lean. -/
structure ProjectedForceData where
  γ : ℝ
  Δp : ℝ
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  H_M : Vec3 → ℝ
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
  hYL : ∀ᵐ x ∂μM, γ * H_M x = Δp
  h_surf_div_ez : ∫ x, H_M x * vZ (νE x) ∂μM = -∫ s, vZ (mM s) ∂μΓ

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

/-- Translation-invariant (`y`-periodic, Case (b) of Theorem 1C) rigid transportability of a
    compact 2D cross-section `K_2D ⊂ ℝ²` inside a 2D quotient domain `U_2D` from `interior E_2D`
    to `V_air_2D` via continuous `y`-axis-preserving Euclidean isometries (`Vec2 ≃ᵢ Vec2`). -/
def PeriodicTransportable2D (U2 E2 V2 K2 : Set Vec2) : Prop :=
  IsCompact K2 ∧ K2.Nonempty ∧
    ∃ R : ℝ → (Vec2 ≃ᵢ Vec2),
      Continuous (fun p : ℝ × Vec2 => R p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, R t '' K2 ⊆ U2) ∧
      R 0 '' K2 ⊆ interior E2 ∧
      (R 1 '' K2 ∩ V2).Nonempty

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

/-- Constructed attaining 3D liquid domain `E_DR` suspended above the lower hemispherical meniscus
    pinned at the sharp ridge `{r = R_th, z = -t}` of `bevelledRidgePlate R_th t β` (Theorem 1C). -/
def bevelledRidgeLiquid (R_th t : ℝ) : Set Vec3 :=
  {x : Vec3 | 0 < x 2} ∪
    {x : Vec3 | radXY x < R_th ∧ -t ≤ x 2 ∧ x 2 ≤ 0} ∪
    {x : Vec3 | x 2 < -t ∧ x 0 ^ 2 + x 1 ^ 2 + (x 2 + t) ^ 2 < R_th ^ 2}

/-- Constructed lower hemispherical separating meniscus `M_DR` of radius `R_th` pinned at
    `{r = R_th, z = -t}` attaining exact breakthrough pressure `Δp = 2 γ / R_th` (Theorem 1C). -/
def bevelledRidgeMeniscus (R_th t : ℝ) : Set Vec3 :=
  {x : Vec3 | x 2 ≤ -t ∧ x 0 ^ 2 + x 1 ^ 2 + (x 2 + t) ^ 2 = R_th ^ 2}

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

/-- Grand-canonical energy along vertical scaling `Φ_λ(x, y, z) = (x, y, λ z)` for a sessile drop
    (algebraic form used as an internal bridge). -/
noncomputable def sessileGVert (γ p0 V W_wet Ugrav : ℝ)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaVertScale μM νE lam - γ * W_wet + lam ^ 2 * Ugrav - lam * (p0 * V)

/-- Grand-canonical energy along horizontal dilation `Ψ_λ(x, y, z) = (λ x, λ y, z)` for a sessile
    drop (algebraic form used as an internal bridge). -/
noncomputable def sessileGHoriz (γ p0 V θY A0 Ugrav : ℝ)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaHorizScale μM νE lam - lam ^ 2 * (γ * Real.cos θY * A0) +
    lam ^ 2 * Ugrav - lam ^ 2 * (p0 * V)

/-- Grand-canonical energy `G_{p_0}(Φ_λ(E))` evaluated on the actual vertically scaled 3D set
    `Φ_λ(E)` using 3D Lebesgue volume and gravity integral. -/
noncomputable def sessileGVertReal (γ drho_g p0 W_wet : ℝ) (E : Set Vec3)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaVertScale μM νE lam - γ * W_wet +
    drho_g * (∫ x in vertScale lam '' E, vZ x) -
    p0 * (MeasureTheory.volume (vertScale lam '' E)).toReal

/-- Grand-canonical energy `G_{p_0}(Ψ_λ(E))` evaluated on the actual horizontally dilated 3D set
    `Ψ_λ(E)` and 2D wetted footprint `Ψ_λ(W)` using Lebesgue measure. -/
noncomputable def sessileGHorizReal (γ drho_g p0 θY : ℝ) (E : Set Vec3) (W : Set Vec2)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaHorizScale μM νE lam -
    γ * Real.cos θY * (MeasureTheory.volume (horizScale2D lam '' W)).toReal +
    drho_g * (∫ x in horizScale lam '' E, vZ x) -
    p0 * (MeasureTheory.volume (horizScale lam '' E)).toReal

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

/-- Radius `R` of a spherical cap of contact angle `θ_Y ∈ (0, π)` and volume `V > 0`. -/
noncomputable def sphericalCapRadius (θY V : ℝ) : ℝ :=
  (3 * V / (Real.pi * (2 - 3 * Real.cos θY + (Real.cos θY) ^ 3))) ^ ((1 : ℝ) / 3)

/-- Explicit 3D spherical-cap drop `E_cap(R, θ_Y) ⊂ {z > 0}` resting on `{z = 0}` with contact angle `θ_Y`. -/
def sphericalCapSet (R θY : ℝ) : Set Vec3 :=
  {x : Vec3 | 0 < x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + (x 2 + R * Real.cos θY) ^ 2 < R ^ 2}

/-- Total Gauss--Capillary energy `F(E_cap)` of the equal-volume 3D spherical cap trial shape. -/
noncomputable def sphericalCapEnergy (γ drho_g θY V : ℝ) : ℝ :=
  let R := sphericalCapRadius θY V
  γ * (2 * Real.pi * R ^ 2 * (1 - Real.cos θY) -
      Real.cos θY * (Real.pi * R ^ 2 * Real.sin θY ^ 2)) +
    drho_g * (∫ x in sphericalCapSet R θY, vZ x)

/-- Explicit 3D circular cylinder `E_cyl(R, h) = {x₀² + x₁² < R², 0 < z < h} ⊂ {z > 0}`. -/
def cylinderSet (R h : ℝ) : Set Vec3 :=
  {x : Vec3 | x 0 ^ 2 + x 1 ^ 2 < R ^ 2 ∧ 0 < x 2 ∧ x 2 < h}

/-- Total Gauss--Capillary energy `F(E_cyl)` of the equal-volume circular cylinder trial shape of
    thickness `h_∞ = puddleThickness γ drho_g θY` and radius `R = √(V / (π h_∞))`. -/
noncomputable def cylinderEnergy (γ drho_g θY V : ℝ) : ℝ :=
  let h_inf := puddleThickness γ drho_g θY
  let R := Real.sqrt (V / (Real.pi * h_inf))
  γ * ((Real.pi * R ^ 2 + 2 * Real.pi * R * h_inf) - Real.cos θY * (Real.pi * R ^ 2)) +
    drho_g * (∫ x in cylinderSet R h_inf, vZ x)

/-- Equilibrium 3D sessile drop `E ⊂ {z > 0}` resting on `{z = 0}` (Theorem 3A).
    Published input (`EXT-2`, Finn 1986 / Maggi 2012 / Alberti--DeSimone 2011 Eqs. (3.6)--(3.9)):
    `h_vert_stat` is first-variation stationarity `d/dλ|_{λ=1} G_{p_0}(Φ_λ(E)) = 0` under
    the vertical scaling diffeomorphism `Φ_λ(x, y, z) = (x, y, λ z)` fixing `{z = 0}`. -/
structure SessileDrop where
  γ : ℝ
  drho_g : ℝ
  p0 : ℝ
  W_wet : ℝ
  E : Set Vec3
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  hγ : 0 < γ
  hg : 0 ≤ drho_g
  hE_meas : MeasurableSet E
  hE_pos : E ⊆ {x : Vec3 | 0 < vZ x}
  hE_fin : MeasureTheory.volume E ≠ ⊤
  hV_pos : 0 < (MeasureTheory.volume E).toReal
  hz_int : MeasureTheory.IntegrableOn vZ E MeasureTheory.volume
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  h_vert_stat : deriv (sessileGVertReal γ drho_g p0 W_wet E μM νE) 1 = 0

/-- Homogeneous free-contact-line 3D sessile equilibrium on `{z = 0}` (Theorem 3B).
    Published inputs:
    - `EXT-2` (Finn 1986 / Maggi 2012): horizontal dilation stationarity `h_horiz_stat`.
    - `EXT-1` (Simon 1983 / Maggi 2012 3D divergence theorem on `E` for `X(x) = (x_0, 0, 0)`):
      `h_div_x : ∫_M x_0 ν_x dμ_M = |E|` (used to derive `I_⊥ > 0` from `V > 0`). -/
structure HomogeneousSessileDrop extends SessileDrop where
  θY : ℝ
  W : Set Vec2
  hθ0 : 0 < θY
  hθpi : θY < Real.pi
  hW_meas : MeasurableSet W
  hW_fin : MeasureTheory.volume W ≠ ⊤
  hW_wet : W_wet = Real.cos θY * (MeasureTheory.volume W).toReal
  h_horiz_stat : deriv (sessileGHorizReal γ drho_g p0 θY E W μM νE) 1 = 0
  h_div_x : ∫ x, x 0 * (νE x 0) ∂μM = (MeasureTheory.volume E).toReal

/-- Global energy minimizer `E ⊂ {z > 0}` of a 3D sessile drop at volume `V > 0` and gravity
    `drho_g > 0` (Theorem 3B energy sandwich & `Bo → 0⁺`, `Bo → ∞` limit laws).
    Published inputs:
    - `EXT-8` (Winterbottom 1967 / Maggi 2012 Thm 19.21): `F_cap ≥ γ c_cap(θ_Y) V^(2/3)`.
    - `EXT-5` (Federer orthogonal-projection coarea formula / Maggi 2012 Thm 18.11): `h_proj_coarea`
      bounds `∫_M |ν_z| dμ_M` from below by the integral of the 1D vertical-slice boundary
      multiplicity `m(x, y) ≥ ℋ⁰(∂(E_{x,y}) ∩ (0, ∞))`.
    - Global minimality against the constructed equal-volume 3D spherical cap (`h_le_cap`) and
      puddle cylinder (`h_le_cyl`).
    The `1`-on-`W` / `2`-on-`S_proj \ W` slice-multiplicity lower bounds, fiber rearrangement
    `U_grav ≥ drho_g V² / (2 A_proj)`, vertical slicing `F_cap ≥ γ(1 - cos θ_Y) A_proj`,
    positivity `A_proj > 0`, and all trial-shape volumes/energies are proved in Lean. -/
structure GlobalSessileMinimizer where
  γ : ℝ
  drho_g : ℝ
  θY : ℝ
  E : Set Vec3
  W : Set Vec2
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  hγ : 0 < γ
  hg : 0 < drho_g
  hθ0 : 0 < θY
  hθpi : θY < Real.pi
  hE_meas : MeasurableSet E
  hE_pos : E ⊆ {x : Vec3 | 0 < vZ x}
  hE_bdd : ∃ Zmax : ℝ, ∀ x ∈ E, vZ x ≤ Zmax
  hE_fin : MeasureTheory.volume E ≠ ⊤
  hV_pos : 0 < (MeasureTheory.volume E).toReal
  hz_int : MeasureTheory.IntegrableOn vZ E MeasureTheory.volume
  hS_fin : MeasureTheory.volume (projectedSupport E) ≠ ⊤
  hW_meas : MeasurableSet W
  hW_sub : W ⊆ projectedSupport E
  hW_trace : ∀ xy : Vec2, xy ∉ W → (0 : ℝ) ∉ closure {z : ℝ | vec3Pack xy z ∈ E}
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  h_winterbottom :
    γ * winterbottomConst θY * ((MeasureTheory.volume E).toReal) ^ ((2 : ℝ) / 3) ≤
      Fcap γ μM (Real.cos θY * (MeasureTheory.volume W).toReal)
  h_proj_coarea :
    ∃ m : Vec2 → ℝ,
      MeasureTheory.IntegrableOn m (projectedSupport E) MeasureTheory.volume ∧
      (∀ xy ∈ projectedSupport E, ∀ F : Finset ℝ,
        (↑F : Set ℝ) ⊆ frontier {z : ℝ | vec3Pack xy z ∈ E} ∩ Set.Ioi (0 : ℝ) →
        (F.card : ℝ) ≤ m xy) ∧
      (∫ xy in projectedSupport E, m xy) ≤ ∫ x, |vZ (νE x)| ∂μM
  h_le_cap :
    Fcap γ μM (Real.cos θY * (MeasureTheory.volume W).toReal) +
        drho_g * (∫ x in E, vZ x) ≤
      sphericalCapEnergy γ drho_g θY (MeasureTheory.volume E).toReal
  h_le_cyl :
    Fcap γ μM (Real.cos θY * (MeasureTheory.volume W).toReal) +
        drho_g * (∫ x in E, vZ x) ≤
      cylinderEnergy γ drho_g θY (MeasureTheory.volume E).toReal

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

/-- Grand-canonical energy along vertical scaling `Φ_λ(x, y, z) = (x, y, λ z)` for a real 3D
    pendant drop `E ⊂ {z < 0}` (note `∫_{Φ_λ(E)} z dV = λ² ∫_E z dV = -λ² ∫_E |z| dV`). -/
noncomputable def pendantGVertReal (γ drho_g p0 W_wet : ℝ)
    (E : Set Vec3) (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaVertScale μM νE lam - γ * W_wet +
    drho_g * (∫ x in vertScale lam '' E, vZ x) -
    p0 * (MeasureTheory.volume (vertScale lam '' E)).toReal

/-- Grand-canonical energy along horizontal dilation `Ψ_λ(x, y, z) = (λ x, λ y, z)` for a
    homogeneous free-CL 3D pendant drop `E ⊂ {z < 0}` with wetted ceiling footprint `W ⊂ ℝ²`. -/
noncomputable def pendantGHorizReal (γ drho_g p0 θY : ℝ)
    (E : Set Vec3) (W : Set Vec2)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) (lam : ℝ) : ℝ :=
  γ * areaHorizScale μM νE lam -
    γ * Real.cos θY * (MeasureTheory.volume (horizScale2D lam '' W)).toReal +
    drho_g * (∫ x in horizScale lam '' E, vZ x) -
    p0 * (MeasureTheory.volume (horizScale lam '' E)).toReal

/-- Explicit 3D open lower hemisphere `E_hemi(R) = {x ∈ ℝ³ : z < 0, x² + y² + z² < R²}`. -/
def hemisphereSet (R : ℝ) : Set Vec3 :=
  {x : Vec3 | x 2 < 0 ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2}

/-- Spherical-coordinate parametrization of the lower hemisphere `S²_-(R)` of radius `R`:
    `(α, θ) ∈ (0, π/2) × (0, 2π) ↦ (R sin α cos θ, R sin α sin θ, -R cos α)`. -/
noncomputable def hemisphereParam (R : ℝ) (p : ℝ × ℝ) : Vec3 :=
  WithLp.toLp 2 ![R * Real.sin p.1 * Real.cos p.2, R * Real.sin p.1 * Real.sin p.2, -R * Real.cos p.1]

/-- Exact 2D surface area measure `dμ_hemi = R² sin α dα dθ` on the lower hemisphere `S²_-(R)`. -/
noncomputable def hemisphereMeasure (R : ℝ) : MeasureTheory.Measure Vec3 :=
  MeasureTheory.Measure.map (hemisphereParam R)
    ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).withDensity
      (fun p => ENNReal.ofReal (R ^ 2 * Real.sin p.1)))

/-- General cited 3D divergence theorem (`EXT-1`, Simon 1983 / Maggi 2012) on a bounded `C²`
    pendant drop `E ⊂ {z < 0}` with ceiling footprint `W ⊂ {z = 0}` (outward normal `+e_z`)
    and free surface `M` (measure `μM`, outward normal `νE`), for vertical `C¹` vector fields
    `X(x) = (0, 0, g(x))` with vertical partial derivative `∂_z g = dg_dz`. -/
def PendantDiv3D (E : Set Vec3) (W : Set Vec2)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) : Prop :=
  ∀ (g dg_dz : Vec3 → ℝ),
    (∀ x : Vec3, HasDerivAt (fun z => g (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) (dg_dz x) (vZ x)) →
    MeasureTheory.Integrable (fun x => vZ (νE x) * g x) μM →
    MeasureTheory.IntegrableOn (fun xy => g (vec3Pack xy 0)) W MeasureTheory.volume →
    MeasureTheory.IntegrableOn dg_dz E MeasureTheory.volume →
    (∫ x, vZ (νE x) * g x ∂μM) + (∫ xy in W, g (vec3Pack xy 0)) = ∫ x in E, dg_dz x

/-- Equilibrium 3D pendant drop `E ⊂ {z < 0}` hanging from `{z = 0}` (Theorem 4A).
    Published inputs:
    - `EXT-1` (Simon 1983 / Maggi 2012): general 3D divergence theorem `h_div3D` (`PendantDiv3D`),
      horizontal divergence `h_div_x`, and surface divergence of `e_z` (`h_surf_div_ez`).
    - `EXT-2` (Finn 1986 / Maggi 2012): vertical scaling stationarity `h_vert_stat`.
    - `EXT-3` (Sternberg--Zumbrun 1998 / Ros--Souam 1997): Dirichlet pressure stability
      `h_dirichlet_stab` using the real Riemannian surface gradient `surfGradSq`.
    All paper steps — footprint projection `∫ (-ν_z) = A_0`, moment `∫ (-ν_z) z² = 2 ∫_E |z|`,
    Tate-suction balance Eq. (34), `|∇_M z|² = 1 - ν_z²`, `0 < h̄`, `0 < ∫ |A_M|² z²`,
    and Eqs. (20)--(22) — are proved in Lean. -/
structure PendantDrop where
  γ : ℝ
  drho_g : ℝ
  p0 : ℝ
  P0 : ℝ
  W_wet : ℝ
  S_Gamma : ℝ
  E : Set Vec3
  W : Set Vec2
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  H_M : Vec3 → ℝ
  A_M_sq : Vec3 → ℝ
  hγ : 0 < γ
  hg : 0 ≤ drho_g
  hP0 : 0 < P0
  hS_le : S_Gamma ≤ P0
  hE_meas : MeasurableSet E
  hE_neg : E ⊆ {x : Vec3 | vZ x < 0}
  hE_fin : MeasureTheory.volume E ≠ ⊤
  hV_pos : 0 < (MeasureTheory.volume E).toReal
  hW_meas : MeasurableSet W
  hW_fin : MeasureTheory.volume W ≠ ⊤
  hA0_pos : 0 < (MeasureTheory.volume W).toReal
  h_bdd : ∃ R : ℝ, (∀ x ∈ E, ‖x‖ ≤ R) ∧ (∀ᵐ x ∂μM, ‖x‖ ≤ R)
  hM_neg : ∀ᵐ x ∂μM, vZ x ≤ 0
  hM_pos : 0 < surfaceArea μM
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  hA_sq_int : MeasureTheory.Integrable (fun x => A_M_sq x * (vZ x) ^ 2) μM
  hA_sq_ge : ∀ᵐ x ∂μM, (1 / 2 : ℝ) * (H_M x) ^ 2 ≤ A_M_sq x
  hYL : ∀ᵐ x ∂μM, γ * H_M x = p0 - drho_g * vZ x
  -- EXT-1:
  h_div3D : PendantDiv3D E W μM νE
  h_div_x : ∫ x, x 0 * (νE x 0) ∂μM = (MeasureTheory.volume E).toReal
  h_surf_div_ez : ∫ x, H_M x * vZ (νE x) ∂μM = -S_Gamma
  -- EXT-2:
  h_vert_stat : deriv (pendantGVertReal γ drho_g p0 W_wet E μM νE) 1 = 0
  -- EXT-3 (Dirichlet pressure stability over H_0^1(M) using real surfGradSq):
  isAdmissibleH01 : (Vec3 → ℝ) → Prop
  hadm_z : isAdmissibleH01 vZ
  h_dirichlet_stab : ∀ φ : Vec3 → ℝ,
    isAdmissibleH01 φ →
    0 ≤ γ * ((∫ x, surfGradSq νE φ x ∂μM) - ∫ x, A_M_sq x * (φ x) ^ 2 ∂μM) +
      drho_g * ∫ x, vZ (νE x) * (φ x) ^ 2 ∂μM

/-- Homogeneous free-contact-line 3D pendant equilibrium `E ⊂ {z < 0}` (Theorem 4B; does NOT assume
    Dirichlet pressure stability so it covers both pressure-stable and general hydrophobic drops).
    Published inputs (`EXT-1`, `EXT-2`): `PendantDiv3D`, `h_surf_div_ez` (`S_Γ = sin θ_Y P_0`),
    vertical scaling `h_vert_stat`, and horizontal dilation `h_horiz_stat`. -/
structure HomogeneousPendantDrop where
  γ : ℝ
  drho_g : ℝ
  θY : ℝ
  p0 : ℝ
  P0 : ℝ
  E : Set Vec3
  W : Set Vec2
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  H_M : Vec3 → ℝ
  hγ : 0 < γ
  hg : 0 ≤ drho_g
  hθ0 : 0 < θY
  hθpi : θY < Real.pi
  hP0 : 0 < P0
  hE_meas : MeasurableSet E
  hE_neg : E ⊆ {x : Vec3 | vZ x < 0}
  hE_fin : MeasureTheory.volume E ≠ ⊤
  hV_pos : 0 < (MeasureTheory.volume E).toReal
  hW_meas : MeasurableSet W
  hW_fin : MeasureTheory.volume W ≠ ⊤
  hA0_pos : 0 < (MeasureTheory.volume W).toReal
  h_bdd : ∃ R : ℝ, (∀ x ∈ E, ‖x‖ ≤ R) ∧ (∀ᵐ x ∂μM, ‖x‖ ≤ R)
  hM_pos : 0 < surfaceArea μM
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  hYL : ∀ᵐ x ∂μM, γ * H_M x = p0 - drho_g * vZ x
  h_div3D : PendantDiv3D E W μM νE
  h_surf_div_ez : ∫ x, H_M x * vZ (νE x) ∂μM = -(Real.sin θY * P0)
  h_vert_stat :
    deriv (pendantGVertReal γ drho_g p0 (Real.cos θY * (MeasureTheory.volume W).toReal) E μM νE) 1 = 0
  h_horiz_stat :
    deriv (pendantGHorizReal γ drho_g p0 θY E W μM νE) 1 = 0

/-- Single-global-volume-constraint Dirichlet stability data for a bounded 3D pendant drop
    `E ⊂ {z < 0}` (Theorem 4C, Eqs. (26)--(27)).
    Published inputs (`EXT-1`, `EXT-3`): general 3D divergence theorem `PendantDiv3D` and
    volume-constrained second variation `h_stab` using the real Riemannian surface gradient
    `surfGradSq`. Both `|∇_M(z(z-c))|² = (2z - c)²(1 - ν_z²)`, both 3D divergence conversions
    (Eqs. (26)--(27)), `∫_M z < 0`, `∫_M z² > 0`, and mean-zero admissibility are proved in Lean. -/
structure VolumeConstrainedPendant where
  γ : ℝ
  drho_g : ℝ
  E : Set Vec3
  W : Set Vec2
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  A_M_sq : Vec3 → ℝ
  hγ : 0 < γ
  hg : 0 ≤ drho_g
  hE_meas : MeasurableSet E
  hE_neg : E ⊆ {x : Vec3 | vZ x < 0}
  hE_fin : MeasureTheory.volume E ≠ ⊤
  hV_pos : 0 < (MeasureTheory.volume E).toReal
  hW_meas : MeasurableSet W
  hW_fin : MeasureTheory.volume W ≠ ⊤
  h_bdd : ∃ R : ℝ, (∀ x ∈ E, ‖x‖ ≤ R) ∧ (∀ᵐ x ∂μM, ‖x‖ ≤ R)
  hM_neg : ∀ᵐ x ∂μM, vZ x ≤ 0
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  h_div3D : PendantDiv3D E W μM νE
  isAdmissibleH01 : (Vec3 → ℝ) → Prop
  hadm_pinch : ∀ c : ℝ, isAdmissibleH01 (fun p => vZ p * (vZ p - c))
  hadm_x : ∀ xBar : ℝ, isAdmissibleH01 (fun p => (p 0 - xBar) * vZ p)
  hadm_y : ∀ yBar : ℝ, isAdmissibleH01 (fun p => (p 1 - yBar) * vZ p)
  h_stab : ∀ φ : Vec3 → ℝ,
    isAdmissibleH01 φ →
    (∫ x, φ x ∂μM = 0) →
    0 ≤ γ * ((∫ x, surfGradSq νE φ x ∂μM) - ∫ x, A_M_sq x * (φ x) ^ 2 ∂μM) +
      drho_g * ∫ x, vZ (νE x) * (φ x) ^ 2 ∂μM

/-! ## Theorem 5: Capillary Bridges, Rayleigh Ceilings, Furmidge Pinning & Homogenization -/

/-- General cited 3D divergence theorem (`EXT-1`, Simon 1983 / Maggi 2012) on a bounded `C²`
    3D capillary bridge `E ⊂ ℝ² × (0, H)` with bottom plate footprint `W_0 ⊂ {z = 0}`
    (outward normal `-e_z`), top plate footprint `W_H ⊂ {z = H}` (outward normal `+e_z`),
    and free surface `M` (measure `μM`, outward normal `νE`), for vertical `C¹` fields
    `X(x) = (0, 0, g(x))` with `∂_z g = dg_dz`. -/
def BridgeDiv3DVert (E : Set Vec3) (W0 WH : Set Vec2) (H : ℝ)
    (μM : MeasureTheory.Measure Vec3) (νE : Vec3 → Vec3) : Prop :=
  ∀ (g dg_dz : Vec3 → ℝ),
    (∀ x : Vec3, HasDerivAt (fun z => g (vec3Pack (WithLp.toLp 2 ![x 0, x 1]) z)) (dg_dz x) (vZ x)) →
    MeasureTheory.Integrable (fun x => vZ (νE x) * g x) μM →
    MeasureTheory.IntegrableOn (fun xy => g (vec3Pack xy H)) WH MeasureTheory.volume →
    MeasureTheory.IntegrableOn (fun xy => g (vec3Pack xy 0)) W0 MeasureTheory.volume →
    MeasureTheory.IntegrableOn dg_dz E MeasureTheory.volume →
    (∫ x, vZ (νE x) * g x ∂μM) + (∫ xy in WH, g (vec3Pack xy H)) -
      (∫ xy in W0, g (vec3Pack xy 0)) = ∫ x in E, dg_dz x

/-- Gravity-included 3D capillary bridge `E ⊂ ℝ² × (0, H)` between `{z = 0}` and `{z = H}`
    (Theorem 5A, Eq. (28)).
    Published inputs (`EXT-1`, Simon 1983 / Maggi 2012):
    - `h_div3D_vert`: general 3D divergence theorem on `E` for vertical `C¹` fields `(0, 0, g)`.
    - `h_div3D_horiz`: 3D divergence theorem on `E` for `p(x) x_⊥` (`div(p x_⊥) = 2 p`).
    - `h_surf_div_ez`, `h_surf_div_zez`, `h_surf_div_xperp`: surface divergence theorem Eq. (1)
      on `M` for `e_z`, `z e_z`, and `x_⊥`.
    Weight split `F_top - F_bot = Δρ g V`, vertical bridge virial, horizontal bridge virial,
    and Eq. (28) are all derived in Lean. -/
structure CapillaryBridge where
  γ : ℝ
  drho_g : ℝ
  p0 : ℝ
  H : ℝ
  S0 : ℝ
  SH : ℝ
  B0 : ℝ
  BH : ℝ
  E : Set Vec3
  W0 : Set Vec2
  WH : Set Vec2
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  H_M : Vec3 → ℝ
  hγ : 0 < γ
  hg : 0 ≤ drho_g
  hH : 0 < H
  hE_meas : MeasurableSet E
  hE_fin : MeasureTheory.volume E ≠ ⊤
  hV_pos : 0 < (MeasureTheory.volume E).toReal
  hW0_meas : MeasurableSet W0
  hW0_fin : MeasureTheory.volume W0 ≠ ⊤
  hWH_meas : MeasurableSet WH
  hWH_fin : MeasureTheory.volume WH ≠ ⊤
  h_bdd : ∃ R : ℝ, (∀ x ∈ E, ‖x‖ ≤ R) ∧ (∀ᵐ x ∂μM, ‖x‖ ≤ R)
  hfin : MeasureTheory.IsFiniteMeasure μM
  hmeas : MeasureTheory.AEStronglyMeasurable (fun x => vZ (νE x)) μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  hYL : ∀ᵐ x ∂μM, γ * H_M x = p0 - drho_g * vZ x
  h_div3D_vert : BridgeDiv3DVert E W0 WH H μM νE
  h_div3D_horiz :
    (∫ x, (p0 - drho_g * vZ x) * (x 0 * (νE x 0) + x 1 * (νE x 1)) ∂μM) =
      ∫ x in E, 2 * (p0 - drho_g * vZ x)
  h_surf_div_ez : ∫ x, H_M x * vZ (νE x) ∂μM = S0 - SH
  h_surf_div_zez :
    normalPerpSqIntegral μM νE = (∫ x, H_M x * vZ x * vZ (νE x) ∂μM) + H * SH
  h_surf_div_xperp :
    surfaceArea μM + normalZSqIntegral μM νE =
      (∫ x, H_M x * (x 0 * (νE x 0) + x 1 * (νE x 1)) ∂μM) + (2 / γ) * (B0 + BH)

/-- Downward pull force `F_top = γ S_H - (p_0 - Δρ g H) |W_H|` on the top plate `{z = H}`. -/
noncomputable def bridgeFTop (b : CapillaryBridge) : ℝ :=
  b.γ * b.SH - (b.p0 - b.drho_g * b.H) * (MeasureTheory.volume b.WH).toReal

/-- Upward pull force `F_bot = γ S_0 - p_0 |W_0|` on the bottom plate `{z = 0}`. -/
noncomputable def bridgeFBot (b : CapillaryBridge) : ℝ :=
  b.γ * b.S0 - b.p0 * (MeasureTheory.volume b.W0).toReal

/-- Center-of-mass height `z̄ = (1 / |E|) ∫_E z dV` of a 3D capillary bridge. -/
noncomputable def bridgeZBar (b : CapillaryBridge) : ℝ :=
  (∫ x in b.E, vZ x) / (MeasureTheory.volume b.E).toReal

/-- Cylindrical parametrization `(θ, z) ∈ (0, 2π) × (0, H) ↦ (R cos θ, R sin θ, z)` of the
    3D lateral cylinder `M_cyl(R, H)`. -/
noncomputable def cylinderSurfParam (R : ℝ) (p : ℝ × ℝ) : Vec3 :=
  WithLp.toLp 2 ![R * Real.cos p.1, R * Real.sin p.1, p.2]

/-- Exact 2D surface area measure `R dθ dz` on the lateral cylinder `M_cyl(R, H)`. -/
noncomputable def cylinderSurfMeasure (R H : ℝ) : MeasureTheory.Measure Vec3 :=
  MeasureTheory.Measure.map (cylinderSurfParam R)
    ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) H)).withDensity
      (fun _ => ENNReal.ofReal R))

/-- Zero-gravity 3D capillary bridge with Dirichlet single-global-volume-constraint stability
    and first two orthonormal Dirichlet eigenfunctions `u_1, u_2` of `-Δ_M` (Theorem 5B, Eq. (29)).
    Published input (`EXT-3`, Vogel 1987 / Ros--Souam 1997): general volume-constrained Dirichlet
    stability `h_stab` on `isAdmissibleH01` together with `L²`-orthonormality of `u_1, u_2` and
    their Dirichlet energy `dirichletEnergy (c_1 u_1 + c_2 u_2) = c_1² λ_1 + c_2² λ_2`. -/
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
  isAdmissibleH01 : (Vec3 → ℝ) → Prop
  dirichletEnergy : (Vec3 → ℝ) → ℝ
  hγ : 0 < γ
  hfin : MeasureTheory.IsFiniteMeasure μM
  hM_pos : 0 < surfaceArea μM
  hM_ne : Mset.Nonempty
  hM_supp : ∀ᵐ x ∂μM, x ∈ Mset
  hYL : ∀ x ∈ Mset, κ1 x + κ2 x = p0 / γ
  hlam_le : lam1 ≤ lam2
  hu1_int : MeasureTheory.Integrable u1 μM
  hu2_int : MeasureTheory.Integrable u2 μM
  hu1_sq_int : MeasureTheory.Integrable (fun x => (u1 x) ^ 2) μM
  hu2_sq_int : MeasureTheory.Integrable (fun x => (u2 x) ^ 2) μM
  hu12_int : MeasureTheory.Integrable (fun x => u1 x * u2 x) μM
  hu1_norm : (∫ x, (u1 x) ^ 2 ∂μM) = 1
  hu2_norm : (∫ x, (u2 x) ^ 2 ∂μM) = 1
  hu12_orth : (∫ x, u1 x * u2 x ∂μM) = 0
  hadm_lin : ∀ c1 c2 : ℝ, isAdmissibleH01 (fun x => c1 * u1 x + c2 * u2 x)
  h_curv_int : ∀ c1 c2 : ℝ,
    MeasureTheory.Integrable (fun x => ((κ1 x) ^ 2 + (κ2 x) ^ 2) * (c1 * u1 x + c2 * u2 x) ^ 2) μM
  h_rayleigh : ∀ c1 c2 : ℝ,
    dirichletEnergy (fun x => c1 * u1 x + c2 * u2 x) = c1 ^ 2 * lam1 + c2 ^ 2 * lam2
  h_stab : ∀ φ : Vec3 → ℝ,
    isAdmissibleH01 φ →
    (∫ x, φ x ∂μM = 0) →
    (∫ x, ((κ1 x) ^ 2 + (κ2 x) ^ 2) * (φ x) ^ 2 ∂μM) ≤ dirichletEnergy φ

/-- Zero-gravity 3D capillary bridge with boundary-free neutral-plate Neumann single-global-volume
    stability (Theorem 5B, Eq. (30), `eq:thm5b_neu`).
    Published input (`EXT-3`, Vogel 1987 / Ros--Souam 1997): vanishing Robin boundary terms for
    `C^1` adhesion with `θ_Y = π/2` and `∂_{n_W}(-cos θ_Y) = 0`, using the real Riemannian
    surface gradient `surfGradSq νE` (so `|∇_M(cos(π z/H) - c)|² = (π/H)² sin²(π z/H)(1 - ν_z²)`
    is proved in Lean). -/
structure BridgeNeumannStability where
  H : ℝ
  μM : MeasureTheory.Measure Vec3
  νE : Vec3 → Vec3
  A_M_sq : Vec3 → ℝ
  hH : 0 < H
  hfin : MeasureTheory.IsFiniteMeasure μM
  hM_pos : 0 < surfaceArea μM
  hunit : ∀ᵐ x ∂μM, ‖νE x‖ = 1
  hcos_int : MeasureTheory.Integrable (fun x => Real.cos (Real.pi * vZ x / H)) μM
  isAdmissibleNeumann : (Vec3 → ℝ) → Prop
  hadm_cos : ∀ c : ℝ, isAdmissibleNeumann (fun x => Real.cos (Real.pi * vZ x / H) - c)
  h_neu_stab : ∀ φ : Vec3 → ℝ,
    isAdmissibleNeumann φ →
    (∫ x, φ x ∂μM = 0) →
    (∫ x, A_M_sq x * (φ x) ^ 2 ∂μM) ≤ ∫ x, surfGradSq νE φ x ∂μM

/-- Dimensionless concave parabola `u_B(ξ) = sin θ_R (1/2 - ξ) - sin θ_A (1/2 + ξ) + (B/2)(1/4 - ξ²)`
    governing the 2D narrow-stripe rivulet escape in Theorem 5C. -/
noncomputable def rivuletSlope (θR θA B ξ : ℝ) : ℝ :=
  Real.sin θR * (1 / 2 - ξ) - Real.sin θA * (1 / 2 + ξ) + (B / 2) * (1 / 4 - ξ ^ 2)

/-- Height-closure integral `I(B) = ∫_{-1/2}^{1/2} u_B(ξ) / √(1 - u_B(ξ)²) dξ` for the
    2D narrow-stripe rivulet in Theorem 5C. -/
noncomputable def rivuletClosureIntegral (θR θA B : ℝ) : ℝ :=
  ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    rivuletSlope θR θA B ξ / Real.sqrt (1 - (rivuletSlope θR θA B ξ) ^ 2)

/-- Constructed dimensionless 2D equilibrium rivulet graph profile
    `ζ_B(ξ) = ∫_{-1/2}^ξ u_B(s) / √(1 - u_B(s)²) ds` on `[-1/2, 1/2]`. -/
noncomputable def rivuletProfile (θR θA B ξ : ℝ) : ℝ :=
  ∫ s in (-1 / 2 : ℝ)..ξ,
    rivuletSlope θR θA B s / Real.sqrt (1 - (rivuletSlope θR θA B s) ^ 2)

/-- Explicit closed-form upper threshold `B_max` for the 2D narrow-stripe rivulet closure integral
    in Theorem 5C (used for `0 < θ_R < θ_A < π/2`). -/
noncomputable def rivuletBMax (θR θA : ℝ) : ℝ :=
  2 * ((2 - (Real.sin θR - Real.sin θA)) +
    Real.sqrt ((2 - (Real.sin θR - Real.sin θA)) ^ 2 - (Real.sin θR + Real.sin θA) ^ 2))

/-- Non-asymptotic finite-drop `Y`-periodic chemical homogenization data (Theorem 5D, Eq. (32)).
    Published inputs (`EXT-9`): Calderón--Zygmund periodic Poisson field `w ∈ L^∞(Y; ℝ²)` solving
    `div w = cos θ_Y - cos θ_CB` (with `cos θ_CB = (1 / |Y|) ∫_Y cos θ_Y`) and 2D Gauss--Green on
    bounded finite-perimeter footprint `W`. -/
structure PeriodicHomogenizationData where
  γ : ℝ
  freeArea : ℝ
  Ugrav : ℝ
  μY : MeasureTheory.Measure Vec2
  μW : MeasureTheory.Measure Vec2
  μBdryW : MeasureTheory.Measure Vec2
  cosθ_Y : Vec2 → ℝ
  wField : Vec2 → Vec2
  nOut : Vec2 → Vec2
  wInf : ℝ
  hγ : 0 < γ
  hwInf : 0 ≤ wInf
  hfinY : MeasureTheory.IsFiniteMeasure μY
  hY_pos : 0 < (μY Set.univ).toReal
  hfinW : MeasureTheory.IsFiniteMeasure μW
  hfinBdry : MeasureTheory.IsFiniteMeasure μBdryW
  hcos_int : MeasureTheory.Integrable cosθ_Y μW
  hflux_meas : MeasureTheory.AEStronglyMeasurable (fun s => inner ℝ (wField s) (nOut s)) μBdryW
  hw_bound : ∀ᵐ s ∂μBdryW, ‖wField s‖ ≤ wInf
  hn_unit : ∀ᵐ s ∂μBdryW, ‖nOut s‖ = 1
  -- Published input EXT-9 (2D Gauss-Green on W for div w = cos θ_Y - cos θ_CB):
  h_gauss_green :
    (∫ x, (cosθ_Y x - (∫ y, cosθ_Y y ∂μY) / (μY Set.univ).toReal) ∂μW) =
      ∫ s, inner ℝ (wField s) (nOut s) ∂μBdryW

/-- Cell-mean Cassie--Baxter cosine `cos θ_CB = (1 / |Y|) ∫_Y cos θ_Y dA`. -/
noncomputable def cassieBaxterCos (d : PeriodicHomogenizationData) : ℝ :=
  (∫ y, d.cosθ_Y y ∂d.μY) / (d.μY Set.univ).toReal

/-- Capillary + gravitational free energy `F(E)` on a chemically patterned flat plate. -/
noncomputable def patternedEnergy (d : PeriodicHomogenizationData) : ℝ :=
  d.γ * (d.freeArea - ∫ x, d.cosθ_Y x ∂d.μW) + d.Ugrav

/-- Homogenized Cassie--Baxter energy `F_CB(E)` on the same drop `E`. -/
noncomputable def homogenizedCBEnergy (d : PeriodicHomogenizationData) : ℝ :=
  d.γ * (d.freeArea - cassieBaxterCos d * (d.μW Set.univ).toReal) + d.Ugrav

end CapillaryWetting

end
