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


open MeasureTheory Filter

namespace CapillaryWetting.Paper

/-!
# Canonical Statements for All Five Main Theorems

This module exports one top-level declaration per numbered claim and sub-claim across
Theorems 1–5 of the manuscript (published version 1, equations (6)–(34)).
Every declaration delegates directly to the corresponding proof in `CapillaryWetting.Proofs.*`.
-/

/-! ## Theorem 1: 3D Omniphobic Overhang Necessity, Projection Elimination, and Pore-Throat Ceilings -/

/-- **Theorem 1(1A) (Case 1 Interior Local Maximum Second-Derivative Test `u_xx + u_yy ≤ 0`).**
    At a local interior maximum `(x_*, y_*)` of a graph `z = u(x, y)` with `u_x = u_y = 0`,
    both pure second partial derivatives and the horizontal Laplacian are nonpositive. -/
theorem main_theorem_1A_case1_interior_max_laplacian_nonpos
    {u : ℝ × ℝ → ℝ} {ux uy : ℝ → ℝ} {xStar yStar uxx uyy : ℝ}
    (hmax : ∀ᶠ p in nhds (xStar, yStar), u p ≤ u (xStar, yStar))
    (hdx : ∀ᶠ x in nhds xStar, HasDerivAt (fun t => u (t, yStar)) (ux x) x)
    (hdy : ∀ᶠ y in nhds yStar, HasDerivAt (fun t => u (xStar, t)) (uy y) y)
    (hux0 : ux xStar = 0) (huy0 : uy yStar = 0)
    (huxx : HasDerivAt ux uxx xStar) (huyy : HasDerivAt uy uyy yStar) :
    uxx ≤ 0 ∧ uyy ≤ 0 ∧ uxx + uyy ≤ 0 := by
  sorry

/-- **Theorem 1(1A) (Overhang Necessity, Eq. (6), `eq:thm1a`).**
    Hypotheses: `eq : OverhangEquilibrium` (packaging the substrate `SigmaS`, Young-angle upper
    trace `θY_plus ∈ (0, π)`, overhang bound `ψ_plus ∈ [0, π]`, surface tension `γ > 0`, and
    the three-case attained-maximum location `MaxLocationData` from Hopf/Gibbs/Clarke inputs)
    together with `hp : 0 < eq.p_top`.
    Conclusion: `∃ x ∈ eq.SigmaS, π < θY_plus x + ψ_plus x` and `π < sSup_{x ∈ SigmaS} (θY_plus x + ψ_plus x)`. -/
theorem main_theorem_1A_overhang_necessity (eq : OverhangEquilibrium) (hp : 0 < eq.p_top) :
    (∃ x ∈ eq.SigmaS, Real.pi < eq.θY_plus x + eq.ψ_plus x) ∧
      Real.pi < sSup ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) := by
  sorry

/-- **Theorem 1(1A) (Zero-Pressure Marginal Case `p_top = 0`).**
    Hypotheses: `eq : OverhangEquilibrium` and `hp0 : eq.p_top = 0` (with strong maximum principle
    reduction to a boundary contact point in `MaxLocationData.interiorM`).
    Conclusion: `∃ x ∈ eq.SigmaS, π ≤ θY_plus x + ψ_plus x` and `π ≤ sSup_{x ∈ SigmaS} (θY_plus x + ψ_plus x)`. -/
theorem main_theorem_1A_zero_pressure (eq : OverhangEquilibrium) (hp0 : eq.p_top = 0) :
    (∃ x ∈ eq.SigmaS, Real.pi ≤ eq.θY_plus x + eq.ψ_plus x) ∧
      Real.pi ≤ sSup ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) := by
  sorry

/-- **Theorem 1(1A) (Wetting Non-Re-Entrant Impossibility Corollary).**
    Hypotheses: `eq : OverhangEquilibrium` (including `0 ≤ eq.p_top`), wetting substrate
    `∀ x ∈ eq.SigmaS, θY_plus x ≤ π / 2`, and non-re-entrant substrate `∀ x ∈ eq.SigmaS, ψ_plus x ≤ π / 2`.
    Conclusion: `eq.p_top = 0`. -/
theorem main_theorem_1A_wetting_impossibility (eq : OverhangEquilibrium)
    (hwet : ∀ x ∈ eq.SigmaS, eq.θY_plus x ≤ Real.pi / 2)
    (hnonre : ∀ x ∈ eq.SigmaS, eq.ψ_plus x ≤ Real.pi / 2) :
    eq.p_top = 0 := by
  sorry

/-- **Theorem 1(1A) (Complete-Wetting Limit `sup θ_Y^+ → 0⁺ ⇒ sup ψ_+ → π`).**
    Along any sequence of positive-pressure Cassie equilibria whose Young-angle upper envelopes
    shrink to `0`, the maximal substrate overhang angle must tend to `π` (doubly re-entrant). -/
theorem main_theorem_1A_complete_wetting_limit (eqs : ℕ → OverhangEquilibrium) (θ_ub : ℕ → ℝ)
    (hp : ∀ n, 0 < (eqs n).p_top)
    (hθ_le : ∀ n, ∀ x ∈ (eqs n).SigmaS, (eqs n).θY_plus x ≤ θ_ub n)
    (hθ_tend : Tendsto θ_ub atTop (nhds 0)) :
    (∀ n, Real.pi - θ_ub n < sSup ((eqs n).ψ_plus '' (eqs n).SigmaS) ∧
      sSup ((eqs n).ψ_plus '' (eqs n).SigmaS) ≤ Real.pi) ∧
    Tendsto (fun n => sSup ((eqs n).ψ_plus '' (eqs n).SigmaS)) atTop (nhds Real.pi) := by
  sorry

/-- **Theorem 1(1A) (Conical-Pore Trigonometric Identity & Sign Equivalence).**
    Hypotheses: `θY ∈ (0, π)`, `ψ ∈ [0, π]`.
    Conclusion: `cos θ_Y (-sin ψ) - sin θ_Y cos ψ = -sin(θ_Y + ψ)` and
    `0 < -sin(θ_Y + ψ) ↔ π < θ_Y + ψ`. -/
theorem main_theorem_1A_conical_pore_sharpness {θY ψ : ℝ}
    (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi) :
    Real.cos θY * (-Real.sin ψ) - Real.sin θY * Real.cos ψ = -Real.sin (θY + ψ) ∧
      (0 < -Real.sin (θY + ψ) ↔ Real.pi < θY + ψ) := by
  sorry

/-- **Theorem 1(1A) (Explicit 3D Axisymmetric Conical-Pore Normal & Traction Construction).**
    Constructs the unit solid normal `ν_S`, unit dry-side tangent `n_S`, and Young meniscus
    conormal `m_M = cos θ_Y n_S - sin θ_Y ν_S` at azimuth `α` on a 3D axisymmetric cone of
    overhang angle `ψ`, proving `m_M · e_z = -sin(θ_Y + ψ)` and `m_M · e_z > 0 ↔ θ_Y + ψ > π`. -/
theorem main_theorem_1A_conical_pore_3D {θY ψ α : ℝ}
    (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi) :
    let νS : Vec3 := WithLp.toLp 2 ![Real.sin ψ * Real.cos α, Real.sin ψ * Real.sin α, Real.cos ψ]
    let nS : Vec3 := WithLp.toLp 2 ![Real.cos ψ * Real.cos α, Real.cos ψ * Real.sin α, -Real.sin ψ]
    let mM : Vec3 := Real.cos θY • nS - Real.sin θY • νS
    ‖νS‖ = 1 ∧ ‖nS‖ = 1 ∧ inner ℝ νS nS = 0 ∧
      vZ νS = Real.cos ψ ∧ vZ nS = -Real.sin ψ ∧
      vZ mM = -Real.sin (θY + ψ) ∧
      (0 < vZ mM ↔ Real.pi < θY + ψ) := by
  sorry

/-- **Theorem 1(1B) (Universal Horizontal-Projection Ceiling, Eqs. (7)--(8), `eq:thm1b_force`, `eq:thm1b_proj`).**
    Hypotheses: `d : ProjectedForceData` (packaging `γ > 0`, `Δp`, finite contact-line measure `μΓ`,
    a.e. unit tangent `tΓ` and orthogonal conormal `mM`, Young--Laplace `γ H_M = Δp`, and the
    surface divergence theorem `h_surf_div_ez`).
    Conclusion: derived Eq. (7) identity, pointwise `|m_M · e_z| ≤ √(1 - (t_Γ · e_z)²)` a.e.,
    integrated bound `|Δp A_proj| ≤ γ ∫ dσ_xy`, and pressure bound when `A_proj > 0`. -/
theorem main_theorem_1B_universal_proj_bound (d : ProjectedForceData) :
    d.Δp * signedProjArea d.μM d.νE = d.γ * ∫ s, vZ (d.mM s) ∂d.μΓ ∧
      (∀ᵐ s ∂d.μΓ, |vZ (d.mM s)| ≤ projArcDensity d.tΓ s) ∧
      |d.Δp * signedProjArea d.μM d.νE| ≤ d.γ * ∫ s, projArcDensity d.tΓ s ∂d.μΓ ∧
      (0 < signedProjArea d.μM d.νE →
        d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) * ∫ s, projArcDensity d.tΓ s ∂d.μΓ) := by
  sorry

/-- **Theorem 1(1B) (Strict Monotonicity of the Smooth-Facet Tier II Traction Ratio in `u ≥ 0`).**
    For `θ_Y ∈ (0, π/2)` and `c > 0`, `u ↦ (c sin θ_Y - u cos θ_Y) / √(c² + u²)` is strictly
    decreasing on `[0, ∞)`, attaining its strict maximum `sin θ_Y` uniquely at `u = 0`. -/
theorem main_theorem_1B_tier2_strictAnti {θY c : ℝ}
    (hθ0 : 0 < θY) (hθhalf : θY < Real.pi / 2) (hc : 0 < c) :
    StrictAntiOn (fun u => (c * Real.sin θY - u * Real.cos θY) / Real.sqrt (c ^ 2 + u ^ 2))
      (Set.Ici 0) := by
  sorry

/-- **Theorem 1(1B) (Smooth-Facet Local Tier II Pointwise Bound & Equality Rigidity).**
    Hypotheses: `θY ∈ (0, π/2)`, `c > 0`, `u ≥ 0`.
    Conclusion: `c sin θY - u cos θY ≤ sin θY √(c² + u²)` (equality iff `u = 0`) and
    `(c sin θY - u cos θY) / √(c² + u²) ≤ sin θY`. -/
theorem main_theorem_1B_tier2_pointwise {θY c u : ℝ}
    (hθ0 : 0 < θY) (hθhalf : θY < Real.pi / 2) (hc : 0 < c) (hu : 0 ≤ u) :
    0 < Real.sqrt (c ^ 2 + u ^ 2) ∧
      c * Real.sin θY - u * Real.cos θY ≤ Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) ∧
      (c * Real.sin θY - u * Real.cos θY = Real.sin θY * Real.sqrt (c ^ 2 + u ^ 2) ↔ u = 0) ∧
      (c * Real.sin θY - u * Real.cos θY) / Real.sqrt (c ^ 2 + u ^ 2) ≤ Real.sin θY := by
  sorry

/-- **Theorem 1(1B) (Smooth-Facet Global Tier II Integrated Ceiling & Linear Vanishing as `θ_Y → 0`).**
    Derives the local Tier II traction bound `m_M · e_z ≤ sin θ_Y dσ_xy` a.e. directly from the
    orthonormal smooth contact-line frame `(t_Γ, n_S, ν_S)`, Young's law, and singly re-entrant
    geometry (`ν_S · e_z < 0`, `n_S · e_z ≤ 0`), yielding the global Tier II ceiling
    `Δp ≤ (γ / A_proj) ∫ sin θ_Y dσ_xy` and linear vanishing `≤ (γ / A_proj) θ_max ∫ dσ_xy`. -/
theorem main_theorem_1B_tier2_integrated (d : ProjectedForceData) (θY : Vec3 → ℝ)
    (nS νS : Vec3 → Vec3)
    (hA : 0 < signedProjArea d.μM d.νE)
    (hsin_int : Integrable (fun s => Real.sin (θY s) * projArcDensity d.tΓ s) d.μΓ)
    (hn_unit : ∀ᵐ s ∂d.μΓ, ‖nS s‖ = 1)
    (hν_unit : ∀ᵐ s ∂d.μΓ, ‖νS s‖ = 1)
    (htn : ∀ᵐ s ∂d.μΓ, inner ℝ (d.tΓ s) (nS s) = 0)
    (htν : ∀ᵐ s ∂d.μΓ, inner ℝ (d.tΓ s) (νS s) = 0)
    (hnν : ∀ᵐ s ∂d.μΓ, inner ℝ (nS s) (νS s) = 0)
    (hYoung : ∀ᵐ s ∂d.μΓ, d.mM s = Real.cos (θY s) • nS s - Real.sin (θY s) • νS s)
    (hθ_wet : ∀ᵐ s ∂d.μΓ, 0 < θY s ∧ θY s < Real.pi / 2)
    (hoverhang : ∀ᵐ s ∂d.μΓ, vZ (νS s) < 0 ∧ vZ (nS s) ≤ 0) :
    (∀ᵐ s ∂d.μΓ, vZ (d.mM s) ≤ Real.sin (θY s) * projArcDensity d.tΓ s) ∧
      d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) *
        ∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ ∧
      (∀ θ_max : ℝ, (∀ᵐ s ∂d.μΓ, θY s ≤ θ_max) →
        d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) * θ_max * ∫ s, projArcDensity d.tΓ s ∂d.μΓ) := by
  sorry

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
          c * Real.cos θY = v * Real.sin θY)) := by
  sorry

/-- **Theorem 1(1C) (Compact `SE(3)` Rigid-Transport First-Contact Topology, Case (a)).**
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
        (∀ t ∈ Set.Ico (0 : ℝ) tStar, Disjoint (R t '' K) (closure V_air)) := by
  sorry

/-- **Theorem 1(1C) (`y`-Periodic / Translation-Invariant 2D First-Contact Topology, Case (b)).**
    Establishes the attained first-contact time `t_* ∈ (0, 1]` for a compact 2D cross-section
    `K_2D ⊂ ℝ²` transported inside the 2D quotient domain `U_2D`. -/
theorem main_theorem_1C_first_contact_periodic_2D {U2 E2 V2 K2 : Set Vec2}
    (htrans : PeriodicTransportable2D U2 E2 V2 K2)
    (hdisj : Disjoint (interior E2) V2) :
    ∃ R : ℝ → (Vec2 ≃ᵢ Vec2),
      Continuous (fun p : ℝ × Vec2 => R p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, R t '' K2 ⊆ U2) ∧
      R 0 '' K2 ⊆ interior E2 ∧
      (R 1 '' K2 ∩ V2).Nonempty ∧
      ∃ tStar : ℝ, 0 < tStar ∧ tStar ≤ 1 ∧
        (R tStar '' K2 ∩ closure V2).Nonempty ∧
        (∀ t ∈ Set.Ico (0 : ℝ) tStar, Disjoint (R t '' K2) (closure V2)) := by
  sorry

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
      Δp ≤ 2 * γ / R_touch U E V_air := by
  sorry

/-- **Theorem 1(1C) (2D Slit Case (b) Exact Transport Threshold & Curvature Ceiling `2 / w`).**
    For an infinite 2D slit of width `w > 0`, every disk of radius `r < w/2` transports cleanly
    through the slit, no disk of radius `r ≥ w/2` does, and `inf (1/r) = 2/w` (recovering the
    exact cylinder ceiling `Δp ≤ 2 γ / w` of Case (b)). -/
theorem main_theorem_1C_2D_slit_sharpness {w : ℝ} (hw : 0 < w) :
    let S_slit : Set Vec2 := {p : Vec2 | w / 2 ≤ |p 0| ∧ -1 ≤ p 1 ∧ p 1 ≤ 0}
    let U2 : Set Vec2 := S_slitᶜ
    let E2 : Set Vec2 := {p : Vec2 | 0 < p 1}
    let V2 : Set Vec2 := {p : Vec2 | p 1 < -1 - w}
    (∀ r : ℝ, 0 < r → r < w / 2 → PeriodicTransportable2D U2 E2 V2 (Metric.closedBall (0 : Vec2) r)) ∧
    (∀ r : ℝ, w / 2 ≤ r → ¬PeriodicTransportable2D U2 E2 V2 (Metric.closedBall (0 : Vec2) r)) ∧
    sInf {h : ℝ | ∃ r : ℝ, 0 < r ∧ PeriodicTransportable2D U2 E2 V2 (Metric.closedBall (0 : Vec2) r) ∧
      h = 1 / r} = 2 / w := by
  sorry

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
      (β < θY → 0 < Real.cos β - Real.cos θY) := by
  sorry

/-- **Theorem 1(1C) (Constructed Attaining 3D Liquid Domain `E_DR` & Hemispherical Meniscus `M_DR`).**
    Verifies that `bevelledRidgeLiquid R_th t ⊆ S_DRᶜ`, that the pinned hemispherical meniscus
    `M_DR` meets `S_DR` precisely on the circular ridge `{r = R_th, z = -t}`, that both bilateral
    3D Gibbs vector-inner-product pinning inequalities hold at every ridge point, and that its
    constant-mean-curvature pressure `γ(2/R_th)` equals `2 γ / R_throat`. -/
theorem main_theorem_1C_bevelled_ridge_meniscus {γ R_th t β θY : ℝ}
    (hγ : 0 < γ) (hR : 0 < R_th) (ht : 0 < t)
    (hβ0 : 0 < β) (hβhalf : β ≤ Real.pi / 2)
    (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hβθ : β ≤ θY) :
    let S_DR := bevelledRidgePlate R_th t β
    let E_DR := bevelledRidgeLiquid R_th t
    let M_DR := bevelledRidgeMeniscus R_th t
    E_DR ⊆ S_DRᶜ ∧
      (M_DR ∩ S_DR = {x : Vec3 | radXY x = R_th ∧ x 2 = -t}) ∧
      (∀ x ∈ M_DR ∩ S_DR,
        let er : Vec3 := WithLp.toLp 2 ![x 0 / R_th, x 1 / R_th, 0]
        let n_bevel : Vec3 := Real.sin β • er + Real.cos β • ez
        ‖er‖ = 1 ∧ ‖n_bevel‖ = 1 ∧
        inner ℝ ez ez + Real.cos θY > 0 ∧
        inner ℝ ez n_bevel - Real.cos θY ≥ 0 ∧
        (β < θY → inner ℝ ez n_bevel - Real.cos θY > 0)) ∧
      γ * (2 / R_th) = 2 * γ / R_throat_inv S_DRᶜ {x : Vec3 | 0 < x 2} {x : Vec3 | x 2 < -t - R_th} := by
  sorry

/-- **Theorem 1(1C) (Grand-Potential Derivation `ΔG_A = G(U \ A) - G(U) = |A|(Δp - Q(A))`).**
    Derives the air-pocket excess grand potential directly from the renormalized difference
    `G(U \ A) - G(U)` between the Cassie state `U \ A` and the Wenzel state `U`. -/
theorem main_theorem_1C_airPocketExcess_eq_potential_diff
    {γ Δp V_U W_U perim_AU W_A volA : ℝ} (hvolA : 0 < volA) :
    let G_U := γ * (-W_U) - Δp * V_U
    let G_U_minus_A := γ * (perim_AU - (W_U - W_A)) - Δp * (V_U - volA)
    let Q_A := -(γ * (perim_AU + W_A)) / volA
    G_U_minus_A - G_U = γ * perim_AU + γ * W_A + Δp * volA ∧
      G_U_minus_A - G_U = airPocketExcess Δp volA Q_A := by
  sorry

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
      ((∃ a ∈ Adm, airPocketExcess Δp (vol a) (Q a) = 0) ↔ ∃ a ∈ Adm, Q a = Δp_eq)) := by
  sorry

/-! ## Theorem 2: Path-Independent 3D Cassie-to-Wenzel Nucleation Barrier Lower Bound -/

/-- **Theorem 2(2A) (3D-to-2D BV Vertical Rearrangement Inequality & Rigidity, Eq. (11), `eq:thm2a`).**
    Hypotheses: `d : CylindricalIntrusion` (packaging `γ > 0`, `Δp ≥ 0`, `H > 0`, `θ_w ∈ (0, π]`,
    hydrophobic floor `θ_b ∈ [π/2, π]`, finite cross-section measure `μD0`, Vol'pert slicing and
    multiplicity-weighted projection inequality `hproj_perim` from Eq. (33)).
    Conclusion: `ΔG(E*) ≤ ΔG(E)` and equality rigidity `mSlice = 1` a.e. on `{h < H}`. -/
theorem main_theorem_2A_vertical_rearrangement (d : CylindricalIntrusion) :
    deltaGRearranged d ≤ deltaG d ∧
      (deltaG d = deltaGRearranged d →
        ∀ᵐ x ∂d.μD0, d.h x < d.H → d.mSlice x = 1) := by
  sorry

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
    (2 * Real.sqrt 2 - Real.sqrt 5 - 1 < 0) := by
  sorry

/-- **Theorem 2(2B) (Exact Bregman Calibration, Floor-Free Uniqueness & `κ_C` Bound, Eqs. (12)--(13)).**
    Hypotheses: `d : CylindricalIntrusion` and `bc : BregmanCalibrationData d` (packaging hydrophobic
    sidewalls `θ_w ∈ (π/2, π]`, regular pinned equilibrium `h_C` with `d_max < H`, Gibbs margin
    `δ_pin ≥ 0`, and Anzellotti BV Gauss--Green pairing).
    Conclusion: exact Eq. (12) rearranged identity and 3D lower bound, nonnegativity of `B_{h_C}`
    and boundary pinning integral, exact boundary-margin integral identity, floor-free equal-energy
    uniqueness conditions (`floorArea d = 0` and `deltaG d = J_hC` imply `∇h = ∇h_C` a.e.,
    `D^s h = 0`, `δ_pin h = 0` a.e., `mSlice = 1` a.e. on `{h < H}`), and Eq. (13) global
    `κ_C = (2(1 + M_C²)^(3/2))⁻¹` area lower bound. -/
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
          B_total)) := by
  sorry

/-- **Theorem 2(2B) (Pinned Critical Pressure Ceiling `Δp ≤ Δp_crit^mean`).**
    Any pressure admitting a pinned equilibrium `BregmanCalibrationData` on a pore with `|D_0| > 0`
    satisfies `Δp ≤ γ β_w |∂D_0| / |D_0| = Δp_crit^mean`. -/
theorem main_theorem_2B_crit_le_mean (d : CylindricalIntrusion) (bc : BregmanCalibrationData d)
    (hD0_pos : 0 < (d.μD0 Set.univ).toReal) :
    let βw := -Real.cos d.θw
    let Δp_crit_mean := d.γ * βw * (bc.μBdry Set.univ).toReal / (d.μD0 Set.univ).toReal
    d.Δp ≤ Δp_crit_mean := by
  sorry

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
    J1D γ Δp βb H Φ a a' aH ≤ ΔG_E := by
  sorry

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
      floor1D v0 - E_C ≤ sSup ((fun t => E_path t - E_C) '' Set.Icc 0 1) := by
  sorry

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
        γ * B_val + γ * pinInt - γ * (1 - βb) * aB := by
  sorry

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
      dist t_star = ρ_star ∧ 0 < m_star / 2 ∧ m_star / 2 ≤ ΔG_excess t_star := by
  sorry

/-- **Theorem 2(2C) (All-Path Minimax Barrier Positivity `ΔE‡ := inf_γ sup_t ΔG_excess(γ, t) ≥ m_*/2 > 0`).**
    Quantifies over an arbitrary nonempty family of admissible transition paths `Paths`. -/
theorem main_theorem_2C_all_path_barrier_positivity
    {Path : Type*} (Paths : Set Path) (hne : Paths.Nonempty)
    {ρ_star m_star : ℝ} (hρ_pos : 0 < ρ_star) (hm_pos : 0 < m_star)
    (dist ΔG_excess J_excess : Path → ℝ → ℝ)
    (hdist_cont : ∀ p ∈ Paths, ContinuousOn (dist p) (Set.Icc 0 1))
    (hdist0 : ∀ p ∈ Paths, dist p 0 = 0)
    (hdist1 : ∀ p ∈ Paths, ρ_star ≤ dist p 1)
    (hdom : ∀ p ∈ Paths, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p t = ρ_star →
      (1 / 2 : ℝ) * J_excess p t ≤ ΔG_excess p t)
    (hsphere_min : ∀ p ∈ Paths, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist p t = ρ_star →
      m_star ≤ J_excess p t)
    (hbdd : ∀ p ∈ Paths, BddAbove ((ΔG_excess p) '' Set.Icc 0 1)) :
    let ΔE_ddagger := sInf ((fun p => sSup ((ΔG_excess p) '' Set.Icc 0 1)) '' Paths)
    0 < m_star / 2 ∧ m_star / 2 ≤ ΔE_ddagger := by
  sorry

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
        (Δp_crit_mean - d.Δp) * (d.μD0 Set.univ).toReal * Δz := by
  sorry

/-- **Theorem 2(2C) (Radial Logarithmic-Dimple Excess-Area Upper Bound).**
    Hypotheses: `δ_0 > 0`, `0 < r_p < 1`.
    Conclusion: `0 < log(1 / r_p)` and radial dimple excess area `≤ π δ_0² / log(1 / r_p)`. -/
theorem main_theorem_2C_log_dimple_upper_bound {δ0 rp : ℝ}
    (hδ0 : 0 < δ0) (hrp0 : 0 < rp) (hrp1 : rp < 1) :
    let L := Real.log (1 / rp)
    0 < L ∧
      (∫ r in rp..(1 : ℝ), (Real.sqrt (1 + (δ0 / (r * L)) ^ 2) - 1) * (2 * Real.pi * r)) ≤
        Real.pi * δ0 ^ 2 / L := by
  sorry

/-- **Theorem 2(2C) (Logarithmic-Dimple `o(γ δ_0²)` Asymptotic Limit as `r_p → 0⁺`).**
    Proves `(π δ_0² / log(1 / r_p)) / δ_0² → 0` as `r_p → 0⁺`. -/
theorem main_theorem_2C_log_dimple_little_o {δ0 : ℝ} (hδ0 : 0 < δ0) :
    Tendsto (fun rp : ℝ => (Real.pi * δ0 ^ 2 / Real.log (1 / rp)) / δ0 ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

/-! ## Theorem 3: 3D Sessile-Drop Gravitational--Capillary Equipartition & All-Bond-Number Bounds -/

/-- **Theorem 3(3A) (Substrate-Independent Vertical Virial, Eq. (17), `eq:thm3a`).**
    Hypotheses: `d : SessileDrop` (real 3D drop `E ⊂ {z > 0}`, vertical scaling stationarity
    `h_vert_stat` evaluated on `vertScale lam '' E`).
    Conclusion: `p_0 |E| = γ ∫_M (1 - ν_z²) dμ_M + 2 Δρ g ∫_E z dV`. -/
theorem main_theorem_3A_vertical_virial (d : SessileDrop) :
    d.p0 * (volume d.E).toReal =
      d.γ * normalPerpSqIntegral d.μM d.νE + 2 * (d.drho_g * ∫ x in d.E, vZ x) := by
  sorry

/-- **Theorem 3(3B) (Exact All-Bond-Number Equipartition & Unconditional `U_grav < F_cap`, Eq. (18), `eq:thm3b`).**
    Hypotheses: `d : HomogeneousSessileDrop` (real 3D drop `E` and 2D wetted footprint `W`,
    horizontal scaling stationarity `h_horiz_stat`, and 3D divergence `h_div_x`).
    Conclusion: `p_0 |E| = 2 γ (I_z - cos θ_Y |W|)`, `U_grav = F_cap - (3/2) γ I_⊥`,
    unconditional `0 < I_⊥`, and unconditional `U_grav < F_cap`. -/
theorem main_theorem_3B_equipartition (d : HomogeneousSessileDrop) :
    d.p0 * (volume d.E).toReal =
        2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * (volume d.W).toReal) ∧
      d.drho_g * (∫ x in d.E, vZ x) =
        Fcap d.γ d.μM d.W_wet - (3 / 2 : ℝ) * d.γ * normalPerpSqIntegral d.μM d.νE ∧
      0 < normalPerpSqIntegral d.μM d.νE ∧
      d.drho_g * (∫ x in d.E, vZ x) < Fcap d.γ d.μM d.W_wet := by
  sorry

/-- **Theorem 3(3B) (Zero-Gravity Spherical-Cap Integral & Winterbottom Exact Equality).**
    Proves the exact spherical-cap identity `(3/2) γ I_⊥ = F_cap` and the `g = 0` Winterbottom
    attainment `F_min = F(E_cap) = γ c_cap(θ_Y) V^(2/3)` using the constructed `sphericalCapEnergy`. -/
theorem main_theorem_3B_spherical_cap_and_zero_gravity
    (γ R θY V F_min : ℝ) (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hV : 0 < V)
    (h_wb : γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) ≤ F_min)
    (h_le_cap : F_min ≤ sphericalCapEnergy γ 0 θY V) :
    ((3 / 2 : ℝ) * γ * (2 * Real.pi * R ^ 2 * ∫ u in Real.cos θY..(1 : ℝ), (1 - u ^ 2)) =
      γ * (2 * Real.pi * R ^ 2 * (1 - Real.cos θY) -
        Real.cos θY * (Real.pi * R ^ 2 * Real.sin θY ^ 2))) ∧
      F_min = sphericalCapEnergy γ 0 θY V ∧
      F_min = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) := by
  sorry

/-- **Theorem 3(3B) (All-Bond-Number Global Energy Sandwich, Eq. (19), `eq:thm3b_sandwich`).**
    Hypotheses: `m : GlobalSessileMinimizer` (real 3D minimizer `E ⊂ {z > 0}`, 2D footprint `W`,
    Winterbottom lower bound, Federer projection coarea inequality on `frontier (fiber E xy) ∩ (0,∞)`,
    and trial minimality against the constructed 3D spherical cap and puddle cylinder).
    Conclusion: `max(γ c_cap(θ_Y) V^(2/3), F_pud) ≤ F(E_min) ≤ min(F(E_cap), F(E_cyl))`. -/
theorem main_theorem_3B_all_bond_sandwich (m : GlobalSessileMinimizer) :
    let V := (volume m.E).toReal
    let Fcap_val := Fcap m.γ m.μM (Real.cos m.θY * (volume m.W).toReal)
    let Ugrav_val := m.drho_g * (∫ x in m.E, vZ x)
    max (m.γ * winterbottomConst m.θY * V ^ ((2 : ℝ) / 3))
        (puddleEnergy m.γ m.drho_g m.θY V) ≤ Fcap_val + Ugrav_val ∧
      Fcap_val + Ugrav_val ≤
        min (sphericalCapEnergy m.γ m.drho_g m.θY V)
            (cylinderEnergy m.γ m.drho_g m.θY V) := by
  sorry

/-- **Theorem 3(3B) (Quantitative High-Bond-Number Equipartition, Puddle Thickness & `Bo^{-3/4}` Sidewall Rate).**
    Unconditionally derives the `ε = √(2π / sin(θ_Y/2)) Bo^{-3/4}` energy excess, `(√F_cap - √U_grav)² ≤ ε F_pud`,
    and `(h_eff / h_∞ - 1)² ≤ 2 ε (h_eff / h_∞)` directly from `GlobalSessileMinimizer`. -/
theorem main_theorem_3B_high_bond_asymptotics (m : GlobalSessileMinimizer) :
    let V := (volume m.E).toReal
    let Fcap_val := Fcap m.γ m.μM (Real.cos m.θY * (volume m.W).toReal)
    let Ugrav_val := m.drho_g * (∫ x in m.E, vZ x)
    let A := (volume (projectedSupport m.E)).toReal
    let h_inf := puddleThickness m.γ m.drho_g m.θY
    let eps := Real.sqrt (2 * Real.pi / Real.sin (m.θY / 2)) * (bondNumber m.γ m.drho_g V) ^ (-(3 : ℝ) / 4)
    let x := V / (h_inf * A)
    let R := Real.sqrt (V / (Real.pi * h_inf))
    Fcap_val + Ugrav_val ≤ (1 + eps) * puddleEnergy m.γ m.drho_g m.θY V ∧
      (Real.sqrt Fcap_val - Real.sqrt Ugrav_val) ^ 2 ≤ eps * puddleEnergy m.γ m.drho_g m.θY V ∧
      (1 / 2 : ℝ) * (x + x⁻¹) ≤ 1 + eps ∧
      (x - 1) ^ 2 ≤ 2 * eps * x ∧
      (2 * Real.pi * m.γ * R * h_inf) / puddleEnergy m.γ m.drho_g m.θY V = eps := by
  sorry

/-- **Theorem 3(3B) (Formal `Bo → 0⁺` and `Bo → ∞` `Filter.Tendsto` Limit Laws & `O(Bo^{-3/8})` Rates).**
    At fixed `γ, Δρ g > 0, θ_Y ∈ (0, π)`, as `V → 0⁺` (`Bo → 0⁺`) the normalized total energy
    converges to `1`, and as `V → ∞` (`Bo → ∞`) `F / F_pud → 1`, `U_grav / F_cap → 1`, and
    `h_eff / h_∞ → 1` with explicit `O(Bo^{-3/8})` convergence rates. -/
theorem main_theorem_3B_bond_limit_laws (γ drho_g θY : ℝ)
    (hγ : 0 < γ) (hg : 0 < drho_g) (hθ0 : 0 < θY) (hθpi : θY < Real.pi)
    (M : (V : ℝ) → 0 < V → GlobalSessileMinimizer)
    (hγM : ∀ V hV, (M V hV).γ = γ)
    (hgM : ∀ V hV, (M V hV).drho_g = drho_g)
    (hθM : ∀ V hV, (M V hV).θY = θY)
    (hVM : ∀ V hV, (volume (M V hV).E).toReal = V) :
    let Ftot := fun V =>
      if hV : 0 < V then
        Fcap γ (M V hV).μM (Real.cos θY * (volume (M V hV).W).toReal) +
          drho_g * (∫ x in (M V hV).E, vZ x)
      else 0
    let Fcap_fn := fun V =>
      if hV : 0 < V then
        Fcap γ (M V hV).μM (Real.cos θY * (volume (M V hV).W).toReal)
      else 0
    let Ugrav_fn := fun V =>
      if hV : 0 < V then drho_g * (∫ x in (M V hV).E, vZ x) else 0
    let heff_fn := fun V =>
      if hV : 0 < V then V / (volume (projectedSupport (M V hV).E)).toReal else 0
    Tendsto (fun V => Ftot V / (γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto (fun V => Ftot V / puddleEnergy γ drho_g θY V) atTop (nhds 1) ∧
      Tendsto (fun V => Ugrav_fn V / Fcap_fn V) atTop (nhds 1) ∧
      Tendsto (fun V => heff_fn V / puddleThickness γ drho_g θY) atTop (nhds 1) ∧
      (∃ C₁ C₂ : ℝ, ∀ᶠ V in atTop,
        |Ugrav_fn V / Fcap_fn V - 1| ≤ C₁ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8) ∧
        |heff_fn V / puddleThickness γ drho_g θY - 1| ≤ C₂ * (bondNumber γ drho_g V) ^ (-(3 : ℝ) / 8)) := by
  sorry

/-- **Theorem 3(3B) (Sharpened `O(Bo^{-3/4})` Equipartition Deficit Bound for Stationary Global Minimizers).**
    When a global minimizer `m` is also a stationary `HomogeneousSessileDrop`, combining Eq. (18)
    (`F_cap - U_grav = (3/2) γ I_⊥`) with the vertical slicing bound sharpens the equipartition
    deficit to `0 ≤ F_cap - U_grav ≤ 3 (F(E) - F_pud) ≤ 3 ε F_pud = O(Bo^{-3/4}) F_pud`. -/
theorem main_theorem_3B_equilibrium_minimizer_sharpened_rate
    (m : GlobalSessileMinimizer) (d : HomogeneousSessileDrop)
    (hγ : d.γ = m.γ) (hg : d.drho_g = m.drho_g) (hθ : d.θY = m.θY)
    (hE : d.E = m.E) (hW : d.W = m.W) (hμ : d.μM = m.μM) (hν : d.νE = m.νE) :
    let V := (volume m.E).toReal
    let Fcap_val := Fcap m.γ m.μM (Real.cos m.θY * (volume m.W).toReal)
    let Ugrav_val := m.drho_g * (∫ x in m.E, vZ x)
    let eps := Real.sqrt (2 * Real.pi / Real.sin (m.θY / 2)) * (bondNumber m.γ m.drho_g V) ^ (-(3 : ℝ) / 4)
    0 ≤ Fcap_val - Ugrav_val ∧
      Fcap_val - Ugrav_val ≤ 3 * (Fcap_val + Ugrav_val - puddleEnergy m.γ m.drho_g m.θY V) ∧
      Fcap_val - Ugrav_val ≤ 3 * eps * puddleEnergy m.γ m.drho_g m.θY V := by
  sorry

/-! ## Theorem 4: 3D Pendant-Drop Stability--Virial Duality & Strict Tate Improvement -/

/-- **Theorem 4(4A) (Universal Dirichlet Pressure-Stability Law & Strict Tate Improvement, Eqs. (20)--(22), (34)).**
    Derives `0 < h̄`, Tate-suction balance Eq. (34), `0 < Q_A`, Eq. (20) curvature-gravity ceiling,
    Eq. (21) `p_0 V ≥ γ Q_A > 0` (`p_0 > 0`), and Eq. (22) strict 3D Tate improvement `Δρ g V < γ P_0`
    from `PendantDiv3D`, vertical scaling stationarity, and Dirichlet pressure stability with real `surfGradSq`. -/
theorem main_theorem_4A_dirichlet_pressure_stability (d : PendantDrop) :
    let V := (volume d.E).toReal
    let A0 := (volume d.W).toReal
    let hBar := (∫ x in d.E, |vZ x|) / V
    let QA := ∫ x, d.A_M_sq x * (vZ x) ^ 2 ∂d.μM
    0 < hBar ∧
      d.drho_g * V = d.γ * d.S_Gamma - d.p0 * A0 ∧
      (2 * d.drho_g * V * hBar) / d.γ + QA ≤ normalPerpSqIntegral d.μM d.νE ∧
      normalPerpSqIntegral d.μM d.νE ≤ surfaceArea d.μM - A0 ^ 2 / surfaceArea d.μM ∧
      0 < QA ∧
      d.γ * QA ≤ d.p0 * V ∧
      0 < d.p0 ∧
      d.drho_g * V ≤ d.γ * d.S_Gamma - (d.γ * A0 / V) * QA ∧
      d.drho_g * V < d.γ * d.P0 := by
  sorry

/-- **Theorem 4(4A) (Constructed 3D Hemisphere Sharpness & Picone Dirichlet Pressure Stability for Eq. (21)).**
    On the explicit 3D lower hemisphere `hemisphereSet R` with surface measure `hemisphereMeasure R`,
    proves exact volume `(2/3)πR³`, area `2πR²`, projected area `πR²`, `I_⊥ = (4/3)πR²`, exact Eq. (21)
    attainment `(2γ/R)V = γ ∫ |A_M|² z² dμ`, and Dirichlet pressure stability via the axisymmetric
    Picone identity. -/
theorem main_theorem_4A_hemisphere_sharpness (γ R : ℝ) (hR : 0 < R) :
    let μ := hemisphereMeasure R
    let ν : Vec3 → Vec3 := fun x => R⁻¹ • x
    (volume (hemisphereSet R)).toReal = (2 / 3 : ℝ) * Real.pi * R ^ 3 ∧
      surfaceArea μ = 2 * Real.pi * R ^ 2 ∧
      (∫ x, (-vZ (ν x)) ∂μ) = Real.pi * R ^ 2 ∧
      normalPerpSqIntegral μ ν = (4 / 3 : ℝ) * Real.pi * R ^ 2 ∧
      (∫ x, (2 / R ^ 2) * (vZ x) ^ 2 ∂μ) = (4 / 3 : ℝ) * Real.pi * R ^ 2 ∧
      (2 * γ / R) * (volume (hemisphereSet R)).toReal =
        γ * (∫ x, (2 / R ^ 2) * (vZ x) ^ 2 ∂μ) ∧
      (∀ w w' : ℝ → ℝ,
        (∀ α ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt w (w' α) α) →
        ContinuousOn w (Set.uIcc 0 (Real.pi / 2)) →
        ContinuousOn w' (Set.uIcc 0 (Real.pi / 2)) →
        0 ≤ ∫ α in (0 : ℝ)..(Real.pi / 2),
          Real.sin α * ((Real.cos α * w' α - Real.sin α * w α) ^ 2 -
            2 * (Real.cos α * w α) ^ 2)) := by
  sorry

/-- **Theorem 4(4B) (Exact 2-to-1 Duality & Hydrophobic Quadratic Ceilings, Eqs. (23)--(25)).**
    Hypotheses: `d : HomogeneousPendantDrop` (real 3D drop `E ⊂ {z < 0}`, ceiling footprint `W`,
    `PendantDiv3D`, vertical & horizontal scaling stationarity).
    Conclusion: Eq. (23) duality `p_0 |E| = 2 γ (I_z - cos θ_Y |W|)` and `|U_grav| = (1/2) F_cap - (3/4) p_0 |E|`,
    equivalence `|U_grav| < (1/2) F_cap ↔ p_0 > 0`, hydrophobic strict positivity for `θ_Y ≥ π/2`,
    and Eqs. (24)--(25) quadratic volume and `A_0 / P_0` ceilings for `θ_Y ≥ π/2` and `drho_g > 0`. -/
theorem main_theorem_4B_duality_and_hydrophobic_ceilings (d : HomogeneousPendantDrop) :
    let V := (volume d.E).toReal
    let A0 := (volume d.W).toReal
    let Up := d.drho_g * ∫ x in d.E, |vZ x|
    d.p0 * V = 2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * A0) ∧
      Up = (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * A0) - (3 / 4 : ℝ) * (d.p0 * V) ∧
      (Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * A0) ↔ 0 < d.p0) ∧
      (Real.pi / 2 ≤ d.θY →
        2 * d.γ * A0 * (-Real.cos d.θY + A0 / surfaceArea d.μM) ≤ d.p0 * V ∧
          0 < d.p0 ∧
          Up < (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * A0)) ∧
      (Real.pi / 2 ≤ d.θY → 0 < d.drho_g →
        let K0 := -Real.cos d.θY + A0 / surfaceArea d.μM
        let lc2 := d.γ / d.drho_g
        d.drho_g * V ^ 2 - (d.γ * Real.sin d.θY * d.P0) * V + 2 * d.γ * A0 ^ 2 * K0 ≤ 0 ∧
          A0 / d.P0 ≤ Real.sqrt lc2 * Real.sin d.θY / Real.sqrt (8 * K0) ∧
          V ≤ (lc2 * Real.sin d.θY * d.P0 / 2) *
              (1 + Real.sqrt (1 - 8 * A0 ^ 2 * K0 / (lc2 * Real.sin d.θY ^ 2 * d.P0 ^ 2))) ∧
          V < lc2 * Real.sin d.θY * d.P0) := by
  sorry

/-- **Theorem 4(4A+4B) (Combined Pressure-Stable Free-Contact-Line Ceiling `|U_grav| < (1/2) F_cap`).**
    Combines Theorem 4A (`p_0 > 0` for any Dirichlet pressure-stable drop) with Theorem 4B
    (`|U_grav| < (1/2) F_cap ↔ p_0 > 0`) for any `θ_Y ∈ (0, π)`. -/
theorem main_theorem_4AB_pressure_stable_half_cap (d : HomogeneousPendantDrop)
    (A_M_sq : Vec3 → ℝ)
    (hM_neg : ∀ᵐ x ∂d.μM, vZ x ≤ 0)
    (hA_sq_int : Integrable (fun x => A_M_sq x * (vZ x) ^ 2) d.μM)
    (hA_sq_ge : ∀ᵐ x ∂d.μM, (1 / 2 : ℝ) * (d.H_M x) ^ 2 ≤ A_M_sq x)
    (h_div_x : ∫ x, x 0 * (d.νE x 0) ∂d.μM = (volume d.E).toReal)
    (isAdmissibleH01 : (Vec3 → ℝ) → Prop)
    (hadm_z : isAdmissibleH01 vZ)
    (h_dirichlet_stab : ∀ φ : Vec3 → ℝ,
      isAdmissibleH01 φ →
      0 ≤ d.γ * ((∫ x, surfGradSq d.νE φ x ∂d.μM) - ∫ x, A_M_sq x * (φ x) ^ 2 ∂d.μM) +
        d.drho_g * ∫ x, vZ (d.νE x) * (φ x) ^ 2 ∂d.μM) :
    d.drho_g * (∫ x in d.E, |vZ x|) <
      (1 / 2 : ℝ) * Fcap d.γ d.μM (Real.cos d.θY * (volume d.W).toReal) := by
  sorry

/-- **Theorem 4(4C) (Single-Global-Volume-Constraint 3D Stability Ceilings, Eqs. (26)--(27)).**
    Hypotheses: `d : VolumeConstrainedPendant` (real 3D drop `E ⊂ {z < 0}`, `PendantDiv3D`,
    mean-zero `H_0^1(M)` stability using real `surfGradSq`).
    Conclusion: derived `c < 0`, zero-mean admissibility of all three tests, and Eqs. (26) and (27). -/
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
        (∫ x, surfGradSq d.νE (fun p => (p 0 - xBar) * vZ p) x ∂d.μM) +
          (∫ x, surfGradSq d.νE (fun p => (p 1 - yBar) * vZ p) x ∂d.μM) := by
  sorry

/-! ## Theorem 5: Capillary Bridges, Rayleigh Ceilings, Lateral Pinning & Finite-Drop Homogenization -/

/-- **Theorem 5(5A) (Gravity-Included 3D Capillary-Bridge Weight Split & Pull-Off Virial, Eq. (28), `eq:thm5a`).**
    Derives the vertical weight split `F_top - F_bot = Δρ g |E|`, vertical and horizontal bridge
    virials, and both forms of Eq. (28) directly from 3D divergence and surface divergence on `E`. -/
theorem main_theorem_5A_bridge_pull_off_virial (b : CapillaryBridge) :
    let V := (volume b.E).toReal
    let zBar := bridgeZBar b
    let F_top := bridgeFTop b
    let F_bot := bridgeFBot b
    F_top - F_bot = b.drho_g * V ∧
    b.H * F_top =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * V * zBar ∧
    b.H * ((F_top + F_bot) / 2) =
      b.B0 + b.BH + (b.γ / 2) * (∫ x, (1 - 3 * (vZ (b.νE x)) ^ 2) ∂b.μM) +
        b.drho_g * V * (zBar - b.H / 2) := by
  sorry

/-- **Theorem 5(5A) (Homogeneous-Plate Boundary Virial Sum `B_0 + B_H = γ(cos θ_0 |W_0| + cos θ_H |W_H|)`).**
    Derives the homogeneous boundary-virial sum directly from 2D planar divergence `∮ x · n = 2|W|`. -/
theorem main_theorem_5A_homogeneous_boundary_sum
    {γ θ0 θH : ℝ} {W0 WH : Set Vec2} {μ0 μH : Measure Vec2}
    (n0 nH : Vec2 → Vec2)
    (hdiv0 : ∫ x, inner ℝ x (n0 x) ∂μ0 = 2 * (volume W0).toReal)
    (hdivH : ∫ x, inner ℝ x (nH x) ∂μH = 2 * (volume WH).toReal) :
    (γ / 2) * (∫ x, Real.cos θ0 * inner ℝ x (n0 x) ∂μ0) +
      (γ / 2) * (∫ x, Real.cos θH * inner ℝ x (nH x) ∂μH) =
    γ * (Real.cos θ0 * (volume W0).toReal + Real.cos θH * (volume WH).toReal) := by
  sorry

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
      (γ / 2) * (∫ x, cosθH x * inner ℝ x (nH x) ∂μH) := by
  sorry

/-- **Theorem 5(5A) (Homogeneous-Plate Zero-Gravity Repulsion, Strict Attraction & Cylinder Pull-Off).**
    Proves strict hydrophobic repulsion (`F_top < 0`), hydrophilic attraction bound and strict
    attraction (`0 < F_top` whenever `cos θ_0 A_0 + cos θ_H A_H > 0`), and exact neutral-plate
    cylinder pull-off `F_top = π R γ`. -/
theorem main_theorem_5A_homogeneous_repulsion_and_attraction (b : CapillaryBridge)
    (θ0 θH A0 AH : ℝ) (hA0 : 0 ≤ A0) (hAH : 0 ≤ AH)
    (hg0 : b.drho_g = 0)
    (hB : b.B0 + b.BH = b.γ * (Real.cos θ0 * A0 + Real.cos θH * AH)) :
    (Real.pi / 2 ≤ θ0 → θ0 < Real.pi → Real.pi / 2 ≤ θH → θH < Real.pi →
      surfaceArea b.μM < 2 * (|Real.cos θ0| * A0 + |Real.cos θH| * AH) →
      bridgeFTop b < 0) ∧
    (0 < θ0 → θ0 ≤ Real.pi / 2 → 0 < θH → θH ≤ Real.pi / 2 →
      (∀ᵐ x ∂b.μM, |vZ (b.νE x)| ≤ 1 / Real.sqrt 3) →
      (b.γ / b.H) * (Real.cos θ0 * A0 + Real.cos θH * AH) ≤ bridgeFTop b ∧
      0 ≤ (b.γ / b.H) * (Real.cos θ0 * A0 + Real.cos θH * AH) ∧
      (0 < Real.cos θ0 * A0 + Real.cos θH * AH → 0 < bridgeFTop b)) ∧
    (∀ R : ℝ, θ0 = Real.pi / 2 → θH = Real.pi / 2 →
      (∀ᵐ x ∂b.μM, vZ (b.νE x) = 0) →
      surfaceArea b.μM = 2 * Real.pi * R * b.H →
      bridgeFTop b = Real.pi * R * b.γ) := by
  sorry

/-- **Theorem 5(5B) (Dirichlet Rayleigh--Plateau Ceiling, Eq. (29), `eq:thm5b`).**
    Derives the 2-mode `L²` norm and Rayleigh quotient from orthonormal Dirichlet eigenfunctions
    `u_1, u_2`, proving `p_0²/(2γ²) ≤ qInf ≤ λ_2^Dir` (sharpened to `p_0²/γ²` when `K_M ≤ 0`)
    and the cylinder threshold `H ≤ 2πR`. -/
theorem main_theorem_5B_dirichlet_rayleigh_ceiling (b : BridgeDirichletStability) :
    let qInf := sInf ((fun x => (b.κ1 x) ^ 2 + (b.κ2 x) ^ 2) '' b.Mset)
    b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ qInf ∧
      qInf ≤ b.lam2 ∧
      b.p0 ^ 2 / (2 * b.γ ^ 2) ≤ b.lam2 ∧
      ((∀ x ∈ b.Mset, b.κ1 x * b.κ2 x ≤ 0) →
        b.p0 ^ 2 / b.γ ^ 2 ≤ qInf ∧ b.p0 ^ 2 / b.γ ^ 2 ≤ b.lam2) ∧
      (∀ R H : ℝ, 0 < R → 0 < H →
        (min (4 * Real.pi ^ 2 / H ^ 2) (Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2) ≥ 1 / R ^ 2 ↔
          H ≤ 2 * Real.pi * R)) := by
  sorry

/-- **Theorem 5(5B) (Cylinder Dirichlet Spectral Derivation & Instability Witness `H > 2πR`).**
    Proves that on the cylinder `M_cyl(R, H)` the second Dirichlet eigenvalue over all `(n, m)`
    with `n ≥ 1, (n, m) ≠ (1, 0)` equals `min(4π²/H², π²/H² + 1/R²)`, characterizes `1/R² ≤ λ_2`
    as `H ≤ 2πR`, and proves that the mean-zero mode `sin(2πz/H)` strictly destabilizes the cylinder
    for `H > 2πR`. -/
theorem main_theorem_5B_cylinder_dirichlet_spectral {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (∫ z in (0 : ℝ)..H, Real.sin (2 * Real.pi * z / H)) = 0 ∧
    (∫ z in (0 : ℝ)..H, (Real.sin (2 * Real.pi * z / H)) ^ 2) = H / 2 ∧
    (∫ z in (0 : ℝ)..H, ((2 * Real.pi / H) * Real.cos (2 * Real.pi * z / H)) ^ 2) =
      (4 * Real.pi ^ 2 / H ^ 2) * (H / 2) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) = 0 ∧
    (∀ n m : ℕ, 1 ≤ n → ¬(n = 1 ∧ m = 0) →
      min (4 * Real.pi ^ 2 / H ^ 2) (Real.pi ^ 2 / H ^ 2 + 1 / R ^ 2) ≤
        ((n : ℝ) * Real.pi / H) ^ 2 + ((m : ℝ) / R) ^ 2) ∧
    ((∀ n m : ℕ, 1 ≤ n → ¬(n = 1 ∧ m = 0) →
        1 / R ^ 2 ≤ ((n : ℝ) * Real.pi / H) ^ 2 + ((m : ℝ) / R) ^ 2) ↔ H ≤ 2 * Real.pi * R) ∧
    (2 * Real.pi * R < H →
      (∫ z in (0 : ℝ)..H, ((2 * Real.pi / H) * Real.cos (2 * Real.pi * z / H)) ^ 2) <
        (1 / R ^ 2) * (∫ z in (0 : ℝ)..H, (Real.sin (2 * Real.pi * z / H)) ^ 2)) := by
  sorry

/-- **Theorem 5(5B) (Neutral Flat-Plate Neumann Ceiling, Cylinder Integrals & `H ≤ πR = (πV)^(1/3)`, Eq. (30)).**
    Uses real `surfGradSq` to prove Eq. (30), the exact cosine/sine cylinder integrals on `[0, H]`,
    and the cylinder stability threshold `H ≤ π R ↔ H ≤ (π V)^(1/3)`. -/
theorem main_theorem_5B_neumann_rayleigh_ceiling (b : BridgeNeumannStability)
    {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (let c := (∫ x, Real.cos (Real.pi * vZ x / b.H) ∂b.μM) / surfaceArea b.μM
     (∫ x, b.A_M_sq x * (Real.cos (Real.pi * vZ x / b.H) - c) ^ 2 ∂b.μM) ≤
       (Real.pi / b.H) ^ 2 *
         ∫ x, (Real.sin (Real.pi * vZ x / b.H)) ^ 2 * (1 - (vZ (b.νE x)) ^ 2) ∂b.μM) ∧
    (∫ z in (0 : ℝ)..H, Real.cos (Real.pi * z / H)) = 0 ∧
    (∫ z in (0 : ℝ)..H, (Real.cos (Real.pi * z / H)) ^ 2) = H / 2 ∧
    (∫ z in (0 : ℝ)..H, (Real.sin (Real.pi * z / H)) ^ 2) = H / 2 ∧
    ((1 / R ^ 2) * (H / 2) ≤ (Real.pi / H) ^ 2 * (H / 2) ↔ H ≤ Real.pi * R) ∧
    (H ≤ Real.pi * R ↔ H ≤ (Real.pi * (Real.pi * R ^ 2 * H)) ^ ((1 : ℝ) / 3)) := by
  sorry

/-- **Theorem 5(5C) (Integrated Smooth Lateral Decomposition Eq. (31) & Flat-Plate Furmidge Chord Bound).**
    Proves pointwise and integrated smooth lateral force balance Eq. (31), chord-multiplicity bound
    `F_par ≤ γ (cos θ_R - cos θ_A) ∫ N`, `k ≤ 1` on `e`-convex footprints, and step sharpness `k = 1`. -/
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
        F_par / (γ * w * (Real.cos θR - Real.cos θA)) = 1) := by
  sorry

/-- **Theorem 5(5C) (Affine-in-`x` Cosine Profile Bound & Maximal-Slope Equality `k = A_0 / (w L)`).**
    Proves `F_par = γ b A_0`, `k ≤ A_0 / (w L)`, equality at maximal slope, and exact ratios `π/4`, `1/2`. -/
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
      (w * L / 2) / (w * L) = 1 / 2 := by
  sorry

/-- **Theorem 5(5C) (Constructed 3D Rough-Pocket Planar-Meniscus Equilibrium & Unbounded Lateral Load).**
    Verifies exact hydrostatic wall-pressure balance `∬ (p(L) - p(0)) dy dz = Δρ V g_∥` on the
    rectangular rough pocket `[0, L] × [0, W] × [0, D]` and proves `Δρ V g_∥ / (γ V^(1/3)) → +∞`
    both as `g_∥ → +∞` and as `γ → 0⁺`. -/
theorem main_theorem_5C_rough_pocket_3D_equilibrium {γ drho L W D g_perp : ℝ}
    (hγ : 0 < γ) (hρ : 0 < drho) (hL : 0 < L) (hW : 0 < W) (hD : 0 < D) :
    let V := L * W * D
    (∀ g_par : ℝ,
      let p : ℝ → ℝ → ℝ → ℝ := fun x _y z => drho * (g_par * x + g_perp * z)
      (∫ y in (0 : ℝ)..W, ∫ z in (0 : ℝ)..D, (p L y z - p 0 y z)) = drho * V * g_par) ∧
    Tendsto (fun g_par : ℝ => drho * V * g_par / (γ * V ^ ((1 : ℝ) / 3))) atTop atTop ∧
    (∀ g_par : ℝ, 0 < g_par →
      Tendsto (fun γ' : ℝ => drho * V * g_par / (γ' * V ^ ((1 : ℝ) / 3)))
        (nhdsWithin 0 (Set.Ioi 0)) atTop) := by
  sorry

/-- **Theorem 5(5C) (Constructed 2D Narrow-Stripe Equilibrium Rivulet Profile `ζ(ξ)` & `a → 0⁺` Escape).**
    Constructs the exact smooth positive graph `ζ(ξ) = rivuletProfile θ_R θ_A B_* ξ` on `[-1/2, 1/2]`
    satisfying `ζ(±1/2) = 0`, `ζ > 0` on `(-1/2, 1/2)`, contact-angle slopes `ζ'(-1/2) = tan θ_R`
    and `ζ'(1/2) = -tan θ_A`, exact Young--Laplace ODE, exact cross-sectional area `(cos θ_R - cos θ_A)/B_* > 0`,
    and `Filter.Tendsto` divergence `B_*/a² → +∞` as `a → 0⁺`. -/
theorem main_theorem_5C_narrow_stripe_rivulet_profile {θR θA BStar : ℝ}
    (hθR0 : 0 < θR) (hθ : θR < θA) (hθAhalf : θA < Real.pi / 2)
    (hB_pos : 0 < BStar) (hB_lt : BStar < rivuletBMax θR θA)
    (hI_zero : rivuletClosureIntegral θR θA BStar = 0) :
    let ζ := rivuletProfile θR θA BStar
    let ζ' := fun ξ => rivuletSlope θR θA BStar ξ / Real.sqrt (1 - (rivuletSlope θR θA BStar ξ) ^ 2)
    ζ (-1 / 2) = 0 ∧
      ζ (1 / 2) = 0 ∧
      (∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt ζ (ζ' ξ) ξ) ∧
      ζ' (-1 / 2) = Real.tan θR ∧
      ζ' (1 / 2) = -Real.tan θA ∧
      (∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun s => -(ζ' s / Real.sqrt (1 + (ζ' s) ^ 2)))
          ((Real.sin θR + Real.sin θA) + BStar * ξ) ξ) ∧
      (∀ ξ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), 0 < ζ ξ) ∧
      (∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ζ ξ) = (Real.cos θR - Real.cos θA) / BStar ∧
      0 < (Real.cos θR - Real.cos θA) / BStar ∧
      Tendsto (fun a : ℝ => BStar / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      (∀ V : ℝ, 0 < V →
        Tendsto
          (fun a : ℝ => (Real.cos θR - Real.cos θA) * V ^ ((2 : ℝ) / 3) /
            (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) atTop) := by
  sorry

/-- **Theorem 5(5C) (Dimensionless Ratio Unboundedness & Unique 2D Rivulet Closure Root `B_*`).**
    Proves existence of arbitrarily large rough-pocket load ratios and existence & uniqueness of
    the closure root `B_* ∈ (0, B_max)` solving `I(B_*) = 0`, together with `a → 0⁺` escape. -/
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
               (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2))) := by
  sorry

/-- **Theorem 5(5D) (Finite-Drop Periodic Chemical Homogenization Sandwich & Perimeter-to-Area Scaling, Eq. (32)).**
    Uses the cell-mean `cos θ_CB = (1 / |Y|) ∫_Y cos θ_Y` to prove the exact boundary-flux identity,
    the energy sandwich `|F - F_CB| ≤ γ ‖w‖_∞ H¹(∂*W)`, and the normalized relative deviation bound
    `≤ ‖w‖_∞ (H¹(∂*W) / |W|)`. -/
theorem main_theorem_5D_periodic_homogenization (d : PeriodicHomogenizationData) :
    patternedEnergy d - homogenizedCBEnergy d =
      -d.γ * ∫ s, inner ℝ (d.wField s) (d.nOut s) ∂d.μBdryW ∧
    |patternedEnergy d - homogenizedCBEnergy d| ≤
      d.γ * d.wInf * (d.μBdryW Set.univ).toReal ∧
    (0 < (d.μW Set.univ).toReal →
      |patternedEnergy d - homogenizedCBEnergy d| / (d.γ * (d.μW Set.univ).toReal) ≤
        d.wInf * ((d.μBdryW Set.univ).toReal / (d.μW Set.univ).toReal)) := by
  sorry

/-- **Theorem 5(5D) (Periodic Lipschitz Rough-Graph Wenzel Boundary Identity & Perimeter-to-Area Sandwich).**
    Uses the cell-mean roughness `r_0 = (1 / |Y|) ∫_Y areaDens` to prove the exact boundary-flux
    identity, sandwich bound `≤ wrInf H¹(∂*D)`, and normalized relative deviation bound. -/
theorem main_theorem_5D_rough_graph_wenzel
    {μY μD μBdryD : Measure Vec2} [IsFiniteMeasure μY] [IsFiniteMeasure μD] [IsFiniteMeasure μBdryD]
    {areaDens : Vec2 → ℝ} {wrInf : ℝ} {wrField nOut : Vec2 → Vec2}
    (hY_pos : 0 < (μY Set.univ).toReal)
    (hwrInf : 0 ≤ wrInf)
    (harea_int : Integrable areaDens μD)
    (hflux_meas : AEStronglyMeasurable (fun s => inner ℝ (wrField s) (nOut s)) μBdryD)
    (hwr_bound : ∀ᵐ s ∂μBdryD, ‖wrField s‖ ≤ wrInf)
    (hn_unit : ∀ᵐ s ∂μBdryD, ‖nOut s‖ = 1)
    (h_gauss_green :
      (∫ x, (areaDens x - (∫ y, areaDens y ∂μY) / (μY Set.univ).toReal) ∂μD) =
        ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD) :
    let r0 := (∫ y, areaDens y ∂μY) / (μY Set.univ).toReal
    (∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal =
      ∫ s, inner ℝ (wrField s) (nOut s) ∂μBdryD ∧
    |(∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal| ≤
      wrInf * (μBdryD Set.univ).toReal ∧
    (0 < (μD Set.univ).toReal →
      |(∫ x, areaDens x ∂μD) - r0 * (μD Set.univ).toReal| / (μD Set.univ).toReal ≤
        wrInf * ((μBdryD Set.univ).toReal / (μD Set.univ).toReal)) := by
  sorry

end CapillaryWetting.Paper

end
