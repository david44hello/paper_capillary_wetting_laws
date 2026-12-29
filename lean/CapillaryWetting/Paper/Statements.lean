-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CapillaryWetting.Defs
public import CapillaryWetting.Proofs.OmniphobicOverhang
public import CapillaryWetting.Proofs.BarrierReduction
public import CapillaryWetting.Proofs.SessileEquipartition
public import CapillaryWetting.Proofs.PendantDuality
public import CapillaryWetting.Proofs.BridgePinning

@[expose] public section

open MeasureTheory

namespace CapillaryWetting.Paper

/-!
# Canonical Statements for All Five Main Theorems

This module exports one top-level declaration per numbered claim and sub-claim across
Theorems 1–5 of the manuscript (published version 1, equations (6)–(32)).
Every declaration delegates directly to the corresponding proof in `CapillaryWetting.Proofs.*`.
-/

/-! ## Theorem 1: 3D Omniphobic Overhang Necessity, Projection Elimination, and Pore-Throat Ceilings -/

/-- **Theorem 1(1A) (Overhang Necessity, Eq. (6), `eq:thm1a`).**
    Hypotheses: `eq : OverhangEquilibrium` (packaging the substrate `SigmaS`, Young-angle upper
    trace `θY_plus ∈ (0, π)`, overhang bound `ψ_plus ∈ [0, π]`, surface tension `γ > 0`, and
    the three-case attained-maximum location `MaxLocationData` from Hopf/Gibbs/Clarke inputs)
    together with `hp : 0 < eq.p_top`.
    Conclusion: `∃ x ∈ eq.SigmaS, π < θY_plus x + ψ_plus x` and `π < sSup_{x ∈ SigmaS} (θY_plus x + ψ_plus x)`. -/
theorem main_theorem_1A_overhang_necessity (eq : OverhangEquilibrium) (hp : 0 < eq.p_top) :
    (∃ x ∈ eq.SigmaS, Real.pi < eq.θY_plus x + eq.ψ_plus x) ∧
      Real.pi < sSup ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) :=
  CapillaryWetting.Omniphobic.theorem_1A_overhang_necessity eq hp

/-- **Theorem 1(1A) (Zero-Pressure Marginal Case `p_top = 0`).**
    Hypotheses: `eq : OverhangEquilibrium` and `hp0 : eq.p_top = 0` (with strong maximum principle
    reduction to a boundary contact point in `MaxLocationData.interiorM`).
    Conclusion: `∃ x ∈ eq.SigmaS, π ≤ θY_plus x + ψ_plus x` and `π ≤ sSup_{x ∈ SigmaS} (θY_plus x + ψ_plus x)`. -/
theorem main_theorem_1A_zero_pressure (eq : OverhangEquilibrium) (hp0 : eq.p_top = 0) :
    (∃ x ∈ eq.SigmaS, Real.pi ≤ eq.θY_plus x + eq.ψ_plus x) ∧
      Real.pi ≤ sSup ((fun x => eq.θY_plus x + eq.ψ_plus x) '' eq.SigmaS) :=
  CapillaryWetting.Omniphobic.theorem_1A_zero_pressure eq hp0

/-- **Theorem 1(1A) (Wetting Non-Re-Entrant Impossibility Corollary).**
    Hypotheses: `eq : OverhangEquilibrium` (including `0 ≤ eq.p_top`), wetting substrate
    `∀ x ∈ eq.SigmaS, θY_plus x ≤ π / 2`, and non-re-entrant substrate `∀ x ∈ eq.SigmaS, ψ_plus x ≤ π / 2`.
    Conclusion: `eq.p_top = 0`. -/
theorem main_theorem_1A_wetting_impossibility (eq : OverhangEquilibrium)
    (hwet : ∀ x ∈ eq.SigmaS, eq.θY_plus x ≤ Real.pi / 2)
    (hnonre : ∀ x ∈ eq.SigmaS, eq.ψ_plus x ≤ Real.pi / 2) :
    eq.p_top = 0 :=
  CapillaryWetting.Omniphobic.theorem_1A_wetting_impossibility eq hwet hnonre

/-- **Theorem 1(1A) (Conical-Pore Trigonometric Identity & Sign Equivalence).**
    Hypotheses: `θY ∈ (0, π)`, `ψ ∈ [0, π]`.
    Conclusion: `cos θ_Y (-sin ψ) - sin θ_Y cos ψ = -sin(θ_Y + ψ)` and
    `0 < -sin(θ_Y + ψ) ↔ π < θ_Y + ψ`. -/
theorem main_theorem_1A_conical_pore_sharpness {θY ψ : ℝ}
    (hθ0 : 0 < θY) (hθpi : θY < Real.pi) (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi) :
    Real.cos θY * (-Real.sin ψ) - Real.sin θY * Real.cos ψ = -Real.sin (θY + ψ) ∧
      (0 < -Real.sin (θY + ψ) ↔ Real.pi < θY + ψ) :=
  CapillaryWetting.Omniphobic.theorem_1A_conical_pore_sharpness hθ0 hθpi hψ0 hψpi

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
        d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) * ∫ s, projArcDensity d.tΓ s ∂d.μΓ) :=
  CapillaryWetting.Omniphobic.theorem_1B_universal_proj_bound d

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
      (c * Real.sin θY - u * Real.cos θY) / Real.sqrt (c ^ 2 + u ^ 2) ≤ Real.sin θY :=
  CapillaryWetting.Omniphobic.theorem_1B_tier2_pointwise hθ0 hθhalf hc hu

/-- **Theorem 1(1B) (Smooth-Facet Global Tier II Integrated Pressure Ceiling).**
    Hypotheses: `d : ProjectedForceData`, `θY : Vec3 → ℝ`, positive projected area `hA`,
    integrability `hsin_int`, and a.e. local Tier II traction inequality `htier2`.
    Conclusion: `d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) * ∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ`. -/
theorem main_theorem_1B_tier2_integrated (d : ProjectedForceData) (θY : Vec3 → ℝ)
    (hA : 0 < signedProjArea d.μM d.νE)
    (hsin_int : Integrable (fun s => Real.sin (θY s) * projArcDensity d.tΓ s) d.μΓ)
    (htier2 : ∀ᵐ s ∂d.μΓ, vZ (d.mM s) ≤ Real.sin (θY s) * projArcDensity d.tΓ s) :
    d.Δp ≤ (d.γ / signedProjArea d.μM d.νE) *
      ∫ s, Real.sin (θY s) * projArcDensity d.tΓ s ∂d.μΓ :=
  CapillaryWetting.Omniphobic.theorem_1B_tier2_integrated d θY hA hsin_int htier2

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
          c * Real.cos θY = v * Real.sin θY)) :=
  CapillaryWetting.Omniphobic.theorem_1B_tier3_pointwise hθ0 hθhalf hc hv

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
        (∀ t ∈ Set.Ico (0 : ℝ) tStar, Disjoint (R t '' K) (closure V_air)) :=
  CapillaryWetting.Omniphobic.first_contact_time_exists htrans hdisj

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
      Δp ≤ 2 * γ / R_touch U E V_air :=
  CapillaryWetting.Omniphobic.theorem_1C_general_body_ceiling hγ hRL hRG hball_Hmax hbody_comp hbdd hRth_pos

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
      (β < θY → 0 < Real.cos β - Real.cos θY) :=
  CapillaryWetting.Omniphobic.theorem_1C_bevelled_ridge_sharpness hR ht hβ0 hβhalf hθ0 hθpi hβθ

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
      ((∃ a ∈ Adm, airPocketExcess Δp (vol a) (Q a) = 0) ↔ ∃ a ∈ Adm, Q a = Δp_eq)) :=
  CapillaryWetting.Omniphobic.theorem_1C_weighted_quotient vol Q Adm hvol hne hbdd Δp

/-! ## Theorem 2: Path-Independent 3D Cassie-to-Wenzel Nucleation Barrier Lower Bound -/

/-- **Theorem 2(2A) (3D-to-2D BV Vertical Rearrangement Inequality & Rigidity, Eq. (11), `eq:thm2a`).**
    Hypotheses: `d : CylindricalIntrusion` (packaging `γ > 0`, `Δp ≥ 0`, `H > 0`, `θ_w ∈ (0, π]`,
    hydrophobic floor `θ_b ∈ [π/2, π]`, finite cross-section measure `μD0`, Vol'pert slicing and
    multiplicity-weighted projection inequality `hproj_perim` from Eq. (33)).
    Conclusion: `ΔG(E*) ≤ ΔG(E)` and equality rigidity `mSlice = 1` a.e. on `{h < H}`. -/
theorem main_theorem_2A_vertical_rearrangement (d : CylindricalIntrusion) :
    deltaGRearranged d ≤ deltaG d ∧
      (deltaG d = deltaGRearranged d →
        ∀ᵐ x ∂d.μD0, d.h x < d.H → d.mSlice x = 1) :=
  CapillaryWetting.Barrier.theorem_2A_vertical_rearrangement d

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
    (2 * Real.sqrt 2 - Real.sqrt 5 - 1 < 0) :=
  CapillaryWetting.Barrier.theorem_2A_two_wedge_counterexample hθb0 hθbh hL ht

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
          B_total)) :=
  CapillaryWetting.Barrier.theorem_2B_bregman_calibration d bc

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
    J1D γ Δp βb H Φ a a' aH ≤ ΔG_E :=
  CapillaryWetting.Barrier.theorem_2C_1D_beltrami_reduction hγ hH hβw ha'_nonpos hAac_bounds
    hL_nonneg hΦ_bounds ha_int hint1 hint2 hcoarea_jensen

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
      floor1D v0 - E_C ≤ sSup ((fun t => E_path t - E_C) '' Set.Icc 0 1) :=
  CapillaryWetting.Barrier.theorem_2C_minimax_floor hv_le hv_cont hv0 hv1 hdom hbdd_path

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
        γ * B_val + γ * pinInt - γ * (1 - βb) * aB :=
  CapillaryWetting.Barrier.theorem_2C_fingering_dominance hγ hδ0 hc hκ hβb_le1 haB hpin
    hρ_2 hρ_3 haB_markov ht'_nonpos ht'_int hsqrt_int hT_markov hB_ge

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
      dist t_star = ρ_star ∧ 0 < m_star / 2 ∧ m_star / 2 ≤ ΔG_excess t_star :=
  CapillaryWetting.Barrier.theorem_2C_strict_barrier_positivity hρ_pos hm_pos
    hdist_cont hdist0 hdist1 hdom hsphere_min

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
        (Δp_crit_mean - d.Δp) * (d.μD0 Set.univ).toReal * Δz :=
  CapillaryWetting.Barrier.theorem_2C_uniform_shift_depinning d bc Δz hgrad_eq hDs0 hsing0
    htrace_const haB0 hD0_pos

/-- **Theorem 2(2C) (Radial Logarithmic-Dimple Excess-Area Upper Bound).**
    Hypotheses: `δ_0 > 0`, `0 < r_p < 1`.
    Conclusion: `0 < log(1 / r_p)` and radial dimple excess area `≤ π δ_0² / log(1 / r_p)`. -/
theorem main_theorem_2C_log_dimple_upper_bound {δ0 rp : ℝ}
    (hδ0 : 0 < δ0) (hrp0 : 0 < rp) (hrp1 : rp < 1) :
    let L := Real.log (1 / rp)
    0 < L ∧
      (∫ r in rp..(1 : ℝ), (Real.sqrt (1 + (δ0 / (r * L)) ^ 2) - 1) * (2 * Real.pi * r)) ≤
        Real.pi * δ0 ^ 2 / L :=
  CapillaryWetting.Barrier.theorem_2C_log_dimple_upper_bound hδ0 hrp0 hrp1

/-! ## Theorem 3: 3D Sessile-Drop Gravitational--Capillary Equipartition & All-Bond-Number Bounds -/

/-- **Theorem 3(3A) (Substrate-Independent Vertical Virial, Eq. (17), `eq:thm3a`).**
    Hypotheses: `d : SessileDrop` (packaging `γ > 0`, `V > 0`, `A_0 ≥ 0`, `U_grav ≥ 0`, finite
    surface measure `μM`, a.e. unit normal `νE`, and vertical scaling stationarity `h_vert_stat`).
    Conclusion: `p_0 V = γ ∫_M (1 - ν_z²) dμ_M + 2 U_grav`. -/
theorem main_theorem_3A_vertical_virial (d : SessileDrop) :
    d.p0 * d.V = d.γ * normalPerpSqIntegral d.μM d.νE + 2 * d.Ugrav :=
  CapillaryWetting.Sessile.theorem_3A_vertical_virial d

/-- **Theorem 3(3B) (Exact All-Bond-Number Equipartition, Eq. (18), `eq:thm3b`).**
    Hypotheses: `d : HomogeneousSessileDrop` (extending `SessileDrop` with constant `θ_Y ∈ (0, π)`,
    `W_wet = cos θ_Y A_0`, and horizontal scaling stationarity `h_horiz_stat`).
    Conclusion: `p_0 V = 2 γ (I_z - cos θ_Y A_0)`, `U_grav = F_cap - (3/2) γ I_⊥`, and
    `U_grav < F_cap` whenever `I_⊥ > 0`. -/
theorem main_theorem_3B_equipartition (d : HomogeneousSessileDrop) :
    d.p0 * d.V = 2 * d.γ * (normalZSqIntegral d.μM d.νE - Real.cos d.θY * d.A0) ∧
      d.Ugrav = Fcap d.γ d.μM d.W_wet - (3 / 2 : ℝ) * d.γ * normalPerpSqIntegral d.μM d.νE ∧
      (0 < normalPerpSqIntegral d.μM d.νE → d.Ugrav < Fcap d.γ d.μM d.W_wet) :=
  CapillaryWetting.Sessile.theorem_3B_equipartition d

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
      F_min = F_cap ∧ F_min = γ * winterbottomConst θY * V ^ ((2 : ℝ) / 3) :=
  ⟨CapillaryWetting.Sessile.theorem_3B_spherical_cap_integral γ R θY,
   CapillaryWetting.Sessile.theorem_3B_zero_gravity_winterbottom_equality γ θY V F_min F_cap
     hV h_wb h_le_cap h_cap_eq⟩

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
              puddleThickness m.γ m.drho_g m.θY) :=
  CapillaryWetting.Sessile.theorem_3B_all_bond_sandwich m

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
           (bondNumber m.γ m.drho_g m.V) ^ (-(3 : ℝ) / 4)) :=
  let h1 := CapillaryWetting.Sessile.theorem_3B_high_bond_asymptotics m ε hε hup
  let h2 := CapillaryWetting.Sessile.theorem_3B_cylinder_excess_rate m.γ m.drho_g m.θY m.V
    m.hγ m.hg m.hθ0 m.hθpi m.hV
  ⟨h1.1, h1.2, h2⟩

/-! ## Theorem 4: 3D Pendant-Drop Stability--Virial Duality & Strict Tate Improvement -/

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
      d.drho_g * d.V < d.γ * d.P0 :=
  CapillaryWetting.Pendant.theorem_4A_dirichlet_pressure_stability d

/-- **Theorem 4(4A) (Zero-Gravity Hemisphere Integral Identity Corresponding to Eq. (21)).**
    Hypotheses: `γ : ℝ`, `R : ℝ`, `hR : R ≠ 0`.
    Conclusion: `(2 γ / R) ((2/3) π R³) = γ (2 π R² ∫_0^1 (2/R²) (R u)² du)`. -/
theorem main_theorem_4A_hemisphere_sharpness (γ R : ℝ) (hR : R ≠ 0) :
    (2 * γ / R) * ((2 / 3 : ℝ) * Real.pi * R ^ 3) =
      γ * (2 * Real.pi * R ^ 2 * ∫ u in (0 : ℝ)..(1 : ℝ), (2 / R ^ 2) * (R * u) ^ 2) :=
  CapillaryWetting.Pendant.theorem_4A_hemisphere_sharpness γ R hR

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
          d.V < lc2 * Real.sin d.θY * d.P0) :=
  CapillaryWetting.Pendant.theorem_4B_duality_and_hydrophobic_ceilings d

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
          (∫ x, d.gradSq (fun p => (p 1 - yBar) * vZ p) x ∂d.μM) :=
  CapillaryWetting.Pendant.theorem_4C_volume_constrained_ceilings d

/-! ## Theorem 5: Capillary Bridges, Rayleigh Ceilings, Lateral Pinning & Finite-Drop Homogenization -/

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
        b.drho_g * b.V * (b.zBar - b.H / 2) :=
  CapillaryWetting.Bridge.theorem_5A_bridge_pull_off_virial b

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
      (γ / 2) * (∫ x, cosθH x * inner ℝ x (nH x) ∂μH) :=
  CapillaryWetting.Bridge.theorem_5A_origin_shift_invariance cosθ0 cosθH n0 nH c
    hint0 hintH hvec0 hvecH hhoriz_bal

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
      b.F_top = Real.pi * R * b.γ) :=
  CapillaryWetting.Bridge.theorem_5A_homogeneous_repulsion_and_attraction b θ0 θH A0 AH hA0 hAH hg0 hB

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
          H ≤ 2 * Real.pi * R)) :=
  CapillaryWetting.Bridge.theorem_5B_dirichlet_rayleigh_ceiling b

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
    ((1 / R ^ 2) * (H / 2) ≤ (Real.pi / H) ^ 2 * (H / 2) ↔ H ≤ Real.pi * R) :=
  ⟨CapillaryWetting.Bridge.theorem_5B_neumann_rayleigh_ceiling b,
   CapillaryWetting.Bridge.theorem_5B_cylinder_neumann_sharpness hR hH⟩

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
        F_par / (γ * w * (Real.cos θR - Real.cos θA)) = 1) :=
  ⟨CapillaryWetting.Bridge.theorem_5C_lateral_balance_smooth θ nS νS e,
   CapillaryWetting.Bridge.theorem_5C_lateral_balance_integrated hm_int hp_int h_eq31_gen hm_smooth,
   CapillaryWetting.Bridge.theorem_5C_furmidge_chord_bound hγ hw hθR0 hθ hθApi
     hS_int hN_int hF_eq hchord⟩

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
      (w * L / 2) / (w * L) = 1 / 2 :=
  CapillaryWetting.Bridge.theorem_5C_affine_profile_identity hγ hw hL hθR0 hθ hθApi
    hb hx_le hxMin_int hxMax_int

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
               (((Real.cos θR - Real.cos θA) / BStar) * a ^ 2))) :=
  ⟨CapillaryWetting.Bridge.theorem_5C_rough_pocket_escape hγ hρ hV M,
   CapillaryWetting.Bridge.theorem_5C_narrow_stripe_rivulet_escape hθR0 hθ hθAhalf⟩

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
      d.γ * d.wInf * (d.μBdryW Set.univ).toReal :=
  CapillaryWetting.Bridge.theorem_5D_periodic_homogenization d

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
      wrInf * (μBdryD Set.univ).toReal :=
  CapillaryWetting.Bridge.theorem_5D_rough_graph_wenzel hwrInf harea_int hflux_meas
    hwr_bound hn_unit h_gauss_green

end CapillaryWetting.Paper

end
