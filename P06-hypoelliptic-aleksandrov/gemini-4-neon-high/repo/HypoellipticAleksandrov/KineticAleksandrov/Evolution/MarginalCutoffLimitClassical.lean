module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ClassicalTerminalOrder
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyRegion
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExternalRegularity
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyTruncation
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TerminalPointValue
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.PastGluingLocality
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitClassical
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitMeasure
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeOperator
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open HypoellipticAleksandrov Set
open scoped MatrixOrder

section
open Filter MeasureTheory Evolution
open scoped Topology
/-- A smooth representative of the zero-source weak equation satisfies the equation
pointwise in the original kinetic coordinates. -/
theorem transportedForwardOperator_eq_zero_of_smooth_weak {n : ℕ}
    {B : FullKineticCoefficient n} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B) {b : Vec n → Vec n}
    (hb : IsSmoothDrift b) {U : Set (KineticPoint n)} (hU : IsOpen U)
    {u V : KineticPoint n → ℝ}
    (hu : IsKineticWeakTransportedSolution B b U u (fun _ => 0))
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (V ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' U)) (hrep : u =ᵐ[volume.restrict U] V) :
    ∀ p ∈ U, transportedForwardOperator B b V p = 0 := by
  have hw : IsKineticWeakTransportedSolution B b U V (fun _ => 0) := by
    refine ⟨(locallyIntegrableOn_congr hrep).mp hu.1, ?_⟩
    intro ψ hψ hc hs
    have he := hu.2 ψ hψ hc hs
    rw [← he]
    apply integral_congr_ae
    filter_upwards [hrep] with p hp
    rw [hp]
  have hp := (isWeakTransportedSolution_comp_iff B b U V (fun _ => 0)).mpr hw
  have hP := (evolutionHomeomorph n).continuous.isOpen_preimage U hU
  have hreg : IsWeakRegularizedSolution B b 0 (evolutionHomeomorph n ⁻¹' U)
      (V ∘ evolutionHomeomorph n) (fun _ => 0) := by
    simpa only [IsWeakRegularizedSolution, IsWeakTransportedSolution,
      IsDistributionalSolution, regularizedAdjoint, transportedAdjoint,
      Function.comp_def, zero_mul, add_zero, sub_zero] using hp
  have he := regularizedOperator_eq_zero_of_smooth_weak hP hB hBs hb 0 hV hreg
  intro p hpin
  let x := (evolutionHomeomorph n).symm p
  have hx : x ∈ evolutionHomeomorph n ⁻¹' U := by simpa [x] using hpin
  have heq := he x hx
  rw [regularizedOperator_comp 0 ((hV.contDiffAt (hP.mem_nhds hx)).of_le (by simp)),
    zero_mul, add_zero] at heq
  simpa [x] using heq

/-- Interior compactness retains all integrable tests as well as a smooth representative.
Boundary extension is handled separately by uniform trace estimates. -/
theorem exists_smooth_viscosity_sequence_limit
    (hH : HormanderHypoellipticityStatement)
    (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
    (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)) (C : ℝ) (hC : 0 ≤ C)
    (v : ℕ → KineticPoint n → ℝ)
    (hv : ∀ j : ℕ, IsClassicalViscousTerminalSolution Ω γ B b (1 / ((j : ℝ) + 1)) τ F (v j))
    (hb : ∀ j, ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |v j p| ≤ C) :
    ∃ (u V : KineticPoint n → ℝ) (ν : ℕ → ℕ), StrictMono ν ∧
      AEStronglyMeasurable u (volume.restrict (evolutionPastOpenCylinder Ω γ τ)) ∧
      (∀ᵐ p ∂volume.restrict (evolutionPastOpenCylinder Ω γ τ), |u p| ≤ C) ∧
      (∀ ψ : KineticPoint n → ℝ,
        IntegrableOn ψ (evolutionPastOpenCylinder Ω γ τ) volume →
        Tendsto (fun j => ∫ p in evolutionPastOpenCylinder Ω γ τ, v (ν j) p * ψ p)
          atTop (𝓝 (∫ p in evolutionPastOpenCylinder Ω γ τ, u p * ψ p))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (V ∘ evolutionHomeomorph n)
        (evolutionHomeomorph n ⁻¹' evolutionPastOpenCylinder Ω γ τ) ∧
      u =ᵐ[volume.restrict (evolutionPastOpenCylinder Ω γ τ)] V ∧
      (∀ p ∈ evolutionPastOpenCylinder Ω γ τ, |V p| ≤ C) ∧
      (∀ p ∈ evolutionPastOpenCylinder Ω γ τ, transportedForwardOperator B b V p = 0) := by
  let : SecondCountableTopology (KineticPoint n) :=
    (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
  let U := evolutionPastOpenCylinder Ω γ τ
  have hU := isOpen_evolutionPastOpenCylinder
    (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 τ
  have hUS : U ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun p hp => ⟨hp.1.le, subset_closure hp.2⟩
  have hva : ∀ j, AEStronglyMeasurable (v j) (volume.restrict U) := fun j =>
    (((hv j).2.1.mono hUS).aestronglyMeasurable hU.measurableSet)
  have hba : ∀ j, ∀ᵐ p ∂volume.restrict U, |v j p| ≤ C := fun j => by
    filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
    exact hb j p (hUS hp)
  obtain ⟨u, ν, hν, hua, hub, hlim⟩ := exists_sigmaFinite_bounded_weak_subsequence
    (volume.restrict U) v C hC hva hba
  have hε : Tendsto (fun j => 1 / ((ν j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hν.tendsto_atTop
  have hw := weak_transport_equation_of_vanishing_viscosity n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth
    hb_lipschitz hb_coercive τ (fun j => 1 / ((ν j : ℝ) + 1))
    (fun j => by positivity) hε (fun j => v (ν j)) u C hC
    (fun j => classical_viscous_terminalSolution_isWeak
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hB_smooth hB_symm hb_smooth (hv (ν j)))
    (fun j => hba (ν j)) hua hub hlim
  obtain ⟨V, hV, hrep⟩ := exists_smooth_kinetic_representative hH hlam hB_smooth hB_ell
    hb_smooth hm hb_coercive U hU u hw
  have hc : ContinuousOn V U := by
    have hc := hV.continuousOn.comp (evolutionHomeomorph n).symm.continuous.continuousOn
      (fun p hp => by simpa using hp)
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using hc
  refine ⟨u, V, ν, hν, hua, hub, hlim, hV, hrep, ?_, ?_⟩
  · have hh := bounded_weak_limit_abs_sub_le_on_open U U hU Subset.rfl
      (fun j => v (ν j)) u V C 0 C (fun j => hva (ν j)) (fun j => hba (ν j))
      hua hub hlim hc hrep (fun j p hp => by simpa using hb (ν j) p (hUS hp))
    simpa only [sub_zero] using hh
  · exact transportedForwardOperator_eq_zero_of_smooth_weak hB_smooth hB_symm
      hb_smooth hU hw hV hrep
end

section
open Filter MeasureTheory Evolution Classical
open scoped Topology
/-- Existence of a classical terminal solution, derived from viscous existence.  Hörmander's
hypoellipticity theorem and viscous existence are explicit hypotheses. -/
theorem exists_classical_terminalSolution_of_viscous
    (hH : HormanderHypoellipticityStatement)
    (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
    (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    (hvisc : ∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)),
      IsSmoothCompactTerminalDatum Ω γ τ F → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (C : ℝ), 0 ≤ C → (∀ q, |F q| ≤ C) →
      ∃ u : KineticPoint n → ℝ,
        IsClassicalViscousTerminalSolution Ω γ B b ε τ F u ∧
        (∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
        (∀ v : KineticPoint n → ℝ,
          IsClassicalViscousTerminalSolution Ω γ B b ε τ F v →
            EqOn v u (evolutionPastClosedCylinder Ω γ τ)))
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ u : KineticPoint n → ℝ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ C : ℝ, 0 ≤ C → (∀ q, |F q| ≤ C) →
        ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
      (∀ v : KineticPoint n → ℝ,
        IsClassicalTerminalSolution Ω γ B b τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ)) := by
  let : SecondCountableTopology (KineticPoint n) :=
    (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
  obtain ⟨C, hC, hFC⟩ := F.exists_bound
  let family (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :=
    (hvisc τ F hF ε.1 ε.2.1 ε.2.2 C hC hFC).choose
  have hfamily (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :=
    (hvisc τ F hF ε.1 ε.2.1 ε.2.2 C hC hFC).choose_spec
  let seqε (j : ℕ) : {ε : ℝ // 0 < ε ∧ ε ≤ 1} :=
    ⟨1 / ((j : ℝ) + 1), by
      constructor
      · positivity
      · exact (div_le_one (by positivity)).mpr (by
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith)⟩
  let v := fun j => family (seqε j)
  let w := family ⟨1, one_pos, le_rfl⟩
  have hw : IsClassicalViscousTerminalSolution Ω γ B b 1 τ F w := (hfamily _).1
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  let U := evolutionPastOpenCylinder Ω γ τ
  let S := evolutionPastClosedCylinder Ω γ τ
  have hU := isOpen_evolutionPastOpenCylinder hΩo hγ.1 τ
  have hUS : U ⊆ S := fun p hp => ⟨hp.1.le, subset_closure hp.2⟩
  obtain ⟨u, V, ν, hν, hua, hub, hlim, hV, hrep, hVC, hVE⟩ :=
    exists_smooth_viscosity_sequence_limit hH n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth
      hb_lipschitz hb_coercive τ F C hC v
      (fun j => (hfamily (seqε j)).1) (fun j => (hfamily (seqε j)).2.1)
  have hva : ∀ j, AEStronglyMeasurable (v (ν j)) (volume.restrict U) := fun j =>
    (((hfamily (seqε (ν j))).1.2.1.mono hUS).aestronglyMeasurable hU.measurableSet)
  have hba : ∀ j, ∀ᵐ p ∂volume.restrict U, |v (ν j) p| ≤ C := fun j => by
    filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
    exact (hfamily (seqε (ν j))).2.1 p (hUS hp)
  have hcV : ContinuousOn V U := by
    have hc := hV.continuousOn.comp (evolutionHomeomorph n).symm.continuous.continuousOn
      (fun p hp => by simpa using hp)
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using hc
  have ht := uniform_viscous_boundary_traces hΩ hγ hlam hB_ell hb_lipschitz τ F hF
    family (fun ε => (hfamily ε).1)
  have htrace : ∀ p ∈ S, p ∉ U → ∀ η : ℝ, 0 < η →
      ∃ O : Set (KineticPoint n), IsOpen O ∧ p ∈ O ∧
        ∀ q ∈ O ∩ U, |V q - w p| ≤ η := by
    intro p hp hpi η hη
    have hfaces : p ∈ evolutionTerminalClosure Ω γ τ ∨
        p ∈ evolutionLateralFrontier Ω γ τ := by
      by_cases he : p.time = τ
      · exact Or.inl ⟨he, by simpa only [← he] using hp.2⟩
      · right
        refine ⟨hp.1, ?_⟩
        rw [(isOpen_movingDomain hΩo p.time).frontier_eq]
        refine ⟨hp.2, ?_⟩
        intro hi
        exact hpi ⟨lt_of_le_of_ne hp.1 he, hi⟩
    rcases hfaces with hterm | hlat
    · obtain ⟨O, hO, hpO, hbO⟩ := ht.1 p hterm η hη
      refine ⟨O, hO, hpO, ?_⟩
      have hh := bounded_weak_limit_abs_sub_le_on_open U (O ∩ U) (hO.inter hU)
        inter_subset_right (fun j => v (ν j)) u V C
        (F (p.position, p.velocity)) η hva hba hua hub hlim hcV hrep
        (fun j q hq => hbO (seqε (ν j)) q ⟨hq.1, hUS hq.2⟩)
      simpa only [hw.2.2.2.2.1 p hterm] using hh
    · obtain ⟨O, hO, hpO, hbO⟩ := ht.2 p hlat η hη
      refine ⟨O, hO, hpO, ?_⟩
      have hh := bounded_weak_limit_abs_sub_le_on_open U (O ∩ U) (hO.inter hU)
        inter_subset_right (fun j => v (ν j)) u V C 0 η hva hba hua hub hlim hcV hrep
        (fun j q hq => by
          simpa only [sub_zero] using (hbO (seqε (ν j)) q ⟨hq.1, hUS hq.2⟩))
      simpa only [hw.2.2.2.2.2 p hlat] using hh
  let candidate := fun p => if p ∈ U then V p else w p
  have hgerm : ∀ p ∈ U, candidate =ᶠ[𝓝 p] V := by
    intro p hp
    filter_upwards [hU.mem_nhds hp] with q hq
    change (if q ∈ U then V q else w q) = V q
    exact ite_eq_left (hq)
  have hclass : IsClassicalTerminalSolution Ω γ B b τ F candidate := by
    refine ⟨⟨C, hC, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hi : p ∈ U
      · simpa only [candidate, ite_eq_left hi] using hVC p hi
      · simpa only [candidate, ite_eq_right hi] using (hfamily ⟨1, one_pos, le_rfl⟩).2.1 p hp
    · exact continuousOn_interior_patch U S hU hUS V w hcV hw.2.1 htrace
    · rw [evolutionPastInteriorRaw_eq_image]
      apply contDiffOn_comp_evolutionHomeomorph_iff.mp
      apply hV.congr
      intro x hx
      change (if evolutionHomeomorph n x ∈ U then _ else _) = _
      exact ite_eq_left (hx)
    · intro p hp
      have he := viscousTransportedOperator_congr_germ B b 0 (hgerm p hp)
      simpa only [viscousTransportedOperator_zero, hVE p hp] using he
    · intro p hp
      have hi : p ∉ U := fun h => (ne_of_lt h.1) hp.1
      simpa only [candidate, ite_eq_right hi] using hw.2.2.2.2.1 p hp
    · intro p hp
      have hf := hp.2
      rw [(isOpen_movingDomain hΩo p.time).frontier_eq] at hf
      have hi : p ∉ U := fun h => hf.2 h.2
      simpa only [candidate, ite_eq_right hi] using hw.2.2.2.2.2 p hp
  have hzero := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F candidate).mpr hclass
  refine ⟨candidate, hclass, ?_, ?_⟩
  · intro D hD hFD
    have _hD := hD
    exact classical_abs_le_const hΩo hγ.1 hlam hB_ell hb_lipschitz
      le_rfl zero_le_one hzero hFD
  · intro z hz
    exact classical_unique hΩo hγ.1 hlam hB_ell hb_lipschitz le_rfl zero_le_one
      ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F z).mpr hz) hzero
end

section
variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
include hn hlam hlamLam hm hmLb

/-- Bounded classical terminal solutions exist and are unique on the closed past
cylinder, relative only to the Lieberman ellipsoid and Hörmander inputs. -/
theorem exists_classical_terminalSolution
    (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    (hLE : LiebermanEllipsoidDirichletStatement) (hH : HormanderHypoellipticityStatement)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ u : KineticPoint n → ℝ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ C : ℝ, 0 ≤ C → (∀ q, |F q| ≤ C) →
        ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
      (∀ v : KineticPoint n → ℝ,
        IsClassicalTerminalSolution Ω γ B b τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ)) := by
  apply exists_classical_terminalSolution_of_viscous hH n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth
    hb_lipschitz hb_coercive
    (fun τ F hF ε hε hε1 C hC hFC => ?_) τ F hF
  exact exists_viscous_terminalSolution
    (n := n) (hn := hn) (lam := lam) (Lam := Lam) (m := m) (L_b := L_b)
    (hlam := hlam) (hlamLam := hlamLam) (hm := hm) (hmLb := hmLb)
    (Ω := Ω) (γ := γ) (B := B) (b := b) (hΩ := hΩ) (hγ := hγ)
    (hB_smooth := hB_smooth) (hB_symm := hB_symm) (hB_ell := hB_ell)
    (hb_smooth := hb_smooth) (hb_lipschitz := hb_lipschitz) (hb_coercive := hb_coercive)
    hLE hH τ F hF ε hε hε1 C hC hFC

/-- The existence premise used for the terminal point value and its consumers is discharged
by the existence theorem above, with only the same two hypotheses. -/
theorem classicalTerminalExistence_holds
    (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    (hLE : LiebermanEllipsoidDirichletStatement) (hH : HormanderHypoellipticityStatement)
    : ClassicalTerminalExistence Ω γ B b := by
  exact exists_classical_terminalSolution n hn lam Lam m L_b hlam hlamLam hm hmLb
    Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hLE hH

end

section
open HypoellipticAleksandrov.Parabolic Filter MeasureTheory Evolution
open scoped Topology
theorem tendsto_quadratic_tail (K : ℝ) :
    Tendsto (fun N : ℕ => K / ((N : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact tendsto_const_nhds.div_atTop h

/-- A sequence with the quadratic tail bound `|a M - a N| ≤ K / (N+1)²` (`M ≥ N`) is Cauchy. -/
theorem cauchySeq_of_quadratic_tail {a : ℕ → ℝ} {K : ℝ}
    (h : ∀ N M : ℕ, N ≤ M → |a M - a N| ≤ K / ((N : ℝ) + 1) ^ 2) : CauchySeq a := by
  refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (K / ((N : ℝ) + 1) ^ 2)) ?_ ?_
  · intro n m N hn hm
    have h1 := h N n hn
    have h2 := h N m hm
    rw [dist_eq]
    calc |a n - a m| ≤ |a n - a N| + |a N - a m| := abs_sub_le _ _ _
      _ = |a n - a N| + |a m - a N| := by rw [abs_sub_comm (a N) (a m)]
      _ ≤ 2 * (K / ((N : ℝ) + 1) ^ 2) := by linarith
  · simpa using (tendsto_quadratic_tail K).const_mul 2

/-- **Cutoff limit** (Proposition 2.1).  The pointwise limit of classical
solutions `u_N` of the cutoff data `F(y) χ_N(z)` exists on the past closed cylinder and is a
classical terminal solution for the `z`-independent datum `F(y)`. -/
theorem exists_cutoff_limit_classical
    (hH : HormanderHypoellipticityStatement)
    (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
    (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    (τ : ℝ) (F : BoundedBorel (Vec n)) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
    (u : ℕ → KineticPoint n → ℝ)
    (hu : ∀ N, IsClassicalTerminalSolution Ω γ B b τ (cutoffDatum F N) (u N))
    (hbd : ∀ N, ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u N p| ≤ C) :
    ∃ V : KineticPoint n → ℝ,
      (∀ p ∈ evolutionPastClosedCylinder Ω γ τ, Tendsto (fun N => u N p) atTop (𝓝 (V p))) ∧
      IsClassicalTerminalSolution Ω γ B b τ (lowerDatum F) V := by
  let : SecondCountableTopology (KineticPoint n) :=
    (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  let S := evolutionPastClosedCylinder Ω γ τ
  let U := evolutionPastOpenCylinder Ω γ τ
  have hU := isOpen_evolutionPastOpenCylinder hΩo hγ.1 τ
  have hUS : U ⊆ S := fun p hp => ⟨hp.1.le, subset_closure hp.2⟩
  obtain ⟨Ct, hCt0, hCt⟩ := classical_sub_le_growthBarrier hΩo hγ.1 hlam hB_ell hb_lipschitz
  -- tail bound
  have hTail : ∀ N M : ℕ, N ≤ M → ∀ p ∈ S,
      |u M p - u N p| ≤ C / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N M hNM p hp
    have hc : 0 ≤ C / ((N : ℝ) + 1) ^ 2 := by positivity
    have h1 := hCt τ (cutoffDatum F M) (cutoffDatum F N) (u M) (u N) _ hc (hu M) (hu N)
      (fun x _ => (le_abs_self _).trans (abs_cutoffDatum_sub_le hC hC0 hNM x)) p hp
    have h2 := hCt τ (cutoffDatum F N) (cutoffDatum F M) (u N) (u M) _ hc (hu N) (hu M)
      (fun x _ => by
        exact (le_abs_self _).trans (by
          rw [abs_sub_comm]
          exact abs_cutoffDatum_sub_le hC hC0 hNM x)) p hp
    rw [abs_le]
    constructor <;> linarith
  have hlimex : ∀ p ∈ S, ∃ v, Tendsto (fun N => u N p) atTop (𝓝 v) := fun p hp =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_quadratic_tail
      (K := C * growthBarrier Ct τ p) (fun N M hNM => by
        have := hTail N M hNM p hp
        rwa [div_mul_eq_mul_div] at this))
  let V : KineticPoint n → ℝ := fun p => limUnder atTop (fun N => u N p)
  have hV : ∀ p ∈ S, Tendsto (fun N => u N p) atTop (𝓝 (V p)) := fun p hp =>
    tendsto_nhds_limUnder (hlimex p hp)
  -- the limit is bounded and satisfies the tail bound
  have hVbd : ∀ p ∈ S, |V p| ≤ C := fun p hp =>
    le_of_tendsto' ((hV p hp).abs) (fun N => hbd N p hp)
  have hVtail : ∀ N : ℕ, ∀ p ∈ S,
      |V p - u N p| ≤ C / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N p hp
    refine le_of_tendsto ((hV p hp).sub_const (u N p) |>.abs) ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact hTail N M hM p hp
  -- continuity on the closed cylinder
  have hcont : ContinuousOn V S := by
    have hloc : TendstoLocallyUniformlyOn (fun N => u N) V atTop S := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      refine ⟨S ∩ {q | growthBarrier Ct τ q < growthBarrier Ct τ x + 1}, ?_, ?_⟩
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((continuous_growthBarrier Ct τ).continuousAt.eventually_lt continuousAt_const
            (lt_add_one _) |>.mono fun q hq => hq))
      · have hlim := tendsto_quadratic_tail (C * (growthBarrier Ct τ x + 1))
        filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN y hy
        rw [dist_eq]
        have h1 := hVtail N y hy.1
        have h2 : C / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ y ≤
            C * (growthBarrier Ct τ x + 1) / ((N : ℝ) + 1) ^ 2 := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hy.2.le hC0
        linarith
    exact hloc.continuousOn (Eventually.of_forall fun N => (hu N).2.1).frequently
  -- terminal and lateral values
  have hterm : ∀ p ∈ evolutionTerminalClosure Ω γ τ,
      V p = lowerDatum F (p.position, p.velocity) := by
    intro p hp
    have hpS : p ∈ S := ⟨hp.1.le, hp.1 ▸ hp.2⟩
    refine tendsto_nhds_unique (hV p hpS) ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖p.velocity‖
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [(hu N).2.2.2.2.1 p hp, cutoffDatum_apply, lowerDatum_apply,
      zCutoffN_eq_one (by
        have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
        simp only
        linarith), mul_one]
  have hlat : ∀ p ∈ evolutionLateralFrontier Ω γ τ, V p = 0 := by
    intro p hp
    have hpS : p ∈ S := ⟨hp.1, frontier_subset_closure hp.2⟩
    refine tendsto_nhds_unique (hV p hpS) ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
    exact ((hu N).2.2.2.2.2 p hp).symm
  -- weak equation, Hörmander, pointwise equation
  have hweak : IsKineticWeakTransportedSolution B b U V (fun _ => 0) := by
    refine weak_transport_equation_of_vanishing_viscosity n hn lam Lam m L_b hlam hlamLam hm hmLb
      Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive τ
      (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds u V C hC0 ?_ ?_ ?_ ?_ ?_
    · intro N
      exact classical_viscous_terminalSolution_isWeak hΩo hγ.1 hB_smooth hB_symm hb_smooth
        ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ _ _).2 (hu N))
    · intro N
      filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact hbd N p (hUS hp)
    · exact (hcont.mono hUS).aestronglyMeasurable hU.measurableSet
    · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact hVbd p (hUS hp)
    · intro ψ hψ
      refine tendsto_integral_of_dominated_convergence (fun p => C * |ψ p|) ?_ ?_ ?_ ?_
      · intro N
        exact (((hu N).2.1.mono hUS).aestronglyMeasurable hU.measurableSet).mul
          hψ.aestronglyMeasurable
      · exact hψ.norm.const_mul C
      · intro N
        filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        rw [norm_mul, norm_eq_abs, norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd N p (hUS hp)) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        exact (hV p (hUS hp)).mul_const _
  obtain ⟨V', hV', hrep⟩ := exists_smooth_kinetic_representative hH hlam hB_smooth hB_ell
    hb_smooth hm hb_coercive U hU V hweak
  have hcontP :=
    (hcont.mono hUS).comp (evolutionHomeomorph n).continuous.continuousOn (fun x hx => hx)
  have hEq := eqOn_of_ae_eq_of_continuousOn_kinetic hU hcontP hV'.continuousOn hrep
  have hVsmooth := hV'.congr fun x hx => hEq hx
  refine ⟨V, hV, ⟨C, hC0, fun p hp => hVbd p hp⟩, hcont, ?_, ?_, ?_, ?_⟩
  · rw [evolutionPastInteriorRaw_eq_image]
    exact contDiffOn_comp_evolutionHomeomorph_iff.mp hVsmooth
  · exact transportedForwardOperator_eq_zero_of_smooth_weak hB_smooth hB_symm hb_smooth hU
      hweak hVsmooth (EventuallyEq.refl _ _)
  · exact hterm
  · exact hlat
end

end HypoellipticAleksandrov.KineticAleksandrov
