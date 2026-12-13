module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.JointQueryBorelProbe
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Algebra.Support

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set

section
open MeasureTheory Filter
open scoped Topology
/-- The integral of a fixed probe at admissible terminal times, and zero at the other times. -/
def validTerminalProbeIntegral (n : ℕ) (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (μ : EvolutionQuery Ω γ → Measure (EvolutionAmbientState n))
    (F : BoundedBorel (EvolutionAmbientState n)) (q : EvolutionQuery Ω γ) : ℝ := by
  classical
  exact if IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F then ∫ x, F x ∂(μ q) else 0

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μT" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- At every query where a fixed smooth compact datum is admissible, its upper-time
measurable probe approximations converge to the terminal measure integral. -/
theorem tendsto_upper_terminal_probe
    (q : EvolutionQuery Ω γ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F) :
    Tendsto (fun j => extendedTerminalProbe n Ω γ B b hEx
      (terminalTimeMesh j q.1.2.1) F (evolutionQueryPoint q)) atTop
      (𝓝 (∫ x, F x ∂(μT q))) := by
  let τ := q.1.2.1
  let σ := q.1.1
  let p : EvolutionState Ω γ σ := ⟨q.1.2.2, q.2.2⟩
  obtain ⟨δ, hδ, hwindow⟩ := hF.exists_terminal_window
    (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1
  obtain ⟨M, hM0, herr⟩ := terminalOperators_terminal_time_error n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx τ F hF
  have hnear :=
    (tendsto_terminalTimeMesh τ).eventually (Metric.ball_mem_nhds τ hδ)
  have hevent : ∀ᶠ j in atTop,
      |extendedTerminalProbe n Ω γ B b hEx (terminalTimeMesh j τ) F (evolutionQueryPoint q) -
        P₀ σ τ q.2.1 (terminalStateDatum F) p| ≤ (terminalTimeMesh j τ - τ) * M := by
    filter_upwards [hnear] with j hj
    have hτj := le_terminalTimeMesh j τ
    have hFj := hwindow (terminalTimeMesh j τ) hj
    have hs : ∀ t ∈ Icc τ (terminalTimeMesh j τ),
        tsupport F ⊆ evolutionStateSet Ω γ t := by
      intro t ht
      have hd : dist t τ ≤ dist (terminalTimeMesh j τ) τ := by
        rw [dist_eq, dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1),
          abs_of_nonneg (sub_nonneg.mpr hτj)]
        exact sub_le_sub_right ht.2 τ
      exact (hwindow t (hd.trans_lt hj)).2.2
    have hh := herr (terminalTimeMesh j τ) hτj hFj
      (terminalDatum_zero_lateral_of_support (isOpen_of_isAdmissibleEvolutionDomain hΩ) hs)
      σ q.2.1 p
    change |extendedTerminalProbe n Ω γ B b hEx (terminalTimeMesh j τ) F
      ⟨σ, p.1.1, p.1.2⟩ - P₀ σ τ q.2.1 (terminalStateDatum F) p| ≤ _
    rw [extendedTerminalProbe_eq_operator n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
      hb_smooth hb_lipschitz hb_coercive hEx σ (terminalTimeMesh j τ)
      (q.2.1.trans hτj) p F hFj]
    exact hh
  have hlim : Tendsto (fun j => extendedTerminalProbe n Ω γ B b hEx
      (terminalTimeMesh j τ) F (evolutionQueryPoint q)) atTop
      (𝓝 (P₀ σ τ q.2.1 (terminalStateDatum F) p)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun j => abs_nonneg _) hevent
    simpa using ((tendsto_terminalTimeMesh τ).sub_const τ).mul_const M
  have heq : P₀ σ τ q.2.1 (terminalStateDatum F) p = ∫ x, F x ∂(μT q) := by
    rw [terminalOperators_apply_smooth]
    exact ((terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).2.2 F hF).symm
  rw [heq] at hlim
  exact hlim

section
variable (F : BoundedBorel (EvolutionAmbientState n))

/-- Fixed compact smooth test integrals are jointly measurable on the subtype of queries
where the test datum is supported in the terminal fiber. -/
theorem measurable_terminal_probe_on_admissible_queries :
    Measurable (fun q : {q : EvolutionQuery Ω γ //
      IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F} => ∫ x, F x ∂(μT q.1)) := by
  apply measurable_of_tendsto_metrizable
    (fun j => (measurable_upper_terminal_probe n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
      hb_smooth hb_lipschitz hb_coercive hEx j F).comp measurable_subtype_coe)
  apply tendsto_pi_nhds.mpr
  intro q
  exact tendsto_upper_terminal_probe n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx q.1 F q.2

/-- A fixed smooth compact test integral, taken as zero when the test is not admissible,
is jointly measurable on the entire valid query space. -/
theorem measurable_valid_terminal_probe
    (hFs : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    Measurable (validTerminalProbeIntegral n Ω γ μT F) := by
  classical
  unfold validTerminalProbeIntegral
  let D : Set (EvolutionQuery Ω γ) :=
    {q | IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F}
  have hs : MeasurableSet D := by
    have hopen := IsCompact.isOpen_terminal_support_times
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hFc
    have hm : Measurable (fun q : EvolutionQuery Ω γ => q.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
    simpa only [D, IsSmoothCompactTerminalDatum, hFs, hFc, true_and,
      preimage, mem_ofPred_eq] using
      hopen.measurableSet.preimage hm
  apply measurable_of_restrict_of_restrict_compl hs
  · convert measurable_terminal_probe_on_admissible_queries n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
      hb_smooth hb_lipschitz hb_coercive hEx F using 1
    funext q
    exact ite_eq_left q.2
  · have hf : Dᶜ.domRestrict (fun q : EvolutionQuery Ω γ =>
        if IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F then ∫ x, F x ∂(μT q) else 0) =
        (fun _ : ↥(Dᶜ) => (0 : ℝ)) := by
      funext q
      exact ite_eq_right q.2
    rw [hf]
    exact measurable_const

end

end EvolutionData
end

section
open MeasureTheory Function Filter
open scoped Topology
/-- Restrict a bounded Borel time-state probe to a terminal time. -/
def jointTerminalProbeSlice {n : ℕ}
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n)) (τ : ℝ) :
    BoundedBorel (EvolutionAmbientState n) :=
  ⟨fun x => Φ (τ, x), Φ.measurable.comp (measurable_const.prodMk measurable_id), by
    obtain ⟨C, hC0, hC⟩ := Φ.exists_bound
    exact ⟨C, hC0, fun x => hC (τ, x)⟩⟩

/-- Every slice of a smooth compact time-state probe is smooth and compactly supported. -/
theorem jointTerminalProbeSlice_regular {n : ℕ}
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ) (τ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (jointTerminalProbeSlice Φ τ) ∧
      HasCompactSupport (jointTerminalProbeSlice Φ τ) := by
  refine ⟨hΦ.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  apply HasCompactSupport.intro (hc.image continuous_snd)
  intro x hx
  apply notMem_support.mp
  intro hnon
  exact hx ⟨(τ, x), subset_closure hnon, rfl⟩

/-- Near a fixed terminal time, all neighboring slices of a compact graph-supported
probe are supported inside that fixed terminal fiber. -/
theorem eventually_jointTerminalProbeSlice_admissible {n : ℕ}
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → Vec n}
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ)
    (hs : tsupport Φ ⊆ {q : ℝ × EvolutionAmbientState n |
      q.2 ∈ evolutionStateSet Ω γ q.1}) (τ : ℝ) :
    ∀ᶠ t in 𝓝 τ, IsSmoothCompactTerminalDatum Ω γ τ (jointTerminalProbeSlice Φ t) := by
  let K :=
    tsupport Φ ∩ {z | z.2 ∉ evolutionStateSet Ω γ τ}
  have hK : IsCompact K := hc.inter_right
    (((isOpen_movingDomain hΩ τ).prod isOpen_univ).isClosed_compl.preimage continuous_snd)
  have hclosed := (hK.image continuous_fst).isClosed
  have hnot : τ ∉ Prod.fst '' K := by
    rintro ⟨z, hz, hzt⟩
    have hi := hs hz.1
    change z.2 ∈ evolutionStateSet Ω γ z.1 at hi
    rw [hzt] at hi
    exact hz.2 hi
  have hnear := hclosed.isOpen_compl.mem_nhds hnot
  filter_upwards [hnear] with t ht
  obtain ⟨hr, hcompact⟩ := jointTerminalProbeSlice_regular Φ hΦ hc t
  refine ⟨hr, hcompact, ?_⟩
  intro x hx
  by_contra hxu
  have hxs :=
    tsupport_comp_subset_preimage Φ (continuous_const.prodMk continuous_id) hx
  exact ht ⟨(t, x), ⟨hxs, hxu⟩, rfl⟩
end

section
open MeasureTheory Filter
open scoped Topology
section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μT" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- Integrating a smooth compact graph-supported time-state probe against the terminal
measure at its own terminal time is jointly Borel measurable. -/
theorem measurable_joint_terminal_probe
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ)
    (hs : tsupport Φ ⊆ {z : ℝ × EvolutionAmbientState n |
      z.2 ∈ evolutionStateSet Ω γ z.1}) :
    Measurable (fun q : EvolutionQuery Ω γ => ∫ x, Φ (q.1.2.1, x) ∂(μT q)) := by
  let A (j : ℕ) (q : EvolutionQuery Ω γ) := validTerminalProbeIntegral n Ω γ μT
    (jointTerminalProbeSlice Φ (terminalTimeMesh j q.1.2.1)) q
  have hA (j : ℕ) : Measurable (A j) := by
    apply measurable_countable_lookup
      (fun q : EvolutionQuery Ω γ => terminalTimeMeshIndex j q.1.2.1)
      (fun k q => validTerminalProbeIntegral n Ω γ μT
        (jointTerminalProbeSlice Φ ((k : ℝ) / ((j : ℝ) + 1))) q)
    · intro k
      obtain ⟨hr, hcompact⟩ := jointTerminalProbeSlice_regular Φ hΦ hc
        ((k : ℝ) / ((j : ℝ) + 1))
      exact measurable_valid_terminal_probe n hn lam Lam m L_b
        hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
        hb_smooth hb_lipschitz hb_coercive hEx _ hr hcompact
    · exact (measurable_terminalTimeMeshIndex j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))
  apply measurable_of_tendsto_metrizable hA
  apply tendsto_pi_nhds.mpr
  intro q
  have : IsFiniteMeasure (μT q) := ⟨(terminalMeasure_spec n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx q).1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨C, _, hC⟩ := Φ.exists_bound
  have hlim := tendsto_integral_of_dominated_convergence (μ := μT q)
    (F := fun j x => Φ (terminalTimeMesh j q.1.2.1, x))
    (f := fun x => Φ (q.1.2.1, x)) (fun _ => C)
    (fun j => (Φ.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const C)
    (fun j => Eventually.of_forall fun x => by
      simpa using hC (terminalTimeMesh j q.1.2.1, x))
    (Eventually.of_forall fun x => hΦ.continuous.continuousAt.tendsto.comp
      ((tendsto_terminalTimeMesh q.1.2.1).prodMk_nhds tendsto_const_nhds))
  have hnear := (tendsto_terminalTimeMesh q.1.2.1).eventually
    (eventually_jointTerminalProbeSlice_admissible
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) Φ hΦ hc hs q.1.2.1)
  apply hlim.congr'
  filter_upwards [hnear] with j hj
  exact (ite_eq_left hj).symm

end EvolutionData
end

section
open MeasureTheory Filter
open scoped Topology
section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μT" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- Integrals of arbitrary bounded ambient smooth probes against the terminal measures
are jointly measurable, without any terminal-support premise on the probe. -/
theorem measurable_integral_terminal_smooth
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Measurable (fun q : EvolutionQuery Ω γ => ∫ x, F x ∂(μT q)) := by
  obtain ⟨χ, hχ, hb, _, hcover⟩ := exists_increasing_smooth_interior_cutoffs
    (isOpen_terminal_state_graph (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1)
  obtain ⟨C, hC0, hC⟩ := F.exists_bound
  have hbound (j : ℕ) (z : ℝ × EvolutionAmbientState n) : |χ j z * F z.2| ≤ C := by
    rw [abs_mul, abs_of_nonneg (hb j z).1]
    exact (mul_le_mul_of_nonneg_right (hb j z).2 (abs_nonneg _)).trans
      (by simpa only [one_mul] using hC z.2)
  let Φ (j : ℕ) : BoundedBorel (ℝ × EvolutionAmbientState n) :=
    ⟨fun z => χ j z * F z.2,
      ((hχ j).1.continuous.measurable.mul (F.measurable.comp measurable_snd)),
      ⟨C, hC0, hbound j⟩⟩
  have hΦr (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Φ j) :=
    (hχ j).1.mul (hF.comp contDiff_snd)
  have hΦc (j : ℕ) : HasCompactSupport (Φ j) := (hχ j).2.1.mul_right
  have hΦs (j : ℕ) : tsupport (Φ j) ⊆
      {z : ℝ × EvolutionAmbientState n | z.2 ∈ evolutionStateSet Ω γ z.1} :=
    tsupport_mul_subset_left.trans (hχ j).2.2
  apply measurable_of_tendsto_metrizable
    (fun j => measurable_joint_terminal_probe n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
      hb_smooth hb_lipschitz hb_coercive hEx (Φ j) (hΦr j) (hΦc j) (hΦs j))
  apply tendsto_pi_nhds.mpr
  intro q
  have hspec := terminalMeasure_spec n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx q
  have : IsFiniteMeasure (μT q) := ⟨hspec.1.trans_lt ENNReal.one_lt_top⟩
  have hU : MeasurableSet (evolutionStateSet Ω γ q.1.2.1) :=
    measurableSet_evolutionStateSet_of_isOpen (isOpen_of_isAdmissibleEvolutionDomain hΩ)
  have ha : ∀ᵐ x ∂(μT q), x ∈ evolutionStateSet Ω γ q.1.2.1 := by
    apply ae_iff.mpr
    change (μT q) (evolutionStateSet Ω γ q.1.2.1)ᶜ = 0
    rw [← hspec.2.1, Measure.restrict_apply hU.compl]
    simp only [compl_inter_self, measure_empty]
  apply tendsto_integral_of_dominated_convergence
    (F := fun j x => Φ j (q.1.2.1, x)) (f := fun x => F x) (fun _ => C)
    (fun j => ((Φ j).measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const C)
    (fun j => Eventually.of_forall fun x => by
      change |χ j (q.1.2.1, x) * F x| ≤ C
      exact hbound j (q.1.2.1, x))
  filter_upwards [ha] with x hx
  obtain ⟨N, hN⟩ := hcover (q.1.2.1, x) hx
  apply tendsto_const_nhds.congr'
  apply eventually_atTop.mpr
  refine ⟨N, fun j hj => ?_⟩
  change F x = χ j (q.1.2.1, x) * F x
  rw [hN j hj, one_mul]

end EvolutionData
end

section
open MeasureTheory
open scoped CompactlySupported
section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μT" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The terminal measure family is jointly Borel on the actual valid
query subtype, including the equal-time endpoint. -/
theorem measurable_terminalMeasure : Measurable (fun q : EvolutionQuery Ω γ => μT q) := by
  have hmass (q : EvolutionQuery Ω γ) :=
    (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).1
  have (q : EvolutionQuery Ω γ) : IsFiniteMeasure (μT q) :=
    ⟨(hmass q).trans_lt ENNReal.one_lt_top⟩
  apply measurable_measure_family_of_smooth_tests μT hmass
  intro f hf
  exact measurable_integral_terminal_smooth n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx (compactProbeDatum f) hf

end EvolutionData
end

section
variable {n : ℕ}

section
variable (h : Vec n)

/-- Shift the transported coordinate of a kinetic point by `h`. -/
def kineticVelocityShift (p : KineticPoint n) : KineticPoint n :=
  ⟨p.time, p.position, p.velocity + h⟩

/-- The velocity shift of kinetic points is continuous. -/
theorem continuous_kineticVelocityShift :
    Continuous (kineticVelocityShift h) :=
  KineticPoint.continuous_mk continuous_time continuous_position
    (continuous_velocity.add continuous_const)

/-- The shift of the transported coordinate of an ambient state is Borel. -/
theorem measurable_ambientShift :
    Measurable (evolutionAmbientStateShift h) :=
  measurable_fst.prodMk (measurable_snd.add_const h)

/-- The shift of the transported coordinate of an ambient state, as a homeomorphism. -/
def ambientShiftHomeomorph :
    EvolutionAmbientState n ≃ₜ EvolutionAmbientState n :=
  (Homeomorph.refl (Vec n)).prodCongr (Homeomorph.addRight h)

/-- The terminal datum `F ∘ (z ↦ z + h)`. -/
def terminalDatumShift (F : BoundedBorel (EvolutionAmbientState n)) :
    BoundedBorel (EvolutionAmbientState n) :=
  F.pullback (evolutionAmbientStateShift h) (measurable_ambientShift h)

end

/-- The transported-coordinate shift preserves smooth compactly supported terminal data. -/
theorem IsSmoothCompactTerminalDatum.shift {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} (h : Vec n)
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    IsSmoothCompactTerminalDatum Ω γ τ (terminalDatumShift h F) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hF.1.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  · exact hF.2.1.comp_homeomorph (ambientShiftHomeomorph h)
  · intro x hx
    have hx' : ambientShiftHomeomorph h x ∈ tsupport (F : EvolutionAmbientState n → ℝ) := by
      have := tsupport_comp_eq_preimage (F : EvolutionAmbientState n → ℝ)
        (ambientShiftHomeomorph h)
      rwa [← mem_preimage, ← this]
    exact ⟨(hF.2.2 hx').1, mem_univ _⟩

/-- The transported forward operator commutes with the transported-coordinate shift when the
coefficient does not depend on that coordinate. -/
theorem transportedForwardOperator_comp_velocityShift {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z')
    (h : Vec n) (u : KineticPoint n → ℝ) (p : KineticPoint n) :
    transportedForwardOperator B b (fun q => u (kineticVelocityShift h q)) p =
      transportedForwardOperator B b u (kineticVelocityShift h p) := by
  rw [transportedForwardOperator_apply, transportedForwardOperator_apply]
  have e1 : kineticTimeDerivative (fun q => u (kineticVelocityShift h q)) p =
      kineticTimeDerivative u (kineticVelocityShift h p) := rfl
  have e2 : diffusedHessian (fun q => u (kineticVelocityShift h q)) p =
      diffusedHessian u (kineticVelocityShift h p) := rfl
  have e3 : kineticVelocityGradient (fun q => u (kineticVelocityShift h q)) p =
      kineticVelocityGradient u (kineticVelocityShift h p) := by
    funext i
    simp only [kineticVelocityGradient, classicalGradient_apply]
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := fun v : Vec n => u ⟨p.time, p.position, v⟩)
      (x := p.velocity) h
    exact congrArg (fun L => L (basisVec i)) this
  have e4 : fullKineticCoefficientAt B p = fullKineticCoefficientAt B (kineticVelocityShift h p) :=
    hBz _ _ _ _
  rw [e1, e2, e3, e4]
  rfl

/-- A shifted classical terminal solution is a classical terminal solution for the shifted datum,
provided the coefficient does not depend on the transported coordinate. -/
theorem IsClassicalTerminalSolution.velocityShift {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z') (h : Vec n)
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) :
    IsClassicalTerminalSolution Ω γ B b τ (terminalDatumShift h F)
      (fun p => u (kineticVelocityShift h p)) := by
  obtain ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, hl⟩ := hu
  refine ⟨⟨C, hC0, fun p hp => hC (kineticVelocityShift h p) hp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc.comp (continuous_kineticVelocityShift h).continuousOn (fun p hp => hp)
  · have hf : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Vec n × Vec n) => (q.1, (q.2.1, q.2.2 + h)))
        (evolutionPastInteriorRaw Ω γ τ) :=
      (contDiff_fst.prodMk
        (contDiff_snd.fst.prodMk (contDiff_snd.snd.add contDiff_const))).contDiffOn
    exact ContDiffOn.comp
      (g := fun q : ℝ × (Vec n × Vec n) => u ⟨q.1, q.2.1, q.2.2⟩) hs hf (fun q hq => hq)
  · intro p hp
    rw [transportedForwardOperator_comp_velocityShift hBz]
    exact hop (kineticVelocityShift h p) hp
  · intro p hp
    exact ht (kineticVelocityShift h p) hp
  · intro p hp
    exact hl (kineticVelocityShift h p) hp
end

end HypoellipticAleksandrov.KineticAleksandrov
