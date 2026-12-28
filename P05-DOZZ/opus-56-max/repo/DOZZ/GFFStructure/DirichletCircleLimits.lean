module

public import DOZZ.GFFStructure.HarmonicMoments
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Analysis.Normed.Module.Dual
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFF.RadialEnergy
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public section

section

open Filter MeasureTheory ProbabilityTheory Set Metric TopologicalSpace

open scoped Topology ENNReal NNReal

namespace DOZZ.Proofs

/-- Continuous sample fields with coordinate versions in a raw sigma algebra have a joint raw version. -/
theorem exists_raw_joint_continuous_modification {Ω T : Type*} [MeasurableSpace Ω]
    [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (P : Measure Ω) (m0 : MeasurableSpace Ω) (F : Ω → T → ℝ)
    (hF : ∀ᵐ ω ∂P, Continuous (F ω))
    (hversion : ∀ t, ∃ g : Ω → ℝ, Measurable[m0] g ∧ g =ᵐ[P] fun ω => F ω t) :
    ∃ G : Ω → T → ℝ, Measurable[m0.prod inferInstance] (fun p  => G p.1 p.2) ∧
       ∀ᵐ ω ∂P, ∀ t, G ω t = F ω t  := by
  choose g hgm hge using hversion
  let U (n : ℕ) (p : Ω × T)  := g (stronglyMeasurable_id.approx n p.2) p.1
  have hUm n : Measurable[m0.prod inferInstance] (U n) := by
    let  := m0
    have hfin : Measurable  fun p : Ω × (stronglyMeasurable_id.approx n).range => g p.2.1 p.1  :=
      measurable_from_prod_countable_left  fun t => hgm t.1 
    exact hfin.comp (measurable_fst.prodMk (((stronglyMeasurable_id.approx n).measurable.comp measurable_snd).subtype_mk : Measurable fun p : Ω × T =>
       (⟨stronglyMeasurable_id.approx n p.2,SimpleFunc.mem_range_self ..⟩ : (stronglyMeasurable_id.approx n).range)))
  refine ⟨fun ω t => limUnder atTop fun n => U n (ω,t),(StronglyMeasurable.limUnder  fun n => (hUm n).stronglyMeasurable ).measurable,?_⟩
  · filter_upwards [hF,(ae_all_iff.mpr  fun j => hge j.2.1  : ∀ᵐ ω ∂P, ∀ j : (n : ℕ) × (stronglyMeasurable_id.approx n).range, g j.2.1 ω = F ω j.2.1)] with ω hc hm
    intro t
    apply Tendsto.limUnder_eq
    rw [show (fun n => U ..) = fun n => F ω (stronglyMeasurable_id.approx n t) by
        funext n
        exact hm ⟨n,⟨stronglyMeasurable_id.approx n t,by simp⟩⟩]
    exact (hc.tendsto t).comp (stronglyMeasurable_id.tendsto_approx t)

/-- A literal random L² limit of raw-sigma-measurable variables has a raw measurable coordinate version. -/
theorem exists_raw_measurable_version_of_L2_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m0 : MeasurableSpace Ω) (U : ℕ → Ω → ℝ) (V : Ω → ℝ)
    (hUm : ∀ n, Measurable[m0] (U n)) (hU : ∀ n, MemLp (U n) 2 P) (hV : MemLp V 2 P)
    (hlim : Tendsto (fun n => eLpNorm (fun ω => U n ω-V ω) 2 P) atTop (𝓝 0)) :
    ∃ g : Ω → ℝ, Measurable[m0] g ∧ g =ᵐ[P] V := by
  let  := mΩ
  obtain ⟨s,_hs,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp (tendsto_toLp_of_eLpNorm_sub hU hV hlim)).exists_seq_tendsto_ae'
  refine ⟨fun ω => limUnder atTop fun n => U (s n) ω,by
      let  := m0
      exact (StronglyMeasurable.limUnder  fun n => (hUm _).stronglyMeasurable ).measurable,?_⟩
  filter_upwards [hAE, ae_all_iff.mpr fun n => (hU (s n)).coeFn_toLp ,hV.coeFn_toLp] with ω htω hu hv
  apply Tendsto.limUnder_eq
  grind

/-- Every distribution test evaluation is measurable for its literal raw evaluation sigma algebra. -/
theorem measurable_raw_distribution_eval {Ω : Type*} (D : Ω → Distr) (f : TestFn) :
    Measurable[MeasurableSpace.comap (fun ω => fun g : TestFn => D ω g) MeasurableSpace.pi]
      (fun ω => D ω f) :=
  (measurable_pi_apply f).comp (comap_measurable _)

end DOZZ.Proofs

end
