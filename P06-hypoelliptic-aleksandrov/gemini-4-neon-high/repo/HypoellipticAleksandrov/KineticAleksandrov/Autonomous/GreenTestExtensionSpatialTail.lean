module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EarlyExit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitConeTransition
import Mathlib.Topology.Connected.Basic
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE Real

/-- A finite disjoint union is represented by its actual open interval components. -/
structure FiniteIntervalUnion where
  count : ℕ
  component : Fin count → Interval
  disjoint : Pairwise (fun i j => Disjoint (component i).carrier (component j).carrier)

variable (H : FiniteIntervalUnion)

section
open Set MeasureTheory HypoellipticAleksandrov Filter SectionTwo TheoremA Evolution
open scoped Topology
section
variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)

/-- No velocity-face exit occurs at or before the pole time. -/
theorem stripExitOfRealization_face_at_pole_zero (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    stripExitOfRealization hH hlam hLam A H E hE T e
      {p | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time} = 0 := by
  let Ω := stripExitOfRealization hH hlam hLam A H E hE T e
  let d := min (e.1.velocity 0 - H.lo) (H.hi - e.1.velocity 0)
  let c := d ^ 2 / (4 * Lam)
  have hd : 0 < d := lt_min (sub_pos.mpr e.2.2.1) (sub_pos.mpr e.2.2.2)
  have hc : 0 < c := div_pos (sq_pos_of_pos hd)
    (mul_pos (by norm_num) (hlam.trans_le hLam))
  have hn (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb (n : ℕ) : Ω {p | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time} ≤
      ENNReal.ofReal (2 * exp (-((n : ℝ) + 1) * c)) := by
    have h := strip_exit_early_face_of_realization hH hlam hLam A H E hE e.1.time T e
      le_rfl (1 / ((n : ℝ) + 1)) (by positivity)
    have hsub : {p : Point | p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time} ⊆
        {p | p.velocity 0 ∈ frontier H.carrier ∧
          p.time ≤ e.1.time + 1 / ((n : ℝ) + 1)} := by
      intro p hp
      exact ⟨hp.1, hp.2.trans (le_add_of_nonneg_right (by positivity))⟩
    have heq : -d ^ 2 / (4 * Lam * (1 / ((n : ℝ) + 1))) = -((n : ℝ) + 1) * c := by
      dsimp only [c]
      field_simp
    exact (measure_mono hsub).trans (by simpa only [← heq, d] using h)
  have htop :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const hc
  have hz : Tendsto (fun n : ℕ => ENNReal.ofReal
      (2 * exp (-((n : ℝ) + 1) * c))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ => exp (-((n : ℝ) + 1) * c)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
    have hr : Tendsto (fun n : ℕ => 2 * exp (-((n : ℝ) + 1) * c))
        atTop (𝓝 0) := by simpa using hexp.const_mul 2
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hr
  exact le_antisymm (ge_of_tendsto hz (Eventually.of_forall hb)) (zero_le)

/-- The actual probability measure has the prescribed exit support even at the lower time. -/
theorem strip_exit_probability_of_realization (sMinus T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) (he : sMinus ≤ e.1.time) :
    stripExitOfRealization hH hlam hLam A H E hE T e univ = 1 ∧
      stripExitOfRealization hH hlam hLam A H E hE T e
        (reconstructionExit H sMinus T)ᶜ = 0 ∧
      stripExitOfRealization hH hlam hLam A H E hE T e
        {p | p.time < e.1.time} = 0 := by
  refine ⟨stripExitOfRealization_mass_one hH hlam hLam A H E hE T e, ?_,
    stripExitOfRealization_before_pole hH hlam hLam A H E hE T e⟩
  have hf : ∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      ¬ (p.velocity 0 ∈ frontier H.carrier ∧ p.time ≤ e.1.time) := by
    rw [ae_iff]
    simpa using stripExitOfRealization_face_at_pole_zero hH hlam hLam A H E hE T e
  have hb : ∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      p ∈ stripClosedExit H T := by
    rw [ae_iff]
    exact stripExitOfRealization_compl_closedExit hH hlam hLam A H E hE T e
  have hs : ∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      p ∈ reconstructionExit H sMinus T := by
    filter_upwards [hb, hf] with p hp hpf
    rcases hp with hp | hp
    · exact Or.inl hp
    · by_cases ht : p.time = T
      · refine Or.inl ⟨ht, ?_⟩
        rcases hp.2 with hv | hv <;> rw [hv]
        · exact ⟨le_rfl, H.ordered.le⟩
        · exact ⟨H.ordered.le, le_rfl⟩
      · have hv : p.velocity 0 ∈ frontier H.carrier := by
          change p.velocity 0 ∈ frontier (Ioo H.lo H.hi)
          rw [frontier_Ioo H.ordered]
          simpa only [mem_insert_iff, mem_singleton_iff] using hp.2
        have htime := lt_of_not_ge (fun h => hpf ⟨hv, h⟩)
        exact Or.inr ⟨he.trans_lt htime, lt_of_le_of_ne hp.1 ht, hp.2⟩
  rw [ae_iff] at hs
  exact hs

end

/-- Canonical probability normalization and exact terminal/lateral exit support. -/
theorem strip_exit_probability
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (sMinus T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) (he : sMinus ≤ e.1.time) :
    stripExit hH hLE hlam hLam A H T e univ = 1 ∧
      stripExit hH hLE hlam hLam A H T e (reconstructionExit H sMinus T)ᶜ = 0 ∧
      stripExit hH hLE hlam hLam A H T e {p | p.time < e.1.time} = 0 :=
  strip_exit_probability_of_realization hH hlam hLam A H _
    (stripEvolution_spec hH hLE hlam hLam A H) sMinus T e he
end

section
open Set MeasureTheory HypoellipticAleksandrov
/-- The physical velocity carrier of the finite union. -/
def FiniteIntervalUnion.carrier (H : FiniteIntervalUnion) : Set ℝ :=
  ⋃ i, (H.component i).carrier

/-- Every component is contained in the velocity union. -/
theorem FiniteIntervalUnion.component_subset (i : Fin H.count) :
    (H.component i).carrier ⊆ H.carrier := subset_iUnion (fun j => (H.component j).carrier) i

/-- The union is open in the physical scalar velocity coordinate. -/
theorem FiniteIntervalUnion.isOpen_carrier : IsOpen H.carrier :=
  isOpen_iUnion (fun _ => isOpen_Ioo)

/-- A velocity in the union belongs to exactly one component. -/
theorem FiniteIntervalUnion.existsUnique_component
    {v : ℝ} (hv : v ∈ H.carrier) : ∃! i, v ∈ (H.component i).carrier := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hv
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact disjoint_left.mp (H.disjoint hji) hj hi

section
variable (v : ℝ) (hv : v ∈ H.carrier)
include hv

/-- The selected component is chosen from proved unique geometric membership. -/
def FiniteIntervalUnion.componentIndex : Fin H.count :=
  (H.existsUnique_component hv).exists.choose

/-- The selected component contains the given physical velocity. -/
theorem FiniteIntervalUnion.mem_componentIndex : v ∈ (H.component (H.componentIndex v hv)).carrier :=
  (H.existsUnique_component hv).exists.choose_spec

end

/-- Any certified component gives the same selected index; there is no choice dependence. -/
theorem FiniteIntervalUnion.componentIndex_eq
    {v : ℝ} (hv : v ∈ H.carrier) (i : Fin H.count) (hi : v ∈ (H.component i).carrier) :
    H.componentIndex v hv = i := by
  obtain ⟨j, hj, hu⟩ := H.existsUnique_component hv
  exact (hu _ (H.mem_componentIndex v hv)).trans (hu i hi).symm

/-- A physical pole for a finite disjoint union retains the same time convention. -/
abbrev FiniteUnionPole (H : FiniteIntervalUnion) (T : WithTop ℝ) :=
  {p : Point // (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier}

section
variable (T : WithTop ℝ) (e : FiniteUnionPole H T)
include e

/-- The component selected by a physical union pole. -/
def finiteUnionPoleIndex : Fin H.count := H.componentIndex (e.1.velocity 0) e.2.2

/-- Regard a union pole as a pole in its unique interval component. -/
def finiteUnionComponentPole : StripPole (H.component (finiteUnionPoleIndex H T e)) T :=
  ⟨e.1, e.2.1, H.mem_componentIndex _ e.2.2⟩

end

section
variable (i : Fin H.count) (T : WithTop ℝ) (e : StripPole (H.component i) T)
include e

/-- Include a certified component pole into the union without changing physical coordinates. -/
def componentPoleInclusion : FiniteUnionPole H T :=
  ⟨e.1, e.2.1, H.component_subset i e.2.2⟩

/-- Component inclusion followed by selection recovers the original component. -/
theorem finiteUnionPoleIndex_inclusion :
    finiteUnionPoleIndex H T (componentPoleInclusion H i T e) = i :=
  H.componentIndex_eq _ i e.2.2

end

/-- A single interval is a finite union with one component. -/
def Interval.toFiniteUnion (H : Interval) : FiniteIntervalUnion where
  count := 1
  component := fun _ => H
  disjoint := fun _i _j h => False.elim (h (Subsingleton.elim _ _))

/-- The singleton representation has exactly the original scalar carrier. -/
theorem Interval.toFiniteUnion_carrier (H : Interval) : H.toFiniteUnion.carrier = H.carrier := by
  ext v
  simp only [FiniteIntervalUnion.carrier, Interval.toFiniteUnion, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact hi
  · intro hv
    exact ⟨0, hv⟩
end

section
open Set
/-- An interval included in a finite disjoint interval union lies in one component. -/
theorem Interval.exists_component_containing (I : Interval) (H : FiniteIntervalUnion)
    (hsub : I.carrier ⊆ H.carrier) : ∃ j, I.carrier ⊆ (H.component j).carrier := by
  let v := (I.lo + I.hi) / 2
  have hv : v ∈ I.carrier := by
    change I.lo < v ∧ v < I.hi
    dsimp only [v]
    constructor <;> linarith [I.ordered]
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub hv)
  let V : Set ℝ := ⋃ k, ⋃ (_ : k ≠ j), (H.component k).carrier
  have hV : IsOpen V := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_Ioo))
  have hd : Disjoint (H.component j).carrier V := by
    apply disjoint_left.mpr
    intro x hx hxV
    obtain ⟨k, hk, hxk⟩ := mem_iUnion.mp hxV |>.imp fun _ h => mem_iUnion.mp h
    exact disjoint_left.mp (H.disjoint hk.symm) hx hxk
  have hc : I.carrier ⊆ (H.component j).carrier ∪ V := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hsub hx)
    by_cases hkj : k = j
    · exact Or.inl (hkj ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkj, hk⟩⟩)
  exact ⟨j, IsPreconnected.subset_left_of_subset_union isOpen_Ioo hV hd hc
    ⟨v, hv, hj⟩ isPreconnected_Ioo⟩

/-- Every component of a nested finite union lies in a component of the larger union. -/
theorem FiniteIntervalUnion.component_contained (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (i : Fin H1.count) :
    ∃ j, (H1.component i).carrier ⊆ (H2.component j).carrier :=
  (H1.component i).exists_component_containing H2 ((H1.component_subset i).trans hsub)
end

section
open Set HypoellipticAleksandrov SectionTwo TheoremA Evolution
/-- Scalar physical coordinates retain the source's time-position-velocity order. -/
def reconstructionScalarHomeomorph : (ℝ × ℝ × ℝ) ≃ₜ Point :=
  ((Homeomorph.refl ℝ).prodCongr
    (scalarToVecOneContinuousLinearEquiv.toHomeomorph.prodCongr
      scalarToVecOneContinuousLinearEquiv.toHomeomorph)).trans
    (KineticPoint.homeomorphProd 1).symm

/-- The full physical closed slab at finite times. -/
def reconstructionClosedSlab (H : Interval) (a T : ℝ) : Set Point :=
  {p | a ≤ p.time ∧ p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi}

/-- The closure of a nonempty physical open strip is its literal closed slab. -/
theorem closure_reconstructionStrip (H : Interval) (a T : ℝ) (ha : a < T) :
    closure (reconstructionStrip H a T) = reconstructionClosedSlab H a T := by
  let S : Set (ℝ × ℝ × ℝ) := Ioo a T ×ˢ (univ ×ˢ Ioo H.lo H.hi)
  have heq : reconstructionStrip H a T = reconstructionScalarHomeomorph '' S := by
    ext p
    constructor
    · intro hp
      refine ⟨(p.time, p.position 0, p.velocity 0), ⟨⟨hp.1, hp.2.1⟩, mem_univ _, hp.2.2⟩, ?_⟩
      refine KineticPoint.ext rfl ?_ ?_
      · funext i
        fin_cases i
        rfl
      · funext i
        fin_cases i
        rfl
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.1.1, hq.1.2, hq.2.2⟩
  rw [heq, ← Homeomorph.image_closure]
  rw [closure_prod_eq, closure_prod_eq, closure_Ioo ha.ne, closure_univ,
    closure_Ioo H.ordered.ne]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1.1, hq.1.2, hq.2.2⟩
  · intro hp
    refine ⟨(p.time, p.position 0, p.velocity 0), ⟨⟨hp.1, hp.2.1⟩, mem_univ _, hp.2.2⟩, ?_⟩
    refine KineticPoint.ext rfl ?_ ?_
    · funext i
      fin_cases i
      rfl
    · funext i
      fin_cases i
      rfl

/-- Every closed future slab lies in the regular strip together with its prescribed exit. -/
theorem reconstructionClosedSlab_subset_strip_union_exit (H : Interval)
    {lower a T : ℝ} (ha : lower < a) :
    reconstructionClosedSlab H a T ⊆ reconstructionStrip H lower T ∪ reconstructionExit H
      lower T := by
  intro p hp
  by_cases ht : p.time = T
  · exact Or.inr (Or.inl ⟨ht, hp.2.2⟩)
  · have hpt : p.time < T := lt_of_le_of_ne hp.2.1 ht
    by_cases hv : p.velocity 0 ∈ H.carrier
    · exact Or.inl ⟨ha.trans_le hp.1, hpt, hv⟩
    · have hf : p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi := by
        change ¬(H.lo < p.velocity 0 ∧ p.velocity 0 < H.hi) at hv
        rcases not_and_or.mp hv with hv | hv
        · exact Or.inl (le_antisymm (not_lt.mp hv) hp.2.2.1)
        · exact Or.inr (le_antisymm hp.2.2.2 (not_lt.mp hv))
      exact Or.inr (Or.inr ⟨ha.trans_le hp.1, hpt, hf⟩)

/-- The original interior bound extends to every closed future slab by the prescribed continuity. -/
theorem reconstruction_closed_slab_test_bound
    (H : Interval) {lower a T : ℝ} (ha : lower < a) (hT : a < T)
    (phi : Point → ℝ)
    (hc : ContinuousOn phi (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    (M : ℝ) (hM : ∀ p ∈ reconstructionStrip H lower T, |phi p| ≤ M) :
    ∀ p ∈ reconstructionClosedSlab H a T, |phi p| ≤ M := by
  have hcl := closure_reconstructionStrip H a T hT
  intro p hp
  rw [← hcl] at hp
  apply le_on_closure
    (s := reconstructionStrip H a T) (f := fun p => |phi p|) (g := fun _ => M)
    (fun p hp => hM p ⟨ha.trans hp.1, hp.2⟩)
  · rw [hcl]
    exact (hc.mono (reconstructionClosedSlab_subset_strip_union_exit H ha)).abs
  · exact continuousOn_const
  · exact hp
end

section
open Set HypoellipticAleksandrov Parabolic SectionTwo TheoremA Evolution
section
variable (H : Interval) (lower T : ℝ) (u : Point → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm) (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
include hu

/-- Smoothness in raw physical coordinates transfers to the fixed packed kinetic coordinates. -/
theorem reconstruction_physical_smooth_to_packed :
    ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ reconstructionPhysicalHomeomorph)
      (reconstructionPhysicalHomeomorph ⁻¹' reconstructionStrip H lower T) := by
  let c : EvolutionVec 1 → ℝ × Vec 1 × Vec 1 := fun x =>
    ((evolutionProdCLE 1 x).1, (evolutionProdCLE 1 x).2.2, (evolutionProdCLE 1 x).2.1)
  have hc : ContDiff ℝ (⊤ : ℕ∞) c :=
    (evolutionProdCLE 1).contDiff.fst.prodMk
      ((evolutionProdCLE 1).contDiff.snd.snd.prodMk (evolutionProdCLE 1).contDiff.snd.fst)
  have hmaps : MapsTo c (reconstructionPhysicalHomeomorph ⁻¹' reconstructionStrip H lower T)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T) := by
    intro x hx
    exact ⟨reconstructionPhysicalHomeomorph x, hx, rfl⟩
  have hh := hu.comp hc.contDiffOn hmaps
  exact hh

/-- Actual physical joint smoothness gives native slice regularity at every interior point. -/
theorem reconstruction_physical_slice_regular
    (p : Point) (hp : sectionTwoPoint p ∈ reconstructionStrip H lower T) :
    IsSliceRegularAt (u ∘ sectionTwoPoint) p := by
  let D := sectionTwoPoint ⁻¹' reconstructionStrip H lower T
  have hD := (isOpen_reconstructionStrip H lower T).preimage
    (continuous_sectionTwoPoint 1)
  exact reconstruction_slice_regular_of_contDiffOn hD
    (reconstruction_physical_smooth_to_packed H lower T u hu) p hp

end

/-- Growth comparison controls a homogeneous solution gap by its actual exit discrepancy. -/
theorem reconstruction_homogeneous_gap_le_barrier
    {lam Lam : ℝ} (hlam : 0 < lam) (A : SmoothAutonomous lam Lam)
    (H : Interval) (lower T : ℝ) (e : StripPole H (T : WithTop ℝ)) (he : lower < e.1.time)
    (u v : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' reconstructionStrip H lower T))
    (huop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a u p = 0)
    (hvop : ∀ p ∈ reconstructionStrip H lower T, forwardScalarOperator A.a v p = 0)
    (huc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    (hvc : ContinuousOn v (reconstructionStrip H lower T ∪ reconstructionExit H lower T))
    (Mu Mv : ℝ)
    (hub : ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ Mu)
    (hvb : ∀ p ∈ reconstructionClosedSlab H e.1.time T, |v p| ≤ Mv)
    (eps : ℝ) (q : Point → ℝ) (hqc : Continuous q)
    (hqr : ∀ p, IsSliceRegularAt q p) (hqn : ∀ p, 0 ≤ q p)
    (hqo : ∀ p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) q p ≤ 0)
    (hbd : ∀ p ∈ stripClosedExit H T, e.1.time ≤ p.time →
      u p - v p ≤ eps + q (sectionTwoPoint p)) :
    u e.1 - v e.1 ≤ eps + q (sectionTwoPoint e.1) := by
  let a := e.1.time
  have hact : ∀ p ∈ movingActiveSlab (intervalDomain H) (fun _ => 0) a T,
      sectionTwoPoint p ∈ reconstructionStrip H lower T := by
    intro p hp
    refine ⟨he.trans_le hp.1, hp.2.1, ?_⟩
    simpa only [mem_movingDomain_iff, mem_translateSet_iff_sub_mem, sub_zero,
      intervalDomain, mem_oneDimensionalAxisBox_iff, vecOneCoordinate, Interval.carrier,
      sectionTwoPoint] using hp.2.2
  have hslab : ∀ p ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T,
      sectionTwoPoint p ∈ reconstructionClosedSlab H a T := by
    intro p hp
    change a ≤ p.time ∧ p.time ≤ T ∧ p.position 0 ∈ Icc H.lo H.hi
    exact ⟨hp.1, hp.2.1, intervalDomain_closure_bounds H (by
      simpa only [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)⟩
  have hur (p : Point) (hp : p ∈ movingActiveSlab (intervalDomain H) (fun _ => 0) a T) :=
    reconstruction_physical_slice_regular H lower T u hu p (hact p hp)
  have hvr (p : Point) (hp : p ∈ movingActiveSlab (intervalDomain H) (fun _ => 0) a T) :=
    reconstruction_physical_slice_regular H lower T v hv p (hact p hp)
  have huc' := huc.comp (continuous_sectionTwoPoint 1).continuousOn
    (reconstruction_closedSlab_mapsTo H he)
  have hvc' := hvc.comp (continuous_sectionTwoPoint 1).continuousOn
    (reconstruction_closedSlab_mapsTo H he)
  have hmax := growth_comparison
    (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)) continuous_const
    hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
    (le_refl 0) zero_le_one (a := a) (T := T)
    (u := fun p => (u (sectionTwoPoint p) - v (sectionTwoPoint p) - eps) - q p)
    ⟨Mu + Mv + |eps|, fun p hp => by
      have h1 := (le_abs_self _).trans (hub _ (hslab p hp))
      have h2 := (neg_le_abs _).trans (hvb _ (hslab p hp))
      have h3 := neg_le_abs eps
      have h4 := hqn p
      linarith⟩
    (((huc'.sub hvc').sub continuousOn_const).sub hqc.continuousOn)
    (fun p hp => ((hur p hp).sub (hvr p hp) |>.sub (IsSliceRegularAt.const eps p)).sub (hqr p))
    (fun p hp => by
      change 0 ≤ viscousTransportedOperator (evolutionCoefficient A.a) (identityDrift 1) 0
        (fun y => ((u ∘ sectionTwoPoint) y - (v ∘ sectionTwoPoint) y -
          (fun _ : Point => eps) y) - q y) p
      rw [viscousTransportedOperator_sub
        ((hur p hp).sub (hvr p hp) |>.sub (IsSliceRegularAt.const eps p)) (hqr p),
        viscousTransportedOperator_sub ((hur p hp).sub (hvr p hp)) (IsSliceRegularAt.const eps p),
        viscousTransportedOperator_sub (hur p hp) (hvr p hp),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        reconstruction_scalar_operator_swap, reconstruction_scalar_operator_swap,
        huop _ (hact p hp), hvop _ (hact p hp), viscousTransportedOperator_const,
        viscousTransportedOperator_zero]
      have hh := hqo p ⟨hp.2.1, hp.2.2⟩
      linarith)
    (fun p hp hpt => by
      have hvel := intervalDomain_closure_bounds H (by
        simpa only [mem_closure_movingDomain_iff, sub_zero] using hp.2.2)
      have hh := hbd (sectionTwoPoint p) (Or.inl ⟨hpt, hvel⟩) hp.1
      change (u (sectionTwoPoint p) - v (sectionTwoPoint p) - eps) - q p ≤ 0
      rw [sectionTwoPoint_involutive] at hh
      linarith)
    (fun p hp hpf => by
      have hvel := reconstruction_interval_frontier_eq H (by
        simpa only [movingDomain, translateSet_zero] using hpf)
      have hh := hbd (sectionTwoPoint p) (Or.inr ⟨hp.2.1, hvel⟩) hp.1
      rw [sectionTwoPoint_involutive] at hh
      linarith)
  have hp : sectionTwoPoint e.1 ∈ movingClosedSlab (intervalDomain H) (fun _ => 0) a T :=
    ⟨le_rfl, (WithTop.coe_lt_coe.mp e.2.1).le, subset_closure (stripPoleState H T e).2.1⟩
  have hh := hmax _ hp
  rw [sectionTwoPoint_involutive] at hh
  linarith
end

section
open Set HypoellipticAleksandrov Topology SectionTwo TheoremA Evolution
open scoped CompactlySupported
/-- A bounded continuous future slab trace admits uniformly bounded smooth compact probes,
with arbitrary accuracy on every specified finite position box. -/
theorem exists_reconstruction_smooth_trace_probe
    (H : Interval) (a T : ℝ) (ha : a < T) (u : Point → ℝ)
    (hc : ContinuousOn u (reconstructionClosedSlab H a T)) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ p ∈ reconstructionClosedSlab H a T, |u p| ≤ M)
    (R eps : ℝ) (heps : 0 < eps) :
    ∃ F : exitProbeSubmodule,
      (∀ p, |exitProbePhysical F p| ≤ M + eps) ∧
      ∀ p ∈ reconstructionClosedSlab H a T, |p.position 0| ≤ R →
        |exitProbePhysical F p - u p| ≤ eps := by
  let D := reconstructionClosedSlab H a T
  have hD : IsClosed D := by
    change IsClosed (reconstructionClosedSlab H a T)
    rw [← closure_reconstructionStrip H a T ha]
    exact isClosed_closure
  let f : BoundedContinuousFunction D ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => u p.1) (continuousOn_iff_continuous_domRestrict.mp hc) M
    (fun p => by rw [norm_eq_abs]; exact hb p.1 p.2)
  let j : D → EvolutionVec 1 := fun p => reconstructionPhysicalHomeomorph.symm p.1
  have hj := reconstructionPhysicalHomeomorph.symm.isClosedEmbedding.comp
    hD.isClosedEmbedding_subtypeVal
  obtain ⟨G, hGb, hG⟩ :=
    BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding f
      (fun p => abs_le.mp (hb p.1 p.2)) (by linarith) hj
  let pack (q : ℝ × ℝ × ℝ) : EvolutionVec 1 :=
    packPoint q.1 (fun _ => q.2.2) (fun _ => q.2.1)
  let K : Set (EvolutionVec 1) := pack '' (Icc a T ×ˢ (Icc (-R) R ×ˢ Icc H.lo H.hi))
  have hp : Continuous pack := by
    change Continuous (fun q : ℝ × ℝ × ℝ =>
      (evolutionProdCLE 1).symm (q.1, (fun _ => q.2.2), (fun _ => q.2.1)))
    exact (evolutionProdCLE 1).symm.continuous.comp
      (continuous_fst.prodMk ((continuous_pi fun _ => continuous_snd.snd).prodMk
        (continuous_pi fun _ => continuous_snd.fst)))
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hp
  obtain ⟨chi, hchi, hcc, _, hcb, hone⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ _)
  let g : C_c(EvolutionVec 1, ℝ) :=
    ⟨⟨fun x => chi x * G x, hchi.continuous.mul G.continuous⟩, hcc.mul_right⟩
  obtain ⟨s, hs, hclose⟩ := exists_smooth_compact_probe_close g eps heps
  let F : exitProbeSubmodule := ⟨s, hs, s.hasCompactSupport⟩
  have hg (x : EvolutionVec 1) : |g x| ≤ M := by
    change |chi x * G x| ≤ M
    rw [abs_mul, abs_of_nonneg (hcb x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hcb x).2).trans (abs_le.mpr (hGb x))
  refine ⟨F, ?_, ?_⟩
  · intro p
    have hh := (abs_add_le (s (reconstructionPhysicalHomeomorph.symm p) -
      g (reconstructionPhysicalHomeomorph.symm p)) (g (reconstructionPhysicalHomeomorph.symm
        p))).trans
        (add_le_add (hclose _) (hg _))
    change |s (reconstructionPhysicalHomeomorph.symm p)| ≤ _
    rw [sub_add_cancel] at hh
    exact hh.trans_eq (add_comm eps M)
  · intro p hpd hpr
    have hpk : reconstructionPhysicalHomeomorph.symm p ∈ K := by
      refine ⟨(p.time, p.position 0, p.velocity 0),
        ⟨⟨hpd.1, hpd.2.1⟩, abs_le.mp hpr, hpd.2.2⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
    have hGp : G (reconstructionPhysicalHomeomorph.symm p) = u p :=
      congrFun hG ⟨p, hpd⟩
    have hgp : g (reconstructionPhysicalHomeomorph.symm p) = u p := by
      change chi _ * G _ = _
      rw [hone _ hpk, one_mul, hGp]
    change |s (reconstructionPhysicalHomeomorph.symm p) - u p| ≤ _
    rw [← hgp]
    exact hclose _
end

section
open Set MeasureTheory HypoellipticAleksandrov Filter Parabolic SectionTwo TheoremA Evolution
/-- An actual reconstruction satisfying its proved formula and trace continuity remains
uniformly bounded up to every closed future slab. -/
theorem reconstruction_uniform_bound
    (H : Interval) (E : StripEvolution H) {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (lower T : ℝ) (e : StripPole H (T : WithTop ℝ)) (he : lower < e.1.time)
    (phi u : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H lower T))
    (hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H lower T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M)
    (hformula : ∀ e : StripPole H (T : WithTop ℝ), lower < e.1.time →
      u e.1 = phi e.1 - ∫ p, -forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e)
    (hc : ContinuousOn u (reconstructionStrip H lower T ∪ reconstructionExit H lower T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ reconstructionClosedSlab H e.1.time T, |u p| ≤ B := by
  obtain ⟨g, hg, _⟩ := exists_bounded_reconstruction_source A H lower T phi hphi hb
  obtain ⟨C, hC, hgb⟩ := g.exists_bound
  obtain ⟨M, hM⟩ := hb
  have heD : e.1 ∈ reconstructionStrip H lower T :=
    ⟨he, WithTop.coe_lt_coe.mp e.2.1, e.2.2⟩
  have hM0 := (abs_nonneg _).trans (hM e.1 heD).1
  have hLT := he.trans (WithTop.coe_lt_coe.mp e.2.1)
  let B := M + C * (T - lower)
  have hB := add_nonneg hM0 (mul_nonneg hC (sub_nonneg.mpr hLT.le))
  refine ⟨B, hB, reconstruction_closed_slab_test_bound H he
    (WithTop.coe_lt_coe.mp e.2.1) u hc B ?_⟩
  intro p hp
  let ep : StripPole H (T : WithTop ℝ) := ⟨p, WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2⟩
  have hAE : g =ᵐ[stripGreenOfKernel H E.2 T ep] fun q => -forwardScalarOperator A.a phi q := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T ep,
      reconstruction_green_ae_time_gt H E.2 T ep] with q hq ht
    exact hg q ⟨hp.1.trans ht, hq⟩
  have hpot := reconstruction_potential_abs_le_time H E.2 T g C hC hgb p
  have htime :=
    max_le (sub_le_sub_left hp.1.le T) (sub_nonneg.mpr hLT.le)
  have hh := mul_le_mul_of_nonneg_left htime hC
  have heq : u p = phi p - stripSourcePotential H E.2 T g p := by
    rw [hformula ep hp.1, stripSourcePotential_eq_green H E.2 T g ep, stripPotentialOfKernel, integral_congr_ae hAE]
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add (hM p hp).1 (hpot.trans hh)))
end

section
open HypoellipticAleksandrov Parabolic SectionTwo TheoremA Evolution
/-- The proper spatial weight dominates the exponential of absolute position. -/
theorem reconstructionSpatialWeight_exp_abs_le (x : ℝ) :
    exp |x| ≤ reconstructionSpatialWeight x := by
  unfold reconstructionSpatialWeight
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos (not_le.mp hx).le]
    exact le_add_of_nonneg_left (exp_pos _).le

/-- A scaled proper supersolution dominates its constant amplitude outside a position box. -/
theorem reconstructionSpatialBarrier_tail (H : Interval) (T R C : ℝ) (hC : 0 ≤ C)
    (p : Point) (ht : p.time ≤ T) (hx : R ≤ |p.velocity 0|) :
    C ≤ C * exp (-R) * reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T p := by
  have hV : 0 ≤ max |H.lo| |H.hi| + 1 := by positivity
  have ht' :=
    one_le_exp_iff.mpr (mul_nonneg hV (sub_nonneg.mpr ht))
  have hx' := (exp_le_exp.mpr hx).trans
    (reconstructionSpatialWeight_exp_abs_le (p.velocity 0))
  have hq : exp R ≤ reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T p := by
    unfold reconstructionSpatialBarrier
    exact (by simpa only [one_mul] using
      mul_le_mul ht' hx' (exp_pos R).le (le_trans zero_le_one ht'))
  have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg hC (exp_pos (-R)).le)
  have he : exp (-R) * exp R = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  simpa only [mul_assoc, he, mul_one] using hmul

/-- Every nonnegative scalar multiple remains an actual classical supersolution. -/
theorem reconstructionSpatialBarrier_scaled_operator {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (H : Interval) (T C : ℝ) (hC : 0 ≤ C)
    (p : Point) (hp : p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      (fun q => C * reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T q) p ≤ 0 := by
  rw [← viscousTransportedOperator_zero,
    viscousTransportedOperator_const_mul C (reconstructionSpatialBarrier_regular _ _ p),
    viscousTransportedOperator_zero]
  have hh := reconstructionSpatialBarrier_operator_le A.a H T p hp
  have hw : 0 ≤ reconstructionSpatialWeight (p.velocity 0) :=
    add_nonneg (exp_pos _).le (exp_pos _).le
  exact mul_nonpos_of_nonneg_of_nonpos hC (hh.trans (neg_nonpos.mpr hw))
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
