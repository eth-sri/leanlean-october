module

public import PottsDiscontinuity.Duality.Flux
public import PottsDiscontinuity.RCInfinite.Cylinders

@[expose] public section
noncomputable section
namespace PottsDiscontinuity.FK
open Medial Set Finset Filter Topology MeasureTheory
open scoped Classical

/-! For the Peierls argument it suffices to dominate the dual of a wired box
by the free measure on any larger box containing its crossed edges. -/

/-- Holley comparison for a complemented subsystem. -/
lemma compare_complement {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    (i : E ↪ F) (g : Finset E → ℝ) (f μ : Finset F → ℝ)
    (hg : ∀ a, 0 < g a) (hf : ∀ a, 0 < f a)
    (hμ : Monotone μ) (hμ' : 0 ≤ μ) (hs : ∑ a, g a = ∑ a, f a)
    (hl : ∀ a b, f a * f b ≤ f (a ∩ b) * f (a ∪ b))
    (hi : ∀ A e, e ∉ A → g A * f ((insert e A : Finset E)ᶜ.map i) ≤ g (insert e A) * f (Aᶜ.map i)) :
    ∑ a, g a * μ (aᶜ.map i) ≤ ∑ b, f b * μ b := by
  let D (A : Finset E) := Aᶜ.map i
  have hD : Function.Injective D := (Finset.map_injective i).comp compl_injective
  let r := Function.extend D (fun A => g A / f (D A)) (fun _ => 0)
  have hr (A) : r (D A) = g A / f (D A) := hD.extend_apply _ _ _
  have h0 (b) (hb : b ∉ Set.range D) : r b = 0 := Function.extend_apply' _ _ _ hb
  have hp (b) : 0 ≤ r b := by
    by_cases hb : b ∈ Set.range D
    · obtain ⟨A,rfl⟩ := hb
      rw [hr]; exact (div_pos (hg A) (hf _)).le
    exact (h0 _ hb).symm.le
  have hm : Antitone r := by
    apply Finset.antitone_iff_forall_insert_le.mpr
    intro B e he
    by_cases hb : insert e B ∈ Set.range D
    · obtain ⟨A,hA⟩ := hb
      obtain ⟨a,ha,rfl⟩ := mem_map.mp (show e ∈ Aᶜ.map i by rw [show Aᶜ.map i = _ from hA];simp)
      have heq : D (insert a A) = B := by
        simp only [D,Finset.compl_insert,Finset.map_erase,show Aᶜ.map i = _ from hA,erase_insert he]
      rw [← hA,← heq,hr,hr,div_le_div_iff₀ (hf _) (hf _)]
      exact hi A a (mem_compl.mp ha)
    rw [h0 _ hb];exact hp B
  have hsum (v : Finset F → ℝ) : ∑ b, v b * (r b * f b) = ∑ a, g a * v (D a) := by
    rw [← sum_subset (Finset.subset_univ (univ.image D)),sum_image hD.injOn]
    · simp_rw [hr,div_mul_cancel₀ _ (hf _).ne',mul_comm (v _)]
    intro b _ hb
    simp [h0 b (fun ⟨x,hx⟩ => hb (mem_image.mpr ⟨x,mem_univ _,hx⟩))]
  rw [show (∑ a, g a * μ (aᶜ.map i)) = _ from (hsum μ).symm]
  simp_rw [mul_comm (f _) (μ _)]
  refine holley _ _ _ hμ' (fun b => mul_nonneg (hp b) (hf _).le) (fun b => (hf b).le) hμ ?_ ?_
  · simpa [hs] using hsum (fun _ => 1)
  intro a b
  simp only [mul_assoc]
  exact mul_le_mul (hm inf_le_left) (hl _ _) (mul_pos (hf _) (hf _)).le (hp _)

lemma rcCriticalParameter_mem_Ioo (q : Set.Ici (1 : ℝ)) :
    (rcCriticalParameter q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · exact div_pos (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one q.property)) (by positivity)
  · exact (div_lt_one (by positivity)).2 (by simp)
/-- The admissible FK parameter record at the exact frozen critical point. -/
def criticalParameters (q : Set.Ici (1 : ℝ)) : Parameters where
  val := q
  property := q.property
  edgeProbability := ⟨rcCriticalParameter q, rcCriticalParameter_mem_Ioo q⟩

open Real

lemma crit_complement (q : Set.Ici (1:ℝ)) :
    let θ := criticalParameters q
    1 - edgeParameter θ = edgeParameter θ / (edgeParameter θ + (1-edgeParameter θ) * θ.val) := by
  dsimp only
  rw [eq_div_iff (edge_conditional_denominator_pos _).ne']
  change (1-√q.val/(1+√q.val))*(√q.val/(1+√q.val)+(1-√q.val/(1+√q.val))*q.val) = √q.val/(1+√q.val)
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ q.val from zero_le_one.trans q.property)]

lemma positive_edge {V : Type} [Finite V] {G : SimpleGraph V} [DecidableEq G.edgeSet] (q : Set.Ici (1:ℝ))
    (ξ : BoundaryCondition V) (A : Configuration G) {u v} (h : G.Adj u v)
    (he : (⟨s(u,v),G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∉ A) :
    let θ := criticalParameters q
    let f := configurationProbability G θ ξ
    let z := f (insert ⟨s(u,v),G.mem_edgeSet.mpr h⟩ A) / (f A + f (insert ⟨s(u,v),G.mem_edgeSet.mpr h⟩ A))
    1 - edgeParameter θ ≤ z ∧ ((componentSetoid G ξ A) u v → z = edgeParameter θ) := by
  dsimp only
  rw [show 1 - edgeParameter (criticalParameters q) = _ from crit_complement q]
  exact ⟨(configurationProbability_pair_ratio_bounds _ _ _ h he).1,
    configurationProbability_pair_ratio_of_related _ _ _ h he⟩

local notation "L" => LatticeVertex
local notation "V" => BoxVertex (0,0)
local notation "G" => boxGraph (0,0)
local notation "emb" => boxEdgeEmbedding (0,0)
local notation "W" => wiredBoxConfiguration (0,0)
local notation "B" => boxConfiguration (0,0)
abbrev wire (n : ℕ) := BoundaryCondition.wired (boxVertexBoundary (0,0) n)
local notation "crossE" => wholePlaneDualCrossingEdgeEquiv
local notation "dual" => wholePlaneDualConfigurationHomeomorph

variable {n m : ℕ}

lemma separates (A : Configuration (G n)) (x : V n)
    (hx : ∀ u ∈ boxVertexBoundary (0,0) n, ¬componentSetoid (G n) (wire n) A x u) :
    ∃ s : Finset L, (∀ u : V n, u.val ∈ s ↔ componentSetoid (G n) (wire n) A x u) ∧
      ∀ b : LatticeBond, ¬(b.source ∈ s ↔ b.target ∈ s) → W n A (latticeBondEdge b) = false := by
  let R := componentSetoid (G n) (wire n) A
  let s := (univ.filter (fun y => R x y)).image Subtype.val
  have hs (u : V n) : u.val ∈ s ↔ R x u := by simp [s]
  refine ⟨s,hs,?_⟩
  have he {u v : L} (hu : u ∈ s) (h : squareLattice.Adj u v)
      (ho : W n A ⟨s(u,v), squareLattice.mem_edgeSet.mpr h⟩ = true) : v ∈ s := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
    have hxu : R x w := (hs w).mp hu
    have hv : v ∈ latticeBox (0,0) n := by
      by_contra hn
      exact hx w ⟨w.property,v,h,hn⟩ hxu
    apply (hs ⟨v,hv⟩).mpr
    apply R.iseqv.trans hxu
    apply actualConnected_component
    apply actualConnected_of_adj
    rw [openGraph_adj]
    exact ⟨⟨s(w,⟨v,hv⟩),(G n).mem_edgeSet.mpr h⟩,
      (wiredBoxConfiguration_open_iff ..).mp ho _ rfl,rfl⟩
  intro b hb
  by_contra! hn
  have ho := Bool.eq_true_of_not_eq_false hn
  apply hb
  refine ⟨fun hs => he hs b.adjacent ho,fun hs => he hs b.adjacent.symm ?_⟩
  convert ho using 2;exact Subtype.ext Sym2.eq_swap

lemma wired_cut (A : Configuration (G n)) {u v : V n}
    (h : ¬componentSetoid (G n) (wire n) A u v) :
    ∃ s : Finset L, ¬(u.val ∈ s ↔ v.val ∈ s) ∧
      ∀ b : LatticeBond, ¬(b.source ∈ s ↔ b.target ∈ s) → W n A (latticeBondEdge b) = false := by
  let R := componentSetoid (G n) (wire n) A
  by_cases hu : ∃ a ∈ boxVertexBoundary (0,0) n, R u a
  · obtain ⟨a,ha,hu⟩ := hu
    obtain ⟨s,hs,hb⟩ := separates A v (fun y hy h' => h (R.iseqv.trans hu (R.iseqv.trans
      (boundary_component _ _ _ (show (wire n).partition a y from Or.inr ⟨ha,hy⟩)) (R.iseqv.symm h'))))
    exact ⟨s,fun he => h (R.iseqv.symm ((hs _).mp (he.mpr ((hs _).mpr (R.iseqv.refl _))))),hb⟩
  obtain ⟨s,hs,hb⟩ := separates A u (fun y hy h => hu ⟨y,hy,h⟩)
  exact ⟨s,fun he => h ((hs _).mp (he.mp ((hs _).mpr (R.iseqv.refl _)))),hb⟩

lemma next_box (n : ℕ) : ∀ᶠ m in atTop,
    ∃ i : (G n).edgeSet ↪ (G m).edgeSet, ∀ e, crossE (emb m (i e)) = emb n e := by
  have h (e : (G n).edgeSet) : ∀ᶠ m in atTop, ∃ d, emb m d = (crossE).symm (emb n e) := by
    filter_upwards [eventually_edge_lift_box ((crossE).symm (emb n e))] with m hm
    suffices ∃ d : (G m).edgeSet, Sym2.map Subtype.val d.val = ((crossE).symm (emb n e)).val by
      obtain ⟨d,hd⟩ := this; exact ⟨d,Subtype.ext hd⟩
    rw [← latticeBox_origin_eq_box] at hm;exact hm
  filter_upwards [eventually_all.mpr h] with m hm
  choose i hi using hm
  exact ⟨⟨i,fun a b he => (emb n).injective ((crossE).symm.injective (by rw [← hi a,← hi b,he]))⟩,
    fun e => (congrArg crossE (hi e)).trans ((crossE).apply_symm_apply _)⟩

variable {i : (G n).edgeSet ↪ (G m).edgeSet}
    (hi : ∀ e, crossE (emb m (i e)) = emb n e)

local instance edgeFin (n : ℕ) : Fintype (G n).edgeSet := Fintype.ofFinite _

include hi in
lemma dual_box (A : Configuration (G n)) : dual (W n A) = B m (Aᶜ.map i) := by
  funext d
  rw [wholePlaneDualConfigurationHomeomorph_apply,Bool.eq_iff_iff,boxConfiguration_open_iff]
  simp only [Bool.not_eq_true',wiredBoxConfiguration,decide_eq_false_iff_not,not_forall,
    exists_prop,Finset.mem_map,Finset.mem_compl]
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨_,⟨e,h,rfl⟩,(crossE).injective ((hi _).trans he)⟩
  · rintro ⟨_,⟨e,h,rfl⟩,rfl⟩
    exact ⟨e,(hi _).symm,h⟩

/-- The label of a finite component, extended to all dual sites, is constant
across every bond open in the closed extension. -/
def label (A : Configuration (G n)) (u : V n) :=
  Function.extend Subtype.val (fun v => if componentSetoid (G n) (.free ∅) A u v then (1:ℤ) else 0)
    (fun _ => 0)

lemma label_val (A : Configuration (G n)) (u v : V n) :
    label A u v.val = if componentSetoid (G n) (.free ∅) A u v then 1 else 0 :=
  Subtype.val_injective.extend_apply _ _ _

lemma label_open (A : Configuration (G n)) (u : V n) {b : LatticeBond} (hb : B n A (latticeBondEdge b) = true) :
    label A u b.source = label A u b.target := by
  obtain ⟨⟨e,he⟩,ha,h⟩ := Finset.mem_map.mp ((boxConfiguration_open_iff ..).mp hb)
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hr := actualConnected_component (G n) (.free ∅) A (u:=x) (v:=y)
      (actualConnected_of_adj _ _ ((openGraph_adj ..).mpr ⟨⟨s(x,y),he⟩,ha,rfl⟩))
    have hs : label A u x.val = label A u y.val := by
      let R := componentSetoid (G n) (.free ∅) A
      rw [label_val,label_val]
      simp [show R u x ↔ R u y from ⟨fun h => R.iseqv.trans h hr, fun h => R.iseqv.trans h (R.iseqv.symm hr)⟩]
    have heq : s(x.val,y.val) = s(b.source,b.target) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp heq with ⟨e,f⟩ | ⟨e,f⟩ <;> rw [← e,← f] <;> first | exact hs | exact hs.symm

lemma dual_cross (b : LatticeBond) : crossE (latticeBondEdge (dualBondOfPrimal b)) = latticeBondEdge b := by
  change wholePlaneBondEdgeEquiv (primalBondOfDual (wholePlaneBondEdgeEquiv.symm
    (wholePlaneBondEdgeEquiv (dualBondOfPrimal b)))) = _
  simp; rfl

include hi in
theorem connected_alternative (A : Configuration (G n)) {u v : V n} {x y : V m} (h : (G n).Adj u v)
    (e : (G n).edgeSet) (he : e.val = s(u,v)) (he' : (i e).val = s(x,y)) :
    componentSetoid (G n) (wire n) A u v ∨
      componentSetoid (G m) (.free ∅) ((insert e A : Configuration _)ᶜ.map i) x y := by
  by_cases hr : componentSetoid (G n) (wire n) A u v
  · exact Or.inl hr
  right
  obtain ⟨s,hs,hc⟩ := wired_cut A hr
  obtain ⟨b,hb⟩ := LatticeBond.exists_of_adj (u:=u.val) (v:=v.val) h
  have hbe : latticeBondEdge b = emb n e := by
    apply Subtype.ext
    change b.toSym2 = Sym2.map Subtype.val e.val
    rw [he,hb];rfl
  have hcut : ¬ (b.source ∈ s ↔ b.target ∈ s) := by
    change s(b.source,b.target) = _ at hb
    rcases Sym2.eq_iff.mp hb with ⟨a,d⟩ | ⟨a,d⟩ <;> rw [a,d]
    · exact hs
    exact fun h => hs h.symm
  let P := ((insert e A : Configuration _)ᶜ.map i)
  have hf : label P x (b.faceBase false) = label P x (b.faceBase true) := by
    apply cut_avoids_one s _ hcut
    intro d hd hne
    have hx : B m P (latticeBondEdge (dualBondOfPrimal d)) = true := by
      rw [show B m P = _ from (dual_box hi (insert e A)).symm,wholePlaneDualConfigurationHomeomorph_apply,
        dual_cross,Bool.not_eq_true']
      have ho := hc d hd
      rw [wiredBoxConfiguration,decide_eq_false_iff_not] at ho ⊢
      intro hall
      apply ho
      intro f hf
      rcases mem_insert.mp (hall f hf) with hfe|ha
      · subst f; exact False.elim (hne ((wholePlaneBondEdgeEquiv.injective (hbe.trans hf)).symm))
      exact ha
    simpa using label_open P x hx
  have hde : latticeBondEdge (dualBondOfPrimal b) = emb m (i e) :=
    (crossE).injective (by rw [dual_cross,hbe,hi])
  have hsxy : s(b.faceBase false,b.faceBase true) = s(x.val,y.val) := by
    rw [← dualBondOfPrimal_source, ← dualBondOfPrimal_target]
    have ha : s((dualBondOfPrimal b).source,(dualBondOfPrimal b).target) = Sym2.map Subtype.val (i e).val :=
      congrArg Subtype.val hde
    rw [ha,he'];rfl
  have hh : label P x x.val = label P x y.val := by
    rcases Sym2.eq_iff.mp hsxy with ⟨a,d⟩|⟨a,d⟩ <;> rw [a,d] at hf
    · exact hf
    exact hf.symm
  rw [label_val,label_val,ite_eq_left ((componentSetoid _ _ _).iseqv.refl x)] at hh
  split at hh
  · assumption
  · contradiction

lemma edge_cases {α : Type} {H : SimpleGraph α} (e : H.edgeSet) :
    ∃ u v, H.Adj u v ∧ e.val = s(u,v) := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨u,v,H.mem_edgeSet.mp he,rfl⟩

private lemma odds {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : 1 ≤ b/(a+b) + d/(c+d)) : a*c ≤ b*d := by
  field_simp at h;linarith

include hi in
lemma crossed_balance (q : Set.Ici (1:ℝ)) (A : Configuration (G n)) (e : (G n).edgeSet) (he : e ∉ A) :
    let θ := criticalParameters q
    let g := configurationProbability (G n) θ (wire n)
    let f := configurationProbability (G m) θ (.free ∅)
    g A * f ((insert e A : Configuration _)ᶜ.map i) ≤ g (insert e A) * f (Aᶜ.map i) := by
  let P := ((insert e A : Configuration _)ᶜ.map i)
  have he' : i e ∉ P := by simp [P]
  have heq : insert (i e) P = Aᶜ.map i := by
    rw [← Finset.map_insert,Finset.compl_insert,insert_erase (mem_compl.mpr he)]
  obtain ⟨u,v,h,h1⟩ := edge_cases e
  obtain ⟨x,y,h',h2⟩ := edge_cases (i e)
  have e1 : (⟨s(u,v),(G n).mem_edgeSet.mpr h⟩ : (G n).edgeSet) = e := Subtype.ext h1.symm
  have e2 : (⟨s(x,y),(G m).mem_edgeSet.mpr h'⟩ : (G m).edgeSet) = i e := Subtype.ext h2.symm
  have hu := positive_edge q (wire n) A h (by rwa [e1])
  have hx := positive_edge q (.free ∅) P h' (by rwa [e2])
  dsimp only at hu hx ⊢
  rw [e1] at hu;rw [e2,heq] at hx
  apply odds <;> try exact configurationProbability_pos _ _ _ _
  rcases connected_alternative hi A h e h1 h2 with hr|hr
  · linarith only [hu.2 hr,hx.1]
  · linarith only [hu.1,hx.2 hr]


attribute [local instance] configurationMeasurableSpace

include hi in
theorem crossed_bound (q : Set.Ici (1:ℝ)) {s : Set LatticeConfiguration}
    (hs : MeasurableSet s) (hu : IsUpperSet s) :
    (wiredBoxProbabilityMeasure (criticalParameters q) (0,0) n).toMeasure.real (dual ⁻¹' s) ≤
    (boxProbabilityMeasure (criticalParameters q) (0,0) m).toMeasure.real s := by
  let θ := criticalParameters q
  let μ (A : Configuration (G m)) := s.indicator (fun _ => (1:ℝ)) (B m A)
  have hp : 0 ≤ μ := fun A => by unfold μ; simp [Set.indicator];split <;> simp
  have hm : Monotone μ := by
    intro A Y ha
    by_cases hA : B m A ∈ s
    · simp [μ,hA,hu (Internal.boxConfiguration_mono _ _ ha) hA]
    simpa [μ,hA] using hp Y
  have hx := compare_complement i (configurationProbability _ θ (wire n))
    (configurationProbability _ θ (.free ∅)) μ (configurationProbability_pos _ _ _)
    (configurationProbability_pos _ _ _) hm hp ((sum_configurationProbability ..).trans
      (sum_configurationProbability ..).symm) (by intro a b; convert configurationProbability_lattice_condition θ (.free ∅) a b using 1;congr!) (crossed_balance hi q)
  change ((PMF.map (W n) (law (G n) θ (wire n))).toMeasure _).toReal ≤
    ((PMF.map (B m) (law (G m) θ (.free ∅))).toMeasure s).toReal
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top (hs.preimage (dual).measurable),
    PMF.toMeasure_map_apply _ _ _ measurable_from_top hs]
  change (FK.measure _ θ _ _).toReal ≤ (FK.measure _ θ _ _).toReal
  rw [measure_toReal_eq_indicator_sum,measure_toReal_eq_indicator_sum]
  simpa only [μ,Set.indicator,Set.mem_preimage,dual_box hi] using hx

open Duality

theorem critical_connection_bound (q : Set.Ici (1:ℝ)) (μ ν : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 0 μ)
    (hν : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 1 ν)
    (x y : L) : (ν.map dual) (connectionEvent x y) ≤ μ (connectionEvent x y) := by
  rw [measure_connectionEvent_eq_iSup,measure_connectionEvent_eq_iSup]
  refine iSup_mono fun a => ?_
  have ha := finiteConnectionUnion_isClopen x y a
  rw [Measure.map_apply (dual).measurable ha.isOpen.measurableSet]
  let := hμ.1
  let := hν.1
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  have hl := (NNReal.continuous_coe.tendsto _).comp (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (RCInfinite.boxMeasure_tendsto _ _ _ hν) (ha.preimage (dual).continuous))
  have hu := (NNReal.continuous_coe.tendsto _).comp (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (RCInfinite.boxMeasure_tendsto _ _ _ hμ) ha)
  apply le_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  apply ge_of_tendsto hu
  filter_upwards [next_box n] with m hm
  exact crossed_bound hm.choose_spec q ha.isOpen.measurableSet (finiteConnectionUnion_isUpperSet ..)
