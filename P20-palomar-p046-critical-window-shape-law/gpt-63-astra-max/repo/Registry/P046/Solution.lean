module
public import proofs.Survival

@[expose] public section

/-! # Finite catalyst pools and the two quantitative resolutions

The upper estimate lets every mark fire, charging an error for short
catalysts at seed channels. For the lower estimate we order a random
catalyst array according to its own peeling trajectory. -/

noncomputable section
namespace RAFCriticalWindowQuantitative
open Classical Finset MeasureTheory ProbabilityTheory unitInterval
  RAF.Concrete RAF.Polymer OverlapCorrectedRAF.Source RAFReactionQuotient
  HordijkSteelThreshold RAFEmergenceApprox.Generic

/-! ## A permutation proof of the finite lower barrier

Sort the catalysts by the stages at which they leave the pool. From the
permuted field we can reconstruct the entire peeling trajectory, and hence
also the permutation. This gives an atom-weight preserving bijection and
avoids computing the distribution of adaptive histories. -/

variable {M X R Ω : Type} [DecidableEq M] [Fintype M] [Fintype R] (p : I)

section
variable (M)

abbrev Slots := Fin (Fintype.card M)

def initial k := univ.filter fun i : Slots M => i.val < k

end

/-- Order all the (finitely many) distinct cuts of the decreasing chain
simultaneously, breaking ties by a fixed enumeration. -/
theorem sort_chain (C : ℕ → Finset M) : ∃ e : Slots M ≃ M, Antitone C →
    ∀ t, (initial M (C t).card).map e.toEmbedding = C t := by
  let R (x : M) := ⨅ i, ⨅ _ : x ∉ C i, (i : ℕ∞)
  let f i := OrderDual.toDual (R ((Fintype.equivFin M).symm i))
  let e := (Tuple.sort f).trans (Fintype.equivFin M).symm
  refine ⟨e,fun h t => ?_⟩
  let a : ℕ∞ := ↑(t+1)
  have test (x) : a ≤ R x ↔ x ∈ C t := by
    simp [R,a,le_iInf_iff,-Nat.cast_add]
    simp [Antitone,Finset.subset_iff] at h; grind
  let T := univ.filter fun i => a ≤ R (e i)
  have ht : T.map e.toEmbedding = C t := by ext; simp [T,test]
  rw [← ht,card_map,initial]
  congr 1
  ext i
  simp [T]
  exact Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.monotone_sort f).dual_right

namespace Peel

variable (Q : ReversibleCRS M R) (ω : R → M → Prop) (v : R → X → Prop)

def raf := ∃ S, IsRevRAF Q (fun x r => ω r x) S

def pooled (S : Finset X) (v : X → Prop) := ∃ x ∈ S, v x

def grow S :=
  fullClosure Q (active (pooled S ∘ v))

theorem mono : Monotone (grow Q v) := by
  intro A B h
  apply close_mono
  grind [is_active,pooled]

/-- A fixed catalytic pool larger than the food gives an actual RAF.
Discard every reaction that never fires. -/
theorem terminal {A} (he : grow Q ω A = A) (ha : Q.food.card < A.card) : raf Q ω := by
  let S := active (pooled A ∘ ω)
  let T := S.filter fun r => Q.lhs r ∪ Q.rhs r ⊆ A
  have h : A ⊆ fullClosure Q T := by
    have := close_mono Q (show T ⊆ S by grind)
    rw [← he]
    apply least (food_le ..)
    have := closed Q S
    have := closed Q T
    grind [grow,balanced,Subset.trans,union_subset_iff]
  refine ⟨T,?_,?_⟩
  · by_contra! hc
    exact ha.not_ge (card_le_card (h.trans (least Subset.rfl (by grind))))
  · grind [RevFoodGenerated,RevReflexivelyAutocatalytic,Subset.trans,is_active,pooled,fullClosure]

def trace i := (grow Q ω)^[i] univ

theorem decreasing : Antitone (trace Q ω) :=
  (mono Q ω).antitone_iterate_of_map_le (subset_univ _)

def tape r i :=
  ω r ((sort_chain (trace Q ω)).choose i)

theorem recover i : trace Q ω (i+1) =
    grow Q (tape Q ω) (initial M (trace Q ω i).card) := by
  rw [trace,Function.iterate_succ_apply',←trace]
  unfold grow
  nth_rw 1 [← (sort_chain (trace Q ω)).choose_spec (decreasing Q ω) i]
  congr 1; ext; simp [tape,pooled,mem_map,-mem_map_equiv]

theorem tape_inj : Function.Injective (tape Q) := by
  intro x y h
  have ht : trace Q x = trace Q y := by
    funext i
    induction i <;> first | rfl | grind [recover]
  simpa [tape,ht,funext_iff,(sort_chain (trace Q y)).choose.surjective.forall] using h

abbrev catalyst [Fintype X] : Measure (R → X → Prop) :=
  law (fun _ => p)

theorem tape_law : (catalyst p).map (tape Q) = catalyst p := by
  have h := (Fintype.bijective_iff_injective_and_card _).mpr ⟨tape_inj Q,by simp [Slots]⟩
  refine Measure.ext_of_singleton fun y => ?_
  obtain ⟨x,rfl⟩ := h.surjective y
  rw [Measure.map_apply .of_discrete .of_discrete,
    ← Set.image_singleton,h.injective.preimage_image,Set.image_singleton]
  simp only [catalyst,law,colLaw,Measure.pi_singleton]
  exact prod_congr rfl fun r _ => ((sort_chain (trace Q x)).choose.prod_comp (fun i => ambientCoordLaw p {x r i})).symm

theorem barrier {k} (hk : k ≤ Fintype.card M) (hf : Q.food.card < k) :
    (catalyst p).real {v | k ≤ (grow Q v (initial M k)).card} ≤
      (catalyst p).real {x | raf Q x} := by
  rw [← tape_law p Q,map_measureReal_apply .of_discrete .of_discrete]
  refine measureReal_mono ?_
  intro x hx
  have ha (i) : k ≤ (trace Q x i).card := by
    induction i with
    | zero => simpa [trace] using hk
    | succ i ih =>
      rw [recover]
      exact hx.trans (card_le_card (mono Q _ (by grind [initial])))
  obtain ⟨i,h⟩ := WellFoundedLT.antitone_chain_condition (decreasing Q x)
  specialize h _ (Nat.le_succ i)
  simp [trace,Function.iterate_succ_apply'] at h
  exact terminal Q x h.symm (hf.trans_le (ha i))

end Peel
open Peel

/-! ## Reindex and pool independent catalysts -/

variable [Fintype X] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Generate an iid field by independent trials on arbitrary columns. -/
theorem columns [IsProbabilityMeasure μ]
    {f : Ω → Prop} {p : I} (hf : Measurable f) (hp : μ.real {x | f x} = p)
    E :
    (colLaw R p).real E = (Measure.pi fun _ : R => μ).real {ω | f ∘ ω ∈ E} := by
  let _ : Zero Prop := ⟨False⟩
  have e := (hasLaw_indicator_bernoulliMeasure True (P := μ)
    (measurableSet_setOfPred.mpr hf).nullMeasurableSet).map_eq
  unfold Set.indicator at e
  simp [show (0:Prop) = False from rfl] at e
  exact ((measurePreserving_pi _ _ (f := fun _ : R => f) (fun _ =>
    ⟨hf,e.trans (congrArg (bernoulliMeasure True False) (Subtype.ext hp))⟩)).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet).symm

theorem threshold E : (colLaw R p).real E =
    (Measure.pi fun _ : R => (volume : Measure I)).real {ω | (fun i => ω i ≤ p) ∈ E} := by
  apply columns (f := fun x : I => x ≤ p) (by fun_prop)
  erw [measureReal_def,volume_Iic p,ENNReal.toReal_ofReal p.2.1]

theorem pool (S : Finset X) (r : I) (hr : (r:ℝ) = 1-(1-p)^S.card) E :
    (colLaw R r).real E = (catalyst p).real {ω | pooled S ∘ ω ∈ E} := by
  apply columns .of_discrete
  rw [← compl_compl {v | pooled S v}, probReal_compl_eq_one_sub .of_discrete,
      show {v | pooled S v}ᶜ = (S : Set X).pi (fun _ => {False}) by ext; simp [pooled],
      measureReal_def,colLaw,Measure.pi_pi_finset]
  simp [hr,ambientCoordLaw]

theorem mark_prob (r : R) (x : X) : (catalyst p).real {ω | ω r x} = p := by
  have h := (measurePreserving_eval (fun _ => ambientCoordLaw p) x).comp
    (measurePreserving_eval (fun _ => colLaw X p) r)
  simpa [measureReal_def,Set.preimage,ambientCoordLaw] using!
    h.measureReal_preimage (MeasurableSet.singleton True).nullMeasurableSet

/-- Read a column array in the molecule-first coordinate convention. -/
theorem transpose : MeasurePreserving
    (fun ω : R → X → Prop => {z : X × R | ω z.2 z.1}) (catalyst p) (setBernoulli Set.univ p) := by
  refine ⟨.of_discrete, Measure.ext_of_singleton fun s => ?_⟩
  rw [Measure.map_apply .of_discrete .of_discrete,
    show _ ⁻¹' {s} = {fun r x => (x,r) ∈ s} by ext; simp [Set.ext_iff,funext_iff]; exact forall_comm,
    setBernoulli_apply,Set.image_singleton,Measure.infinitePi_eq_pi]
  simp [catalyst,law,colLaw,Measure.pi_singleton,Fintype.prod_prod_type_right,
    ambientCoordLaw,bernoulliMeasure_def]

/-- The two blocks of the split sample are a partition of the same iid array. -/
theorem ordered_catalysis n (hn : 4 ≤ n) (p : I) :
    splitCatalyticProbability n p = catalyst p {ω | raf (binaryPolymerCRS n 2) ω} := by
  let lam : ℝ := p*Fintype.card (Reaction n)/n
  have hp : catalysisP n lam = p := by
    have : Nonempty (Reaction n) := ⟨⟨⟨1,by omega⟩,0,0⟩⟩
    have e : rawCatalysisP n lam = p := by unfold rawCatalysisP lam; field_simp
    ext; simp [catalysisP,e]; grind
  have h := ((transpose p).prod (transpose p)).comp (measurePreserving_piEquivPiSubtypeProd
    (fun _ => colLaw (Molecule n) p) (RevSeedReaction (binaryPolymerCRS n 2)))
  unfold splitCatalyticProbability uniformCatalysisMeasure
  rw [hp,← h.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  unfold HasRAFEvent raf catalysisOf
  simp [Set.preimage,catalyst,law]

/-! ## Near-full pools and the seed-channel count -/

variable {n m k : ℕ}

def shorten (x : Molecule n) (h : molLength x ≤ k) : Molecule k := ⟨⟨_,h⟩,x.2⟩

theorem food_card (n k) : (binaryFood n k).card ≤ Fintype.card (Molecule k) := by
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (fun x : binaryFood n k => shorten x.val (in_food.mp x.property))
    fun _ _ h => Subtype.ext (bits_inj (congrArg (@bits k) h))

/-- Double count missing molecules on the event that the seed was acquired
but the pool barrier was not reached. -/
theorem loss [DecidableEq X] [Fintype Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure μ]
    (C : Ω → Finset X) {E : Set Ω} (hm : 0 < m) (hn : 0 < Fintype.card X)
    (h : ∀ x, μ.real {ω | ω ∈ E ∧ x ∉ C ω} ≤ 1/m^2) :
    μ.real E ≤ μ.real {ω | (m-1)*(Fintype.card X/m) ≤ (C ω).card} + 1/m := by
  let N := Fintype.card X
  let B := {ω | ω ∈ E ∧ ¬ (m-1)*(N/m) ≤ (C ω).card}
  have hl : N * μ.real B ≤ m * ∑ x, μ.real {ω | ω ∈ E ∧ x ∉ C ω} := by
    unfold B
    simp_rw [finite_mass]
    rw [sum_comm,mul_sum,mul_sum]
    apply sum_le_sum
    intro ω _
    split
    · rename_i hb
      simp only [hb.1,true_and,← sum_filter]
      simp [nsmul_eq_mul,filter_notMem_eq_sdiff,← mul_assoc,card_sdiff_of_subset (subset_univ _)]
      gcongr
      norm_cast
      rw [Nat.mul_sub]
      apply Nat.le_sub_of_add_le
      nlinarith [Nat.sub_add_cancel hm,Nat.div_mul_le_self N m,not_le.mp hb.2]
    · simp; positivity
  refine charge le_rfl (le_of_mul_le_mul_left (hl.trans ?_) (by positivity))
  grw [sum_le_card_nsmul univ _ _ (fun x _ => h x)]
  simp [nsmul_eq_mul,N]
  field_simp
  rfl

namespace Model
variable (d : Model)

def ports : Model → Finset (Molecule 2 × Molecule 2)
  | ordered => univ
  | commuting => univ.filter fun p => displayedConcat p.1 p.2 ≠ displayedConcat p.2 p.1 ∨
      moleculePrecedes p.1 p.2

theorem gate_count n : (active (RevSeedReaction (d.Q n))).card ≤ d.ports.card := by
  let U := active (RevSeedReaction (d.Q n))
  have lim (j : U) : molLength (d.factors j.val).1 ≤ 2 ∧ molLength (d.factors j.val).2 ≤ 2 := by
    obtain ⟨z,l,r,e⟩ := d.ends j.val
    have h := is_active.mp j.property
    have := congrArg List.length e
    simp [addr,key,RevSeedReaction,l,r,insert_subset_iff] at h this; omega
  refine card_le_card_of_injective (f := fun j : U =>
    (⟨(shorten _ (lim j).1,shorten _ (lim j).2),?_⟩ : d.ports)) ?_
  · cases d <;> simp [ports]
    exact j.val.property.2
  intro x y e; exact Subtype.ext (d.addr_inj (congrArg (@key 2) (congrArg Subtype.val e)))

/-- Both comparisons use the same pool and peeling estimates. -/
theorem comparison n m K (hm : 0 < m) p hp hp1 q hq h1 :
    let k := nearFullPoolSize n m
    6 < k → q ≤ rationalPool p k → ∀ s hs hs1 ε he,
    let N := Fintype.card (Molecule n)
    let L := d.seed q hq h1 m
    let P := rationalParameter p hp hp1
    let Y := (catalyst P).real {ω | raf (d.Q n) ω}
    |Y - (d.live (rationalParameter s hs hs1)).toReal| ≤ rationalIntervalError
      (d.acquire n L q - 1/m, d.eval (rationalPool p N) K + Fintype.card (Molecule (K+2))*d.ports.card*p)
      (d.total s hs hs1 ε he) := by
  intro k hk hpool s hs hs1 ε he N L P Y
  let C v := fullClosure (d.Q n) (active v)
  have v (k : ℕ) := Set.Icc.one_sub_mem ((⟨_,Set.Icc.one_sub_mem ⟨hp,hp1⟩⟩ : Set.Icc (0:ℚ) 1)^k).2
  let r k := rationalParameter _ (v k).1 (v k).2
  have e k : (r k:ℝ) = 1-(1-P)^k := by
    simp [r,P,rationalParameter]
  -- Lower endpoint: compensate for possible loss of catalysts from the pool.
  have lo : d.acquire n L q ≤ Y + 1/m := by
    have h : k ≤ N := (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans (Nat.mul_div_le ..)
    rw [acquire,weigh q hq.le h1]
    refine (loss C hm (by omega) ?_).trans (add_le_add ?_ le_rfl)
    · intro x
      rw [d.read]
      refine (measureReal_mono ?_).trans (d.missing _ q hq h1 hm le_rfl (bits_spec x).1 (bits_spec x).2)
      rintro ω ⟨hs,hx⟩ he
      apply hx
      replace hs : binaryFood n L ⊆ C (d.readAt ω) := by
        simpa [C,↓project,active,splitSeedBool] using hs
      simp only [C,d.read_full] at hs ⊢
      refine least ?_ ?_ (reach_bits.mp he)
      · grind [binaryPolymerCRS,in_food]
      exact closed (binaryPolymerCRS n 2) _
    · trans (colLaw _ (r k)).real {x | k ≤ (C x).card}
      · rw [threshold,threshold]
        exact measureReal_mono fun _ he => he.trans (card_le_card
          (close_mono _ (monotone_filter_right _ fun _ _ hx => hx.trans ((Rat.cast_le (K := ℝ)).mpr hpool))))
      · rw [pool P (initial (Molecule n) k) _ (by rw [initial,Fin.card_filter_val_lt,min_eq_right h]; exact e k)]
        exact barrier P _ h (by rw [d.food]; exact (food_card ..).trans_lt hk)

  -- Upper endpoint: all catalysts can help, but a short seed firing costs a mark.
  have hi : Y ≤ d.eval (rationalPool p N) K +
      Fintype.card (Molecule (K+2)) * d.ports.card * p := by
    erw [d.eval_eq _ (v N).1 (v N).2]
    let U := binaryFood n (K+2) ×ˢ active (RevSeedReaction (d.Q n))
    refine charge (A := {ω | far (K+2) (grow (d.Q n) ω univ)}) ?_
      ((cover U (fun i => {ω | ω i.2 i.1}) ?_ (fun _ _ => (mark_prob ..).le)).trans ?_)
    · erw [← pool P univ (r N) (e N) {v | far (K+2) (C v)},d.read]
      refine measureReal_mono ?_
      rintro ω ⟨x,hx,h⟩
      simp only [C,d.read_full] at hx
      exact ⟨bits x,by rwa [bits_len],(reach_bits.mpr hx).lift⟩
    · rintro ω ⟨⟨S,hS⟩,hn⟩
      obtain ⟨j,hj,hseed⟩ := seed_of_raf hS
      obtain ⟨x,k,hx,hc⟩ := hS.2.2 j hj
      refine ⟨(x,j),?_,hc⟩
      simp [U,hseed]
      by_contra! hs
      refine hn ⟨x,stages_le (food_le ..) (fun r h => closed _ _ r ?_) k hx,hs⟩
      grind [is_active,pooled,IsRevRAF,RevReflexivelyAutocatalytic]
    · apply mul_le_mul_of_nonneg_right _ P.2.1
      unfold U
      rw [card_product]
      exact_mod_cast Nat.mul_le_mul (food_card ..) (d.gate_count n)

  have := d.profile.enclosure s hs hs1 ε he
  rw [abs_le,rationalIntervalError]; push_cast; grind

end Model

theorem source : SourceGuarantees := by
  constructor
  · intro n m K hn
    rw [funext (ordered_catalysis n hn),Model.ordered_live]
    exact Model.ordered.comparison n m K
  · exact fun n m K _ => Model.commuting.comparison n m K

/-- Compiled minimum quantitative/computability successor for both literal RAF models.
The programs are explicit definitions; no desired bound or validity oracle is assumed. -/
theorem quantitative_critical_window_resolution :
    ProfileGuarantees staticSurvival splitEscapeProbability
      splitTotalInterval splitEvaluationCap splitSparseCoefficient ∧
    ProfileGuarantees quotientSurvival quotientEscapeProbability
      quotientTotalInterval quotientEvaluationCap quotientSparseCoefficient ∧
    SourceGuarantees ∧
    (∀ N k S x, x ∈ temporaryReactionClosure (N := N) 2 S → 2^(k+1) < molLength x →
      ∃ T, ProductiveHistory (binaryPolymerCRS N 2) S k T ∧ T.card = k ∧ T ⊆ S) ∧
    (∀ N k S x, x ∈ quotientClosure N 2 S → 2^(k+1) < molLength x →
      ∃ T, ProductiveHistory (repositoryCRS N 2) S k T ∧ T.card = k ∧ T ⊆ S) ∧
    (∀ a : I, (a : ℝ) ≤ 1/10^20 → (staticSurvival a).toReal < 8/10^26) := by
  refine ⟨?_,Model.commuting.profile,source,Model.ordered.history,Model.commuting.history,Model.worked⟩
  rw [Model.ordered_live]; exact Model.ordered.profile

end RAFCriticalWindowQuantitative

