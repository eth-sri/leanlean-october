module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part04

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def historyCoverEdge (U : Finset α) (a b) :=
  a ∈ U ∧ b ∈ U ∧ (a ⋖ b ∨ b ⋖ a)

def HistoryCoverConnected (U) (a b : α) :=
  Relation.EqvGen (historyCoverEdge U) a b

omit [DecidableEq α] in
theorem historyCoverConnected_comparable {U : Finset α} {a b : α}
    (h : HistoryCoverConnected U a b) : HistoryConnected U a b := Relation.EqvGen.mono
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.elim (fun h => Or.inl h.le) fun h => Or.inr h.le⟩) a b h

omit [DecidableEq α] in
theorem historyCoverConnected_of_le [Fintype α] {U : Finset α}
    (hU : IsHistoryUpper Finset.univ U) {a b : α} (ha : a ∈ U) (hab : a ≤ b) :
    HistoryCoverConnected U a b := by
  classical
  let : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  induction le_iff_reflTransGen_covBy.1 hab with
  | refl => exact .refl _
  | @tail c b hac hcb ih =>
    have hac' := le_iff_reflTransGen_covBy.2 hac
    exact .trans _ _ _ (ih hac') (.rel _ _ ⟨hU.2 a ha c (Finset.mem_univ _) hac', hU.2 a ha b (Finset.mem_univ _) (hac'.trans hcb.le), Or.inl hcb⟩)

omit [DecidableEq α] in
/-- Actual upper-set comparability connectivity equals cover connectivity. -/
theorem historyConnected_iff_coverConnected [Fintype α] {U : Finset α}
    (hU : IsHistoryUpper Finset.univ U) {a b : α} :
    HistoryConnected U a b ↔ HistoryCoverConnected U a b := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab.2.2 with hab' | hba'
      · exact historyCoverConnected_of_le hU hab.1 hab'
      · exact .symm _ _ (historyCoverConnected_of_le hU hab.2.1 hba')
    | refl a => exact .refl _
    | symm a b hab ih => exact .symm _ _ ih
    | trans a b c hab hbc ihab ihbc => exact .trans _ _ _ ihab ihbc
  · exact historyCoverConnected_comparable

def historyInducedCoverGraph (U : Finset α) : SimpleGraph U where
  Adj a b := (a : α) ⋖ b ∨ (b : α) ⋖ a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.ne rfl⟩

def historyCoverGraph (α) [PartialOrder α] : SimpleGraph α where
  Adj a b := a ⋖ b ∨ b ⋖ a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.ne rfl⟩

instance historyCoverGraph_locallyFinite [Fintype α] : (historyCoverGraph α).LocallyFinite :=
  fun _ => Fintype.ofFinite _

omit [DecidableEq α] in
theorem historyInducedCoverGraph_reachable_connected {U : Finset α} {a b : U}
    (h : (historyInducedCoverGraph U).Reachable a b) :
    HistoryCoverConnected U a b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons a c b hac p ih => exact .trans _ _ _ (.rel _ _ ⟨a.prop, c.prop, hac⟩) ih

theorem historyConnected_iff_coverGraph_reachable [Fintype α]
    (hU : IsHistoryUpper Finset.univ U) {a b : α} (ha hb) :
    HistoryConnected U a b ↔ (historyInducedCoverGraph U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [historyConnected_iff_coverConnected hU]
  have historyCoverConnected_reachable (h : HistoryCoverConnected U a b) : (historyInducedCoverGraph U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    induction h with
    | rel a b hab => exact (show (historyInducedCoverGraph U).Adj ⟨a, hab.1⟩ ⟨b, hab.2.1⟩ from hab.2.2).reachable
    | refl a => rfl
    | symm a b hab ih => exact (ih hb ha).symm
    | trans a b c hab hbc ihab ihbc =>
      by_cases hbU : b ∈ U
      · exact (ihab ha hbU).trans (by tauto)
      · have hs : ∀ {x y}, HistoryCoverConnected U x y → x = y ∨ x ∈ U ∧ y ∈ U := by
          intro x y h
          induction h with
          | rel x y h => exact Or.inr ⟨h.1, h.2.1⟩
          | refl x => simp
          | symm x y h ih => tauto
          | trans x y z hxy hyz ihxy ihyz =>
            grind
        rcases hs hab with hab' | hab'
        all_goals grind
  exact ⟨historyCoverConnected_reachable, historyInducedCoverGraph_reachable_connected⟩

end

section
universe u

/-- The source's DFS encoding is available for every actual finite connected graph. -/
theorem finite_connected_closed_spanning_walk {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (r) :
    ∃ p : G.Walk r r, p.length = 2 * (Fintype.card V - 1) ∧ ∀ v, v ∈ p.support := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨p, hplen, hpall⟩ := (by
    classical
    have hmain : ∀ n : ℕ, ∀ (V : Type u) [Fintype V], Fintype.card V = n →
        ∀ (T : SimpleGraph V), T.IsTree → ∀ r : V,
          ∃ p : T.Walk r r, p.length = 2 * (Fintype.card V - 1) ∧ ∀ v, v ∈ p.support := by
      intro n
      induction n using Nat.strong_induction_on
      rename_i n ih
      intro V instV hcard T hT r
      by_cases hs : Subsingleton V
      · let : Unique V := { default := r, uniq := fun v => Subsingleton.elim v r }
        use .nil, by simp
        intro v
        simp [Subsingleton.elim v r]
      · let := not_subsingleton_iff_nontrivial.1 hs
        obtain ⟨a, b, hab, ha, hb⟩ := hT.exists_ne_and_degree_eq_one
        have hleaf : ∃ v : V, v ≠ r ∧ T.degree v = 1 := by
          grind
        obtain ⟨v, hvr, hdeg⟩ := hleaf
        let S : Set V := {v}ᶜ
        let T' := T.induce S
        let r' : S := ⟨r, by tauto⟩
        have hT' : T'.IsTree := {
          connected := hT.connected.induce_compl_singleton_of_degree_eq_one hdeg
          isAcyclic := hT.isAcyclic.induce S }
        have hcard' : Fintype.card S = Fintype.card V - 1 := by
          simp only [S, Fintype.card_compl_set, Fintype.card_unique]
        have hlt : Fintype.card S < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := v) (by tauto)
        obtain ⟨p', hp'len, hp'all⟩ := ih (Fintype.card S) hlt S rfl T' hT' r'
        let f : T' →g T := { toFun := Subtype.val, map_rel' := fun h => h }
        let p : T.Walk r r := p'.map f
        have hplen : p.length = 2 * (Fintype.card S - 1) := by
          simpa [p] using hp'len
        have hpall : ∀ x : V, x ≠ v → x ∈ p.support := by
          intro x hxv
          rw [SimpleGraph.Walk.support_map]
          exact List.mem_map.2 ⟨⟨x, by tauto⟩, hp'all _, rfl⟩
        obtain ⟨w, hvw, _⟩ := T.degree_eq_one_iff_existsUnique_adj.1 hdeg
        have hwv := hvw.ne.symm
        have hwp := hpall w hwv
        let left := p.takeUntil w hwp
        let right := p.dropUntil w hwp
        let excursion : T.Walk w w := .cons hvw.symm (.cons hvw .nil)
        let q := (left.append excursion).append right
        have hsplit : left.length + right.length = p.length := by
          have hh := congrArg SimpleGraph.Walk.length (p.take_spec hwp)
          simpa only [SimpleGraph.Walk.length_append] using hh
        have hqLen : q.length = 2 * (Fintype.card V - 1) := by
          simp [q, excursion]
          have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.2 inferInstance
          omega
        use q, hqLen
        intro x
        by_cases hxv : x = v
        · subst x
          simp only [q, SimpleGraph.Walk.mem_support_append_iff, excursion,
            SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons]
          simp
        · have hx := hpall x hxv
          have hxsplit : x ∈ left.support ∨ x ∈ right.support := by
            rw [← p.take_spec hwp, SimpleGraph.Walk.mem_support_append_iff] at hx
            tauto
          simp [q]
          tauto
    tauto : ∃ p : T.Walk r r, p.length = 2 * (Fintype.card V - 1) ∧ ∀ v, v ∈ p.support)
  exact ⟨p.mapLe hTG, by simp_all,
    by simp_all⟩
end

theorem graph_walk_count_le [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (D) (hD : ∀ v, G.degree v ≤ D) (n u v) :
    (G.finsetWalkLength n u v).card ≤ D ^ n := by
  induction n generalizing u with
  | zero =>
    grind [SimpleGraph.finsetWalkLength]
  | succ n ih =>
    calc
      _ ≤ _ :=
        Finset.card_biUnion_le
      _ = ∑ w : G.neighborSet u, (G.finsetWalkLength n w v).card := by simp
      _ ≤ ∑ _w : G.neighborSet u, D ^ n := Finset.sum_le_sum (by grind)
      _ = _ := by simp
      _ ≤ D * D ^ n := Nat.mul_le_mul_right _ (hD u)
      _ = _ := by ring

def graphConnectedSubsets [Fintype V] (G : SimpleGraph V) (x : V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter (fun P => x ∈ P ∧ P.card = k ∧ (G.induce (P : Set V)).Connected)

theorem mem_graphConnectedSubsets [Fintype V] :
    P ∈ graphConnectedSubsets G x k ↔ x ∈ P ∧ P.card = k ∧ (G.induce (P : Set V)).Connected := by
  classical
  simp [graphConnectedSubsets]

section
theorem history_finite_geom_sum_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (N) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.2 hr1)).2
  rw [geom_sum_mul_neg]
  simp_all

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

omit [Fintype α] in
@[simp] theorem historyRestrictedUpperDensity_empty (weight : α → ℝ) (ρ t : ℝ) (S : Finset α) :
    historyRestrictedUpperDensity weight ρ t S ∅ = 1 := by
  rw [historyRestrictedUpperDensity_eq_gas]
  exact historyGasPartition_empty _ historyMaximalPieces
    _ fun _ hP => historyUpperPolymer_support_nonempty hP

/-- The actual finite history density has the source's uniform maximal-piece bounds. -/
theorem historyUpperDensity_bounds_of_degree_bound (weight : α → ℝ) (ρ t B)
    (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B) (hw : ∀ x, |weight x| ≤ B)
    (D) (hD : ∀ x, (historyCoverGraph α).degree x ≤ D)
    (hsmall : t * B / ρ ≤ 1 / (2 + 2 * D ^ 2)) :
    (1 / 2) ^ (historyMaximalPieces (Finset.univ : Finset α)).card ≤
        historyScaledUpperDensity weight ρ Finset.univ t ∧
      historyScaledUpperDensity weight ρ Finset.univ t ≤
        (3 / 2) ^ (historyMaximalPieces (Finset.univ : Finset α)).card := by
  have hpos : ∀ R, 0 < historyRestrictedUpperDensity weight ρ t Finset.univ R ∧ ∀ x ∈ R,
    historyRestrictedUpperDensity weight ρ t Finset.univ (R.erase x) / 2 ≤
      historyRestrictedUpperDensity weight ρ t Finset.univ R ∧
    historyRestrictedUpperDensity weight ρ t Finset.univ R ≤
      3 / 2 * historyRestrictedUpperDensity weight ρ t Finset.univ (R.erase x) := by
    apply historyRestrictedUpperDensity_positive
    intro R x hx
    classical
    let A := historyGasRows (historyUpperPolymers Finset.univ) historyMaximalPieces R x
    let ε := t * B / ρ
    have hε : 0 ≤ ε := by positivity
    have hthreshold : 0 ≤ 2 * (↑D) ^ 2 * ε ∧ 2 * (↑D) ^ 2 * ε < 1 ∧ ε / (1 - 2 * (↑D) ^ 2 * ε) ≤ 1 / 2 := by
      have hs := (le_div_iff₀ (by positivity)).1 hsmall
      have hp : 0 < 1 - 2 * (↑D) ^ 2 * ε := by
        nlinarith
      refine ⟨by positivity, by linarith, (div_le_iff₀ hp).2 ?_⟩
      nlinarith
    have hmap : ∀ P ∈ A, P.card - 1 ∈ Finset.range (Fintype.card α) := by
      intro P hP
      have hxP := historyMaximalPieces_subset P (Finset.mem_filter.1 hP).2.1
      have hle := Finset.card_le_univ P
      grind
    have hterm : ∀ P ∈ A,
        |historyComponentWeight weight ρ t P| * 2 ^ ((historyMaximalPieces P).card - 1) ≤
          ε ^ P.card * 2 ^ (P.card - 1) := by
      intro P hP
      exact mul_le_mul (historyComponentWeight_abs_le P hρ ht hB fun y _ => hw y) (pow_le_pow_right₀ (by simp) (Nat.sub_le_sub_right (Finset.card_le_card (historyMaximalPieces_subset P)) 1))
        (by positivity) (by positivity)
    have hfiber : ∀ j,
        ∑ P ∈ A.filter fun P => P.card - 1 = j,
          |historyComponentWeight weight ρ t P| * 2 ^ ((historyMaximalPieces P).card - 1) ≤
            D ^ (2 * j) * (ε ^ (j + 1) * 2 ^ j) := by
      intro j
      calc
        _ ≤ ∑ _P ∈ A.filter _, ε ^ (j + 1) * 2 ^ j := by
          apply Finset.sum_le_sum
          intro P hP
          have hPA := Finset.mem_filter.1 hP
          have hxP := historyMaximalPieces_subset P (Finset.mem_filter.1 hPA.1).2.1
          grind
        _ = (A.filter fun P => P.card - 1 = j).card * (ε ^ (j + 1) * 2 ^ j) := by simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (by
            classical
            calc
              _ ≤ (graphConnectedSubsets _ x (j + 1)).card := by
                apply Finset.card_le_card
                intro P hP
                obtain ⟨hProw, hsize⟩ := Finset.mem_filter.1 hP
                have hPpoly := Finset.mem_filter.1 hProw
                have hxP := historyMaximalPieces_subset P hPpoly.2.1
                exact mem_graphConnectedSubsets.2 ⟨hxP, by
                  grind, (by
                    have hupper := mem_historyUpperPolymers.1 hPpoly.1
                    obtain ⟨x, hx⟩ := hupper.2.1
                    let : Nonempty P := ⟨⟨x, hx⟩⟩
                    constructor
                    intro a b
                    exact (historyConnected_iff_coverGraph_reachable hupper.1 a.prop b.prop).1 (hupper.2.2 a a.prop b b.prop))⟩
              _ ≤ _ := (by
                classical
                exact le_trans (by
                    apply Finset.card_le_card_of_injOn fun P =>
                  if hP : P ∈ graphConnectedSubsets (historyCoverGraph α) x (j + 1) then Classical.choose ((by
                    classical
                    obtain ⟨hx, hcard, hconn⟩ := mem_graphConnectedSubsets.1 hP
                    let x' : P := ⟨x, hx⟩
                    obtain ⟨p, hplen, hpall⟩ := finite_connected_closed_spanning_walk ((historyCoverGraph α).induce (P : Set α)) hconn x'
                    let f : (historyCoverGraph α).induce (P : Set α) →g (historyCoverGraph α) := { toFun := Subtype.val, map_rel' := fun h => h }
                    refine ⟨p.map f, ?_, ?_⟩
                    · have hc : Fintype.card (P : Set α) = P.card :=
                        Fintype.card_ofFinset P (fun _ => Iff.rfl)
                      simpa only [SimpleGraph.Walk.length_map, hc, hcard] using hplen
                    · ext y
                      rw [List.mem_toFinset, SimpleGraph.Walk.support_map, List.mem_map]
                      constructor
                      · rintro ⟨z, hz, hzy⟩
                        exact hzy ▸ z.prop
                      · intro hy
                        exact ⟨⟨y, hy⟩, hpall _, rfl⟩ : ∃ p : (historyCoverGraph α).Walk x x, p.length = 2 * ((j + 1) - 1) ∧ p.support.toFinset = P)) else .nil
                    · intro P hP
                      exact SimpleGraph.mem_finsetWalkLength_iff.2 (by grind)
                    · intro P hP Q hQ hPQ
                      grind) (graph_walk_count_le (historyCoverGraph α) D hD _ _ _) : (graphConnectedSubsets (historyCoverGraph α) x (j + 1)).card ≤ D ^ (2 * ((j + 1) - 1))))
    calc
      _ = _ :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
      _ ≤ ∑ j ∈ Finset.range _,
          D ^ (2 * j) * ε ^ (j + 1) * 2 ^ j := Finset.sum_le_sum (by grind)
      _ = ε * ∑ j ∈ Finset.range (Fintype.card α), (2 * D ^ 2 * ε) ^ j := by
        rw [Finset.mul_sum]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (history_finite_geom_sum_le hthreshold.1 hthreshold.2.1 _) hε
      _ = _ := by ring
      _ ≤ _ := hthreshold.2.2
  have hb := deletion_ratios_global_bounds (historyRestrictedUpperDensity weight ρ t Finset.univ)
    (by simp) (by grind)
    (historyMaximalPieces Finset.univ)
  have heq : historyRestrictedUpperDensity weight ρ t Finset.univ (historyMaximalPieces Finset.univ) =
      historyScaledUpperDensity weight ρ Finset.univ t := by
    unfold historyRestrictedUpperDensity
    rw [(by
      ext U
      rw [mem_historyRestrictedUpperSets, mem_historyUpperSets]
      exact ⟨by tauto, fun h => ⟨h, historyUpper_maximal_subset h⟩⟩ : historyRestrictedUpperSets Finset.univ (historyMaximalPieces Finset.univ) = historyUpperSets Finset.univ), historyScaledUpperDensity_eq_components]
  grind

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyWord_sum_count (word : List J) : ∑ j : J, word.count j = word.length := by
  induction word with
  | nil => simp
  | cons a word ih =>
    have hc : ∀ j : J, (a :: word).count j = word.count j + if j = a then 1 else 0 := by
      grind
    simp_rw [hc]
    rw [Finset.sum_add_distrib, ih]
    simp

def historyShapeLength (dependent : J → J → Prop)
    (g) := ∑ j : J, historyShapeMultiplicity dependent j g

theorem historyShapeLength_mk (dependent) (word : List J) :
    historyShapeLength dependent (Quotient.mk _ word) = word.length := historyWord_sum_count word

def historyReferenceRho (Δ) := (1 / 2 : ℝ) ^ (Δ + 1)

theorem historyReferenceRho_pos (Δ) : 0 < historyReferenceRho Δ := by
  unfold historyReferenceRho
  positivity

def historyShapeReferenceWeight (dependent : J → J → Prop) (Δ g) :=
  historyReferenceRho Δ ^ historyShapeLength dependent g

theorem historyReferenceWeight_fiber_majorant (dependent)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (A : Finset _) (n) :
    ∑ g ∈ A.filter fun g => (fun j => historyShapeMultiplicity dependent j g) = n,
      historyShapeReferenceWeight dependent Δ g ≤ (1 / 4) ^ ∑ j : J, n j := by
  classical
  have heq : ∑ g ∈ A.filter fun g => (fun j => historyShapeMultiplicity dependent j g) = n,
      historyShapeReferenceWeight dependent Δ g =
      (A.filter fun g => (fun j => historyShapeMultiplicity dependent j g) = n).card *
        historyReferenceRho Δ ^ ∑ j : J, n j := by
    calc
      _ = ∑ _g ∈ A.filter _,
          historyReferenceRho Δ ^ ∑ j : J, n j := by
        apply Finset.sum_congr rfl
        grind [historyShapeReferenceWeight, historyShapeLength]
      _ = _ := by simp
  rw [heq]
  calc
    _ ≤ 2 ^ ((Δ - 1) * ∑ j : J, n j) * historyReferenceRho Δ ^ ∑ j : J, n j := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (historyReferenceRho_pos Δ).le _)
      exact_mod_cast (by
        classical
        let F := A.filter fun g => (fun j => historyShapeMultiplicity dependent j g) = n
        let f : F → HistoryMultiplicityShape dependent n := fun g =>
          ⟨g.val, fun j => congrFun (Finset.mem_filter.1 g.prop).2 j⟩
        let := Finite.of_injective _ (historyMultiplicityPairCode_injective dependent hrefl hsymm n)
        have hh := Nat.card_le_card_of_injective f (by
          intro g h heq
          grind)
        simpa using hh.trans (historyMultiplicityShape_card_le_degree dependent hrefl hsymm Δ hlabels n))
    _ = _ := by
      rw [pow_mul, ← mul_pow, mul_comm _, (by
        have hc : Δ + 1 = Δ - 1 + 2 := by omega
        unfold historyReferenceRho
        rw [hc]
        calc
          _ = (1 / 2 * 2) ^ (Δ - 1) * (1 / 2 : ℝ) ^ 2 := by rw [mul_pow]; ring
          _ = _ := by norm_num : historyReferenceRho Δ * 2 ^ (Δ - 1) = 1 / 4)]

theorem historyReferenceWeight_finite_sum_le (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (A) :
    ∑ g ∈ A, historyShapeReferenceWeight dependent Δ g ≤ (4 / 3) ^ Fintype.card J := by
  classical
  let code := fun g => fun j => historyShapeMultiplicity dependent j g
  let C := A.image code
  let N := ∑ n ∈ C, ∑ j : J, n j + 1
  have hmap : ∀ g ∈ A, code g ∈ C := by grind
  have hbox : C ⊆ Fintype.piFinset fun _ => Finset.range N := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro j
    have h1 : n j ≤ ∑ i : J, n i := Finset.single_le_sum (by simp) (Finset.mem_univ j)
    have h2 : ∑ j : J, n j ≤ ∑ m ∈ C, ∑ j : J, m j :=
      Finset.single_le_sum (by simp) hn
    grind
  calc
    _ = _ :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ n ∈ C, (1 / 4 : ℝ) ^ ∑ j : J, n j := by
      apply Finset.sum_le_sum
      grind [historyReferenceWeight_fiber_majorant]
    _ ≤ ∑ n ∈ Fintype.piFinset _, (1 / 4) ^ ∑ j : J, n j :=
      by gcongr
    _ = _ := by
      simp_rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.sum_prod_piFinset _ _
    _ ≤ ∏ _j : J, 4 / 3 := by
      gcongr with j hj
      have hh := history_finite_geom_sum_le (by simp)
        (by norm_num : (1 / 4 : ℝ) < 1) N
      linarith
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

abbrev HistoryMarked (dependent : J → J → Prop) (E) :=
  Σ g, Fin (historyShapeLength dependent g) → E

/-- Each canonical history fiber is measurably included in the marked-history space. -/
theorem historyMarked_measurable_mk (dependent : J → J → Prop)
    [MeasurableSpace E] (g) :
    Measurable fun marks => (⟨g, marks⟩ : HistoryMarked dependent E) := by
  apply Measurable.of_le_map
  exact iInf_le _ g

/-- A map on histories is measurable exactly when it is measurable on every shape fiber. -/
theorem historyMarked_measurable_iff (dependent : J → J → Prop)
    [MeasurableSpace E] [MeasurableSpace X] (f : HistoryMarked dependent E → X) :
    Measurable f ↔ ∀ g, Measurable fun marks => f ⟨g, marks⟩ := by
  constructor
  · intro hf g
    exact hf.comp (historyMarked_measurable_mk dependent g)
  · intro hf s hs
    rw [MeasurableSpace.measurableSet_iInf]
    measurability

/-- A countable disjoint union of Borel fibers has exactly their sum sigma-algebra. -/
theorem historySigma_borelSpace {I : Type*} [Countable I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] :
    BorelSpace (Sigma X) := by
  constructor
  apply le_antisymm
  · intro s hs
    let := borel (Sigma X)
    let : BorelSpace (Sigma X) := ⟨rfl⟩
    have hu : s = ⋃ i, Sigma.mk i '' Sigma.mk i ⁻¹' s := by
      ext x
      constructor
      · intro hx; exact Set.mem_iUnion.2 (by grind)
      · intro hx
        rcases Set.mem_iUnion.1 hx with ⟨i, y, hy, rfl⟩
        tauto
    exact hu ▸ MeasurableSet.iUnion fun i =>
      Topology.IsClosedEmbedding.sigmaMk (i := i).measurableEmbedding.measurableSet_image' (MeasurableSpace.measurableSet_iInf.1 hs i)
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    exact (hs.preimage continuous_sigmaMk).measurableSet

/-- The chosen representative has exactly the intrinsic number of pieces. -/
theorem historyShapeLength_out (dependent : J → J → Prop)
    (g) :
    historyShapeLength dependent g = g.out.length := by
  have hh := congrArg (historyShapeLength dependent) (Quotient.out_eq g)
  rw [historyShapeLength_mk] at hh
  omega

/-- Label evaluations in the canonical word of a shape. -/
def historyShapeCanonicalLabels (dependent : J → J → Prop)
    (g) : Fin (historyShapeLength dependent g) → J :=
  fun i => g.out.get (Fin.cast (historyShapeLength_out dependent g) i)

omit [Fintype J] [LinearOrder J] in
/-- Finite marked update recursion is measurable for measurable local updates. -/
theorem historyMarked_indexFold_measurable {E X : Type*}
    [MeasurableSpace E] [MeasurableSpace X] (update : J → E → X → X)
    (hu : ∀ j, Measurable (fun ex : E × X => update j ex.1 ex.2))
    (n : ℕ) (labels : Fin n → J) (indices : List (Fin n))
    (f : (Fin n → E) → X) (hf : Measurable f) :
    Measurable (fun marks => indices.foldl (fun state i => update (labels i) (marks i) state) (f marks)) := by
  induction indices generalizing f with
  | nil => measurability
  | cons i indices ih =>
    fun_prop

/-- The actual finite recursion on a canonical marked representative. -/
def historyMarkedRawState (dependent : J → J → Prop)
    (update : J → E → X → X) (initial) (h : HistoryMarked dependent E) :=
  (List.ofFn fun i => i).foldl
    (fun state i => update (historyShapeCanonicalLabels dependent h.1 i) (h.2 i) state) initial

/-- No measurability of a desired law is assumed: it follows from the finite recursion. -/
theorem historyMarkedRawState_measurable (dependent : J → J → Prop)
    [MeasurableSpace E] [MeasurableSpace X] (update)
    (hu : ∀ j, Measurable fun ex : E × X => update j ex.1 ex.2) (initial) :
    Measurable (historyMarkedRawState dependent update initial) := by
  rw [historyMarked_measurable_iff]
  intro g
  exact historyMarked_indexFold_measurable update hu _
    (historyShapeCanonicalLabels dependent g) (List.ofFn fun i => i)
    _ measurable_const

/-- The unnormalized source measure: countably many shapes, independently marked. -/
def historyMarkedReferenceRaw (dependent : J → J → Prop) (Δ : ℕ)
    [MeasurableSpace E] (π : Measure E) : Measure (HistoryMarked dependent E) :=
  Measure.sum fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) •
    Measure.map (Sigma.mk g) (Measure.pi fun _ => π)

theorem historyMarkedReferenceRaw_univ (dependent : J → J → Prop) (Δ)
    [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π] :
    historyMarkedReferenceRaw dependent Δ π Set.univ =
      ∑' g, ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) := by
  simp [historyMarkedReferenceRaw]

/-- The empty shape contributes exactly one unit of raw reference mass. -/
theorem historyMarkedReferenceRaw_univ_one_le (dependent : J → J → Prop) (Δ)
    [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π] :
    1 ≤ historyMarkedReferenceRaw dependent Δ π Set.univ := by
  rw [historyMarkedReferenceRaw_univ]
  let empty : HistoryShape fun a b => ¬ dependent a b := Quotient.mk _ []
  have he : ENNReal.ofReal (historyShapeReferenceWeight dependent Δ empty) = 1 := by
    simp [empty, historyShapeReferenceWeight, historyShapeLength_mk]
  rw [← he]
  exact ENNReal.le_tsum (f := fun g => ENNReal.ofReal _) empty

theorem historyMarkedReferenceRaw_finite (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
     [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π] :
    IsFiniteMeasure (historyMarkedReferenceRaw dependent Δ π) := by
  constructor
  rw [historyMarkedReferenceRaw_univ]
  exact ((summable_of_sum_le (fun _ => pow_nonneg (historyReferenceRho_pos Δ).le _)
      (historyReferenceWeight_finite_sum_le dependent hrefl hsymm Δ hΔ hlabels))).tsum_ofReal_lt_top

/-- The normalized actual infinite marked-history reference law `tau_0`. -/
def historyMarkedReference (dependent : J → J → Prop) (Δ)
    [MeasurableSpace E] (π : Measure E) :=
  (historyMarkedReferenceRaw dependent Δ π Set.univ)⁻¹ • historyMarkedReferenceRaw dependent Δ π

theorem historyMarkedReference_probability (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
     [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (historyMarkedReference dependent Δ π) := by
  let :=
    historyMarkedReferenceRaw_finite dependent hrefl hsymm Δ hΔ hlabels π
  have hpos : historyMarkedReferenceRaw dependent Δ π Set.univ ≠ 0 := by
    have hh := historyMarkedReferenceRaw_univ_one_le dependent Δ π
    positivity
  unfold historyMarkedReference
  constructor
  simpa using ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The signed mark at an actual canonical heap occurrence. -/
def historyMarkedPieceWeight (dependent : J → J → Prop) {E }
    (a : E → ℝ) (h : HistoryMarked dependent E) (x : WordHeapPiece h.1.out dependent) :=
  a (h.2 (Fin.cast (historyShapeLength_out dependent h.1).symm x.position))

/-- The source upper-set polynomial on the actual marked dependency heap. -/
def historyMarkedDensity (dependent : J → J → Prop) (ρ t a) (h : HistoryMarked dependent E) :=
  historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ Finset.univ t

theorem historyMarkedDensity_fiber_measurable (dependent : J → J → Prop) (ρ t)
    [MeasurableSpace E] (a : E → ℝ) (ha : Measurable a)
    (g) :
    Measurable fun marks => historyMarkedDensity dependent ρ t a ⟨g, marks⟩ := by
  classical
  unfold historyMarkedDensity
  simp_rw [historyScaledUpperDensity_eq_components, historyComponentWeight]
  change Measurable fun marks : Fin _ → E =>
    ∑ P ∈ historyUpperSets (Finset.univ : Finset (WordHeapPiece g.out dependent)),
      (t / ρ) ^ P.card * historyOrderVolume P * ∏ x ∈ P,
        a (marks (Fin.cast (historyShapeLength_out dependent g).symm x.position))
  fun_prop

theorem historyMarkedDensity_measurable (dependent : J → J → Prop) (ρ t)
    [MeasurableSpace E] (a : E → ℝ) (ha : Measurable a) :
    Measurable (historyMarkedDensity dependent ρ t a) :=
  (historyMarked_measurable_iff dependent _).2
    (historyMarkedDensity_fiber_measurable dependent ρ t a ha)

/-- The source positivity interval is uniform over all shapes and all bounded marks. -/
theorem historyMarkedDensity_bounds (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (ρ t B) (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B)
     (a) (ha : ∀ e, |a e| ≤ B)
    (hsmall : t * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) (h : HistoryMarked dependent E) :
    (1 / 2) ^ Fintype.card J ≤ historyMarkedDensity dependent ρ t a h ∧
      historyMarkedDensity dependent ρ t a h ≤ (3 / 2) ^ Fintype.card J :=
  by
  have hD : ∀ x : WordHeapPiece h.1.out dependent, (historyCoverGraph _).degree x ≤ 2 * Δ := by
    intro x
    exact ((by
      classical
      change ((wordHeapCoverGraph h.1.out dependent).neighborFinset x).card ≤ _
      grind [wordHeapCoverGraph_neighbors, wordHeap_upper_covers_card, wordHeap_lower_covers_card] : (wordHeapCoverGraph h.1.out dependent).degree x ≤
      2 * (dependentLabelFinset dependent (wordHeapLabel x)).card)).trans (by grind)
  have hb := historyUpperDensity_bounds_of_degree_bound (historyMarkedPieceWeight dependent a h) ρ t B hρ ht hB (fun _ => ha _) _ hD (by
    grind)
  have hc := wordHeap_maximal_card_le_labels hrefl hsymm (Finset.univ : Finset (WordHeapPiece h.1.out dependent))
  constructor
  · exact (pow_le_pow_of_le_one (by simp) (by linarith) hc).trans hb.1
  · exact hb.2.trans (pow_le_pow_right₀ (by linarith) hc)

theorem historyIntegrable_pi_finset_prod [Fintype I] [DecidableEq I]
    [MeasurableSpace E] (π) [IsProbabilityMeasure π] (a : E → ℝ)
    (ha : Integrable a π) (S) :
    Integrable (fun marks : I → E => ∏ i ∈ S, a (marks i)) (Measure.pi fun _ => π) := by
  classical
  have hp := Integrable.fintype_prod
    (f := fun i e => if i ∈ S then a e else 1)
    (by measurability)
  measurability

/-- Occurrences in a canonical heap have distinct independent mark coordinates. -/
def historyMarkedPieceIndex (dependent : J → J → Prop)
    (g) : WordHeapPiece g.out dependent → Fin (historyShapeLength dependent g) :=
  fun x => Fin.cast (historyShapeLength_out dependent g).symm x.position

@[simp] theorem historyMarkedDensity_zero (dependent : J → J → Prop) (ρ a) (h : HistoryMarked dependent E) : historyMarkedDensity dependent ρ 0 a h = 1 := by
  unfold historyMarkedDensity historyScaledUpperDensity
  simp

/-- The actual polynomial tilts the independent marks within a shape. -/
def historyMarkedFiberPrior (dependent : J → J → Prop) (Δ t)
    [MeasurableSpace E] (π : Measure E) (a g) :=
  (Measure.pi fun _ => π).withDensity
    fun marks => ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a ⟨g, marks⟩)

/-- The actual positive marked-history prior before source reference normalization. -/
def historyMarkedPriorRaw (dependent : J → J → Prop) (Δ : ℕ) (t : ℝ)
    [MeasurableSpace E] (π : Measure E) (a : E → ℝ) : Measure (HistoryMarked dependent E) :=
  Measure.sum fun g => ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) •
    Measure.map (Sigma.mk g) (historyMarkedFiberPrior dependent Δ t π a g)

/-- The path uses exactly the same time-independent source normalizer. -/
def historyMarkedPrior (dependent : J → J → Prop) (Δ t)
    [MeasurableSpace E] (π) (a : E → ℝ) :=
  (historyMarkedReferenceRaw dependent Δ π Set.univ)⁻¹ • historyMarkedPriorRaw dependent Δ t π a

/-- The source path of positive prior measures is genuinely constructed for the whole interval. -/
theorem historyMarkedPrior_probability (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (t B) (ht : 0 ≤ t) (hB : 0 ≤ B) [MeasurableSpace E]
    (π) [IsProbabilityMeasure π] (a : E → ℝ) (ha : Integrable a π)
    (hcenter : ∫ e, a e ∂π = 0) (habound : ∀ e, |a e| ≤ B)
    (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2)) :
    IsProbabilityMeasure (historyMarkedPrior dependent Δ t π a) := by
  let :=
    historyMarkedReferenceRaw_finite dependent hrefl hsymm Δ hΔ hlabels π
  constructor
  unfold historyMarkedPrior
  rw [Measure.smul_apply, (by
    rw [historyMarkedReferenceRaw_univ]
    unfold historyMarkedPriorRaw
    rw [Measure.sum_apply _ MeasurableSet.univ]
    congr 1
    funext g
    let  : IsProbabilityMeasure (historyMarkedFiberPrior dependent Δ t π a g):=
      by
        have he : ∫ marks, historyMarkedDensity dependent (historyReferenceRho Δ) t a ⟨g, marks⟩
          ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π) = 1 := by
          classical
          let index := historyMarkedPieceIndex dependent g
          have hi : Function.Injective index := by
            intro x y hxy
            apply WordHeapPiece.ext
            exact Fin.cast_injective _ hxy
          have hterm : ∀ P : Finset _,
              Integrable (fun marks => (t / (historyReferenceRho Δ)) ^ P.card * historyOrderVolume P * ∏ x ∈ P, a (marks (index x)))
                (Measure.pi fun _ => π) := by
            intro P
            exact ((by simpa [Finset.prod_image hi.injOn] using historyIntegrable_pi_finset_prod π a ha (P.image index) : Integrable (fun marks : (Fin (historyShapeLength dependent g)) → E => ∏ x ∈ P, a (marks (index x))) (Measure.pi fun _ => π))).const_mul _
          unfold historyMarkedDensity
          simp_rw [historyScaledUpperDensity_eq_components, historyComponentWeight]
          change ∫ marks, ∑ P ∈ historyUpperSets Finset.univ,
            (t / (historyReferenceRho Δ)) ^ P.card * historyOrderVolume P * ∏ x ∈ P, a (marks (index x))
            ∂Measure.pi (fun _ => π) = 1
          rw [integral_finsetSum _ (by fun_prop)]
          have historyIntegral_pi_indexed_prod (P : Finset (WordHeapPiece (Quotient.out g) dependent)) : ∫ marks : (Fin (historyShapeLength dependent g)) → E, ∏ x ∈ P, a (marks (index x)) ∂Measure.pi (fun _ => π) =
            ∏ _x ∈ P, ∫ e, a e ∂π := by
            have hp : ∀ marks : (Fin (historyShapeLength dependent g)) → E, ∏ i ∈ P.image index, a _ =
                ∏ x ∈ P, a (marks _) := fun marks => Finset.prod_image hi.injOn
            have historyIntegral_pi_finset_prod (S) : ∫ marks : (Fin (historyShapeLength dependent g)) → E, ∏ i ∈ S, a (marks i) ∂Measure.pi (fun _ => π) =
              ∏ _i ∈ S, ∫ e, a e ∂π := by
              classical
              have hp : ∀ marks : (Fin (historyShapeLength dependent g)) → E, (∏ i : (Fin (historyShapeLength dependent g)), if i ∈ S then a (marks i) else 1) =
                  ∏ i ∈ S, a (marks i) := by simp
              simp_rw [← hp]
              rw [integral_fintype_prod_eq_prod fun i e => if i ∈ S then a e else 1]
              calc
                _ = _ := by
                  apply Finset.prod_congr rfl
                  intro i hi
                  by_cases hS : i ∈ S <;> simp [hS]
                _ = _ := Finset.prod_ite_mem_eq S _
            calc
              _ = _ := by
                simp_all
              _ = _ := historyIntegral_pi_finset_prod _
              _ = _ := Finset.prod_image hi.injOn
          simp_rw [integral_const_mul, historyIntegral_pi_indexed_prod, hcenter]
          rw [Finset.sum_eq_single ∅]
          all_goals simp_all
        constructor
        unfold historyMarkedFiberPrior
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one he) (Filter.Eventually.of_forall (by
          intro marks
          exact (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans (historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels _ t B
            (historyReferenceRho_pos Δ) ht hB a habound hsmall ⟨g, marks⟩).1)), he]
        simp
    simp : historyMarkedPriorRaw dependent Δ t π a Set.univ = historyMarkedReferenceRaw dependent Δ π Set.univ)]
  exact ENNReal.inv_mul_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one (historyMarkedReferenceRaw_univ_one_le dependent Δ π))) (by simp)

@[simp] theorem historyMarkedPrior_zero (dependent : J → J → Prop) (Δ)
    [MeasurableSpace E] (π) (a : E → ℝ) :
    historyMarkedPrior dependent Δ 0 π a = historyMarkedReference dependent Δ π := by
  unfold historyMarkedPrior historyMarkedReference historyMarkedPriorRaw historyMarkedReferenceRaw
  unfold historyMarkedFiberPrior
  simp
end

section AbsoluteMark
variable {E : Type*} [MeasurableSpace E]

def signedMarkMass (μ : Measure E) (w : E → ℝ) := ∫ e, |w e| ∂μ

def absoluteMarkLaw (μ : Measure E) (w) :=
  μ.withDensity fun e => ENNReal.ofReal (|w e| / signedMarkMass μ w)

def absoluteActivation (μ w) (e : E) :=
  signedMarkMass μ w * (w e / |w e|)

theorem signedMarkMass_nonneg (μ) (w : E → ℝ) :
    0 ≤ signedMarkMass μ w := integral_nonneg (fun _ => abs_nonneg _)

theorem signedMarkMass_eq_variation (μ) (w : E → ℝ) (hw : Integrable w μ) :
    signedMarkMass μ w = ((μ.withDensityᵥ w).variation univ).toReal := by
  rw [Measure.variation_withDensityᵥ hw, withDensity_apply _ MeasurableSet.univ]
  simp
  rw [← integral_norm_eq_lintegral_enorm hw.aestronglyMeasurable]
  rfl

theorem absoluteMarkLaw_probability (μ) (w : E → ℝ)
    (hw : Integrable w μ) (hpos : 0 < signedMarkMass μ w) :
    IsProbabilityMeasure (absoluteMarkLaw μ w) := by
  constructor
  rw [absoluteMarkLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hw.abs.div_const _)
      (Filter.Eventually.of_forall fun e => by positivity),
    integral_div]
  change ENNReal.ofReal (signedMarkMass μ w / signedMarkMass μ w) = 1
  simp [div_self hpos.ne']

theorem absoluteActivation_measurable (μ) (w : E → ℝ) (hw : Measurable w) :
    Measurable (absoluteActivation μ w) :=
  (hw.div hw.abs).const_mul _

theorem absoluteActivation_bound (μ w) (e : E) :
    |absoluteActivation μ w e| ≤ signedMarkMass μ w := by
  rw [absoluteActivation, abs_mul, abs_of_nonneg (signedMarkMass_nonneg μ w)]
  exact (mul_le_mul_of_nonneg_left (by
    grind) (signedMarkMass_nonneg μ w)).trans_eq (mul_one _)

theorem absoluteMarkLaw_activation_integral (μ w)
    (hmw : Measurable w) (hpos : 0 < signedMarkMass μ w) (F : E → ℝ) :
    ∫ e, absoluteActivation μ w e * F e ∂absoluteMarkLaw μ w =
      ∫ e, w e * F e ∂μ := by
  rw [absoluteMarkLaw, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop)
    (by simp)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro e
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (by simp) hpos.le), smul_eq_mul,
    absoluteActivation]
  grind

theorem absoluteActivation_centered (μ) (w : E → ℝ)
    (hmw : Measurable w) (hpos : 0 < signedMarkMass μ w)
    (hzero : ∫ e, w e ∂μ = 0) :
    ∫ e, absoluteActivation μ w e ∂absoluteMarkLaw μ w = 0 := by
  have h := absoluteMarkLaw_activation_integral μ w hmw hpos fun _ => 1
  grind

theorem absoluteMarkLaw_signed_action (μ w)
    (hw : Integrable w μ) (hmw : Measurable w) (hpos : 0 < signedMarkMass μ w)
    (F : E → ℝ) (hF : Measurable F) (M) (hbound : ∀ e, ‖F e‖ ≤ M) :
    ∫ e, absoluteActivation μ w e * F e ∂absoluteMarkLaw μ w =
      ∫ᵛ e, F e ∂<•μ.withDensityᵥ w := by
  rw [absoluteMarkLaw_activation_integral μ w hmw hpos F,
    signedDensity_integral μ w hw hmw F hF M hbound]

end AbsoluteMark

section History
variable {E J : Type*} [MeasurableSpace E] [Fintype J] [LinearOrder J]

end History

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

def highPacketMarkMass (σ : Measure Z) (a b m r D q C)
    (A : Z → ι → ι → ℝ) :=
  signedMarkMass (σ.prod Measure.count) (highPacketMarkWeight a b m r D q C A)

def highPacketAbsoluteLaw (σ : Measure Z) (a b : ℝ) (m r D q) (C : ℝ)
    (A : Z → ι → ι → ℝ) : Measure (Z × HighPacketMarkIndex ι m r D q) :=
  absoluteMarkLaw (σ.prod Measure.count) (highPacketMarkWeight a b m r D q C A)

def highPacketActivation (σ : Measure Z) (a b : ℝ) (m r D q) (C : ℝ)
    (A : Z → ι → ι → ℝ) : Z × HighPacketMarkIndex ι m r D q → ℝ :=
  absoluteActivation (σ.prod Measure.count) (highPacketMarkWeight a b m r D q C A)

theorem highPacketMarkMass_eq_variation (σ) [IsFiniteMeasure σ]
    (a b m r D q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ) :
    highPacketMarkMass σ a b m r D q C A =
      ((highPacketSignedMeasure σ a b m r D q C A).variation univ).toReal :=
  signedMarkMass_eq_variation _ _ (highPacketMarkWeight_integrable σ a b m r D q C A hA hcost)

theorem highPacketAbsoluteLaw_probability (σ) [IsFiniteMeasure σ]
    (a b m r D q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ)
    (hpos : 0 < highPacketMarkMass σ a b m r D q C A) :
    IsProbabilityMeasure (highPacketAbsoluteLaw σ a b m r D q C A) :=
  absoluteMarkLaw_probability _ _ (highPacketMarkWeight_integrable σ a b m r D q C A hA hcost) hpos

theorem highPacketActivation_centered (σ) [IsFiniteMeasure σ]
    (a b m r D q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ)
    (hpos : 0 < highPacketMarkMass σ a b m r D q C A) :
    ∫ e, highPacketActivation σ a b m r D q C A e
      ∂highPacketAbsoluteLaw σ a b m r D q C A = 0 :=
  absoluteActivation_centered _ _ (highPacketMarkWeight_measurable a b m r D q C A hA)
    hpos ((by
      have h := highPacketSignedMeasure_zero_mass σ a b m r D q C A hA hcost
      rwa [highPacketSignedMeasure, withDensityᵥ_apply
        (highPacketMarkWeight_integrable σ a b m r D q C A hA hcost) MeasurableSet.univ,
        Measure.restrict_univ] at h))

end Packet

theorem finite_even_odd_sum_zero [Fintype I]
    (e : Equiv.Perm I) (w f : I → ℝ)
    (hw : ∀ i, w (e i) = w i) (hf : ∀ i, f (e i) = -f i) :
    ∑ i, w i * f i = 0 := by
  have he : ∑ i, w i * f i = -∑ i, w i * f i := by
    calc
      _ = ∑ i, w (e i) * f (e i) := by
        symm
        apply Fintype.sum_equiv e
        simp
      _ = _ := by grind
      _ = _ := Finset.sum_neg_distrib _
  linarith

def densityMarkReflection (m r D) : Equiv.Perm (HighDensityMarkIndex m r D) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => Fin.revPerm)

def packetMarkReflection (ι m r D q) : Equiv.Perm (HighPacketMarkIndex ι m r D q) :=
  Equiv.prodCongr (densityMarkReflection m r D) (Equiv.refl _)

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

def highPacketIntercept (a b m r D q)
    (e : Z × HighPacketMarkIndex ι m r D q) :=
  (densityPacketAtom a b m r D e.2.1).1

def highPacketSlope (a b m r D q) (B : Z → Fin r → ℝ)
    (e : Z × HighPacketMarkIndex ι m r D q) :=
  densityMargin a b (highPacketIntercept a b m r D q e) / (r * b) *
    ∑ l, (densityPacketAtom a b m r D e.2.1).2 l * B e.1 l

theorem highPacketIntercept_measurable (a b m r D q) :
    Measurable (highPacketIntercept (Z := Z) (ι := ι) a b m r D q) := by
  apply measurable_from_prod_countable_left
  intro h
  change Measurable fun _ => (densityPacketAtom a b m r D h.1).1
  fun_prop

theorem highPacketSlope_measurable (a b m r D q) (B : Z → Fin r → ℝ)
    (hB : ∀ l, Measurable fun ζ => B ζ l) :
    Measurable (highPacketSlope (ι := ι) a b m r D q B) := by
  apply measurable_from_prod_countable_left
  unfold highPacketSlope highPacketIntercept
  measurability

theorem highPacketSlope_bound (a b) (ha : 0 < a) (hab : a < b)
    (m r D q) (hr : 1 ≤ r) (B) (hB : ∀ ζ l, |B ζ l| ≤ 1)
    (e : Z × HighPacketMarkIndex ι m r D q) :
    |highPacketSlope a b m r D q B e| ≤ (b - a) / (4 * b) :=
  localDensityReset_slope_bound a b ha hab r hr
    _
    (densityPacketAtom_mem a b hab.le m r D e.2.1).1
    _
    (densityPacketAtom_mem a b hab.le m r D e.2.1).2
    (fun _ l => B e.1 l) () (hB e.1)

theorem absoluteMarkLaw_integral [MeasurableSpace E]
    (μ w) (hmw : Measurable w)
    (hpos : 0 < signedMarkMass μ w) (F : E → ℝ) :
    ∫ e, F e ∂absoluteMarkLaw μ w = (∫ e, |w e| * F e ∂μ) / signedMarkMass μ w := by
  rw [absoluteMarkLaw, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop)
    (by simp)]
  have he : (fun e => (ENNReal.ofReal (|w e| / signedMarkMass μ w)).toReal • F e) =
      fun e => |w e| * F e / signedMarkMass μ w := by
    funext e
    rw [ENNReal.toReal_ofReal (div_nonneg (by simp) hpos.le), smul_eq_mul]
    ring
  rw [he, integral_div]

theorem highPacketSlope_integrable (σ) [IsFiniteMeasure σ]
    (a b) (ha : 0 < a) (hab : a < b) (m r D q) (hr : 1 ≤ r) (C)
    (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ)
    (hpos : 0 < highPacketMarkMass σ a b m r D q C A)
    (B) (hmB : ∀ l, Measurable fun ζ => B ζ l)
    (hB : ∀ ζ l, |B ζ l| ≤ 1) :
    Integrable (highPacketSlope a b m r D q B) (highPacketAbsoluteLaw σ a b m r D q C A) := by
  letI := highPacketAbsoluteLaw_probability σ a b m r D q C A hA hcost hpos
  apply (integrable_const _).mono'
    (highPacketSlope_measurable a b m r D q B hmB).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun e => by
    simpa using highPacketSlope_bound a b ha hab m r D q hr B hB e

/-- Absolute derivative-rule reflection kills the actual affine slope under
the genuine normalized absolute packet law. No desired slope mean is supplied. -/
theorem highPacketAbsoluteLaw_slope_integral_zero (σ) [IsFiniteMeasure σ]
    (a b) (ha : 0 < a) (hab : a < b) (m r D q) (hr : 1 ≤ r) (C)
    (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ)
    (hpos : 0 < highPacketMarkMass σ a b m r D q C A)
    (B) (hmB : ∀ l, Measurable fun ζ => B ζ l)
    (hB : ∀ ζ l, |B ζ l| ≤ 1) :
    ∫ e, highPacketSlope a b m r D q B e ∂highPacketAbsoluteLaw σ a b m r D q C A = 0 := by
  rw [highPacketAbsoluteLaw, absoluteMarkLaw_integral _ _
    (highPacketMarkWeight_measurable a b m r D q C A hA) hpos,
    integral_prod _ ((highPacketMarkWeight_integrable σ a b m r D q C A hA hcost).abs.mul_bdd
    (highPacketSlope_measurable a b m r D q B hmB).aestronglyMeasurable
    (Filter.Eventually.of_forall fun e => highPacketSlope_bound a b ha hab m r D q hr B hB e))]
  have highPacketSlope_absolute_finite_sum_zero (ζ : Z) : ∑ h : HighPacketMarkIndex ι m r D q,
    |highPacketMarkWeight a b m r D q C A (ζ, h)| * highPacketSlope a b m r D q B (ζ, h) = 0 := finite_even_odd_sum_zero (packetMarkReflection ι m r D q) _ _
      (by have highPacketMarkWeight_abs_reflection (h) : |highPacketMarkWeight a b m r D q C A (ζ, packetMarkReflection ι m r D q h)| =
            |highPacketMarkWeight a b m r D q C A (ζ, h)| := by
            change |densityPacketWeight a b m r D (densityMarkReflection m r D h.1) *
                highResponseMarkWeight C q (A ζ) h.2| = _
            simp [(by
              change |densityPacketPrefactor a b r * exteriorWeight a b _ h.1.1 *
                  ∏ l, densityDerivativeWeight D (h.1.2 l).rev| = _
              simp only [densityPacketWeight, abs_mul, Finset.abs_prod]
              have hp : (∏ l, |densityDerivativeWeight D (h.1.2 l).rev|) =
                  ∏ l, |densityDerivativeWeight D (h.1.2 l)| := by
                congr with l hl
                exact lobattoDerivativeWeight_abs_reflection _ _
              grind : |densityPacketWeight a b m r D (densityMarkReflection m r D h.1)| =
              |densityPacketWeight a b m r D h.1|), highPacketMarkWeight]
          simp [highPacketMarkWeight_abs_reflection])
      (by have highPacketSlope_reflection (h) : highPacketSlope a b m r D q B (ζ, packetMarkReflection ι m r D q h) =
            -highPacketSlope a b m r D q B (ζ, h) := by
            change densityMargin a b _ / (r * b) *
                ∑ l, lobattoNode _ (h.1.2 l).rev * B ζ l = _
            simp_rw [lobattoNode_reflection (derivativeOrder D) (by unfold derivativeOrder; omega)]
            simp
            rfl
          simp [highPacketSlope_reflection])
  simp [highPacketSlope_absolute_finite_sum_zero]

end Packet

section
open Polynomial
def fineModulationNode (i : Fin 3) : ℝ := if i = 0 then -1 else if i = 1 then 0 else 1
def fineModulationWeight (i : Fin 3) : ℝ := if i = 1 then -1 else 1 / 2

theorem fineModulation_eval (f : ℝ → ℝ) :
    ∑ i : Fin 3, fineModulationWeight i * f (fineModulationNode i) =
      f (-1) / 2 - f 0 + f 1 / 2 := by
  simp [Fin.sum_univ_succ, fineModulationWeight, fineModulationNode]
  ring

theorem fineModulationNode_bound (i) : |fineModulationNode i| ≤ 1 := by
  fin_cases i <;> norm_num [fineModulationNode]

theorem fineModulation_moment_odd (n) (hn : Odd n) :
    ∑ i : Fin 3, fineModulationWeight i * fineModulationNode i ^ n = 0 := by
  rw [fineModulation_eval fun z => z ^ n]
  have hn0 : n ≠ 0 := by grind
  simp [hn.neg_one_pow, zero_pow hn0]
  norm_num

theorem fineModulation_moment_even (n) (hn : Even n) (hn0 : n ≠ 0) :
    ∑ i : Fin 3, fineModulationWeight i * fineModulationNode i ^ n = 1 := by
  rw [fineModulation_eval fun z => z ^ n]
  simp [hn.neg_one_pow, zero_pow hn0]
  norm_num

theorem fineModulation_moment (n) :
    ∑ i : Fin 3, fineModulationWeight i * fineModulationNode i ^ n =
      if n = 0 then 0 else if Even n then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst n; simpa using (by
    rw [fineModulation_eval fun z => z ^ 0]
    norm_num : ∑ i : Fin 3, fineModulationWeight i * fineModulationNode i ^ 0 = 0)
  · rcases Nat.even_or_odd n with hn | hn
    all_goals grind [fineModulation_moment_even, fineModulation_moment_odd]

abbrev FinePairDensityIndex (M) := Fin (M + 3) × Fin 3

def finePairDensityPrefactor (a b) := b ^ 2 / densityMargin a b 0 ^ 2

def finePairDensityAtom (a b M) (i : FinePairDensityIndex M) :=
  (exteriorNode a b _ i.1, fineModulationNode i.2)

def finePairDensityWeight (a b M) (i : FinePairDensityIndex M) :=
  finePairDensityPrefactor a b * exteriorWeight a b _ i.1 * fineModulationWeight i.2

def finePairDensitySignedRule (a b M) :=
  atomicSignedRule (finePairDensityAtom a b M) (finePairDensityWeight a b M)

theorem finePairDensityWeight_variation (a b) (ha : 0 < a) (hab : a < b) (M) :
    ∑ i : FinePairDensityIndex M, |finePairDensityWeight a b M i| =
      2 * |finePairDensityPrefactor a b| *
        Real.cosh ((M + 2 : ℕ) * exteriorTau ((a + b) / (b - a))) := by
  simp only [finePairDensityWeight, abs_mul, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, (by norm_num [Fin.sum_univ_succ, fineModulationWeight] : ∑ i : Fin 3, |fineModulationWeight i| = 2)]
  rw [← Finset.sum_mul, ← Finset.mul_sum, exterior_rule_variation a b ha hab _ (by omega)]
  ring

def finePairDensityReset {U : Type*} (a b z eps) (p ψ : U → ℝ) (u) :=
  z + densityMargin a b z / b * p u * eps * ψ u

theorem finePairDensityReset_mem_interval (a b) (ha : 0 < a) (hab : a < b)
    (z eps) (hz : z ∈ Icc a b) (heps : |eps| ≤ 1)
    (p ψ) (u : U) (hp : p u ∈ Icc a b) (hψ : |ψ u| ≤ 1) :
    finePairDensityReset a b z eps p ψ u ∈ Icc a b := by
  simpa [localDensityReset, finePairDensityReset, mul_assoc] using localDensityReset_mem_interval a b ha hab 1 (by omega) z hz (fun _ => eps)
    (by grind) p (fun u _ => ψ u) u hp (by grind)

theorem finePairDensityReset_slope_bound {U : Type*} (a b) (ha : 0 < a) (hab : a < b)
    (z eps) (hz : z ∈ Icc a b) (heps : |eps| ≤ 1)
    (ψ : U → ℝ) (u) (hψ : |ψ u| ≤ 1) :
    |densityMargin a b z / b * eps * ψ u| ≤ (b - a) / (4 * b) := by
  simpa [mul_assoc] using localDensityReset_slope_bound a b ha hab 1 (by omega) z hz (fun _ => eps)
    (by grind) (fun u _ => ψ u) u (by grind)

theorem fineModulation_affine_zero (z c) :
    ∑ i : Fin 3, fineModulationWeight i * (z + c * fineModulationNode i) = 0 := by
  rw [fineModulation_eval fun eps => z + c * eps]
  ring

theorem fineModulation_quadratic (z c c') :
    ∑ i : Fin 3, fineModulationWeight i *
      ((z + c * fineModulationNode i) * (z + c' * fineModulationNode i)) = c * c' := by
  rw [fineModulation_eval fun eps => (z + c * eps) * (z + c' * eps)]
  ring

def finePairCountCoefficient (a b M k j) :=
  finePairDensityPrefactor a b * ∑ h : Fin (M + 3), exteriorWeight a b _ h *
    (exteriorNode a b _ h ^ (k - j) * (densityMargin a b (exteriorNode a b _ h) / b) ^ j)

theorem finePairCountCoefficient_two_exact (a b) (ha : 0 < a) (hab : a < b)
    (M k) (hk : 2 ≤ k) (hM : k ≤ M) :
    finePairCountCoefficient a b M k 2 = if k = 2 then 1 else 0 := by
  rw [(by
    unfold finePairCountCoefficient finePairDensityPrefactor densityCountCoefficient
    rw [Finset.mul_sum, Finset.sum_div]
    grind : finePairCountCoefficient a b M k 2 = densityCountCoefficient a b M 2 k)]
  exact densityCountCoefficient_exact a b ha hab M 2 k (by omega) hk hM

theorem finePairDensityWeight_exponential_cost (a b) (ha : 0 < a) (hab : a < b) (M) :
    ∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h| ≤
      2 * |finePairDensityPrefactor a b| * Real.exp (2 * exteriorTau ((a + b) / (b - a))) *
        Real.exp (M * exteriorTau ((a + b) / (b - a))) := by
  rw [finePairDensityWeight_variation a b ha hab M]
  have he : Real.cosh ((M + 2 : ℕ) * exteriorTau ((a + b) / (b - a))) ≤
      Real.exp ((M + 2 : ℕ) * exteriorTau ((a + b) / (b - a))) := by
    rw [← exterior_rule_variation a b ha hab _ (by omega)]
    exact exterior_rule_variation_le_exp a b ha hab _ (by omega)
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
  rw [Nat.cast_add, add_mul, Real.exp_add]
  ring

theorem finePairDensitySignedRule_integral (a b M) (f : ℝ → ℝ → ℝ) :
    ∫ᵛ e, f e.1 e.2 ∂<•finePairDensitySignedRule a b M =
      finePairDensityPrefactor a b * ∑ j : Fin (M + 3), exteriorWeight a b _ j *
        ∑ i : Fin 3, fineModulationWeight i * f (exteriorNode a b _ j) (fineModulationNode i) := by
  rw [finePairDensitySignedRule, atomicSignedRule_integral]
  simp [finePairDensityAtom, finePairDensityWeight, Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum]

theorem finePairDensitySignedRule_product_expansion [DecidableEq U]
    (a b M S) (p ψ : U → ℝ) :
    ∫ᵛ e, ∏ u ∈ S, finePairDensityReset a b e.1 e.2 p ψ u
      ∂<•finePairDensitySignedRule a b M =
      ∑ W ∈ S.powerset, finePairCountCoefficient a b M S.card W.card * (∏ u ∈ W, p u * ψ u) *
        if W.card = 0 then 0 else if Even W.card then 1 else 0 := by
  rw [finePairDensitySignedRule_integral a b M fun z eps => ∏ u ∈ S, finePairDensityReset a b z eps p ψ u]
  have he z eps u : finePairDensityReset a b z eps p ψ u =
      z + densityMargin a b z / b * (p u * ψ u) * eps := by
    unfold finePairDensityReset
    ring
  have hprod z W :
      ∏ u ∈ W, densityMargin a b z / b * (p u * ψ u) =
      (densityMargin a b z / b) ^ W.card * ∏ u ∈ W, p u * ψ u := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have fineModulation_product (z) (c : U → ℝ) : ∑ h : Fin 3, fineModulationWeight h * ∏ i ∈ S, (z + c i * fineModulationNode h) =
    ∑ U ∈ S.powerset, z ^ (S.card - U.card) * (∏ i ∈ U, c i) *
      if U.card = 0 then 0 else if Even U.card then 1 else 0 := by
    simp_rw [add_comm z, Finset.prod_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U' hU
    simp only [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]
    have he h : fineModulationWeight h *
        ((∏ i ∈ U', c i) * fineModulationNode h ^ U'.card * z ^ (S.card - U'.card)) =
        z ^ (S.card - U'.card) * (∏ i ∈ U', c i) *
          (fineModulationWeight h * fineModulationNode h ^ U'.card) := by ring
    simp_rw [he]
    rw [← Finset.mul_sum, fineModulation_moment]
  simp_rw [he, fineModulation_product, hprod]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W hW
  unfold finePairCountCoefficient
  have hterm h : finePairDensityPrefactor a b *
      (exteriorWeight a b _ h *
       (exteriorNode a b _ h ^ (S.card - W.card) *
        ((densityMargin a b (exteriorNode a b _ h) / b) ^ W.card * ∏ u ∈ W, p u * ψ u) *
        if W.card = 0 then 0 else if Even W.card then 1 else 0)) =
      finePairDensityPrefactor a b *
        (exteriorWeight a b _ h * (exteriorNode a b _ h ^ (S.card - W.card) *
          (densityMargin a b (exteriorNode a b (M + 2) h) / b) ^ W.card)) *
        ((∏ u ∈ W, p u * ψ u) * if W.card = 0 then 0 else if Even W.card then 1 else 0) := by ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem finePairDensitySignedRule_linear_zero (a b M p ψ) (u : U) :
    ∫ᵛ e, finePairDensityReset a b e.1 e.2 p ψ u
      ∂<•finePairDensitySignedRule a b M = 0 := by
  rw [finePairDensitySignedRule_integral a b M fun z eps => finePairDensityReset a b z eps p ψ u]
  have he z eps : finePairDensityReset a b z eps p ψ u =
      z + densityMargin a b z / b * p u * ψ u * eps := by
    unfold finePairDensityReset
    ring
  simp_rw [he, fineModulation_affine_zero]
  simp

section Field
variable {Z : Type*} [MeasurableSpace Z]

def finePairFieldReset (a b M p) (ψ : Z → U → ℝ)
    (e : Z × FinePairDensityIndex M) (u) :=
  finePairDensityReset a b (finePairDensityAtom a b M e.2).1
    (finePairDensityAtom a b M e.2).2 p (ψ e.1) u

theorem finePairFieldReset_mem_interval (a b) (ha : 0 < a) (hab : a < b)
    (M p) (hp : ∀ u, p u ∈ Icc a b) (ψ)
    (hψ : ∀ ζ u, |ψ ζ u| ≤ 1) (e : Z × FinePairDensityIndex M) (u : U) :
    finePairFieldReset a b M p ψ e u ∈ Icc a b :=
  finePairDensityReset_mem_interval a b ha hab _ _
    (exteriorNode_mem a b hab.le _ e.2.1) (fineModulationNode_bound e.2.2)
    p _ u (hp u) (by grind)

theorem finePairFieldReset_abs_le (a b) (ha : 0 < a) (hab : a < b)
    (M p) (hp : ∀ u, p u ∈ Icc a b) (ψ)
    (hψ : ∀ ζ u, |ψ ζ u| ≤ 1) (e : Z × FinePairDensityIndex M) (u : U) :
    |finePairFieldReset a b M p ψ e u| ≤ b := by
  grind [finePairFieldReset_mem_interval]

end Field
end

abbrev FinePairPacketIndex (ι : Type*) (M q) := FinePairDensityIndex M × HighResponseMarkIndex ι q

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

def finePairPacketWeight (a b M q C) (A : Z → ι → ι → ℝ)
    (e : Z × FinePairPacketIndex ι M q) :=
  finePairDensityWeight a b M e.2.1 * highResponseMarkWeight C q (A e.1) e.2.2

theorem finePairPacketWeight_slice_measurable (a b M q C)
    (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (h) : Measurable fun ζ => finePairPacketWeight a b M q C A (ζ, h) := by
  dsimp [finePairPacketWeight, highResponseMarkWeight, covarianceWeight]
  fun_prop

theorem finePairPacketWeight_measurable (a b M q C)
    (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable fun ζ => A ζ i j) :
    Measurable (finePairPacketWeight a b M q C A) :=
  measurable_from_prod_countable_left (finePairPacketWeight_slice_measurable a b M q C A hA)

theorem finePairPacketWeight_slice_integrable (σ : Measure Z) (a b M q C A) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) (h : FinePairPacketIndex ι M q) :
    Integrable (fun ζ => finePairPacketWeight a b M q C A (ζ, h)) σ := by
  dsimp [finePairPacketWeight]
  exact (((((separatedMatrix_entry_integrable σ A hA hcost h.2.1.1 h.2.1.2).const_mul
    _).mul_const _).mul_const _).const_mul
      _).const_mul _

theorem finePairPacketWeight_integrable (σ) [IsFiniteMeasure σ]
    (a b M q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ) :
    Integrable (finePairPacketWeight a b M q C A) (σ.prod Measure.count) :=
  joint_finite_integrable σ _ (finePairPacketWeight_slice_measurable a b M q C A hA)
    (finePairPacketWeight_slice_integrable σ a b M q C A hA hcost)

def finePairPacketSignedMeasure (σ : Measure Z) (a b : ℝ) (M q) (C : ℝ)
    (A : Z → ι → ι → ℝ) : SignedMeasure (Z × FinePairPacketIndex ι M q) :=
  (σ.prod Measure.count).withDensityᵥ (finePairPacketWeight a b M q C A)

theorem finePairPacketSignedMeasure_totalVariation (σ) [IsFiniteMeasure σ]
    (a b M q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ) :
    ((finePairPacketSignedMeasure σ a b M q C A).variation univ).toReal =
      (∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h|) *
        (∑ h : Fin _, |responseWeight q h|) * (2 * C ^ 2) *
          ∫ ζ, separatedMatrixCost A ζ ∂σ := by
  have hw := finePairPacketWeight_integrable σ a b M q C A hA hcost
  rw [finePairPacketSignedMeasure, Measure.variation_withDensityᵥ hw,
    withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← integral_norm_eq_lintegral_enorm hw.aestronglyMeasurable, integral_prod _ hw.norm]
  have finePairPacketWeight_variation (ζ : Z) : ∑ h : FinePairPacketIndex ι M q, |finePairPacketWeight a b M q C A (ζ, h)| =
    (∑ h : FinePairDensityIndex M, |finePairDensityWeight a b M h|) *
      (∑ h : Fin _, |responseWeight q h|) * (2 * C ^ 2) * separatedMatrixCost A ζ := by
    rw [Fintype.sum_prod_type]
    simp only [finePairPacketWeight, abs_mul]
    simp_rw [← Finset.mul_sum, highResponseMark_variation]
    rw [← Finset.sum_mul]
    unfold separatedMatrixCost
    ring
  simp only [integral_count, Real.norm_eq_abs, finePairPacketWeight_variation]
  rw [integral_const_mul]

def finePairPacketObservable (a b M q C c)
    (G : Z → ℝ → ℝ → ℝ) (Φ : (ι → ℝ) → ℝ)
    (e : Z × FinePairPacketIndex ι M q) :=
  G e.1 (finePairDensityAtom a b M e.2.1).1 (finePairDensityAtom a b M e.2.1).2 *
    Φ (coefficientReset c (highResponseMarkAtom C q e.2.2).2 (highResponseMarkAtom C q e.2.2).1)

theorem finePairPacketObservable_finite_action (a b M q C A c G Φ) (ζ : Z) :
    ∑ h : FinePairPacketIndex ι M q, finePairPacketWeight a b M q C A (ζ, h) *
      finePairPacketObservable a b M q C c G Φ (ζ, h) =
      (∫ᵛ e, G ζ e.1 e.2 ∂<•finePairDensitySignedRule a b M) * responseMatrixAction q C (A ζ) c Φ := by
  rw [Fintype.sum_prod_type, finePairDensitySignedRule, atomicSignedRule_integral]
  unfold finePairPacketWeight finePairPacketObservable
  have he h v :
      finePairDensityWeight a b M h * highResponseMarkWeight C q (A ζ) v *
      (G ζ (finePairDensityAtom a b M h).1 (finePairDensityAtom a b M h).2 *
        Φ (coefficientReset c (highResponseMarkAtom C q v).2 (highResponseMarkAtom C q v).1)) =
      finePairDensityWeight a b M h * G ζ (finePairDensityAtom a b M h).1 (finePairDensityAtom a b M h).2 *
        (highResponseMarkWeight C q (A ζ) v *
          Φ (coefficientReset c (highResponseMarkAtom C q v).2 (highResponseMarkAtom C q v).1)) := by ring
  simp_rw [he, ← Finset.mul_sum, highResponseMark_action]
  rw [← Finset.sum_mul]

theorem finePairPacketSignedMeasure_factor_integral (σ) [IsFiniteMeasure σ]
    (a b M q C A)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j) (hcost : Integrable (separatedMatrixCost A) σ)
    (c) (G : Z → ℝ → ℝ → ℝ) (hG : ∀ z eps, Measurable fun ζ => G ζ z eps)
    (L) (hL : 0 ≤ L) (hGbound : ∀ ζ h,
      |G ζ (finePairDensityAtom a b M h).1 (finePairDensityAtom a b M h).2| ≤ L)
    (Φ R) (hΦ : ∀ h : HighResponseMarkIndex ι q,
      |Φ (coefficientReset c (highResponseMarkAtom C q h).2 (highResponseMarkAtom C q h).1)| ≤ R) :
    ∫ᵛ e, finePairPacketObservable a b M q C c G Φ e ∂<•finePairPacketSignedMeasure σ a b M q C A =
      ∫ ζ, (∫ᵛ e, G ζ e.1 e.2 ∂<•finePairDensitySignedRule a b M) * responseMatrixAction q C (A ζ) c Φ ∂σ := by
  have finePairPacketSignedMeasure_integral (f : Z × FinePairPacketIndex ι M q → ℝ) (hf : ∀ h, Measurable fun ζ => f (ζ, h)) (hb : ∀ ζ h, ‖f (ζ, h)‖ ≤ (L * R)) : ∫ᵛ e, f e ∂<•finePairPacketSignedMeasure σ a b M q C A =
    ∫ ζ, ∑ h : FinePairPacketIndex ι M q, finePairPacketWeight a b M q C A (ζ, h) * f (ζ, h) ∂σ := by
    have hm := measurable_from_prod_countable_left hf
    have hw := finePairPacketWeight_integrable σ a b M q C A hA hcost
    rw [finePairPacketSignedMeasure, signedDensity_integral _ _ hw
      (finePairPacketWeight_measurable a b M q C A hA) f hm (L * R) (by grind),
      integral_prod _ (hw.mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall fun e => hb e.1 e.2))]
    simp
  rw [finePairPacketSignedMeasure_integral _
    fun h => by
      change Measurable fun ζ => G ζ (finePairDensityAtom a b M h.1).1
        (finePairDensityAtom a b M h.1).2 *
        Φ (coefficientReset c (highResponseMarkAtom C q h.2).2 (highResponseMarkAtom C q h.2).1)
      fun_prop fun ζ h => by
      simpa [finePairPacketObservable] using mul_le_mul (hGbound ζ h.1) (hΦ h.2) (abs_nonneg _) hL]
  simp_rw [finePairPacketObservable_finite_action]

theorem finePairPacketSignedMeasure_pair_action (σ) [IsFiniteMeasure σ]
    (a b) (ha : 0 < a) (hab : a < b) (M q) (hM : 2 ≤ M) (C A) (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) (c p) (hp : ∀ u, p u ∈ Icc a b) (ψ : Z → U → ℝ)
    (hmψ : ∀ u, Measurable fun ζ => ψ ζ u) (hψ : ∀ ζ u, |ψ ζ u| ≤ 1)
    (u v Φ R) (hΦ : ∀ h : HighResponseMarkIndex ι q,
      |Φ (coefficientReset c (highResponseMarkAtom C q h).2 (highResponseMarkAtom C q h).1)| ≤ R) :
    ∫ᵛ e, finePairPacketObservable a b M q C c
      (fun ζ z eps => finePairDensityReset a b z eps p (ψ ζ) u *
        finePairDensityReset a b z eps p (ψ ζ) v) Φ e
      ∂<•finePairPacketSignedMeasure σ a b M q C A =
      p u * p v * ∫ ζ, ψ ζ u * ψ ζ v * responseMatrixAction q C (A ζ) c Φ ∂σ := by
  have hm z eps u :
      Measurable fun ζ => finePairDensityReset a b z eps p (ψ ζ) u := by
    unfold finePairDensityReset
    fun_prop
  rw [finePairPacketSignedMeasure_factor_integral σ a b M q C A hA hcost c
    _
    (by fun_prop) (b ^ 2) (by positivity) (fun ζ h => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (finePairFieldReset_abs_le a b ha hab M p hp ψ hψ (ζ, h) u)
        (finePairFieldReset_abs_le a b ha hab M p hp ψ hψ (ζ, h) v) (abs_nonneg _) (by linarith)) Φ R hΦ]
  have finePairDensitySignedRule_pair_exact (ψ) (u v : U) : ∫ᵛ e, finePairDensityReset a b e.1 e.2 p ψ u * finePairDensityReset a b e.1 e.2 p ψ v
    ∂<•finePairDensitySignedRule a b M = p u * p v * ψ u * ψ v := by
    rw [finePairDensitySignedRule_integral a b M
      fun z eps => finePairDensityReset a b z eps p ψ u * finePairDensityReset a b z eps p ψ v]
    have he z eps u : finePairDensityReset a b z eps p ψ u =
        z + densityMargin a b z / b * p u * ψ u * eps := by
      unfold finePairDensityReset
      ring
    simp_rw [he, fineModulation_quadratic]
    have hc := densityCountCoefficient_exact a b ha hab M 2 2 (by omega) (by omega) hM
    simp [densityCountCoefficient] at hc
    have hs : ∑ j : Fin _, exteriorWeight a b _ j *
        densityMargin a b (exteriorNode a b (M + 2) j) ^ 2 = densityMargin a b 0 ^ 2 := by
      grind
    have hterm j : exteriorWeight a b _ j *
        (densityMargin a b (exteriorNode a b _ j) / b * p u * ψ u *
         (densityMargin a b (exteriorNode a b _ j) / b * p v * ψ v)) =
        exteriorWeight a b _ j * densityMargin a b (exteriorNode a b (M + 2) j) ^ 2 *
        (p u * p v * ψ u * ψ v / b ^ 2) := by ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, hs]
    unfold finePairDensityPrefactor
    field_simp [densityMargin_zero_ne a b ha hab, (ha.trans hab).ne']
  simp_rw [finePairDensitySignedRule_pair_exact]
  have he ζ : p u * p v * ψ ζ u * ψ ζ v * responseMatrixAction q C (A ζ) c Φ =
      p u * p v * (ψ ζ u * ψ ζ v * responseMatrixAction q C (A ζ) c Φ) := by ring
  simp_rw [he]
  exact integral_const_mul _ _

end Packet

theorem ModelConstants.order_eq (C : ModelConstants d) :
    C.order = Nat.ceil C.smoothness - 1 := by
  have hc : Nat.ceil C.smoothness = C.order + 1 := by
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero C.order)).mpr
    simpa using
      And.intro C.order_lt C.smoothness_le_order_add_one
  omega

theorem designLaw_isProbability (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) :
    IsProbabilityMeasure (designLaw θ) := by
  refine ⟨?_⟩
  simpa [designLaw] using hθ.2.2.2.1

theorem observationLaw_isProbability (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) :
    IsProbabilityMeasure (observationLaw θ) := by
  letI := designLaw_isProbability C θ hθ
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk ((hθ.2.1.comp measurable_fst).add measurable_snd)).aemeasurable).mpr
      inferInstance

theorem sampleLaw_isProbability (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (n) :
    IsProbabilityMeasure (sampleLaw θ n) := by
  letI := observationLaw_isProbability C θ hθ
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

def constantEstimator (d n : ℕ) (v : ℝ) : Estimator d n :=
  ⟨fun _ => v, measurable_const⟩

theorem constantEstimator_risk_bound (C θ) (hθ : Admissible C θ) :
    meanSquaredRisk (constantEstimator d n C.varianceLower) θ ≤
      ENNReal.ofReal ((C.varianceUpper - C.varianceLower) ^ 2) := by
  letI := sampleLaw_isProbability C θ hθ n
  obtain ⟨_, _, _, _, _, hlo, hhi, _⟩ := hθ
  have hs : (C.varianceLower - θ.variance) ^ 2 ≤
      (C.varianceUpper - C.varianceLower) ^ 2 := by
    nlinarith
  simpa [meanSquaredRisk, constantEstimator] using ENNReal.ofReal_le_ofReal hs

theorem minimaxRisk_le_worstCaseRisk (C)
    (T : Estimator d n) : minimaxRisk C n ≤ worstCaseRisk C T :=
  iInf_le _ T

end NearlyMinimax
