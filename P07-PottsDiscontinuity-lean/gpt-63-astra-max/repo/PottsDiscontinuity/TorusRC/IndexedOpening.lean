module

public import PottsDiscontinuity.TorusRC.LiftedBoxes

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusRC

open CorrLength Torus Finset MeasureTheory
open scoped Classical

section

variable {N M : ℕ}

/-! # Vertical rectangle crossings -/

/-- A bottom-to-top primal crossing of the lifted rectangle
`[0,3n] × [0,n]`. The horizontal strip graph forces every edge of the path
to remain in the rectangle's horizontal span; the walk-support condition
imposes the two vertical sides. -/
def torusRCVerticalRectangleCrossing (hN : 0 < N) (hM : 0 < M)
    (n : ℕ) (A : RCConfig N M) : Prop :=
  ∃ u v : RotatedVertex,
    u.val.2 = 0 ∧ v.val.2 = n ∧
      ∃ w : (liftedStripGraph hN hM A 0 (3 * n)).Walk u v,
        ∀ z ∈ w.support, 0 ≤ z.val.2 ∧ z.val.2 ≤ n

/-! # Extracting an endpoint pair from the rectangle-crossing estimate -/

/-- A rectangle crossing with the two horizontal endpoint coordinates fixed.
Impossible parity choices simply give an empty event. -/
def rectanglePairConnection (hNp : 0 < N) (hMp : 0 < M) (n : ℕ)
    (i j : Fin (3 * n + 1)) : Set (RCConfig N M) :=
  {A | ∃ u v : RotatedVertex,
    u.val = ((i.val : ℤ), 0) ∧ v.val = ((j.val : ℤ), (n : ℤ)) ∧
      ∃ w : (liftedStripGraph hNp hMp A 0 (3 * n)).Walk u v,
        ∀ z ∈ w.support, 0 ≤ z.val.2 ∧ z.val.2 ≤ n}

theorem rectangleCrossing_covered_by_pairs (hNp : 0 < N) (hMp : 0 < M)
    (n : ℕ) (hn : 0 < n) (A : RCConfig N M)
    (hA : torusRCVerticalRectangleCrossing hNp hMp n A) :
    ∃ ij : Fin (3 * n + 1) × Fin (3 * n + 1),
      A ∈ rectanglePairConnection hNp hMp n ij.1 ij.2 := by
  obtain ⟨u,v,hu,hv,w,hw⟩ := hA
  have huv : u ≠ v := by
    grind
  have hend {a b : RotatedVertex}
      (p : (liftedStripGraph hNp hMp A 0 (3 * n)).Walk a b) (hab : a ≠ b) :
      0 ≤ a.val.1 ∧ a.val.1 ≤ 3 * n := by
    cases p with
    | nil => grind
    | cons hadj _ => exact hadj.2.2.1 ..
  have hux := hend w huv
  have hvx := hend w.reverse huv.symm
  let i : Fin (3 * n + 1) := ⟨u.val.1.toNat, by omega⟩
  let j : Fin (3 * n + 1) := ⟨v.val.1.toNat, by omega⟩
  refine ⟨(i,j),u,v,?_,?_,w,hw⟩
  · apply Prod.ext <;> dsimp [i] <;> omega
  · apply Prod.ext <;> dsimp [j] <;> omega

/-- A finite union bound for the exact normalized indexed torus law. -/
theorem torusRCProbability_le_sum_of_cover {ι : Type*} [Fintype ι]
    (hN : Even N) (hM : Even M) (q : Set.Ici 1)
    (E : Set (RCConfig N M)) (F : ι → Set (RCConfig N M))
    (hcover : ∀ A ∈ E, ∃ i, A ∈ F i) :
    torusRCProbability hN hM q E ≤ ∑ i, torusRCProbability hN hM q (F i) := by
  rw [torusRCProbability_eq_sum]
  simp_rw [torusRCProbability_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro A _
  have hnonneg : ∀ i, 0 ≤ (F i).indicator (torusRCMass hN hM q) A := by
    intro i
    by_cases hA : A ∈ F i <;> simp [Set.indicator, hA, (torusRCMass_pos hN hM q A).le]
  by_cases hA : A ∈ E
  · obtain ⟨i,hi⟩ := hcover A hA
    rw [Set.indicator_of_mem hA]
    calc
      _ = (F i).indicator (torusRCMass hN hM q) A := (Set.indicator_of_mem hi _).symm
      _ ≤ _ :=
        Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  · rw [Set.indicator_of_notMem hA]
    exact Finset.sum_nonneg (fun i _ => hnonneg i)

/-- The crossing lower bound supplies an actual pair, with the elementary
endpoint count (3n+1)^2. Its replacement by 16n^2 only changes the uniform
positive constant in the source's 9n^2 convention. -/
theorem rectanglePair_probability_ge (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (q : Set.Ici 1)
    (n : ℕ) (hn : 0 < n) (c : ℝ)
    (hc : c ≤ torusRCProbability hN hM q
      {A | torusRCVerticalRectangleCrossing hNp hMp n A}) :
    ∃ ij : Fin (3 * n + 1) × Fin (3 * n + 1),
      c / ((3 * n + 1) ^ 2) ≤
        torusRCProbability hN hM q (rectanglePairConnection hNp hMp n ij.1 ij.2) := by
  by_contra h
  push Not at h
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => h i)
  have heq : ∑ _ : Fin (3 * n + 1) × Fin (3 * n + 1),
      c / ((3 * n + 1) ^ 2) = c := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  rw [heq] at hlt
  exact (not_lt_of_ge (hc.trans
    (torusRCProbability_le_sum_of_cover hN hM q _ (fun ij : Fin (3 * n + 1) × Fin (3 * n + 1) =>
      rectanglePairConnection hNp hMp n ij.1 ij.2)
      (rectangleCrossing_covered_by_pairs hNp hMp n hn)))) hlt

/-! # FKG association for the critical indexed torus law -/

def openIndexSet (A : RCConfig N M) : Finset (Fin N × Fin M) :=
  univ.filter fun v => A v = true

private theorem openIndexSet_inf (A B : RCConfig N M) :
    openIndexSet (A ⊓ B) = openIndexSet A ∩ openIndexSet B := by
  ext v
  simp only [openIndexSet, mem_filter, mem_univ, true_and, mem_inter]
  simp

private theorem openIndexSet_sup (A B : RCConfig N M) :
    openIndexSet (A ⊔ B) = openIndexSet A ∪ openIndexSet B := by
  ext v
  simp only [openIndexSet, mem_filter, mem_univ, true_and, mem_union]
  simp

private theorem openCount_lattice (A B : RCConfig N M) :
    openCount (A ⊓ B) + openCount (A ⊔ B) = openCount A + openCount B := by
  change (openIndexSet (A ⊓ B)).card + (openIndexSet (A ⊔ B)).card = (openIndexSet A).card + (openIndexSet B).card; rw [openIndexSet_inf, openIndexSet_sup, card_inter_add_card_union]

private theorem closedCount_lattice (A B : RCConfig N M) :
    closedCount (A ⊓ B) + closedCount (A ⊔ B) = closedCount A + closedCount B := by
  have hA := openCount_add_closedCount A
  have hB := openCount_add_closedCount B
  have hi := openCount_add_closedCount (A ⊓ B)
  have hu := openCount_add_closedCount (A ⊔ B)
  have ho := openCount_lattice A B
  omega

theorem torusRCWeight_lattice_condition (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A B : RCConfig N M) :
    torusRCWeight hN hM q A * torusRCWeight hN hM q B ≤
      torusRCWeight hN hM q (A ⊓ B) * torusRCWeight hN hM q (A ⊔ B) := by
  let p := (rcCriticalParameter q).val
  have hprod (C D : RCConfig N M) :
      torusRCWeight hN hM q C * torusRCWeight hN hM q D =
        (p ^ (openCount C + openCount D) *
          (1 - p) ^ (closedCount C + closedCount D)) *
            q.val ^ (clusterCount hN hM true C + clusterCount hN hM true D) := by
    grind [torusRCWeight, pow_add]
  rw [hprod, hprod, ← openCount_lattice,
    ← closedCount_lattice]
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_right₀ q.property (clusterCount_supermodular hN hM A B)
  · exact mul_nonneg (pow_nonneg (criticalParameter_pos q).le _)
      (pow_nonneg (sub_nonneg.mpr (criticalParameter_lt_one q).le) _)

theorem torusRCMass_lattice_condition (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (A B : RCConfig N M) :
    torusRCMass hN hM q A * torusRCMass hN hM q B ≤
      torusRCMass hN hM q (A ⊓ B) * torusRCMass hN hM q (A ⊔ B) := by
  simp [torusRCMass]
  rw [div_mul_div_comm, div_mul_div_comm]
  exact (div_le_div_iff_of_pos_right
    (mul_pos (torusRCPartition_pos hN hM q) (torusRCPartition_pos hN hM q))).2
      (torusRCWeight_lattice_condition hN hM q A B)

/-- Increasing nonnegative functions are positively associated under the torus law. -/
theorem torusRC_positive_association (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (f g : RCConfig N M → ℝ)
    (hf0 : ∀ A, 0 ≤ f A) (hg0 : ∀ A, 0 ≤ g A)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ A, torusRCMass hN hM q A * f A) *
      (∑ A, torusRCMass hN hM q A * g A) ≤
        ∑ A, torusRCMass hN hM q A * (f A * g A) := by
  simpa [sum_torusRCMass] using _root_.fkg (μ := torusRCMass hN hM q) (f := f) (g := g)
    (fun A => (torusRCMass_pos hN hM q A).le) hf0 hg0 hf hg
    (torusRCMass_lattice_condition hN hM q)

/-- Increasing events are positively associated under the normalized torus law. -/
theorem torusRCProbability_inter_ge_mul (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E F : Set (RCConfig N M))
    (hE : ∀ ⦃A B⦄, A ≤ B → A ∈ E → B ∈ E)
    (hF : ∀ ⦃A B⦄, A ≤ B → A ∈ F → B ∈ F) :
    torusRCProbability hN hM q E * torusRCProbability hN hM q F ≤
      torusRCProbability hN hM q (E ∩ F) := by
  let f : RCConfig N M → ℝ := fun A => if A ∈ E then 1 else 0
  let g : RCConfig N M → ℝ := fun A => if A ∈ F then 1 else 0
  have hf0 : ∀ A, 0 ≤ f A := by
    intro A
    positivity
  have hg0 : ∀ A, 0 ≤ g A := by
    intro A
    positivity
  have hf : Monotone f := by
    intro A B hAB
    by_cases hA : A ∈ E
    · simp [f, hA, hE hAB hA]
    · have hfA : f A = 0 := by simp [f, hA]
      simp_all
  have hg : Monotone g := by
    intro A B hAB
    by_cases hA : A ∈ F
    · simp [g, hA, hF hAB hA]
    · have hgA : g A = 0 := by simp [g, hA]
      simp_all
  have hassoc := torusRC_positive_association hN hM q f g hf0 hg0 hf hg
  have hleft : ∑ A, torusRCMass hN hM q A * f A =
      torusRCProbability hN hM q E := by
    simp [torusRCProbability_eq_sum, f, Set.indicator]
  have hmiddle : ∑ A, torusRCMass hN hM q A * g A =
      torusRCProbability hN hM q F := by
    simp [torusRCProbability_eq_sum, g, Set.indicator]
  have hright : ∑ A, torusRCMass hN hM q A * (f A * g A) =
      torusRCProbability hN hM q (E ∩ F) := by
    rw [torusRCProbability_eq_sum]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hE' : A ∈ E <;> by_cases hF' : A ∈ F <;>
      simp [f, g, hE', hF', Set.indicator, Set.mem_inter_iff]
  rw [← hleft, ← hmiddle, ← hright]
  exact hassoc

/-- A finite intersection of increasing torus events has probability at least
the product of the individual probabilities. -/
theorem torusRCProbability_finset_inter_ge_prod
    {ι : Type*} [DecidableEq ι] (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (s : Finset ι)
    (E : ι → Set (RCConfig N M))
    (hE : ∀ i ⦃A B⦄, A ≤ B → A ∈ E i → B ∈ E i) :
    ∏ i ∈ s, torusRCProbability hN hM q (E i) ≤
      torusRCProbability hN hM q {A | ∀ i ∈ s, A ∈ E i} := by
  let F (t : Finset ι) := {A | ∀ i ∈ t, A ∈ E i}
  have hFmono (t : Finset ι) : ∀ ⦃A B⦄, A ≤ B → A ∈ F t → B ∈ F t := by
    tauto
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have hEq : F (insert a s) = F s ∩ E a := by
        ext A
        grind
      calc
        _ =
            (∏ i ∈ s, torusRCProbability hN hM q (E i)) *
              torusRCProbability hN hM q (E a) := by
                rw [Finset.prod_insert ha]
                ring
        _ ≤ torusRCProbability hN hM q (F s) *
              torusRCProbability hN hM q (E a) :=
                mul_le_mul_of_nonneg_right ih
                  (torusRCProbability_nonneg hN hM q (E a))
        _ ≤ torusRCProbability hN hM q (F s ∩ E a) := torusRCProbability_inter_ge_mul hN hM q (F s) (E a)
          (hFmono s) (hE a)
        _ = torusRCProbability hN hM q (F (insert a s)) := by rw [hEq]

end

section

variable {N M : ℕ}

/-! # Joint disintegration retaining the exterior configuration -/

local instance splitGraphDecidableEq (hN : Even N) (hM : Even M) :
    DecidableEq (fullDiamondGraph hN hM).edgeSet := Classical.decEq _

private theorem map_pair_right_apply {α β : Type*} (p : PMF α) (b : β) (x : α × β) :
    p.map (fun a => (a, b)) x = if x.2 = b then p x.1 else 0 := by
  aesop

/-- The torus law disintegrates jointly into the actual exterior marginal and
the exact conditional FK fiber law, retaining the exterior as a coordinate. -/
theorem torusRCPMF_map_split_eq_bind_fiber (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM)) :
    (torusRCPMF hN hM q).map
        (fun A => FK.configurationSplitEquiv (fullDiamondGraph hN hM) R
          (torusRCConfigurationEquiv hN hM hN4 hM4 A)) =
      (FK.frozenMarginalLaw (torusRCBridgeParameters q)
        (FK.BoundaryCondition.free ∅) R).bind
        (fun H => (torusRCFiberLaw hN hM hN4 hM4 q R H).map
          (fun A => (A, H))) := by
  have hmap :
      (torusRCPMF hN hM q).map
          (fun A => FK.configurationSplitEquiv (fullDiamondGraph hN hM) R
            (torusRCConfigurationEquiv hN hM hN4 hM4 A)) =
        ((torusRCPMF hN hM q).map
          (torusRCConfigurationEquiv hN hM hN4 hM4)).map
          (FK.configurationSplitEquiv (fullDiamondGraph hN hM) R) := (PMF.map_comp _ _ _).symm
  rw [hmap, torusRCPMF_map_edgeEquiv]
  ext ⟨A, H⟩
  rw [FK.FiniteProbability.map_equiv_apply, FK.configurationSplitEquiv_symm_apply,
    FK.law_restore_eq_conditional_mul_marginal, PMF.bind_apply]
  simp_rw [map_pair_right_apply]
  simp [mul_ite, mul_zero, tsum_ite_eq']
  rw [torusRCFiberLaw_eq_remainingLaw, mul_comm]

/-- Real event probabilities are expectations of their indicator functions. -/
theorem torusRCProbability_eq_expectation (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (E : Set (RCConfig N M)) :
    torusRCProbability hN hM q E =
      FK.FiniteProbability.expectation (torusRCPMF hN hM q)
        (E.indicator (fun _ => 1)) := by
  rw [torusRCProbability_eq_sum, FK.FiniteProbability.expectation]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A ∈ E <;>
    simp [Set.indicator, hA, torusRCPMF_apply,
      ENNReal.toReal_ofReal (torusRCMass_pos hN hM q A).le]

local instance splitRemainingFintype (hN : Even N) (hM : Even M)
    (R : FK.Configuration (fullDiamondGraph hN hM)) :
    Fintype (FK.RemainingConfiguration (fullDiamondGraph hN hM) R) := Fintype.ofFinite _

local instance splitRemovedFintype (hN : Even N) (hM : Even M)
    (R : FK.Configuration (fullDiamondGraph hN hM)) :
    Fintype (FK.RemovedConfiguration (fullDiamondGraph hN hM) R) := Fintype.ofFinite _

/-- Exact expectation disintegration, with both the retained and frozen edge
states available to the observable. -/
theorem torusRCPMF_expectation_split (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (f : FK.RemainingConfiguration (fullDiamondGraph hN hM) R ×
      FK.RemovedConfiguration (fullDiamondGraph hN hM) R → ℝ) :
    FK.FiniteProbability.expectation (torusRCPMF hN hM q)
        (fun A => f (FK.configurationSplitEquiv (fullDiamondGraph hN hM) R
          (torusRCConfigurationEquiv hN hM hN4 hM4 A))) =
      FK.FiniteProbability.expectation
        (FK.frozenMarginalLaw (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅) R)
        (fun H => FK.FiniteProbability.expectation
          (torusRCFiberLaw hN hM hN4 hM4 q R H) (fun A => f (A, H))) := by
  rw [← FK.FiniteProbability.expectation_map,
    torusRCPMF_map_split_eq_bind_fiber,
    FK.FiniteProbability.expectation_bind]
  simp_rw [FK.FiniteProbability.expectation_map]

/-- Joint event probabilities are averaged over exactly the exterior states
in the exterior event, using their actual marginal probabilities. -/
theorem torusRCProbability_split_event (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (S : Set (FK.RemovedConfiguration (fullDiamondGraph hN hM) R))
    (E : FK.RemovedConfiguration (fullDiamondGraph hN hM) R →
      Set (FK.RemainingConfiguration (fullDiamondGraph hN hM) R)) :
    torusRCProbability hN hM q {A |
      let P := FK.configurationSplitEquiv (fullDiamondGraph hN hM) R
        (torusRCConfigurationEquiv hN hM hN4 hM4 A)
      P.2 ∈ S ∧ P.1 ∈ E P.2} =
    FK.FiniteProbability.expectation
      (FK.frozenMarginalLaw (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅) R)
      (S.indicator (fun H => torusRCFiberEventProbability
        (torusRCFiberLaw hN hM hN4 hM4 q R H) (E H))) := by
  let T : Set (FK.RemainingConfiguration (fullDiamondGraph hN hM) R ×
      FK.RemovedConfiguration (fullDiamondGraph hN hM) R) :=
    {P | P.2 ∈ S ∧ P.1 ∈ E P.2}
  rw [torusRCProbability_eq_expectation]
  change FK.FiniteProbability.expectation (torusRCPMF hN hM q)
    (fun A => T.indicator (fun _ => 1)
      (FK.configurationSplitEquiv (fullDiamondGraph hN hM) R
        (torusRCConfigurationEquiv hN hM hN4 hM4 A))) = _
  rw [torusRCPMF_expectation_split]
  apply congrArg
  funext H
  by_cases hH : H ∈ S
  · simp [Set.indicator_of_mem hH, torusRCFiberEventProbability]
    apply congrArg
    funext A
    simp [T, Set.indicator, hH]
  · simp [Set.indicator_of_notMem hH]
    have hz : (fun A : FK.RemainingConfiguration (fullDiamondGraph hN hM) R =>
        T.indicator (fun _ => (1 : ℝ)) (A, H)) = fun _ => 0 := by
      aesop
    rw [hz, FK.FiniteProbability.expectation_const]

/-- A uniform conditional-fiber bound survives conditioning on any event
determined by the frozen edges. No association of that exterior event is needed. -/
theorem torusRCProbability_fiber_lower_bound (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (S : Set (FK.RemovedConfiguration (fullDiamondGraph hN hM) R))
    (E : FK.RemovedConfiguration (fullDiamondGraph hN hM) R →
      Set (FK.RemainingConfiguration (fullDiamondGraph hN hM) R))
    (c : ℝ) (hc : ∀ H ∈ S, c ≤ torusRCFiberEventProbability
      (torusRCFiberLaw hN hM hN4 hM4 q R H) (E H)) :
    c * torusRCProbability hN hM q {A |
      (FK.configurationSplitEquiv (fullDiamondGraph hN hM) R
        (torusRCConfigurationEquiv hN hM hN4 hM4 A)).2 ∈ S} ≤
    torusRCProbability hN hM q {A |
      let P := FK.configurationSplitEquiv (fullDiamondGraph hN hM) R
        (torusRCConfigurationEquiv hN hM hN4 hM4 A)
      P.2 ∈ S ∧ P.1 ∈ E P.2} := by
  have hout := torusRCProbability_split_event hN hM hN4 hM4 q R S (fun _ => Set.univ)
  simp [Set.mem_univ, and_true] at hout
  simp [torusRCFiberEventProbability, Set.indicator_univ,
    FK.FiniteProbability.expectation_const] at hout
  rw [hout, torusRCProbability_split_event,
    FK.FiniteProbability.expectation, FK.FiniteProbability.expectation, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro H _
  by_cases hH : H ∈ S
  · simp [Set.indicator_of_mem hH, mul_one]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hc H hH) ENNReal.toReal_nonneg
  · simp [Set.indicator_of_notMem hH]

end

section

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-! # Finite-energy factors for prescribed retained open edges -/

local instance fiberEnergyEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance fiberEnergyEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

/-- The FK lower single-edge opening probability. -/
def fkOpenEnergy (θ : FK.Parameters) : ℝ :=
  FK.edgeParameter θ / (FK.edgeParameter θ + (1 - FK.edgeParameter θ) * θ.val)

theorem fkOpenEnergy_pos (θ : FK.Parameters) : 0 < fkOpenEnergy θ :=
  div_pos (FK.edgeParameter_pos θ) (FK.edge_conditional_denominator_pos θ)

theorem fkOpenEnergy_le_one (θ : FK.Parameters) : fkOpenEnergy θ ≤ 1 :=
  (FK.lower_edge_conditional_le_parameter θ).trans
    (by have h := FK.one_sub_edgeParameter_pos θ; linarith)

/-- Prescribing finitely many original edges open costs at most one lower
single-edge factor per edge, for every boundary condition. -/
theorem fk_allOpen_probability_ge (θ : FK.Parameters) (ξ : FK.BoundaryCondition V)
    (s : FK.Configuration G) :
    fkOpenEnergy θ ^ s.card ≤ (FK.measure G θ ξ {A | s ⊆ A}).toReal := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s hes ih =>
    have hrepr : ∃ u v : V, ∃ huv : G.Adj u v,
        e = ⟨s(u,v), G.mem_edgeSet.mpr huv⟩ := by
      obtain ⟨uv, huv⟩ := e
      induction uv using Sym2.inductionOn with
      | hf u v => exact ⟨u,v,G.mem_edgeSet.mp huv,rfl⟩
    obtain ⟨u,v,huv,rfl⟩ := hrepr
    let e : G.edgeSet := ⟨s(u,v), G.mem_edgeSet.mpr huv⟩
    have henergy := (FK.configurationProbability_edge_finite_energy θ ξ
      {A | s ⊆ A} huv (by
        grind)).1
    have hevent : {A : FK.Configuration G | s ⊆ A} ∩ {A | e ∈ A} =
        {A | insert e s ⊆ A} := by
      ext A
      simp [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.insert_subset_iff]
      exact and_comm
    rw [hevent] at henergy
    rw [Finset.card_insert_of_notMem hes, pow_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left ih
      (div_nonneg (FK.edgeParameter_pos θ).le (FK.edge_conditional_denominator_pos θ).le)).trans henergy

/-- Expectation form of the finite-set opening bound. -/
theorem fk_allOpen_eventProbability_ge (θ : FK.Parameters) (ξ : FK.BoundaryCondition V)
    (s : FK.Configuration G) :
    fkOpenEnergy θ ^ s.card ≤ torusRCFiberEventProbability (FK.law G θ ξ) {A | s ⊆ A} := by
  have heq : (FK.measure G θ ξ {A | s ⊆ A}).toReal =
      torusRCFiberEventProbability (FK.law G θ ξ) {A | s ⊆ A} := by
    rw [FK.measure_toReal_eq_indicator_sum]
    apply Finset.sum_congr rfl; intro A _; rw [FK.law_apply, ENNReal.toReal_ofReal (FK.configurationProbability_pos G θ ξ A).le]
  rw [← heq]
  exact fk_allOpen_probability_ge ..

local instance fiberEnergyRemainingFintype (R : FK.Configuration G) :
    Fintype (FK.RemainingConfiguration G R) := Fintype.ofFinite _
local instance fiberEnergyDeletedEdgeFintype (R : FK.Configuration G) :
    Fintype (FK.edgeRestriction G R).edgeSet := Fintype.ofFinite _

/-- The same opening bound on a graph with a prescribed set of removed edges.
The event only prescribes actual retained edges; it adds no boundary wiring. -/
theorem fk_remaining_allOpen_eventProbability_ge (θ : FK.Parameters)
    (ξ : FK.BoundaryCondition V) (R : FK.Configuration G)
    (s : FK.Configuration (FK.edgeRestriction G R)) :
    fkOpenEnergy θ ^ s.card ≤ torusRCFiberEventProbability (FK.remainingLaw G θ ξ R)
      {A | (FK.edgeRestrictionConfigurationEquiv G R s).val ⊆ A.val} := by
  have heq : torusRCFiberEventProbability (FK.remainingLaw G θ ξ R)
      {A | (FK.edgeRestrictionConfigurationEquiv G R s).val ⊆ A.val} =
      torusRCFiberEventProbability (FK.law (FK.edgeRestriction G R) θ ξ) {A | s ⊆ A} := by
    unfold torusRCFiberEventProbability
    rw [← FK.law_edgeRestriction_map, FK.FiniteProbability.expectation_map]
    apply congrArg
    funext A
    simp [Set.indicator]
  simp_all [heq, fk_allOpen_eventProbability_ge]

end

section

variable {N M : ℕ}

/-! # Opening retained edge sets on every exact torus fiber -/

local instance retainedOpeningRemainingFintype (hN : Even N) (hM : Even M)
    (R : FK.Configuration (fullDiamondGraph hN hM)) :
    Fintype (FK.RemainingConfiguration (fullDiamondGraph hN hM) R) := Fintype.ofFinite _

/-- Each exact exterior fiber gives a prescribed retained-edge opening event
the usual finite-energy lower bound, uniformly in the exterior state. -/
theorem torusRCFiber_allOpen_ge (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R)
    (s : FK.Configuration (FK.edgeRestriction (fullDiamondGraph hN hM) R)) :
    fkOpenEnergy (torusRCBridgeParameters q) ^ s.card ≤
      torusRCFiberEventProbability (torusRCFiberLaw hN hM hN4 hM4 q R H)
        {A | (FK.edgeRestrictionConfigurationEquiv (fullDiamondGraph hN hM) R s).val ⊆ A.val} := (fk_remaining_allOpen_eventProbability_ge (fullDiamondGraph hN hM)
    (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅) R s).trans
      (torusRCFiberEventProbability_ge_free hN hM hN4 hM4 q R H _
        (fun _ _ hAB hA => hA.trans hAB))

/-- By fiber FKG, opening a retained collar costs at most its finite-energy
factor even in conjunction with any increasing event on that same fiber. -/
theorem torusRCFiber_allOpen_inter_ge (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (R : FK.Configuration (fullDiamondGraph hN hM))
    (H : FK.RemovedConfiguration (fullDiamondGraph hN hM) R)
    (s : FK.Configuration (FK.edgeRestriction (fullDiamondGraph hN hM) R))
    (E : Set (FK.RemainingConfiguration (fullDiamondGraph hN hM) R))
    (hE : IsUpperSet E) :
    fkOpenEnergy (torusRCBridgeParameters q) ^ s.card *
      torusRCFiberEventProbability (torusRCFiberLaw hN hM hN4 hM4 q R H) E ≤
      torusRCFiberEventProbability (torusRCFiberLaw hN hM hN4 hM4 q R H)
        ({A | (FK.edgeRestrictionConfigurationEquiv (fullDiamondGraph hN hM) R s).val ⊆ A.val} ∩ E) := (mul_le_mul_of_nonneg_right
    (torusRCFiber_allOpen_ge hN hM hN4 hM4 q R H s)
    (torusRCFiberEventProbability_nonneg _ E)).trans
      (torusRCFiberEventProbability_inter_ge_mul hN hM hN4 hM4 q R H _ E
        (fun _ _ hAB hA => hA.trans hAB) hE)

/-! # Finite-energy opening of prescribed indexed torus edges -/

/-- Exact indexed finite-energy bound, obtained through the simple-edge
bijection rather than forgetting indexed-edge multiplicity. -/
theorem torusRCProbability_allOpen_ge (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (s : Finset (Fin N × Fin M)) :
    fkOpenEnergy (torusRCBridgeParameters q) ^ s.card ≤
      torusRCProbability hN hM q {A | ∀ e ∈ s, A e = true} := by
  let f := torusIndexedEdgeEquiv hN hM hN4 hM4
  let g := torusRCConfigurationEquiv hN hM hN4 hM4
  have hmem (A : RCConfig N M) (e : Fin N × Fin M) : f e ∈ g A ↔ A e = true := mem_torusRCConfigurationEquiv ..
  have himage : g '' {A | ∀ e ∈ s, A e = true} = {C | s.map f.toEmbedding ⊆ C} := by
    ext C
    constructor
    · rintro ⟨A,hA,rfl⟩ e he
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp he
      exact (hmem A v).mpr (hA v hv)
    · intro hC
      refine ⟨g.symm C,?_,g.apply_symm_apply C⟩
      intro e he
      apply (hmem (g.symm C) e).mp
      simpa using hC (Finset.mem_map.mpr ⟨e,he,rfl⟩)
  rw [torusRCProbability_eq_fk_image hN hM hN4 hM4 q, himage]
  simpa [MeasureTheory.Measure.real] using fk_allOpen_probability_ge (fullDiamondGraph hN hM)
    (torusRCBridgeParameters q) (FK.BoundaryCondition.free ∅) (s.map f.toEmbedding)

/-- Prescribing open edges costs its finite-energy factor even when combined
with any increasing event. -/
theorem torusRCProbability_allOpen_inter_ge (hN : Even N) (hM : Even M)
    (hN4 : 4 ≤ N) (hM4 : 4 ≤ M) (q : Set.Ici 1)
    (s : Finset (Fin N × Fin M)) (E : Set (RCConfig N M))
    (hE : ∀ ⦃A B⦄, A ≤ B → A ∈ E → B ∈ E) :
    fkOpenEnergy (torusRCBridgeParameters q) ^ s.card * torusRCProbability hN hM q E ≤
      torusRCProbability hN hM q ({A | ∀ e ∈ s, A e = true} ∩ E) := (mul_le_mul_of_nonneg_right
    (torusRCProbability_allOpen_ge hN hM hN4 hM4 q s)
    (torusRCProbability_nonneg hN hM q E)).trans
      (torusRCProbability_inter_ge_mul hN hM q _ E (by
        tauto) hE)

end

end PottsDiscontinuity.TorusRC
