module

public import Erdos821.S2.SpanSumTask
public import Erdos821.Leaves.OrphanExp

public section

namespace Erdos821.P3Sum

/-- Replace an optional distinguished endpoint by a canonical finite endpoint,
provided the duplicate optional endpoint contributes zero. -/
theorem option_sum_recode {α } [Fintype α] [DecidableEq α]
    (a) (f : Option α → ℝ) (hz : f (some a) = 0) :
    ∑ x : Option α, f x = ∑ x : α, f (if x = a then none else some x) := by
  classical
  have hleft :
      ∑ x ∈ Finset.univ.erase a, f (some x) + f (some a) =
        ∑ x : α, f (some x) :=
    by simp
  have hright :
      ∑ x : α, f (if x = a then none else some x) =
        ∑ x ∈ Finset.univ.erase a, f (some x) + f none := by
    calc
      _ = _ :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ a)).symm
      _ = _ := by
        congr 1
        · apply Finset.sum_congr rfl
          grind
        · simp
  rw [Fintype.sum_option]
  grind

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m) (Q : ResiduePath A n) (g : P.BigGroup) (p : P.Prime g.val) (hbase : baselinePrime F n p.val ≠ 0)
include hbase

/-- The absent-prime case is the orphan expansion with its constant part
collected into the baseline. -/
theorem inactive_span_sum
    (hactive : Q.activeVisits g p = ∅) :
    ∑ span : PrimeSpan n, Q.spanWeight g p span =
      (baselinePrime F n p.val)⁻¹ *
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i)) (Q.activeVisits g p) := by
  classical
  let η : Fin (n + 1) → ℝ := fun i => eta F n i
  let h : Fin (n + 1) → ZMod p.val := fun i => (Q.offset i : ZMod p.val)
  let B : ℝ := baselinePrime F n p.val
  let C : ℝ := ((p.val : ℝ) * B)⁻¹
  let pairSum : ℝ :=
    ∑ birth : Fin (n + 1), ∑ stop ∈ Finset.univ.filter (fun stop : Fin (n + 1) => birth < stop),
      η birth * η stop * (if h birth = h stop then 1 else 0) *
        ∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => birth < t ∧ t < stop),
          (1 - η t * if h t = h birth then 1 else 0)
  let pairTerm : Fin (n + 1) → Fin (n + 1) → ℝ := fun birth stop =>
    if birth < stop ∧ h birth = h stop then
      C * η birth * η stop *
        ∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => birth < t ∧ t < stop),
          (1 - η t * if h t = h birth then 1 else 0)
    else 0
  have hcast (i j : Fin (n + 1)) :
      ((Q.offset i - Q.offset j : ℤ) : ZMod p.val) = 0 ↔ h i = h j := by
    grind
  have hvalid (birth stop : Fin (n + 1)) :
      Q.spanValid g p (some (birth, stop)) ↔ birth < stop ∧ h birth = h stop := by
    unfold ResiduePath.spanValid
    grind
  have hpcast : (p.val : ℝ) ≠ 0 := by
    exact_mod_cast NeZero.ne p.val
  have hweight (birth stop : Fin (n + 1)) :
      Q.spanWeight g p (some (birth, stop)) = pairTerm birth stop := by
    by_cases hpairs : birth < stop ∧ h birth = h stop
    · rw [ResiduePath.spanWeight, ite_eq_left ((hvalid birth stop).2 hpairs)]
      simp_rw [hcast]
      rw [hactive]
      have hfilter :
          Finset.univ.filter (fun t : Fin (n + 1) =>
            birth < t ∧ t < stop ∧ t ∉ (∅ : Finset (Fin (n + 1)))) =
          Finset.univ.filter (fun t : Fin (n + 1) => birth < t ∧ t < stop) := by
        ext t
        simp
      grind
    · rw [ResiduePath.spanWeight, ite_eq_right (fun hv => hpairs ((hvalid birth stop).1 hv))]
      grind
  have hspan :
      ∑ span : PrimeSpan n, Q.spanWeight g p span =
        1 + C * pairSum := by
    rw [Fintype.sum_option, show Q.spanWeight g p none = 1 by simp [ResiduePath.spanWeight, hactive], Fintype.sum_prod_type]
    simp_rw [hweight]
    have hinner (birth : Fin (n + 1)) :
        ∑ stop : Fin (n + 1), pairTerm birth stop =
          C * ∑ stop ∈ Finset.univ.filter (fun stop => birth < stop),
            η birth * η stop * (if h birth = h stop then 1 else 0) *
              ∏ t ∈ Finset.univ.filter (fun t => birth < t ∧ t < stop),
                (1 - η t * if h t = h birth then 1 else 0) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro stop _
      by_cases hlt : birth < stop
      · by_cases heq : h birth = h stop
        · grind
        grind
      grind
    rw [show ∑ birth : Fin (n + 1), ∑ stop : Fin (n + 1), pairTerm birth stop = ∑ birth : Fin (n + 1), C * ∑ stop ∈ Finset.univ.filter (fun stop : Fin (n + 1) => birth < stop), η birth * η stop * (if h birth = h stop then 1 else 0) * ∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => birth < t ∧ t < stop), (1 - η t * if h t = h birth then 1 else 0) by
        apply Finset.sum_congr rfl
        intro birth _
        exact hinner birth, Finset.mul_sum]
  have hbase_formula : B = 1 - (p.val : ℝ)⁻¹ * ∑ i : Fin (n + 1), η i := by
    rfl
  have hexp := show (p.val : ℝ)⁻¹ * ∑ r : ZMod p.val, ∏ i, (1 - η i * if r + h i = 0 then 1 else 0) = 1 - (p.val : ℝ)⁻¹ * ∑ i, η i + (p.val : ℝ)⁻¹ * ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j < i), η j * η i * (if h j = h i then 1 else 0) * ∏ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => j < t ∧ t < i), (1 - η t * if h t = h j then 1 else 0) by
      have hfin : ∀ r : ZMod p.val,
          ∏ i, (1 - η i * if r + h i = 0 then (1:ℝ) else 0)
          = 1 - ∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0) +
            ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
              η j * (if r + h j = 0 then (1:ℝ) else 0) *
              (η i * if r + h i = 0 then (1:ℝ) else 0) *
              ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
                (1 - η t * if r + h t = 0 then (1:ℝ) else 0) := by
        grind [Erdos821.GraphLemmas.fin_orphan]
      have hsum : ∑ r : ZMod p.val, ∏ i, (1 - η i * if r + h i = 0 then (1:ℝ) else 0)
          = ∑ _r : ZMod p.val, (1:ℝ) - ∑ r : ZMod p.val, ∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0) +
            (∑ r : ZMod p.val, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
              (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
              (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
              ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
                (1 - η t * (if r + h t = 0 then (1:ℝ) else 0))) := by
        calc (∑ r : ZMod p.val, ∏ i, (1 - η i * (if r + h i = 0 then (1:ℝ) else 0)))
            = ∑ r : ZMod p.val, (1 - (∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
              (∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
                (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
                (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
                ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
                  (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)))) := by
              apply Finset.sum_congr rfl
              intro r _
              exact hfin r
          _ = ((∑ _r : ZMod p.val, (1:ℝ)) - (∑ r : ZMod p.val, ∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
              (∑ r : ZMod p.val, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
                (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
                (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
                ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
                  (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)))) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hDrew : (∑ r : ZMod p.val, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
              (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
              (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
              ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
                (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)))
          = (∑ r : ZMod p.val, ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i => j < i),
            η j * η i *
              (((if r + h j = 0 then (1:ℝ) else 0) * (if r + h i = 0 then (1:ℝ) else 0) *
              ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
                (1 - η t * (if r + h t = 0 then (1:ℝ) else 0))))) := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        grind
      have hS := show (∑ r : ZMod p.val, ∑ i : Fin (n + 1), η i * (if r + h i = 0 then (1:ℝ) else 0)) = ∑ i : Fin (n + 1), η i by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum]
          have h1 : (∑ r : ZMod p.val, (if r + h i = 0 then (1:ℝ) else 0)) = 1 := by
            rw [Finset.sum_eq_single (-h i)]
            · simp
            · grind
            · simp
          grind
      have hD := show (∑ r : ZMod p.val, ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i => j < i), η j * η i * (((if r + h j = 0 then (1:ℝ) else 0) * (if r + h i = 0 then (1:ℝ) else 0) * ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i), (1 - η t * (if r + h t = 0 then (1:ℝ) else 0))))) = ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i => j < i), η j * η i * (((if h j = h i then (1:ℝ) else 0) * ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i), (1 - η t * (if h t = h j then (1:ℝ) else 0)))) by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
          congr 1
          by_cases heq : h j = h i
          · rw [ite_eq_left heq, one_mul, Finset.sum_eq_single (-h i)]
            · grind
            · grind
            · simp
          · rw [ite_eq_right heq, zero_mul]
            apply Finset.sum_eq_zero
            grind
      calc ((p.val : ℝ)⁻¹ * ∑ r : ZMod p.val, ∏ i, (1 - η i * if r + h i = 0 then 1 else 0))
          = (p.val:ℝ)⁻¹ * ((∑ _r : ZMod p.val, (1:ℝ)) - (∑ r : ZMod p.val, ∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
            (∑ r : ZMod p.val, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
              (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
              (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
              ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
                (1 - η t * (if r + h t = 0 then (1:ℝ) else 0)))) := by
            grind
        _ = ((p.val:ℝ)⁻¹ * ∑ _r : ZMod p.val, (1:ℝ)) - (p.val:ℝ)⁻¹ * (∑ r : ZMod p.val, ∑ i, η i * (if r + h i = 0 then (1:ℝ) else 0)) +
            (p.val:ℝ)⁻¹ * (∑ r : ZMod p.val, ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
              (η j * (if r + h j = 0 then (1:ℝ) else 0)) *
              (η i * (if r + h i = 0 then (1:ℝ) else 0)) *
              ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i),
                (1 - η t * (if r + h t = 0 then (1:ℝ) else 0))) := by
            ring
        _ = _ := by
            rw [(show ((p.val : ℝ)⁻¹ * ∑ _r : ZMod p.val, (1 : ℝ)) = 1 by simp), hS, hDrew, hD]
            ring_nf
  have hexpectation :
      onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i)) (Q.activeVisits g p) =
        B + (p.val : ℝ)⁻¹ * pairSum := by
    have hraw :
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i)) (Q.activeVisits g p) =
        (p.val : ℝ)⁻¹ * ∑ r : ZMod p.val, ∏ i : Fin (n + 1),
          (1 - η i * if r + h i = 0 then 1 else 0) := by
      simp [onePrimeExpectation, hactive, η, h]
    grind
  grind

/-- Reindex the active prime's valid lifespans by their optional ghost endpoints. -/
theorem active_span_sum_formula
    (hnonempty : Q.activeVisits g p ≠ ∅) :
    ∑ span : PrimeSpan n, Q.spanWeight g p span =
      (baselinePrime F n p.val)⁻¹ *
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i)) (Q.activeVisits g p) := by
  classical
  let η : Fin (n + 1) → ℝ := eta F n
  let h : Fin (n + 1) → ZMod p.val := fun i => (Q.offset i : ZMod p.val)
  let active : Finset (Fin (n + 1)) := Q.activeVisits g p
  have hne := Finset.nonempty_iff_ne_empty.mpr hnonempty
  let a : Fin (n + 1) := active.min' hne
  let z : Fin (n + 1) := active.max' hne
  have ha : a ∈ active := Finset.min'_mem active hne
  have hz : z ∈ active := Finset.max'_mem active hne
  have hfirst : ∀ i ∈ active, a ≤ i := by
    intro i hi
    exact Finset.min'_le active i hi
  have hlast : ∀ i ∈ active, i ≤ z := by
    intro i hi
    exact Finset.le_max' active i hi
  have haz : a ≤ z := Finset.min'_le_max' active hne
  let B : ℝ := baselinePrime F n p.val
  let f : Fin (n + 1) → ℝ := fun i => η i * if h i = h a then 1 else 0
  let birthCode : Fin (n + 1) → Option (Fin (n + 1)) :=
    fun birth => if birth = a then none else some birth
  let stopCode : Fin (n + 1) → Option (Fin (n + 1)) :=
    fun stop => if stop = z then none else some stop
  let T : Option (Fin (n + 1)) → Option (Fin (n + 1)) → ℝ :=
    activeSpanTerm p.val (n + 1) η h active a z
  have hcast (i j : Fin (n + 1)) :
      ((Q.offset i - Q.offset j : ℤ) : ZMod p.val) = 0 ↔ h i = h j := by
    grind
  have hcastZ (i j : Fin (n + 1)) :
      (Q.offset i : ZMod p.val) - (Q.offset j : ZMod p.val) = 0 ↔ h i = h j := by
    grind
  have hfilterEmpty (x : Fin (n + 1)) :
      Finset.univ.filter (fun i : Fin (n + 1) => x < i ∧ i < x) = ∅ := by
    grind
  have hprefixSome (birth : Fin (n + 1)) (hlt : birth < a) :
      prefixChoice a f (some birth) =
        -f birth * ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => birth < i ∧ i < a),
          (1 - f i) := by
    simp [prefixChoice, hlt]
  have hsuffixSome (stop : Fin (n + 1)) (hlt : z < stop) :
      suffixChoice z f (some stop) =
        -f stop * ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => z < i ∧ i < stop),
          (1 - f i) := by
    simp [suffixChoice, hlt]
  have hcompat_of_valid (birth stop : Fin (n + 1))
      (hv : Q.spanValid g p (some (birth, stop))) :
      (∀ i ∈ active, h i = h a) ∧ h birth = h a ∧ h stop = h a ∧
        birth ≤ a ∧ z ≤ stop := by
    rcases hv with ⟨_, _, hinside, hstop, hhit⟩
    have hbirthA : h birth = h a := by
      exact ((hcast a birth).mp (hhit a ha)).symm
    have hstopA : h stop = h a := by
      have hstopB := (hcast stop birth).mp hstop
      have hAB := (hcast a birth).mp (hhit a ha)
      exact hstopB.trans hAB.symm
    refine ⟨?_, hbirthA, hstopA, (hinside a ha).1, (hinside z hz).2⟩
    intro i hi
    have hiB := (hcast i birth).mp (hhit i hi)
    have hAB := (hcast a birth).mp (hhit a ha)
    exact hiB.trans hAB.symm
  have hprod (birth stop : Fin (n + 1))
      (hv : Q.spanValid g p (some (birth, stop))) :
      ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
        birth < i ∧ i < stop ∧ i ∉ active),
          (1 - η i * if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => birth < i ∧ i < a), (1 - f i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          a < i ∧ i < z ∧ i ∉ active), (1 - f i)) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => z < i ∧ i < stop), (1 - f i) := by
    obtain ⟨_, hbirthA, _, hba, hze⟩ := hcompat_of_valid birth stop hv
    have hfactor (i : Fin (n + 1)) :
        (1 - η i * if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0) =
          1 - f i := by
      rw [Int.cast_sub]
      simp [hcastZ i birth, hbirthA, f]
    calc
      _ = ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          birth < i ∧ i < stop ∧ i ∉ active), (1 - f i) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hfactor i
      _ = _ := by
          classical
          let pre := Finset.univ.filter (fun i => birth < i ∧ i < a)
          let mid := Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active)
          let post := Finset.univ.filter (fun i => z < i ∧ i < stop)
          let whole := Finset.univ.filter (fun i => birth < i ∧ i < stop ∧ i ∉ active)
          change ∏ i ∈ whole, (fun i => 1 - f i) i = (∏ i ∈ pre, (fun i => 1 - f i) i) * (∏ i ∈ mid, (fun i => 1 - f i) i) * ∏ i ∈ post, (fun i => 1 - f i) i
          rw [show whole = pre ∪ mid ∪ post by
              ext i
              constructor
              · grind
              grind, Finset.prod_union (by
              apply Finset.disjoint_left.mpr
              grind), Finset.prod_union (by
              apply Finset.disjoint_left.mpr
              grind)]
  have hprefix (birth stop : Fin (n + 1))
      (hv : Q.spanValid g p (some (birth, stop))) :
      prefixChoice a f (birthCode birth) =
        (if birth ∈ active then 1 else -η birth) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => birth < i ∧ i < a), (1 - f i) := by
    obtain ⟨_, hbirthA, _, hba, _⟩ := hcompat_of_valid birth stop hv
    by_cases heq : birth = a
    · subst birth
      rw [hfilterEmpty a]
      simp [birthCode, prefixChoice, ha]
    · have hlt : birth < a := lt_of_le_of_ne hba heq
      have hnot : birth ∉ active := by
        intro hi
        exact (not_lt_of_ge (hfirst birth hi)) hlt
      have hf : f birth = η birth := by simp [f, hbirthA]
      simp [birthCode, prefixChoice, heq, hlt, hnot, hf]
  have hsuffix (birth stop : Fin (n + 1))
      (hv : Q.spanValid g p (some (birth, stop))) :
      suffixChoice z f (stopCode stop) =
        (if stop ∈ active then 1 else -η stop) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => z < i ∧ i < stop), (1 - f i) := by
    obtain ⟨_, _, hstopA, _, hze⟩ := hcompat_of_valid birth stop hv
    by_cases heq : stop = z
    · subst stop
      rw [hfilterEmpty z]
      simp [stopCode, suffixChoice, hz]
    · have hlt : z < stop := by omega
      have hf : f stop = η stop := by simp [f, hstopA]
      simp [stopCode, suffixChoice, heq, hlt, show stop ∉ active by
          intro hi
          exact (not_lt_of_ge (hlast stop hi)) hlt, hf]
  have hTformula (birth stop : Fin (n + 1))
      (hall : ∀ i ∈ active, h i = h a) :
      T (birthCode birth) (stopCode stop) =
        (p.val : ℝ)⁻¹ * prefixChoice a f (birthCode birth) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
            a < i ∧ i < z ∧ i ∉ active), (1 - f i)) *
          suffixChoice z f (stopCode stop) := by
    dsimp [T, activeSpanTerm, f]
    rw [ite_eq_left hall]
  have hpcast : (p.val : ℝ) ≠ 0 := by
    exact_mod_cast NeZero.ne p.val
  have hweight (birth stop : Fin (n + 1)) :
      Q.spanWeight g p (some (birth, stop)) = B⁻¹ * T (birthCode birth) (stopCode stop) := by
    by_cases hv : Q.spanValid g p (some (birth, stop))
    · obtain ⟨hall, hbirthA, hstopA, hba, hze⟩ := hcompat_of_valid birth stop hv
      rw [ResiduePath.spanWeight, ite_eq_left hv, hprod birth stop hv]
      rw [hTformula birth stop hall, hprefix birth stop hv, hsuffix birth stop hv]
      rw [show baselinePrime F n p.val = B by rfl]
      ring
    · rw [ResiduePath.spanWeight, ite_eq_right hv]
      simp [show T (birthCode birth) (stopCode stop) = 0 by
          by_cases hall : ∀ i ∈ active, h i = h a
          · by_contra hT
            have hprefixNe : prefixChoice a f (birthCode birth) ≠ 0 := by
              intro hzero
              apply hT
              rw [hTformula birth stop hall, hzero]
              simp
            have hsuffixNe : suffixChoice z f (stopCode stop) ≠ 0 := by
              intro hzero
              apply hT
              rw [hTformula birth stop hall, hzero]
              simp
            have hba : birth ≤ a := by
              by_cases heq : birth = a
              · omega
              · by_contra hnot
                apply hprefixNe
                rw [show birthCode birth = some birth by simp [birthCode, heq]]
                simp only [prefixChoice, ite_eq_right (not_lt_of_ge (lt_of_not_ge hnot).le)]
            have hze : z ≤ stop := by
              by_cases heq : stop = z
              · omega
              · by_contra hnot
                apply hsuffixNe
                rw [show stopCode stop = some stop by simp [stopCode, heq]]
                simp only [suffixChoice, ite_eq_right (not_lt_of_ge (lt_of_not_ge hnot).le)]
            have hbirthA : h birth = h a := by
              by_cases heq : birth = a
              · simp [heq]
              · have hf : f birth ≠ 0 := by
                  intro hf
                  apply hprefixNe
                  rw [show birthCode birth = some birth by simp [birthCode, heq], hprefixSome birth (lt_of_le_of_ne hba heq), hf]
                  simp
                by_contra hneq
                apply hf
                simp [f, hneq]
            exact hv (by
                unfold ResiduePath.spanValid
                refine ⟨le_trans hba (le_trans haz hze), ?_, ?_, ?_, ?_⟩
                · intro hempty
                  exact (hnonempty hempty).elim
                · intro i hi
                  exact ⟨le_trans hba (hfirst i hi), le_trans (hlast i hi) hze⟩
                · exact (hcast stop birth).mpr ((show h stop = h a by
                    by_cases heq : stop = z
                    · subst stop
                      exact hall z hz
                    · have hf : f stop ≠ 0 := by
                        intro hf
                        apply hsuffixNe
                        rw [show stopCode stop = some stop by simp [stopCode, heq]]
                        rw [hsuffixSome stop (show z < stop by omega), hf]
                        simp
                      by_contra hneq
                      apply hf
                      simp [f, hneq]).trans hbirthA.symm)
                · intro i hi
                  exact (hcast i birth).mpr ((hall i hi).trans hbirthA.symm))
          · simp [T, activeSpanTerm, hall]]
  have hnone : Q.spanWeight g p none = 0 := by
    simp [ResiduePath.spanWeight, hnonempty]
  have hzero_birth (stop : Option (Fin (n + 1))) : T (some a) stop = 0 := by
    simp [T, activeSpanTerm, prefixChoice]
  have hzero_stop (birth : Option (Fin (n + 1))) : T birth (some z) = 0 := by
    simp [T, activeSpanTerm, suffixChoice]
  have hactiveSum :
      ∑ birth : Option (Fin (n + 1)), ∑ stop : Option (Fin (n + 1)), T birth stop =
        onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
    simpa [T, η, h, active] using
      show ∑ birth : Option (Fin (n + 1)), ∑ stop : Option (Fin (n + 1)), activeSpanTerm p.val (n + 1) η h active a z birth stop = onePrimeExpectation p.val (n + 1) η h active by
          let f (i : Fin (n + 1)) := η i * if h i = h a then 1 else 0
          let mid : ℝ := ∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (1 - f i)
          have he := show ∏ i ∈ Finset.univ.filter (fun i => i ∉ active), (1 - f i) = (1 - ∑ j ∈ Finset.univ.filter (fun j => j < a), f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i)) * (∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (1 - f i)) * (1 - ∑ j ∈ Finset.univ.filter (fun j => z < j), f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i)) by
              rw [(show (∏ i ∈ Finset.univ.filter (fun i => i ∉ active), (fun i => 1 - f i) i) = (∏ i ∈ Finset.univ.filter (fun i => i < a), (fun i => 1 - f i) i) * (∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (fun i => 1 - f i) i) * (∏ i ∈ Finset.univ.filter (fun i => z < i), (fun i => 1 - f i) i) by
                  simp only [Finset.prod_filter, ← Finset.prod_mul_distrib]
                  grind)]
              have hp : (∏ i ∈ Finset.univ.filter (fun i => i < a), (1 - f i)) =
                  1 - ∑ j ∈ Finset.univ.filter (fun j => j < a),
                    f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i) := by
                simpa only [Finset.filter_filter, and_comm] using
                  Erdos821.S2.prefix_ghost_ordered (Finset.univ.filter (fun i => i < a)) f
              have hs : (∏ i ∈ Finset.univ.filter (fun i => z < i), (1 - f i)) =
                  1 - ∑ j ∈ Finset.univ.filter (fun j => z < j),
                    f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i) := by
                simpa only [Finset.filter_filter] using
                  Finset.prod_one_sub_ordered (Finset.univ.filter (fun i => z < i)) f
              grind
          rw [(show onePrimeExpectation p.val (n + 1) η h active = (p.val : ℝ)⁻¹ * (if ∀ i ∈ active, h i = h a then ∏ i ∈ Finset.univ.filter (fun i => i ∉ active), (1 - η i * if h i = h a then 1 else 0) else 0) by
              unfold onePrimeExpectation
              congr 1
              rw [Finset.sum_eq_single (-h a)]
              · by_cases hc : ∀ i ∈ active, h i = h a
                · rw [ite_eq_left hc]
                  calc
                    _ = _ := by
                      grind
                    _ = _ := (Finset.prod_filter _ _).symm
                · rw [ite_eq_right hc]
                  obtain ⟨i, hi, he⟩ : ∃ i ∈ active, h i ≠ h a := by
                    grind
                  apply Finset.prod_eq_zero (Finset.mem_univ i)
                  grind
              · intro r _ hr
                apply Finset.prod_eq_zero (Finset.mem_univ a)
                grind
              simp)]
          by_cases hc : ∀ i ∈ active, h i = h a
          · simp only [activeSpanTerm, ite_eq_left hc]
            have hs :
                (∑ birth : Option (Fin (n + 1)), ∑ stop : Option (Fin (n + 1)),
                  (p.val : ℝ)⁻¹ * prefixChoice a f birth * mid * suffixChoice z f stop) =
                (p.val : ℝ)⁻¹ * (∑ birth : Option (Fin (n + 1)), prefixChoice a f birth) * mid *
                  (∑ stop : Option (Fin (n + 1)), suffixChoice z f stop) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
            grind [prefixChoice_sum, suffixChoice_sum]
          · simp only [activeSpanTerm, ite_eq_right hc, Finset.sum_const_zero, mul_zero]
  calc
    _ =
        B⁻¹ * ∑ birth : Option (Fin (n + 1)), ∑ stop : Option (Fin (n + 1)), T birth stop := by
      rw [Fintype.sum_option, hnone]
      simp only [zero_add]
      rw [Fintype.sum_prod_type]
      simp_rw [hweight]
      calc
        _ = _ := rfl
        _ = _ := (by
                calc
                  _ = ∑ birth : Fin (n + 1), B⁻¹ * ∑ stop : Fin (n + 1),
                      T (birthCode birth) (stopCode stop) := by
                    apply Finset.sum_congr rfl
                    intro birth _
                    rw [Finset.mul_sum]
                  _ = _ := by rw [Finset.mul_sum])
        _ = _ := congrArg (fun x => B⁻¹ * x) (show (∑ birth : Option (Fin (n + 1)), ∑ stop : Option (Fin (n + 1)), T birth stop) = ∑ birth : Fin (n + 1), ∑ stop : Fin (n + 1), T (birthCode birth) (stopCode stop) by
            calc
              _ = ∑ birth : Option (Fin (n + 1)), ∑ stop : Fin (n + 1),
                  T birth (stopCode stop) := by
                apply Finset.sum_congr rfl
                intro birth _
                exact option_sum_recode z _ (hzero_stop birth)
              _ = _ := by
                exact option_sum_recode a
                  _
                  (by simp [hzero_birth])).symm
    _ = _ := by
      rw [hactiveSum]
