module

public import Erdos821.P4Probe.CountingTasks
public import Erdos821.S34.Hoeffding
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Count

noncomputable section

abbrev RowFamily (s M) := Fin s → Finset (Fin M)

section
variable {s M : ℕ}

def rowsToFinset (A : RowFamily s M) : Finset (Fin s × Fin M) :=
  Finset.univ.filter (fun z => z.2 ∈ A z.1)

def finsetToRows (S : Finset (Fin s × Fin M)) : RowFamily s M :=
  fun i => Finset.univ.filter (fun a => (i, a) ∈ S)

lemma mem_rowsToFinset (A : RowFamily s M) (z : Fin s × Fin M) :
    z ∈ rowsToFinset A ↔ z.2 ∈ A z.1 := by
  simp [rowsToFinset]

lemma rowsToFinset_finsetToRows (S : Finset (Fin s × Fin M)) :
    rowsToFinset (finsetToRows S) = S := by
  ext z
  simp [rowsToFinset, finsetToRows]

lemma sum_powerset_eq_rows
    (f : Finset (Fin s × Fin M) → ℝ) (g : RowFamily s M → ℝ)
    (hfg : ∀ S, S ⊆ (Finset.univ : Finset (Fin s × Fin M)) →
      f S = g (finsetToRows S)) :
    ∑ S ∈ (Finset.univ : Finset (Fin s × Fin M)).powerset, f S =
      ∑ A ∈ (Finset.univ : Finset (RowFamily s M)), g A := by
  classical
  apply Finset.sum_bij (fun S _ => finsetToRows S)
  · grind
  · grind [rowsToFinset_finsetToRows]
  · intro A hA
    refine ⟨rowsToFinset A, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    funext i
    ext a
    simp [finsetToRows, rowsToFinset]
  grind

end

noncomputable def permFinsetOfCardEq {M : ℕ} (A B : Finset (Fin M))
    (h : A.card = B.card) : Equiv.Perm (Fin M) := by
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  exact Equiv.extendSubtype e

lemma map_permFinsetOfCardEq {M } (A B : Finset (Fin M))
    (h : A.card = B.card) :
    A.map (permFinsetOfCardEq A B h).toEmbedding = B := by
  classical
  unfold permFinsetOfCardEq
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  ext x
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact Equiv.extendSubtype_mem e a ha
  · intro hx
    let a : A := e.symm ⟨x, hx⟩
    refine ⟨a, a.2, ?_⟩
    change Equiv.extendSubtype e a = x
    rw [Equiv.extendSubtype_apply_of_mem]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

section
variable {s M : ℕ}

lemma rowsToFinset_map (A)
    (π) :
    (rowsToFinset A).map
        (Erdos821.P4Probe.rowPermutation s M π).toEmbedding =
      rowsToFinset (fun i => (A i).map (π i).toEmbedding) := by
  classical
  ext z
  simp only [Finset.mem_map, mem_rowsToFinset,
    Erdos821.P4Probe.rowPermutation]
  constructor
  · rintro ⟨⟨i, a⟩, ha, hz⟩
    cases z with
    | mk j b =>
      rcases hz with ⟨rfl, rfl⟩
      change ∃ a' ∈ A i, (π i).toEmbedding a' = π i a
      exact ⟨a, ha, rfl⟩
  · intro hb
    rcases hb with ⟨a, ha, hz⟩
    refine ⟨(z.1, a), ?_, ?_⟩
    · grind
    · apply Prod.ext
      · rfl
      · exact hz

lemma energy_eq_of_rowCard_eq
    (E : Finset (Fin s × Fin M) → ℝ)
    (hinv : ∀ (π : Fin s → Equiv.Perm (Fin M)) S,
      E (S.map (Erdos821.P4Probe.rowPermutation s M π).toEmbedding) = E S)
    (A B : RowFamily s M) (hcard : ∀ i, (A i).card = (B i).card) :
    E (rowsToFinset A) = E (rowsToFinset B) := by
  let π : Fin s → Equiv.Perm (Fin M) := fun i =>
    permFinsetOfCardEq (A i) (B i) (hcard i)
  calc
    _ =
        _ :=
            (hinv π _).symm
    _ = _ := by
      rw [rowsToFinset_map]
      exact congrArg E (congrArg rowsToFinset (funext (by grind [map_permFinsetOfCardEq])))

def rowProfile (A : RowFamily s M) : Fin s → Fin (M + 1) :=
  fun i => ⟨(A i).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (A i))⟩

end

abbrev FullFiber {s M } (k) :=
  {A : RowFamily s M // rowProfile A = k}

section
variable {s M : ℕ} (k : Fin s → Fin (M + 1))

noncomputable def fullFiberEquiv :
    FullFiber k ≃ ∀ i, {A : Finset (Fin M) //
      A ∈ (Finset.univ : Finset (Fin M)).powersetCard (k i).val} where
  toFun A i := ⟨A.val i, by
    have hcard := congrArg Fin.val (congrFun A.property i)
    change (A.val i).card = (k i).val at hcard
    grind
  ⟩
  invFun B := ⟨fun i => (B i).val, by
    funext i
    apply Fin.ext
    exact (Finset.mem_powersetCard.mp (B i).property).2
  ⟩
  left_inv A := by
    simp
  right_inv B := by
    simp

lemma card_fullFiber :
    Fintype.card (FullFiber k) = ∏ i, Nat.choose M (k i).val := by
  rw [Fintype.card_congr (fullFiberEquiv k)]
  simp [Fintype.card_pi]

end

def allowedCoords (J ell : ℕ) : Finset (Fin (J + ell)) :=
  (Finset.univ : Finset (Fin J)).map (Fin.castLEEmb (by omega))

def probeCoords (m J ell : ℕ) : Finset (Fin (J + ell)) :=
  Finset.univ.filter (fun a => a.val < m)

def probePoints {s J ell } (block : Finset (Fin s)) (m : ℕ) :
    Finset (Fin s × Fin (J + ell)) :=
  Finset.univ.filter (fun z => z.1 ∈ block ∧ z.2.val < m)

def tailPoints {s ell } (J) : Finset (Fin s × Fin (J + ell)) :=
  Finset.univ.filter (fun z => J ≤ z.2.val)

section
variable {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)

def rowChoices
    (i) (j)  :=
  ((Finset.univ : Finset (Fin (J + ell))).powersetCard j).filter
    (fun A => A ⊆ allowedCoords J ell ∧ (i ∈ block → probeCoords m J ell ⊆ A))

def selectedRows
    (A : RowFamily s (J + ell))  :=
  ∀ i, A i ⊆ allowedCoords J ell ∧ (i ∈ block → probeCoords m J ell ⊆ A i)

end

lemma mem_allowedCoords {J ell } (a) :
    a ∈ allowedCoords J ell ↔ a.val < J := by
  constructor
  · intro ha
    rcases Finset.mem_map.mp ha with ⟨b, _, hb⟩
    have : b.val = a.val := by simpa [Fin.castLEEmb_apply] using congrArg Fin.val hb
    omega
  · intro ha
    refine Finset.mem_map.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    rfl

lemma card_allowedCoords (J ell) : (allowedCoords J ell).card = J := by
  simp [allowedCoords]

lemma mem_probeCoords {m J ell } (a) :
    a ∈ probeCoords m J ell ↔ a.val < m := by
  simp [probeCoords]

lemma selectedRows_iff {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)
    (S : Finset (Fin s × Fin (J + ell))) :
    probePoints block m ⊆ S ∧ Disjoint (tailPoints J) S ↔
      selectedRows block m (finsetToRows S) := by
  classical
  constructor
  · rintro ⟨hprobe, htail⟩ i
    constructor
    · intro a ha
      rw [mem_allowedCoords]
      by_contra hlt
      apply (Finset.disjoint_right.mp htail) (by simpa [finsetToRows] using ha)
      simpa [tailPoints] using Nat.le_of_not_gt hlt
    · intro hi a ha
      have hS := hprobe (show (i, a) ∈ probePoints block m by simp [probePoints, hi, show a.val < m by grind [mem_probeCoords]])
      simpa [finsetToRows] using hS
  · intro h
    constructor
    · intro z hz
      rcases z with ⟨i, a⟩
      have hz' := Finset.mem_filter.mp hz
      simpa [finsetToRows] using ((h i).2 hz'.2.1) (by
              rw [mem_probeCoords]
              exact hz'.2.2)
    · apply Finset.disjoint_right.mpr
      intro z hzS hzT
      rcases z with ⟨i, a⟩
      have ha := (h i).1 (by simpa [finsetToRows] using hzS)
      rw [mem_allowedCoords] at ha
      have hJ : J ≤ a.val := by simpa [tailPoints] using hzT
      omega

lemma card_probeCoords {m J ell } (hm : m ≤ J + ell) :
    (probeCoords m J ell).card = m := by
  rw [show probeCoords m J ell = (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) by
      ext a
      rw [mem_probeCoords, Finset.mem_map]
      constructor
      · intro ha
        refine ⟨⟨a.val, ha⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        rfl
      · rintro ⟨b, _, hb⟩
        have hval : b.val = a.val := by
          simpa [Fin.castLEEmb_apply] using congrArg Fin.val hb
        omega]
  simp

section
variable {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ)

section
variable (i : Fin s) (j : ℕ) (hi : i ∈ block)
include hi

lemma rowChoices_eq_block :
    rowChoices block m i j =
      ((allowedCoords J ell).powersetCard j).filter
        (fun A => probeCoords m J ell ⊆ A) := by
  ext A
  simp [rowChoices, Finset.mem_filter, Finset.mem_powersetCard, hi,
    and_comm, and_assoc]

lemma card_rowChoices_block (hmJ : m ≤ J)
    (hmj : m ≤ j) :
    (rowChoices (s := s) (J := J) (ell := ell) block m i j).card =
      Nat.choose (J - m) (j - m) := by
  rw [rowChoices_eq_block block m i j hi, Finset.card_filter_powersetCard_subset
    (probeCoords m J ell) (allowedCoords J ell) j
    (by grind [mem_probeCoords, mem_allowedCoords]) (by
      grind [card_probeCoords])]
  grind [card_allowedCoords, card_probeCoords]

end

lemma rowChoices_card_le
    (hm : 1 ≤ m) (he : 1 ≤ ell) (hmJ : m ≤ J)
    (hM : (m + ell) * (m + ell - 1) ≤ J + ell)
    (i) (j) (hj : j ≤ J + ell) :
    (rowChoices (s := s) (J := J) (ell := ell) block m i j).card ≤
      (if i ∈ block then 2 * ell ^ ell / (m : ℝ) ^ ell else 1) *
        Nat.choose (J + ell) j := by
  classical
  by_cases hi : i ∈ block
  · simp only [ite_eq_left hi]
    by_cases hmj : m ≤ j
    · by_cases hjJ : j ≤ J
      · rw [card_rowChoices_block   
          block m i j hi hmJ hmj]
        have hf := Erdos821.S34.Proofs.hoeffding_fraction
          (J + ell) m ell j (by omega) hmj (by omega)
        rw [show J + ell - m - ell = J - m by omega] at hf
        exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))).mp (hf.trans_le (Erdos821.S34.Proofs.hoeffding_fraction_bound
              (J + ell) m ell j hm he hM (by omega)))
      · rw [card_rowChoices_block   
          block m i j hi hmJ hmj]
        simp [show Nat.choose (J - m) (j - m) = 0 by
            apply Nat.choose_eq_zero_of_lt
            omega]
        positivity
    · rw [show (rowChoices (s := s) (J := J) (ell := ell) block m i j).card = 0 by
        rw [rowChoices_eq_block block m i j hi]
        apply Finset.card_eq_zero.mpr
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨A, hA⟩
        have hparts := Finset.mem_filter.mp hA
        have hcard := (Finset.mem_powersetCard.mp hparts.1).2
        have hle := Finset.card_le_card hparts.2
        rw [card_probeCoords (by omega)] at hle
        omega]
      simpa using mul_nonneg (div_nonneg (by positivity) (by positivity)) (by positivity)
  · simp only [ite_eq_right hi, one_mul]
    rw [show rowChoices block m i j = (allowedCoords J ell).powersetCard j by
        ext A
        simp [rowChoices, Finset.mem_filter, Finset.mem_powersetCard, hi,
          and_comm]]
    have hcard := Finset.card_le_card (show (allowedCoords J ell).powersetCard j ⊆ Finset.univ.powersetCard j by simp)
    exact_mod_cast by simpa [Finset.card_powersetCard, card_allowedCoords] using hcard

end

abbrev SelectedFiber {s J ell } (block) (m)
    (k) :=
  {A : RowFamily s (J + ell) // rowProfile A = k ∧ selectedRows block m A}

section
variable {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ) (k : Fin s → Fin (J + ell + 1))

noncomputable def selectedFiberEquiv :
    SelectedFiber block m k ≃ ∀ i, {A : Finset (Fin (J + ell)) //
      A ∈ rowChoices block m i (k i).val} where
  toFun A i := ⟨A.val i, by
    have hcard := congrArg Fin.val (congrFun A.property.1 i)
    change (A.val i).card = (k i).val at hcard
    simp only [rowChoices, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hcard⟩, A.property.2 i⟩
  ⟩
  invFun B := ⟨fun i => (B i).val, by
    constructor
    · funext i
      apply Fin.ext
      exact (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp (B i).property).1).2
    · intro i
      exact (Finset.mem_filter.mp (B i).property).2
  ⟩
  left_inv A := by
    simp
  right_inv B := by
    simp

lemma card_selectedFiber :
    Fintype.card (SelectedFiber block m k) =
      ∏ i, (rowChoices (s := s) (J := J) (ell := ell) block m i (k i).val).card := by
  rw [Fintype.card_congr (selectedFiberEquiv block m k)]
  simp [Fintype.card_pi, Fintype.card_coe]

end

section
variable {s M : ℕ} (k : Fin s → Fin (M + 1))

def canonicalRows : RowFamily s M :=
  fun i => (Finset.univ : Finset (Fin (k i).val)).map
    (Fin.castLEEmb (by omega : (k i).val ≤ M))

lemma canonicalRows_card (i) :
    (canonicalRows k i).card = (k i).val := by
  simp [canonicalRows]

def profileFinset  :=
  Finset.univ.filter (fun A => rowProfile A = k)

end

def selectedProfileFinset {s J ell } (block) (m)
    (k : Fin s → Fin (J + ell + 1))  :=
  Finset.univ.filter (fun A => rowProfile A = k ∧ selectedRows block m A)

section
variable {s M : ℕ} (k : Fin s → Fin (M + 1))

noncomputable def fullFiberFinsetEquiv :
    FullFiber k ≃ ↥(profileFinset k) where
  toFun A := ⟨A.val, by simp [profileFinset, A.property]⟩
  invFun A := ⟨A.val, by simpa [profileFinset] using A.property⟩
  left_inv A := by simp
  right_inv A := by simp

lemma card_profileFinset :
    (profileFinset k).card = Fintype.card (FullFiber k) := by
  calc
    _ = _ := by simp
    _ = _ :=
      (Fintype.card_congr (fullFiberFinsetEquiv k)).symm

end

section
variable {s J ell : ℕ} (block : Finset (Fin s)) (m : ℕ) (k : Fin s → Fin (J + ell + 1))

noncomputable def selectedFiberFinsetEquiv :
    SelectedFiber block m k ≃ ↥(selectedProfileFinset block m k) where
  toFun A := ⟨A.val, by simp [selectedProfileFinset, A.property]⟩
  invFun A := ⟨A.val, by simpa [selectedProfileFinset] using A.property⟩
  left_inv A := by simp
  right_inv A := by simp

lemma card_selectedProfileFinset :
    (selectedProfileFinset block m k).card =
      Fintype.card (SelectedFiber block m k) := by
  calc
    _ =
        _ := by simp
    _ = _ :=
      (Fintype.card_congr (selectedFiberFinsetEquiv block m k)).symm

lemma selectedProfileFinset_eq_filter :
    selectedProfileFinset block m k =
      (profileFinset k).filter (selectedRows block m) := by
  ext A
  simp [selectedProfileFinset, profileFinset, and_comm]

end

lemma sum_eq_profileFibers {s M } (f : RowFamily s M → ℝ) :
    ∑ A ∈ (Finset.univ : Finset (RowFamily s M)), f A =
      ∑ k : Fin s → Fin (M + 1), ∑ A ∈ profileFinset k, f A := by
  classical
  simpa [profileFinset] using (Finset.sum_fiberwise
        (s := Finset.univ) (g := rowProfile) (f := f)).symm

end

end Erdos821.P4Count

theorem Erdos821.P4Probe.ProbeCountingTask_proof :
    Erdos821.P4Probe.ProbeCountingTask := by
  classical
  intro s J ell m block E hm he hmJ hM hnonneg hinv
  change
    (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset,
      if Erdos821.P4Count.probePoints block m ⊆ S ∧
          Disjoint (Erdos821.P4Count.tailPoints J) S then E S else 0) ≤
      (2 * ell ^ ell / m ^ ell) ^ block.card *
        ∑ S ∈ Finset.univ.powerset, E S
  have hleft :
      (∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset,
        if Erdos821.P4Count.probePoints block m ⊆ S ∧
            Disjoint (Erdos821.P4Count.tailPoints J) S then E S else 0) =
        ∑ A ∈ (Finset.univ : Finset
            (Erdos821.P4Count.RowFamily s (J + ell))),
          if Erdos821.P4Count.selectedRows block m A then
            E (Erdos821.P4Count.rowsToFinset A) else 0 := by
    grind [Erdos821.P4Count.sum_powerset_eq_rows, Erdos821.P4Count.rowsToFinset_finsetToRows, Erdos821.P4Count.selectedRows_iff]
  have htotal :
      ∑ S ∈ (Finset.univ : Finset (Fin s × Fin (J + ell))).powerset, E S =
        ∑ A ∈ (Finset.univ : Finset
            (Erdos821.P4Count.RowFamily s (J + ell))),
          E (Erdos821.P4Count.rowsToFinset A) := by
    apply Erdos821.P4Count.sum_powerset_eq_rows
    intro S hS
    exact congrArg E
      (Erdos821.P4Count.rowsToFinset_finsetToRows S).symm
  have hfamily :
      (∑ A ∈ Finset.univ,
        if Erdos821.P4Count.selectedRows block m A then
          E (Erdos821.P4Count.rowsToFinset A) else 0) ≤
        (2 * ell ^ ell / m ^ ell) ^ block.card *
          ∑ A ∈ (Finset.univ : Finset
              (Erdos821.P4Count.RowFamily s (J + ell))),
            E (Erdos821.P4Count.rowsToFinset A) := by
    let fsel : Erdos821.P4Count.RowFamily s (J + ell) → ℝ := fun A =>
      if Erdos821.P4Count.selectedRows block m A then
        E (Erdos821.P4Count.rowsToFinset A) else 0
    let ftotal : Erdos821.P4Count.RowFamily s (J + ell) → ℝ := fun A =>
      E (Erdos821.P4Count.rowsToFinset A)
    change ∑ A ∈ Finset.univ, fsel A ≤
        (2 * ell ^ ell / m ^ ell) ^ block.card *
          ∑ A ∈ Finset.univ, ftotal A
    calc
      _ =
        _ :=
            Erdos821.P4Count.sum_eq_profileFibers fsel
      _ ≤
        _ := by
              apply Finset.sum_le_sum
              intro k hk
              simpa [fsel, ftotal] using
                show (∑ A ∈ Erdos821.P4Count.profileFinset k, if Erdos821.P4Count.selectedRows block m A then E (Erdos821.P4Count.rowsToFinset A) else 0) ≤ (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card * ∑ A ∈ Erdos821.P4Count.profileFinset k, E (Erdos821.P4Count.rowsToFinset A) by
                    let e : ℝ := E (Erdos821.P4Count.rowsToFinset (Erdos821.P4Count.canonicalRows k))
                    rw [show (∑ A ∈ Erdos821.P4Count.profileFinset k, if Erdos821.P4Count.selectedRows block m A then E (Erdos821.P4Count.rowsToFinset A) else 0) = (Erdos821.P4Count.selectedProfileFinset block m k).card • E (Erdos821.P4Count.rowsToFinset (Erdos821.P4Count.canonicalRows k)) by
                        calc
                          _ =
                              _ :=
                                (Finset.sum_filter (s := Erdos821.P4Count.profileFinset k)
                                  (p := Erdos821.P4Count.selectedRows block m) (f := fun A => E _)).symm
                          _ = ∑ A ∈ Erdos821.P4Count.selectedProfileFinset block m k, E _ := by
                            rw [Erdos821.P4Count.selectedProfileFinset_eq_filter]
                          _ = _ := by
                            apply Finset.sum_eq_card_nsmul
                            intro A hA
                            apply Erdos821.P4Count.energy_eq_of_rowCard_eq E hinv A _
                            intro i
                            have hcard := congrArg Fin.val (congrFun ((Finset.mem_filter.mp hA).2.1) i)
                            rwa [Erdos821.P4Count.canonicalRows_card], show ∑ A ∈ Erdos821.P4Count.profileFinset k, E (Erdos821.P4Count.rowsToFinset A) = (Erdos821.P4Count.profileFinset k).card • E (Erdos821.P4Count.rowsToFinset (Erdos821.P4Count.canonicalRows k)) by
                        apply Finset.sum_eq_card_nsmul
                        intro A hA
                        apply Erdos821.P4Count.energy_eq_of_rowCard_eq E hinv A _
                        intro i
                        have hcard := congrArg Fin.val (congrFun ((Finset.mem_filter.mp hA).2) i)
                        rwa [Erdos821.P4Count.canonicalRows_card]]
                    simp only [nsmul_eq_mul]
                    calc
                      _ =
                          _ := rfl
                      _ ≤ _ :=
                          mul_le_mul_of_nonneg_right (show ((Erdos821.P4Count.selectedProfileFinset block m k).card : ℝ) ≤ (2 * ell ^ ell / m ^ ell) ^ block.card * ((Erdos821.P4Count.profileFinset k).card : ℝ) by
                              simpa [Erdos821.P4Count.card_selectedProfileFinset, Erdos821.P4Count.card_profileFinset] using
                                show (Fintype.card (Erdos821.P4Count.SelectedFiber block m k) : ℝ) ≤ (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card * (Fintype.card (Erdos821.P4Count.FullFiber k) : ℝ) by
                                    classical
                                    let β : ℝ := 2 * ell ^ ell / m ^ ell
                                    have hprod :
                                        (∏ i : Fin s, (Erdos821.P4Count.rowChoices (s := s) (J := J) (ell := ell)
                                            block m i (k i).val).card : ℝ) ≤
                                          ∏ i : Fin s,
                                            (if i ∈ block then β else 1) *
                                              (Nat.choose (J + ell) (k i).val : ℝ) := by
                                      apply Finset.prod_le_prod₀
                                      · simp
                                      grind [Erdos821.P4Count.rowChoices_card_le]
                                    have hsplit :
                                        ∏ i : Fin s,
                                          (if i ∈ block then β else 1) * Nat.choose (J + ell) (k i).val =
                                          (∏ i : Fin s, if i ∈ block then β else 1) *
                                            ∏ i : Fin s, (Nat.choose (J + ell) (k i).val : ℝ) :=
                                      Finset.prod_mul_distrib
                                    have hfactor :
                                        (∏ i : Fin s, if i ∈ block then β else 1) = β ^ block.card := by
                                      simp
                                    have hsel :
                                        Fintype.card (Erdos821.P4Count.SelectedFiber block m k) =
                                          ∏ i : Fin s,
                                            ((Erdos821.P4Count.rowChoices (s := s) (J := J) (ell := ell)
                                              block m i (k i).val).card : ℝ) := by
                                      rw [Erdos821.P4Count.card_selectedFiber]
                                      simp
                                    have hfull :
                                        Fintype.card (Erdos821.P4Count.FullFiber k) =
                                          ∏ i : Fin s, (Nat.choose (J + ell) (k i).val : ℝ) := by
                                      rw [Erdos821.P4Count.card_fullFiber]
                                      simp
                                    grind) (by grind)
                      _ = _ := by ring
      _ = (2 * ell ^ ell / m ^ ell) ^ block.card *
          ∑ k : Fin s → Fin (J + ell + 1),
            ∑ A ∈ Erdos821.P4Count.profileFinset k, ftotal A := by
              rw [Finset.mul_sum]
      _ = (2 * ell ^ ell / m ^ ell) ^ block.card *
          ∑ A ∈ (Finset.univ : Finset
              (Erdos821.P4Count.RowFamily s (J + ell))), ftotal A := by
              rw [← Erdos821.P4Count.sum_eq_profileFibers ftotal]
  grind
