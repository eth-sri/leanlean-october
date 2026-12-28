module

public import Erdos821.P3Edge.RowBound
public import Erdos821.P3Edge.ColReversal
public import Erdos821.P3Edge.ColSummable

/-! ### Invariance and factorization of `memoryMass` and `edgeDelta` -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (F : FixedData)

/-- Small-group baseline factor in `memoryMass`. -/
def smallBaseMass (P : PrimeGroups) (J)  :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ *
    ∏ g : P.SmallGroup, P.V g.val ^ (-(J + F.ell : ℕ) : ℤ)

section
variable (J n : ℕ)

lemma memoryMass_eq_of_smallPhysical
    (π) (z)
    (hphys : P.smallPhysical z.1 (P.act π z.2.1)) :
    P.memoryMass F J n z =
      smallBaseMass F P J *
        ∏ g : P.BigGroup,
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val ((P.act π z.2.1) g.val idx)) *
            P.groupMemoryMass F n g.val (z.2.2 g) := by
  unfold PrimeGroups.memoryMass smallBaseMass
  rw [ite_eq_left ((show P.smallPhysical z.1 (P.act π z.2.1) ↔ P.smallPhysical z.1 z.2.1 by
      unfold PrimeGroups.smallPhysical PrimeGroups.act
      refine forall_congr' (fun g => and_congr ?_ ?_)
      · constructor
        · intro h i j hij
          exact (π g.val).symm.injective (by
              apply h
              grind)
        · intro h i j hij
          exact (π g.val).injective (h hij)
      · constructor
        · intro h i
          have h' := h ((π g.val).symm i)
          rwa [(π g.val).apply_symm_apply] at h'
        grind).mp hphys), Finset.prod_mul_distrib, ← mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro g _
  symm
  exact Equiv.prod_comp (π g.val) (fun idx => tiltedMu F P n g.val (z.2.1 g.val idx))

lemma memoryMass_nonneg
    (hV : ∀ g, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (z) :
    0 ≤ P.memoryMass F J n z := by
  unfold PrimeGroups.memoryMass
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
      · exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ => htilted g _))
    · exact Finset.prod_nonneg (fun g _ => groupMemoryMass_nonneg F n (htilted g) (z.2.2 g))
  positivity

end

end

lemma edgeDelta_eq_of_compatible (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward) (a b : P.Labels (J + F.ell)) (u : P.Aux J)
    (hcomp : ν.compatible a b) :
    edgeDelta A ν forward a u = edgeDelta A ν forward b u := by
  have hD : ν.D a u = ν.D b u := by
    unfold Pattern.D
    apply Finset.prod_congr rfl
    intro g _
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ ν.changed g
    · grind
    · rw [ite_eq_right hi, ite_eq_right hi, hcomp g _ ⟨i, rfl, hi⟩]
  unfold edgeDelta
  grind

lemma translateSmallResidues_neg_cancel (d : ℤ) (y : P.SmallResidues) :
    translateSmallResidues (-d) (translateSmallResidues d y) = y := by
  funext g p
  unfold translateSmallResidues
  simp

section
variable (F : FixedData) (r : MemoryParameters F) (n : ℕ)

section
variable (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell))

/-! ### Column fiber definitions and label sum bound -/

/-- Sum over reversed retrieval maps `f'_g` for a single big group in the column bound. -/
def colBigMapSum
    (g) (B'_g A'_g)
    (a_g)  :=
  ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ A'_g} → Fin (tt.2.2 g).card,
    if bigGroupValid ν delta' g (tt.2.1 g.val) (tt.2.2 g) B'_g A'_g f'_g a_g then
      bigGroupWeight F r n ν delta' g (tt.2.1 g.val) (tt.2.2 g) B'_g A'_g f'_g a_g
    else 0

/-- Product of `colBigMapSum` over big groups and `smallPrefixFibre` indicator over small groups. -/
def colLabelTerm
    (B' A' : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (a : P.Labels (J + F.ell))  :=
  (∏ g : P.BigGroup, colBigMapSum F r n ν delta' tt g (B' g) (A' g) (a g.val)) *
  ∏ g : P.SmallGroup,
    if a g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues delta' tt.1 g)
        (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
      smallGroupWeight F J g (translateSmallResidues delta' tt.1 g)
    else 0

end

/-- Summing `colLabelTerm` over `(B, A_retr, a)` is bounded by the product of big and small group constants. -/
lemma sum_colLabelTerm_le
    (Cprom Csmall0)
    (hCprom : ∀ Z' a, a ≤ F.ell + m → Z' ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y, F.ell ≤ Y →
      Y ^ F.ell * F.q ^ (((Y - F.ell : ℕ) : ℝ) / 2) ≤ Csmall0)
    (hVlo : ∀ g, F.vMin ≤ P.V g)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (ν : Pattern P J F.ell m) (delta') (tt) :
    ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∑ a : P.Labels (J + F.ell),
          colLabelTerm F r n ν delta' tt A_retr B a ≤
      bigGroupConst F r m Cprom ^ Fintype.card P.BigGroup *
        max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) ^ Fintype.card P.SmallGroup := by
  classical
  have hVpos := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let F_small : (g : P.SmallGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ :=
    fun g a_g =>
      if a_g ∈ smallPrefixFibre J F.ell
          (translateSmallResidues delta' tt.1 g)
          (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (translateSmallResidues delta' tt.1 g)
      else 0
  have hmap_eq : ∀ (g : P.BigGroup) (B'_g A'_g : Finset (Fin (J + F.ell))),
      ∑ a_g : Fin (J + F.ell) → P.Prime g.val,
        colBigMapSum F r n ν delta' tt g B'_g A'_g a_g =
      bigChoiceMapSum F r n ν delta' tt g B'_g A'_g := by
    intro g B'_g A'_g
    exact Finset.sum_comm
  simp_rw [show ∀ (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell))), ∑ a : P.Labels (J + F.ell), colLabelTerm F r n ν delta' tt A_retr B a = (∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta' tt g (A_retr g) (B g)) * ∏ g : P.SmallGroup, ∑ a_g : Fin (J + F.ell) → P.Prime g.val, F_small g a_g by
      intro B A_retr
      unfold colLabelTerm
      rw [sum_labels_split (fun g a_g => colBigMapSum F r n ν delta' tt g (A_retr g) (B g) a_g) F_small]
      grind, ← Finset.sum_mul]
  rw [Finset.sum_comm, show ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)), ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)), ∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta' tt g (A_retr g) (B g) = ∏ g : P.BigGroup, ∑ A_g : Finset (Fin (J + F.ell)), bigChoiceRetrSum F r n ν delta' tt g A_g by
      rw [Finset.sum_congr rfl (fun A_retr _ => (show ∀ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)), ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)), ∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta' tt g (A_retr g) (B g) = ∏ g : P.BigGroup, bigChoiceRetrSum F r n ν delta' tt g (A_retr g) by
          intro A_retr
          exact sum_pi_prod (fun g B_g => bigChoiceMapSum F r n ν delta' tt g (A_retr g) B_g)) A_retr)]
      exact sum_pi_prod (fun g A_g => bigChoiceRetrSum F r n ν delta' tt g A_g)]
  apply mul_le_mul (by
      apply prod_le_const_pow
      · intro g
        refine Finset.sum_nonneg (fun B_g _ => Finset.sum_nonneg (fun A_g _ =>
          Finset.sum_nonneg (fun f_g _ => Finset.sum_nonneg (fun b_g _ => ?_))))
        split_ifs
        · exact bigGroupWeight_nonneg F r n ν delta' g (hVpos g.val) (htilted_nn g) _ _ _ _ _ _
        positivity
      · intro g
        exact bigGroup_sum_le F r n Cprom hCprom ν delta' g (hVlo g.val)
          (htilted_nn g) (htilted_sum g) (tt.2.1 g.val) (tt.2.2 g)) (by
      apply prod_le_const_pow
      · intro g
        refine Finset.sum_nonneg (fun a_g _ => ?_)
        dsimp [F_small]
        split_ifs
        · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
        positivity
      · intro g
        exact smallPrefixFibre_sum_le F J m Csmall0 hCsmall0 g (hVlo g.val) _ _)
  · refine Finset.prod_nonneg (fun g _ => Finset.sum_nonneg (fun a_g _ => ?_))
    dsimp [F_small]
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
    positivity
  · exact pow_nonneg (bigGroupConst_pos F r m Cprom).le _

section
variable (theta : ℝ) (i : Fin n) (A : Model F P J m)

/-! ### Reversal bound at a single source `s` -/

/-- Inner sum over retrieval maps `f` for fixed `(π, τ, v, u, B, A_retr)` and source `s`. -/
def colSourceMapSum (t)
    (π τ) (v) (u)
    (B A_retr)
    (s)  :=
  ∑ f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card,
    if edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)) then
      P.memoryMass F J n s *
        ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))‖ *
        P.memoryWeight r.v s
    else 0

/-- Expands `P.memoryMass * absoluteMemoryEdgeKernel * P.memoryWeight` at a single `s`
into the outer choice sums of `colSourceMapSum`. -/
lemma source_choice_sum_eq_colSourceMapSum
    (s t) :
    P.memoryMass F J n s *
      absoluteMemoryEdgeKernel A n r.rho theta i .all s t *
      P.memoryWeight r.v s =
    edgeSymmetryFactor P (J + F.ell) *
      ∑ π : P.Permutations (J + F.ell),
        ∑ τ : P.Permutations (J + F.ell),
          ∑ v : Fin A.patternCount,
            ∑ u : P.Aux J,
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  colSourceMapSum F r n theta i A t π τ v u B A_retr s := by
  classical
  have h1 : P.memoryMass F J n s *
        absoluteMemoryEdgeKernel A n r.rho theta i .all s t *
        P.memoryWeight r.v s =
      edgeSymmetryFactor P (J + F.ell) *
        ∑ c : EdgeChoice A s,
          if edgeChoiceValid A .all i s t c then
            P.memoryMass F J n s *
              ‖edgeChoiceCoefficient A n r.rho theta i s t c‖ *
              P.memoryWeight r.v s
          else 0 := by
    unfold absoluteMemoryEdgeKernel
    rw [mul_left_comm (P.memoryMass F J n s) (edgeSymmetryFactor P (J + F.ell)),
      mul_assoc (edgeSymmetryFactor P (J + F.ell)),
      Finset.mul_sum, Finset.sum_mul]
    grind
  rw [h1]
  congr 1
  unfold EdgeChoice TransferChoice colSourceMapSum
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun π _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun v _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun u _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun B _ => ?_)
  rw [Fintype.sum_sigma]

end

end

/-- Pointwise reversal inequality combining all big and small groups at a valid choice `f₀`. -/
lemma col_rawEdge_reversal_le (F : FixedData) (r : MemoryParameters F) (n : ℕ)
    (i : Fin n) (A : Model F P J m)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s t : P.MemoryState (J + F.ell))
    (f₀ : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card)
    (hval₀ : edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f₀⟩))) :
    let ν := A.pattern v
    let ss := permuteActive π s
    let tt := permuteActive τ t
    let delta := edgeDelta A ν (edgeForward i) tt.2.1 u
    (∏ g : P.BigGroup,
      ((retrievalFibre (s.2.2 g) (A_retr g)
        (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
      (P.memoryMass F J n s *
        |rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)| *
        P.memoryWeight r.v s) ≤
    ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
      colRevConst F m ^ Fintype.card P.BigGroup *
      colLabelTerm F r n ν (-delta) tt A_retr B ss.2.1 := by
  classical
  intro ν ss tt delta
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  obtain ⟨hs_phys, ht_phys, hcomp, _, ht_small_raw, hg_raw⟩ := hval₀.1
  have hdelta_eq : edgeDelta A ν (edgeForward i) ss.2.1 u = delta :=
    edgeDelta_eq_of_compatible A ν (edgeForward i) ss.2.1 tt.2.1 u hcomp
  have ht_small : t.1 = translateSmallResidues delta s.1 := by
    have h1 : t.1 = translateSmallResidues (edgeDelta A ν (edgeForward i) ss.2.1 u) s.1 :=
      ht_small_raw
    rwa [hdelta_eq] at h1
  have hs_small : s.1 = translateSmallResidues (-delta) t.1 := by
    rw [ht_small, translateSmallResidues_neg_cancel]
  have hsg_mem : ∀ g : P.SmallGroup,
      ss.2.1 g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues (-delta) t.1 g)
        (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) := by
    intro g
    simp only [smallPrefixFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(hs_phys g).1, ?_, ?_⟩
    · intro idx
      rw [← hs_small]
      exact (hs_phys g).2 idx
    · intro j
      have hch : j ∉ ν.changed g.val := by
        rw [ν.small g.val g.property]
        exact Finset.notMem_empty j
      exact hcomp g.val (ν.slot j) ⟨j, rfl, hch⟩
  set S_prod := ∏ g : P.SmallGroup,
    if ss.2.1 g.val ∈ smallPrefixFibre J F.ell
        (translateSmallResidues (-delta) tt.1 g)
        (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
      smallGroupWeight F J g (translateSmallResidues (-delta) tt.1 g)
    else 0
  have hsmall_prod : smallTargetFactor (P := P) F * smallDamping F J s.1 = S_prod := by
    have h1 : S_prod = ∏ g : P.SmallGroup, smallGroupWeight F J g (s.1 g) := by
      apply Finset.prod_congr rfl
      intro g _
      change (if ss.2.1 g.val ∈ smallPrefixFibre J F.ell
          (translateSmallResidues (-delta) t.1 g)
          (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (translateSmallResidues (-delta) t.1 g) else 0) = _
      rw [ite_eq_left (hsg_mem g), ← hs_small]
    rw [h1, prod_smallGroupWeight_eq]
  have hw_eq : P.memoryWeight r.v s =
      P.memoryWeight r.v t * ∏ g : P.BigGroup, r.v ^ (A_retr g).card / r.v ^ (B g).card := by
    unfold PrimeGroups.memoryWeight PrimeGroups.memorySize
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    have hcard := rawEdgeValid_memory_card A ν (edgeForward i) u ss tt (B, ⟨A_retr, f₀⟩) hval₀.1 g
    have hinj : Function.Injective (f₀ g) := (hg_raw g).2.2.1
    have hle : (A_retr g).card ≤ (s.2.2 g).card := by
      have hc := Fintype.card_le_of_injective (f₀ g) hinj
      simpa using hc
    have hvne : r.v ≠ 0 := ne_of_gt (lt_trans zero_lt_one r.v_gt)
    change r.v ^ (s.2.2 g).card =
      r.v ^ (t.2.2 g).card * (r.v ^ (A_retr g).card / r.v ^ (B g).card)
    have hcard' : (t.2.2 g).card = (s.2.2 g).card - (A_retr g).card + (B g).card := hcard
    rw [hcard', pow_add]
    have hsub : r.v ^ ((s.2.2 g).card - (A_retr g).card) =
        r.v ^ (s.2.2 g).card / r.v ^ (A_retr g).card := by
      rw [eq_div_iff (pow_ne_zero _ hvne), ← pow_add, Nat.sub_add_cancel hle]
    have hA_ne : r.v ^ (A_retr g).card ≠ 0 := pow_ne_zero _ hvne
    have hB_ne : r.v ^ (B g).card ≠ 0 := pow_ne_zero _ hvne
    rw [hsub]
    calc r.v ^ (s.2.2 g).card
        = r.v ^ (s.2.2 g).card / r.v ^ (A_retr g).card * r.v ^ (A_retr g).card *
            (r.v ^ (B g).card / r.v ^ (B g).card) := by
          rw [div_mul_cancel₀ _ hA_ne, div_self hB_ne, mul_one]
      _ = r.v ^ (s.2.2 g).card / r.v ^ (A_retr g).card * r.v ^ (B g).card *
            (r.v ^ (A_retr g).card / r.v ^ (B g).card) := by ring
  have hmass_s := memoryMass_eq_of_smallPhysical F J n π s hs_phys
  have hmass_t := memoryMass_eq_of_smallPhysical F J n τ t ht_phys
  let LHS_g (g : P.BigGroup) : ℝ :=
    ((retrievalFibre (s.2.2 g) (A_retr g)
      (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ) *
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (ss.2.1 g.val idx)) *
    P.groupMemoryMass F n g.val (s.2.2 g) *
    (∏ idx : Fin (J + F.ell),
      if ν.shared g.val idx ∨ idx ∈ A_retr g then 1 else tiltedMu F P n g.val (tt.2.1 g.val idx)) *
    P.V g.val ^ (-((A_retr g).card : ℤ)) *
    r.rho ^ (zeroMemoryIndices (s.2.2 g)).card *
    (r.v ^ (A_retr g).card / r.v ^ (B g).card)
  let RHS_g (g : P.BigGroup) : ℝ :=
    colRevConst F m *
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (tt.2.1 g.val idx)) *
    P.groupMemoryMass F n g.val (t.2.2 g) *
    colBigMapSum F r n ν (-delta) tt g (A_retr g) (B g) (ss.2.1 g.val)
  have hg_le : ∀ g : P.BigGroup, LHS_g g ≤ RHS_g g := by
    intro g
    obtain ⟨hB_g, hA_g, hinj_g, hprom_g, hmem_g⟩ := hg_raw g
    have hret_g : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_retr g},
        (memoryEntry (s.2.2 g) (f₀ g idx)).1 = tt.2.1 g.val idx.val ∧
        (memoryEntry (s.2.2 g) (f₀ g idx)).2 +
          (delta : ZMod (memoryEntry (s.2.2 g) (f₀ g idx)).1.val) = 0 := by
      intro idx
      refine ⟨(hprom_g idx).1, ?_⟩
      have h2 : (memoryEntry (s.2.2 g) (f₀ g idx)).2 +
          (edgeDelta A ν (edgeForward i) ss.2.1 u : ZMod (memoryEntry (s.2.2 g) (f₀ g idx)).1.val) = 0 :=
        (hprom_g idx).2.1
      rwa [hdelta_eq] at h2
    have ht_eq_g : t.2.2 g = translateMemory delta
        (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f₀ g)) +
          storedMemory (ss.2.1 g.val) (B g)) := by
      have hm : t.2.2 g = translateMemory (edgeDelta A ν (edgeForward i) ss.2.1 u)
          (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f₀ g)) +
            storedMemory (ss.2.1 g.val) (B g)) := hmem_g
      rwa [hdelta_eq] at hm
    exact col_bigGroup_reversal_le F r n ν delta g (hVlo g.val) (hVhi g.val)
      (htilted_nn g) (ss.2.1 g.val) (tt.2.1 g.val) (s.2.2 g) (t.2.2 g)
      (B g) (A_retr g) (f₀ g)
      (fun idx hidx => (hB_g idx hidx).1) hA_g (fun idx hsh => hcomp g.val idx hsh)
      hinj_g hret_g ht_eq_g
  have hLHS_g_nn : ∀ g : P.BigGroup, 0 ≤ LHS_g g := by
    intro g
    dsimp [LHS_g]
    have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
    have hfresh_nn : 0 ≤ ∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_retr g then 1 else tiltedMu F P n g.val (tt.2.1 g.val idx) := by
      apply Finset.prod_nonneg (fun idx _ => ?_)
      split_ifs
      · exact zero_le_one
      · exact htilted_nn g _
    have hact_nn : 0 ≤ ∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (ss.2.1 g.val idx) :=
      Finset.prod_nonneg (fun idx _ => htilted_nn g _)
    have hgm_nn : 0 ≤ P.groupMemoryMass F n g.val (s.2.2 g) :=
      groupMemoryMass_nonneg F n (htilted_nn g) (s.2.2 g)
    have hV_nn : 0 ≤ P.V g.val ^ (-((A_retr g).card : ℤ)) := zpow_nonneg (hVpos g.val).le _
    have hrho_nn : 0 ≤ r.rho ^ (zeroMemoryIndices (s.2.2 g)).card := pow_nonneg r.rho_pos.le _
    have hv_nn : 0 ≤ r.v ^ (A_retr g).card / r.v ^ (B g).card :=
      by positivity
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (Nat.cast_nonneg _) hact_nn)
              hgm_nn)
            hfresh_nn)
          hV_nn)
        hrho_nn)
      hv_nn
  have hprod_le : ∏ g : P.BigGroup, LHS_g g ≤ ∏ g : P.BigGroup, RHS_g g := by
    have hind : ∀ s : Finset P.BigGroup, ∏ g ∈ s, LHS_g g ≤ ∏ g ∈ s, RHS_g g := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hg_le a) ih (Finset.prod_nonneg (fun x _ => hLHS_g_nn x))
          (le_trans (hLHS_g_nn a) (hg_le a))
    exact hind Finset.univ
  have hprod_LHS_eq : (∏ g : P.BigGroup,
      ((retrievalFibre (s.2.2 g) (A_retr g)
        (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
      (∏ g : P.BigGroup,
        (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (ss.2.1 g.val idx)) *
          P.groupMemoryMass F n g.val (s.2.2 g)) *
      freshBigFactor F n ν A_retr tt.2.1 *
      (∏ g : P.BigGroup, P.V g.val ^ (-((A_retr g).card : ℤ))) *
      r.rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card) *
      ∏ g : P.BigGroup, r.v ^ (A_retr g).card / r.v ^ (B g).card =
      ∏ g : P.BigGroup, LHS_g g := by
    unfold freshBigFactor
    rw [← Finset.prod_pow_eq_pow_sum]
    simp only [LHS_g, Finset.prod_mul_distrib]
    ring
  have hprod_RHS_eq : ∏ g : P.BigGroup, RHS_g g =
      colRevConst F m ^ Fintype.card P.BigGroup *
      (∏ g : P.BigGroup,
        (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (tt.2.1 g.val idx)) *
          P.groupMemoryMass F n g.val (t.2.2 g)) *
      ∏ g : P.BigGroup, colBigMapSum F r n ν (-delta) tt g (A_retr g) (B g) (ss.2.1 g.val) := by
    simp only [RHS_g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have hdamp_t : smallDamping F J t.1 *
      r.rho ^ ∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card ≤ 1 :=
    source_damp_le_one F r J t.1 tt.2.1 ht_phys _
  have haux_nn : 0 ≤ ν.auxMass u := by
    unfold Pattern.auxMass
    exact Finset.prod_nonneg (fun g _ =>
      Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))
  have hS_nn : 0 ≤ S_prod := by
    apply Finset.prod_nonneg (fun g _ => ?_)
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
    positivity
  have hbase_nn : 0 ≤ smallBaseMass F P J := by
      unfold smallBaseMass
      apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.prod_nonneg (fun g _ => zpow_nonneg (hVpos g.val).le _)
  have hwt_t_nn : 0 ≤ P.memoryWeight r.v t := memoryWeight_nonneg r t
  have hfactor_lhs :
      (∏ g : P.BigGroup,
        ((retrievalFibre (s.2.2 g) (A_retr g)
          (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
        (P.memoryMass F J n s *
          |rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)| *
          P.memoryWeight r.v s) =
      ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
        (∏ g : P.BigGroup, LHS_g g) *
        (smallDamping F J t.1 *
          r.rho ^ ∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card) := by
    rw [abs_of_nonneg (rawEdgeWeight_nonneg r n A ν u ss tt (B, ⟨A_retr, f₀⟩) hVpos htilted_nn),
      hmass_s, hw_eq]
    unfold rawEdgeWeight
    have htd : smallDamping F J tt.1 = smallDamping F J t.1 := rfl
    have hsd : smallDamping F J ss.1 = smallDamping F J s.1 := rfl
    have htz : ∑ g : P.BigGroup, (zeroMemoryIndices (tt.2.2 g)).card =
        ∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card := rfl
    have hsz : ∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card =
        ∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card := rfl
    rw [htd, hsd, htz, hsz, pow_add, ← hprod_LHS_eq, ← hsmall_prod]
    dsimp [ss, tt, permuteActive]
    ring
  rw [hfactor_lhs]
  calc ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
          (∏ g : P.BigGroup, LHS_g g) *
          (smallDamping F J t.1 *
            r.rho ^ ∑ g : P.BigGroup, (zeroMemoryIndices (t.2.2 g)).card)
      ≤ ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
          (∏ g : P.BigGroup, LHS_g g) * 1 := by
        apply mul_le_mul_of_nonneg_left hdamp_t
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg haux_nn hbase_nn) hwt_t_nn) hS_nn)
          (Finset.prod_nonneg (fun g _ => hLHS_g_nn g))
    _ = ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
          ∏ g : P.BigGroup, LHS_g g := mul_one _
    _ ≤ ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
          ∏ g : P.BigGroup, RHS_g g := by
        apply mul_le_mul_of_nonneg_left hprod_le
        exact mul_nonneg (mul_nonneg (mul_nonneg haux_nn hbase_nn) hwt_t_nn) hS_nn
    _ = ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
          colRevConst F m ^ Fintype.card P.BigGroup *
          colLabelTerm F r n ν (-delta) tt A_retr B ss.2.1 := by
        rw [hprod_RHS_eq, hmass_t]
        unfold colLabelTerm
        dsimp [S_prod, tt, ss, permuteActive]
        ring

/-! ### Source sum bound via injectivity of `s ↦ P.act π s.2.1` -/

lemma valid_source_small_and_mem (A : Model F P J m) {n : ℕ} (i : Fin n)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s t : P.MemoryState (J + F.ell))
    (f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card)
    (hv : edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))) :
    let ν := A.pattern v
    let tt := permuteActive τ t
    let delta := edgeDelta A ν (edgeForward i) tt.2.1 u
    s.1 = translateSmallResidues (-delta) t.1 ∧
    ∀ g : P.BigGroup,
      s.2.2 g = translateMemory (-delta) (t.2.2 g) - storedMemory ((P.act π s.2.1) g.val) (B g) +
        (A_retr g).val.map (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩) := by
  intro ν tt delta
  let ss := permuteActive π s
  obtain ⟨_, _, hcomp, _, ht_small_raw, hg⟩ := hv.1
  have hd := edgeDelta_eq_of_compatible A ν (edgeForward i) ss.2.1 tt.2.1 u hcomp
  refine ⟨by rw [show t.1 = translateSmallResidues delta s.1 by rwa [hd] at ht_small_raw, translateSmallResidues_neg_cancel], fun g => ?_⟩
  obtain ⟨_, _, hinj, hprom, hmem⟩ := hg g
  exact (valid_bigGroup_decomp delta g (ss.2.1 g.val) (tt.2.1 g.val)
    (s.2.2 g) (t.2.2 g) (B g) (A_retr g) (f g) hinj (by
        intro idx
        refine ⟨(hprom idx).1, ?_⟩
        have h2 : (memoryEntry (s.2.2 g) (f g idx)).2 +
            edgeDelta A ν (edgeForward i) ss.2.1 u = 0 :=
          (hprom idx).2.1
        rwa [hd] at h2) (by rwa [hd] at hmem)).2.2.2.2

/-- Summing `colSourceMapSum` over `s ∈ S` is bounded by the sum of `colLabelTerm` over `a : P.Labels (J + F.ell)`. -/
lemma sum_source_colSourceMapSum_le (F : FixedData) (r : MemoryParameters F) (n : ℕ) (theta : ℝ)
    (i : Fin n) (A : Model F P J m)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (t : P.MemoryState (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell))) :
    ∑ s ∈ S, colSourceMapSum F r n theta i A t π τ v u B A_retr s ≤
      patternSup A v * (A.pattern v).auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
        colRevConst F m ^ Fintype.card P.BigGroup *
        ∑ a : P.Labels (J + F.ell),
          colLabelTerm F r n (A.pattern v)
            (-edgeDelta A (A.pattern v) (edgeForward i) (permuteActive τ t).2.1 u)
            (permuteActive τ t) A_retr B a := by
  classical
  set ν := A.pattern v
  set tt := permuteActive τ t
  set delta := edgeDelta A ν (edgeForward i) tt.2.1 u
  have hVpos := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let S_val := S.filter (fun s =>
    ∃ f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card,
      edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))
  let C_pref : ℝ := patternSup A v * ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
    colRevConst F m ^ Fintype.card P.BigGroup
  rw [show ∑ s ∈ S, colSourceMapSum F r n theta i A t π τ v u B A_retr s = ∑ s ∈ S_val, colSourceMapSum F r n theta i A t π τ v u B A_retr s by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ S)
      intro s hs hnot
      simp only [Finset.mem_filter, hs, true_and, not_exists] at hnot
      unfold colSourceMapSum
      apply Finset.sum_eq_zero
      grind]
  calc _
      ≤ _ := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨f₀, hv₀⟩ := (Finset.mem_filter.mp hs).2
        classical
        let ν := A.pattern v
        let ss := permuteActive π s
        let tt := permuteActive τ t
        let delta := edgeDelta A ν (edgeForward i) tt.2.1 u
        have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
        let FibSet : Finset ((g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card) :=
          Fintype.piFinset (fun g : P.BigGroup =>
            retrievalFibre (s.2.2 g) (A_retr g)
              (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩))
        have hcard_le : ((Finset.univ.filter (fun f =>
              edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card : ℝ) ≤
            ∏ g : P.BigGroup,
              ((retrievalFibre (s.2.2 g) (A_retr g)
                (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ) := by
          have hc : (Finset.univ.filter (fun f =>
              edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card ≤
              ∏ g : P.BigGroup,
                (retrievalFibre (s.2.2 g) (A_retr g)
                  (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card := by
            calc _
                ≤ FibSet.card := Finset.card_le_card (by
                    intro f hf
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
                    simp only [FibSet, Fintype.mem_piFinset]
                    intro g
                    obtain ⟨_, _, hcomp, _, _, hg⟩ := hf.1
                    obtain ⟨_, _, hinj, hprom, hmem⟩ := hg g
                    have hdelta_eq : edgeDelta A ν (edgeForward i) ss.2.1 u = delta :=
                      edgeDelta_eq_of_compatible A ν (edgeForward i) ss.2.1 tt.2.1 u hcomp
                    have hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_retr g},
                        (memoryEntry (s.2.2 g) (f g idx)).1 = tt.2.1 g.val idx.val ∧
                        (memoryEntry (s.2.2 g) (f g idx)).2 +
                          (delta : ZMod (memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 := by
                      intro idx
                      refine ⟨(hprom idx).1, ?_⟩
                      have h2 : (memoryEntry (s.2.2 g) (f g idx)).2 +
                          (edgeDelta A ν (edgeForward i) ss.2.1 u : ZMod (memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 :=
                        (hprom idx).2.1
                      rwa [hdelta_eq] at h2
                    have ht_eq : t.2.2 g = translateMemory delta
                        (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
                          storedMemory (ss.2.1 g.val) (B g)) := by
                      have hm : t.2.2 g = translateMemory (edgeDelta A ν (edgeForward i) ss.2.1 u)
                          (deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
                            storedMemory (ss.2.1 g.val) (B g)) := hmem
                      rwa [hdelta_eq] at hm
                    exact (valid_bigGroup_decomp delta g (ss.2.1 g.val) (tt.2.1 g.val)
                      (s.2.2 g) (t.2.2 g) (B g) (A_retr g) (f g) hinj hret ht_eq).1)
              _ = _ :=
                  Fintype.card_piFinset _
          exact_mod_cast hc
        let K₀ : ℝ := P.memoryMass F J n s *
          |rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)| *
          P.memoryWeight r.v s
        have hK₀_nn : 0 ≤ K₀ :=
          mul_nonneg (mul_nonneg (memoryMass_nonneg F J n hVpos htilted_nn s) (abs_nonneg _))
            (memoryWeight_nonneg r s)
        have hterm_le : ∀ f ∈ Finset.univ.filter (fun f =>
              edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))),
            P.memoryMass F J n s *
              ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))‖ *
              P.memoryWeight r.v s ≤
            patternSup A v * K₀ := by
          intro f _
          rw [show edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)) = edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f₀⟩)) from rfl]
          have hcoeff := edgeChoiceCoefficient_norm_le_patternSup A n r.rho theta i s t
            (π, τ, v, u, (B, ⟨A_retr, f₀⟩))
          calc P.memoryMass F J n s *
                ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f₀⟩))‖ *
                P.memoryWeight r.v s
              ≤ P.memoryMass F J n s *
                  (patternSup A v * |rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)|) *
                  P.memoryWeight r.v s := by
                apply mul_le_mul_of_nonneg_right _ (memoryWeight_nonneg r s)
                exact mul_le_mul_of_nonneg_left hcoeff (memoryMass_nonneg F J n hVpos htilted_nn s)
            _ = patternSup A v * K₀ := by
                ring
        have hrev := col_rawEdge_reversal_le F r n i A hVlo hVhi htilted_nn π τ v u B A_retr s t f₀ hv₀
        calc colSourceMapSum F r n theta i A t π τ v u B A_retr s
            = ∑ f ∈ Finset.univ.filter (fun f =>
                edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))),
                P.memoryMass F J n s *
                  ‖edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))‖ *
                  P.memoryWeight r.v s := by
              unfold colSourceMapSum
              rw [← Finset.sum_filter]
          _ ≤ ∑ _f ∈ Finset.univ.filter (fun f =>
                edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))),
                patternSup A v * K₀ :=
              Finset.sum_le_sum hterm_le
          _ = ((Finset.univ.filter (fun f =>
                edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card : ℝ) *
                (patternSup A v * K₀) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (∏ g : P.BigGroup,
                ((retrievalFibre (s.2.2 g) (A_retr g)
                  (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
                (patternSup A v * K₀) :=
              mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (patternSup_nonneg A v) hK₀_nn)
          _ = patternSup A v *
                ((∏ g : P.BigGroup,
                  ((retrievalFibre (s.2.2 g) (A_retr g)
                    (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
                  K₀) := by ring
          _ ≤ patternSup A v *
                (ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
                  colRevConst F m ^ Fintype.card P.BigGroup *
                  colLabelTerm F r n ν (-delta) tt A_retr B ss.2.1) :=
              mul_le_mul_of_nonneg_left hrev (patternSup_nonneg A v)
          _ = patternSup A v * ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
                colRevConst F m ^ Fintype.card P.BigGroup *
                colLabelTerm F r n ν (-delta) tt A_retr B (P.act π s.2.1) := by
              dsimp [ss, permuteActive]
              ring
    _ = _ := by
        rw [← Finset.mul_sum]
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (by
            rw [← Finset.sum_image (by
                intro s₁ hs₁ s₂ hs₂ heq
                obtain ⟨f₁, hv₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2
                obtain ⟨f₂, hv₂⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2
                obtain ⟨hs₁_sm, hs₁_mem⟩ := valid_source_small_and_mem A i π τ v u B A_retr s₁ t f₁ hv₁
                obtain ⟨hs₂_sm, hs₂_mem⟩ := valid_source_small_and_mem A i π τ v u B A_retr s₂ t f₂ hv₂
                have h1 : s₁.1 = s₂.1 := hs₁_sm.trans hs₂_sm.symm
                have h2 : s₁.2.1 = s₂.2.1 := by
                  funext g j
                  have hj := congrArg (fun a => a g ((π g).symm j)) heq
                  simpa [PrimeGroups.act] using hj
                have h3 : s₁.2.2 = s₂.2.2 := by
                  funext g
                  have hm₁ := hs₁_mem g
                  have hm₂ := hs₂_mem g
                  grind
                grind)]
            exact Finset.sum_le_univ_sum_of_nonneg (by
                intro a
                unfold colLabelTerm
                apply mul_nonneg
                · exact Finset.prod_nonneg (fun g _ =>
                    by
                        unfold colBigMapSum
                        apply Finset.sum_nonneg
                        intro f'_g _
                        split_ifs
                        · exact bigGroupWeight_nonneg F r n ν (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u) g (hVpos g.val) (htilted_nn g) _ _ _ _ _ _
                        positivity)
                · apply Finset.prod_nonneg (fun g _ => ?_)
                  split_ifs
                  · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
                  positivity)) (show 0 ≤ C_pref by
                exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (patternSup_nonneg A v) (by
                    unfold Pattern.auxMass
                    exact Finset.prod_nonneg (fun g _ =>
                      Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))))
                  (memoryMass_nonneg F J n hVpos htilted_nn t)) (memoryWeight_nonneg r t))
                  (pow_nonneg (colRevConst_pos F m).le _))
