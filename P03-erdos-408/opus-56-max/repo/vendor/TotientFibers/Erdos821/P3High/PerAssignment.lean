module

public import Erdos821.P3High.Initial
public import Erdos821.S2High.MarkedAddresses

/-! Prescribing the values of a finite set `U` of potential birth addresses: the literal
truncated absolute history sum is controlled by the per-operation conditional rows, with one
tilted point mass for every prescribed address. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding permuteActive

open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High

attribute [local instance] bmsFintype ghostChoiceFintype edgeChoiceFintype

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section

variable (F) (J) {n B : ℕ}

abbrev AddrIdx (P) (M n B) := Fin (Fintype.card (BirthAddress P M n B))

def aIdx (a : BirthAddress P (J + F.ell) n B) : AddrIdx P (J + F.ell) n B :=
  Fintype.equivFin _ a

def slI (U : Finset (AddrIdx P (J + F.ell) n B))  :=
  Finset.univ.filter (fun x => aIdx F J (n := n) (B := B) (.inl x) ∈ U)

def valsI (tgt : AddrIdx P (J + F.ell) n B → ℕ) (x)  :=
  tgt (aIdx F J (n := n) (B := B) (.inl x))

def slE (U : Finset (AddrIdx P (J + F.ell) n B)) (i : Fin n) :
    Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter (fun x => aIdx F J (n := n) (B := B) (.inr (.inl (i, x.1, x.2))) ∈ U)

def valsE (tgt : AddrIdx P (J + F.ell) n B → ℕ) (i)
    (x : P.BigGroup × Fin (J + F.ell))  :=
  tgt (aIdx F J (n := n) (B := B) (.inr (.inl (i, x.1, x.2))))

def slG (U : Finset (AddrIdx P (J + F.ell) n B)) (i : Fin (n + 1)) :
    Finset (P.BigGroup × Fin B) :=
  Finset.univ.filter (fun x => aIdx F J (n := n) (B := B) (.inr (.inr (i, x.1, x.2))) ∈ U)

def valsG (tgt : AddrIdx P (J + F.ell) n B → ℕ) (i)
    (x : P.BigGroup × Fin B)  :=
  tgt (aIdx F J (n := n) (B := B) (.inr (.inr (i, x.1, x.2))))

end

/-- Every address of `U` is performed with its prescribed value. -/
def Prescribed {A : Model F P J m} {n } (B) (H : MemoryHistory A n)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ)  :=
  ∀ j ∈ U, H.addressPerformed B ((Fintype.equivFin _).symm j) ∧
    H.addressValue B ((Fintype.equivFin _).symm j) = tgt j

def initMult {n B } (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ)
    (s : P.MemoryState (J + F.ell)) : ℝ :=
  if ∀ x ∈ slI F J U, (s.2.1 x.1.val x.2).val = valsI F J tgt x then 1 else 0

theorem prescribed_local {A : Model F P J m} {n B : ℕ} (H)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ)
    (hH : Prescribed B H U tgt) :
    localFactorR A n (initMult U tgt) (fun i => ghostMult (slG F J U i) (valsG F J tgt i))
      (fun i => edgeMult A (slE F J U i) (valsE F J tgt i)) H = 1 := by
  unfold localFactorR
  rw [show initMult U tgt (H.before 0) = 1 by
      unfold initMult
      rw [ite_eq_left]
      intro x hx
      have hj := hH _ (Finset.mem_filter.1 hx).2
      simp only [aIdx, Equiv.symm_apply_apply] at hj
      exact hj.2, Finset.prod_eq_one (fun i _ => (show ∀ i, ghostMult (slG F J U i) (valsG F J tgt i) (H.before i) (H.after i) (H.ghost i) = 1 by
      intro i
      unfold ghostMult
      rw [ite_eq_left]
      intro x hx
      have hj := hH _ (Finset.mem_filter.1 hx).2
      simp only [aIdx, Equiv.symm_apply_apply] at hj
      exact ⟨hj.1, hj.2⟩) i), Finset.prod_eq_one (fun i _ => (show ∀ i, edgeMult A (slE F J U i) (valsE F J tgt i) (H.after i.castSucc) (H.before i.succ) (H.edge i) = 1 by
      intro i
      unfold edgeMult
      rw [ite_eq_left]
      intro x hx
      have hj := hH _ (Finset.mem_filter.1 hx).2
      simp only [aIdx, Equiv.symm_apply_apply] at hj
      obtain ⟨h1, h2⟩ := hj
      have h1' : x.2 ∈ H.freshTargetSlots i x.1 := h1
      simp only [S2Core.MemoryHistory.freshTargetSlots, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1'
      exact ⟨h1', h2⟩) i)]
  ring

theorem bms_sum_le_tsum {M B } (f : P.MemoryState M → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hs : Summable f) :
    ∑ t : BoundedMemoryState P M B, f t.val ≤ ∑' t, f t := by
  rw [show ∑ t : BoundedMemoryState P M B, f t.val = ∑ x ∈ Finset.univ.map (Function.Embedding.subtype _), f x by
      rw [Finset.sum_map]
      rfl]
  exact hs.sum_le_tsum _ (fun t _ => hf t)

/-- The prescribed truncated absolute history sum, for fixed prescribed values. -/
theorem prescribed_sum_le (A : Model F P J m) (n B : ℕ) (rho theta v CG CE : ℝ)
    (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      1 / 2 ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p)
    (hG : ∀ i s,
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 1 i s t *
        P.memoryWeight v t) ∧
      ∑' t, absoluteScaledMemoryGhostKernel F J n rho 1 i s t * P.memoryWeight v t ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t *
        P.memoryWeight v t) ∧
      ∑' t, absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t *
        P.memoryWeight v t ≤ CE * P.memoryWeight v s)
    (U) (tgt) :
    ∑' H : MemoryHistory A n,
        (if H.Valid ∧ H.Truncated B ∧ Prescribed B H U tgt then ‖H.Weight rho theta‖ else 0) ≤
      CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n *
        ∏ j ∈ U, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) (tgt j) := by
  have hv0 : 0 ≤ v := le_trans zero_le_one hv
  have hw0 : ∀ t : P.MemoryState (J + F.ell), 0 ≤ P.memoryWeight v t := fun t => pow_nonneg hv0 _
  have hw1 : ∀ t : P.MemoryState (J + F.ell), 1 ≤ P.memoryWeight v t := fun t => one_le_pow₀ hv
  have h0 := muHat_nonneg F P n hμ
  let Φ0 := initMult (F := F) (J := J) U tgt
  let φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ :=
    fun i => ghostMult (slG F J U i) (valsG F J tgt i)
  let φE : Fin n → (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ :=
    fun i => edgeMult A (slE F J U i) (valsE F J tgt i)
  let cG : Fin (n + 1) → ℝ := fun i =>
    (∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) * CG
  let cE : Fin n → ℝ := fun i =>
    (∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) * CE
  have hcG : ∀ i, 0 ≤ cG i := fun i =>
    mul_nonneg (Finset.prod_nonneg fun x _ => h0 _ _) hCG
  have hcE : ∀ i, 0 ≤ cE i := fun i =>
    mul_nonneg (Finset.prod_nonneg fun x _ => mul_nonneg two_pos.le (h0 _ _)) hCE
  have step1 : ∑' H : MemoryHistory A n,
      (if H.Valid ∧ H.Truncated B ∧ Prescribed B H U tgt then ‖H.Weight rho theta‖ else 0) ≤
      ∑ d : BoundedHistoryData A n B,
        if (mkH d).Valid then ‖(mkH d).Weight rho theta‖ * localFactorR A n Φ0 φG φE (mkH d)
          else 0 := by
    rw [tsum_truncR A n B _ (fun H hH => ite_eq_right (fun h => hH h.2.1))]
    apply Finset.sum_le_sum
    intro d _
    by_cases hc : (mkH d).Valid ∧ (mkH d).Truncated B ∧ Prescribed B (mkH d) U tgt
    · grind [prescribed_local]
    · rw [ite_eq_right hc]
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (show 0 ≤ localFactorR A n (initMult U tgt) (fun i => ghostMult (slG F J U i) (valsG F J tgt i)) (fun i => edgeMult A (slE F J U i) (valsE F J tgt i)) (mkH d) by
          unfold localFactorR initMult ghostMult edgeMult
          positivity)
      · exact le_rfl
  rw [history_sum_eq] at step1
  calc _ ≤ _ := step1
    _ ≤ _ := pathSumR_le (fun s : BoundedMemoryState P (J + F.ell) B => P.memoryWeight v s.val)
          n
          (fun i (s t : BoundedMemoryState P (J + F.ell) B) => ghostK F J n rho i (φG i) s.val t.val)
          (fun i (s t : BoundedMemoryState P (J + F.ell) B) => edgeK A n rho theta i (φE i) s.val t.val)
          cG cE
          (fun i s t => by
              unfold ghostK
              split_ifs
              · exact Finset.sum_nonneg fun c _ => by
                  split_ifs
                  · exact mul_nonneg (abs_nonneg _) ((fun s t c => by
                      simp only [φG, ghostMult]; split_ifs <;> norm_num) (↑s) (↑t) c)
                  · exact le_rfl
              · exact le_rfl)
          (fun i s t => by
              unfold edgeK
              apply mul_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell))
              exact Finset.sum_nonneg fun c _ => by
                split_ifs
                · exact mul_nonneg (norm_nonneg _) ((fun s t c => by
                    simp only [φE, edgeMult]; split_ifs <;> norm_num) (↑s) (↑t) c)
                · exact le_rfl)
          hcG hcE (by
              intro i s
              have h1 := show ∑ t : BoundedMemoryState P (J + F.ell) B, ghostK F J n rho i (ghostMult (slG F J U i) (valsG F J tgt i)) s.val t.val * P.memoryWeight v t.val ≤ (∏ x ∈ slG F J U i, muHat F P n x.1 ((valsG F J tgt i) x)) * ∑ t : BoundedMemoryState P (J + F.ell) B, absoluteScaledMemoryGhostKernel F J n rho 1 i s.val t.val * P.memoryWeight v t.val by
                  let mult : GT P s.val B → ℝ := fun tr => if ∀ x ∈ slG F J U i, gtSlotCond (valsG F J tgt i) tr x then 1 else 0
                  have step1 : ∀ t : BoundedMemoryState P (J + F.ell) B,
                      ghostK F J n rho i (ghostMult (slG F J U i) (valsG F J tgt i)) s.val t.val * P.memoryWeight v t.val =
                        ∑ c : GhostChoice s.val t.val,
                          if (s.val.1 = t.val.1 ∧ s.val.2.1 = t.val.2.1) ∧ ghostChoiceValid c then
                            gtTerm F n rho i v s.val (gtEnc s.val t.val t.property c) *
                              mult (gtEnc s.val t.val t.property c) else 0 := by
                    intro t
                    unfold ghostK
                    by_cases hsd : s.val.1 = t.val.1 ∧ s.val.2.1 = t.val.2.1
                    · rw [ite_eq_left hsd, Finset.sum_mul]
                      apply Finset.sum_congr rfl
                      intro c _
                      by_cases hc : ghostChoiceValid c
                      · rw [ite_eq_left hc, ite_eq_left ⟨hsd, hc⟩, gtTerm_enc F n rho i v s.val t.val t.property c hsd hc]
                        unfold ghostMult
                        by_cases hS : ∀ x ∈ slG F J U i, ghostSlotCond (valsG F J tgt i) c x
                        · have hS' : ∀ x ∈ slG F J U i, gtSlotCond (valsG F J tgt i) (gtEnc s.val t.val t.property c) x := hS
                          grind
                        · have hS' : ¬ ∀ x ∈ slG F J U i, gtSlotCond (valsG F J tgt i) (gtEnc s.val t.val t.property c) x := hS
                          grind
                      grind
                    · rw [ite_eq_right hsd, zero_mul]
                      symm
                      apply Finset.sum_eq_zero
                      grind
                  calc _
                      = ∑ tr : GT P s.val B, if gtValid tr ∧ P.memorySize (gtTarget s.val tr) ≤ B then
                          gtTerm F n rho i v s.val tr * mult tr else 0 := by
                        rw [Finset.sum_congr rfl (fun t _ => step1 t)]
                        exact ghost_transfer s.val (fun tr => gtTerm F n rho i v s.val tr * mult tr)
                    _ = ∑ tr : GT P s.val B,
                          if ∀ x ∈ slG F J U i, gtSlotCond (valsG F J tgt i) tr x then gtTerm F n rho i v s.val tr else 0 := by
                        apply Finset.sum_congr rfl
                        intro tr _
                        by_cases hvb : gtValid tr ∧ P.memorySize (gtTarget s.val tr) ≤ B
                        · grind
                        · have hz : gtTerm F n rho i v s.val tr = 0 := by unfold gtTerm; grind
                          grind
                    _ ≤ _ :=
                        ghost_slots F n rho i v hv0 hμ hmass1 s.val (valsG F J tgt i) (slG F J U i)
                    _ = _ := by
                        congr 1
                        rw [Finset.sum_congr rfl (fun t _ => (show ∀ t : BoundedMemoryState P (J + F.ell) B, absoluteScaledMemoryGhostKernel F J n rho 1 i s.val t.val * P.memoryWeight v t.val = ∑ c : GhostChoice s.val t.val, if (s.val.1 = t.val.1 ∧ s.val.2.1 = t.val.2.1) ∧ ghostChoiceValid c then gtTerm F n rho i v s.val (gtEnc s.val t.val t.property c) else 0 by
                            intro t
                            unfold absoluteScaledMemoryGhostKernel
                            by_cases hsd : s.val.1 = t.val.1 ∧ s.val.2.1 = t.val.2.1
                            · rw [ite_eq_left hsd, Finset.sum_mul]
                              apply Finset.sum_congr rfl
                              intro c _
                              by_cases hc : ghostChoiceValid c
                              · rw [ite_eq_left hc, ite_eq_left ⟨hsd, hc⟩, gtTerm_enc F n rho i v s.val t.val t.property c hsd hc,
                                  one_pow, mul_one]
                              grind
                            · rw [ite_eq_right hsd, zero_mul]
                              symm
                              apply Finset.sum_eq_zero
                              grind) t), ghost_transfer s.val _]
                        apply Finset.sum_congr rfl
                        intro tr _
                        by_cases hvb : gtValid tr ∧ P.memorySize (gtTarget s.val tr) ≤ B
                        · grind
                        · have hz : gtTerm F n rho i v s.val tr = 0 := by unfold gtTerm; grind
                          grind
              have hP : 0 ≤ ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
                Finset.prod_nonneg fun x _ => h0 _ _
              calc _ ≤ _ := h1
                _ ≤ (∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
                      (CG * P.memoryWeight v s.val) :=
                    mul_le_mul_of_nonneg_left ((bms_sum_le_tsum (B := B)
                          (fun t => absoluteScaledMemoryGhostKernel F J n rho 1 i s.val t * P.memoryWeight v t)
                          (fun t => mul_nonneg (by
                            unfold absoluteScaledMemoryGhostKernel
                            split_ifs
                            · positivity
                            · exact le_rfl) (hw0 t)) (hG i s.val).1).trans (hG i s.val).2) hP
                _ = _ := by ring) (by
              intro i s
              calc _ ≤ _ := (show ∑ t : BoundedMemoryState P (J + F.ell) B, edgeK A n rho theta i (edgeMult A (slE F J U i) (valsE F J tgt i)) s.val t.val * P.memoryWeight v t.val ≤ (∏ x ∈ slE F J U i, 2 * muHat F P n x.1 ((valsE F J tgt i) x)) * ∑ t : BoundedMemoryState P (J + F.ell) B, absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s.val t.val * P.memoryWeight v t.val by
                  have hsym := edgeSymmetryFactor_nonneg P (J + F.ell)
                  calc _
                      ≤ _ :=
                        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ((show ∀ t, edgeK A n rho theta i (edgeMult A (slE F J U i) (valsE F J tgt i)) s.val t ≤ edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s.val, if ∀ x ∈ slE F J U i, edgeSlotCond A (valsE F J tgt i) t c x then eterm A n rho theta i s.val c t else 0 by
                            intro t
                            unfold edgeK
                            apply mul_le_mul_of_nonneg_left _ hsym
                            apply Finset.sum_le_sum
                            intro c _
                            unfold edgeMult
                            by_cases hval : edgeChoiceValid A .all i s.val t c
                            · have hval' : edgeChoiceValid (majorantModel A) .all i s.val t c := hval
                              rw [ite_eq_left hval]
                              by_cases hS : ∀ x ∈ slE F J U i, edgeSlotCond A (valsE F J tgt i) t c x
                              · rw [ite_eq_left hS, ite_eq_left hS, mul_one]
                                unfold eterm
                                grind [norm_coef_le_major]
                              · rw [ite_eq_right hS, ite_eq_right hS, mul_zero]
                            grind [eterm_nonneg]) t.val) ((show ∀ t : P.MemoryState (J + F.ell), 0 ≤ P.memoryWeight v t from fun t => pow_nonneg hv0 _) t.val)
                    _ = edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s.val,
                          ∑ t : BoundedMemoryState P (J + F.ell) B,
                            if ∀ x ∈ slE F J U i, edgeSlotCond A (valsE F J tgt i) t.val c x
                              then eterm A n rho theta i s.val c t.val * P.memoryWeight v t.val else 0 := by
                        simp only [Finset.mul_sum, Finset.sum_mul]
                        conv_lhs => rw [Finset.sum_comm]
                        grind
                    _ ≤ _ :=
                        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
                          edge_slots A n rho theta i B v hv0 hμ hmassJ s.val c (valsE F J tgt i) (slE F J U i)) hsym
                    _ = _ := by
                        simp_rw [absEdge_eq_eterm]
                        simp only [Finset.mul_sum, Finset.sum_mul]
                        conv_lhs => rw [Finset.sum_comm]
                        ring)
                _ ≤ _ :=
                    mul_le_mul_of_nonneg_left ((bms_sum_le_tsum (B := B)
                          _
                          (fun t => mul_nonneg (Erdos821.P3Tail.edgeKernel_nonneg _ n rho theta i _ _) (hw0 t))
                          (hE i s.val).1).trans (hE i s.val).2) (Finset.prod_nonneg fun x _ => mul_nonneg two_pos.le (h0 _ _))
                _ = _ := by ring)
          (fun s => if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0)
          (fun s => if ∀ g, s.val.2.2 g = 0 then 1 else 0)
          (fun s => by
            split_ifs
            · exact mul_nonneg (abs_nonneg _) (by simp only [Φ0, initMult]; grind)
            · exact le_rfl)
          (fun s => by positivity)
          (fun s => by
            grind)
    _ ≤ _ := mul_le_mul_of_nonneg_left (show ∑ s : BoundedMemoryState P (J + F.ell) B, (if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0) * P.memoryWeight v s.val ≤ (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) * initialMemoryBoundaryMass A n by
        rw [Finset.sum_congr rfl (fun s _ => (show ∀ s : BoundedMemoryState P (J + F.ell) B, (if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0) * P.memoryWeight v s.val = if ∀ x ∈ slI F J U, (s.val.2.1 x.1.val x.2).val = valsI F J tgt x then initTerm F J n s.val else 0 by
            intro s
            by_cases hem : ∀ g, s.val.2.2 g = 0
            · have hsz : P.memorySize s.val = 0 := by
                simp [PrimeGroups.memorySize, hem]
              rw [ite_eq_left hem, show P.memoryWeight v s.val = 1 by simp [PrimeGroups.memoryWeight, hsz], mul_one]
              simp only [Φ0, initMult, initTerm, ite_eq_left hem]
              split_ifs <;> ring
            · rw [ite_eq_right hem, zero_mul]
              simp only [initTerm, ite_eq_right hem]
              split_ifs <;> rfl) s)]
        exact (init_slots F J n B hμ hmass1 (valsI F J tgt) (slI F J U)).trans
          (mul_le_mul_of_nonneg_left (by
              let T := (Finset.univ.filter (fun s : BoundedMemoryState P (J + F.ell) B =>
                ∀ g, s.val.2.2 g = 0)).map (Function.Embedding.subtype _)
              calc ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val
                  = ∑ s ∈ Finset.univ.filter (fun s : BoundedMemoryState P (J + F.ell) B =>
                      ∀ g, s.val.2.2 g = 0), |P.memoryMass F J n s.val| := by
                    rw [Finset.sum_filter]
                    rfl
                _ = ∑ x ∈ T, |P.memoryMass F J n x| := by
                    simp only [T, Finset.sum_map, Function.Embedding.coe_subtype]
                _ ≤ _ := by
                    apply Erdos821.P3Tail.start_sum_le A n T
                    intro x hx
                    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                      Function.Embedding.coe_subtype] at hx
                    obtain ⟨s, hs, rfl⟩ := hx
                    exact hs) (Finset.prod_nonneg fun x _ => h0 _ _))) (mul_nonneg (Finset.prod_nonneg fun i _ => hcG i) (Finset.prod_nonneg fun i _ => hcE i))
    _ = _ := by
        rw [show ∏ i, cG i = (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) * CG ^ (n + 1) by simp only [cG, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin], show ∏ i, cE i = (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) * CE ^ n by simp only [cE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (show (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) * (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) * ∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) ≤ ∏ j ∈ U, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) (tgt j) by
        have h0 := muHat_nonneg F P n hμ
        let ψ : BirthAddress P (J + F.ell) n B → ℝ := fun a =>
          if aIdx F J a ∈ U then 2 * muHat F P n (birthAddressGroup a) (tgt (aIdx F J a)) else 1
        have hU : ∏ j ∈ U, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j))
            (tgt j) = ∏ a, ψ a := by
          rw [← Finset.univ_inter U, ← Finset.prod_ite_mem,
            ← (Fintype.equivFin (BirthAddress P (J + F.ell) n B)).prod_comp]
          apply Finset.prod_congr rfl
          intro a _
          rw [Equiv.symm_apply_apply]
          rfl
        have hI : ∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inl x) =
            ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) := by
          unfold slI
          rw [Finset.prod_filter]
          apply Finset.prod_congr rfl
          intro x _
          rcases x with ⟨g, h⟩
          rfl
        rw [hU, show ∏ a, ψ a = (∏ x : P.BigGroup × Fin (J + F.ell), ψ _) * ((∏ i : Fin n, ∏ x : P.BigGroup × Fin (J + F.ell), ψ _) * ∏ i : Fin (n + 1), ∏ x : P.BigGroup × Fin B, ψ _) by
            rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
            congr 2
            · exact Fintype.prod_prod_type (fun y => ψ _)
            · exact Fintype.prod_prod_type (fun z => ψ _), hI]
        simp only [show ∀ i : Fin (n + 1), ∏ x : P.BigGroup × Fin B, ψ (.inr (.inr (i, x))) = ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x) by
            intro i
            unfold slG
            rw [Finset.prod_filter]
            apply Finset.prod_congr rfl
            intro x _
            rcases x with ⟨g, h⟩
            rfl, show ∀ i : Fin n, ∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inr (.inl (i, x))) = ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) by
            intro i
            unfold slE
            rw [Finset.prod_filter]
            apply Finset.prod_congr rfl
            intro x _
            rcases x with ⟨g, h⟩
            rfl]
        have hle1 : ∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x) ≤
            ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) :=
          Finset.prod_le_prod₀ (fun x _ => h0 _ _) (fun x _ => by grind)
        calc _ ≤ _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hle1 (show ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) ≤ ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x) from Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun x _ => h0 _ _)
                    (fun i _ => Finset.prod_le_prod₀ (fun x _ => h0 _ _)
                      (fun x _ => by grind))) (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ => h0 _ _) ((Finset.prod_nonneg fun x _ => h0 _ _).trans hle1)) (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ =>
                    mul_nonneg two_pos.le (h0 _ _))
          _ = _ := by ring) (mul_nonneg (mul_nonneg (pow_nonneg hCG _) (pow_nonneg hCE _)) (show 0 ≤ initialMemoryBoundaryMass A n from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
