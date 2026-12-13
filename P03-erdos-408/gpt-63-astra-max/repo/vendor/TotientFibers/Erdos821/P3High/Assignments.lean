module

public import Erdos821.P3High.Initial

/-! Prescribing the values of a finite set `U` of potential birth addresses: the literal
truncated absolute history sum is controlled by the per-operation conditional rows, with one
tilted point mass for every prescribed address. -/

@[expose] public noncomputable section

namespace Erdos821.P3High

section
open Erdos821.Blueprint.Graph hiding permuteActive
open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High
attribute [local instance] Classical.propDecidable
attribute [local instance] bmsFintype ghostChoiceFintype edgeChoiceFintype
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section Slots
variable (F) (J) {n B : ℕ}

abbrev AddrIdx (P : PrimeGroups) (M n B : ℕ) := Fin <| Fintype.card <| BirthAddress P M n B

def aIdx (a : BirthAddress P (J + F.ell) n B) : AddrIdx P (J + F.ell) n B :=
  Fintype.equivFin _ a

def slI (U : Finset <| AddrIdx P (J + F.ell) n B) : Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter fun x => aIdx F J (n := n) (B := B) (.inl x) ∈ U

def valsI (tgt : AddrIdx P (J + F.ell) n B → ℕ) (x : P.BigGroup × Fin (J + F.ell)) : ℕ :=
  tgt <| aIdx F J (n := n) (B := B) <| .inl x

def slE (U : Finset <| AddrIdx P (J + F.ell) n B) (i : Fin n) :
    Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter fun x => aIdx F J (n := n) (B := B) (.inr <| .inl (i, x.1, x.2)) ∈ U

def valsE (tgt : AddrIdx P (J + F.ell) n B → ℕ) (i : Fin n)
    (x : P.BigGroup × Fin (J + F.ell)) : ℕ :=
  tgt <| aIdx F J (n := n) (B := B) <| .inr <| .inl (i, x.1, x.2)

def slG (U : Finset <| AddrIdx P (J + F.ell) n B) (i : Fin <| n + 1) :
    Finset (P.BigGroup × Fin B) :=
  Finset.univ.filter fun x => aIdx F J (n := n) (B := B) (.inr <| .inr (i, x.1, x.2)) ∈ U

def valsG (tgt : AddrIdx P (J + F.ell) n B → ℕ) (i : Fin <| n + 1)
    (x : P.BigGroup × Fin B) : ℕ :=
  tgt <| aIdx F J (n := n) (B := B) <| .inr <| .inr (i, x.1, x.2)

end Slots

/-- Every address of `U` is performed with its prescribed value. -/
def Prescribed {A : Model F P J m} {n : ℕ} (B : ℕ) (H : MemoryHistory A n)
    (U : Finset <| AddrIdx P (J + F.ell) n B) (tgt : AddrIdx P (J + F.ell) n B → ℕ) : Prop :=
  ∀ j ∈ U, H.addressPerformed B (Fintype.equivFin _ |>.symm j) ∧
    H.addressValue B (Fintype.equivFin _ |>.symm j) = tgt j

def initMult {n B : ℕ} (U : Finset <| AddrIdx P (J + F.ell) n B) (tgt : AddrIdx P (J + F.ell) n B → ℕ)
    (s : P.MemoryState <| J + F.ell) : ℝ :=
  if ∀ x ∈ slI F J U, (s.2.1 x.1.val x.2).val = valsI F J tgt x then 1 else 0

section
variable {A : Model F P J m} {n B : ℕ} (H : MemoryHistory A n)
  (U : Finset <| AddrIdx P (J + F.ell) n B) (tgt : AddrIdx P (J + F.ell) n B → ℕ)

theorem prescribed_local (hH : Prescribed B H U tgt) :
    localFactorR A n (initMult U tgt) (fun i => ghostMult (slG F J U i) <| valsG F J tgt i)
      (fun i => edgeMult A (slE F J U i) <| valsE F J tgt i) H = 1 := by
  have hI : initMult U tgt (H.before 0) = 1 := by
    unfold initMult
    rw [ite_eq_left]
    intro x hx
    have hj := hH _ (Finset.mem_filter.1 hx).2
    simp only [aIdx, Equiv.symm_apply_apply] at hj
    exact hj.2
  have hG : ∀ i, ghostMult (slG F J U i) (valsG F J tgt i) (H.before i) (H.after i)
      (H.ghost i) = 1 := by
    intro i
    unfold ghostMult
    rw [ite_eq_left]
    intro x hx
    have hj := hH _ (Finset.mem_filter.1 hx).2
    simp only [aIdx, Equiv.symm_apply_apply] at hj
    exact ⟨hj.1, hj.2⟩
  have hE : ∀ i, edgeMult A (slE F J U i) (valsE F J tgt i) (H.after i.castSucc)
      (H.before i.succ) (H.edge i) = 1 := by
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
    exact ⟨h1', h2⟩
  unfold localFactorR
  rw [hI, Finset.prod_eq_one fun i _ => hG i, Finset.prod_eq_one fun i _ => hE i]
  ring

theorem localFactor_nonneg :
    0 ≤ localFactorR A n (initMult U tgt) (fun i => ghostMult (slG F J U i) <| valsG F J tgt i)
      (fun i => edgeMult A (slE F J U i) <| valsE F J tgt i) H := by
  unfold localFactorR initMult ghostMult edgeMult
  apply mul_nonneg (mul_nonneg _ _) _
  · split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun i _ => by dsimp only; split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun i _ => by dsimp only; split_ifs <;> norm_num

end

theorem bms_sum_le_tsum {M B : ℕ} (f : P.MemoryState M → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hs : Summable f) :
    ∑ t : BoundedMemoryState P M B, f t.val ≤ ∑' t, f t := by
  rw [show ∑ t : BoundedMemoryState P M B, f t.val =
      ∑ x ∈ (Finset.univ : Finset (BoundedMemoryState P M B)).map
        <| Function.Embedding.subtype _, f x by
    rw [Finset.sum_map]
    rfl]
  exact hs.sum_le_tsum _ fun t _ => hf t

theorem prod_slots_le (n B : ℕ) (U : Finset <| AddrIdx P (J + F.ell) n B)
    (tgt : AddrIdx P (J + F.ell) n B → ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p) :
    (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) *
      (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
      (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) ≤
    ∏ j ∈ U, 2 * muHat F P n (birthAddressGroup <| Fintype.equivFin _ |>.symm j) (tgt j) := by
  have h0 := muHat_nonneg F P n hμ
  let ψ : BirthAddress P (J + F.ell) n B → ℝ := fun a =>
    if aIdx F J a ∈ U then 2 * muHat F P n (birthAddressGroup a) (tgt <| aIdx F J a) else 1
  have hU : (∏ j ∈ U, 2 * muHat F P n (birthAddressGroup <| Fintype.equivFin _ |>.symm j)
      (tgt j)) = ∏ a, ψ a := by
    rw [← Finset.univ_inter U, ← Finset.prod_ite_mem,
      ← Fintype.equivFin (BirthAddress P (J + F.ell) n B) |>.prod_comp]
    apply Finset.prod_congr rfl
    intro a _
    rw [Equiv.symm_apply_apply]
    rfl
  have hI : (∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inl x)) =
      ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) := by
    unfold slI
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    rcases x with ⟨g, h⟩
    rfl
  have hG : ∀ i : Fin <| n + 1, (∏ x : P.BigGroup × Fin B, ψ (.inr <| .inr (i, x))) =
      ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x) := by
    intro i
    unfold slG
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    rcases x with ⟨g, h⟩
    rfl
  have hE : ∀ i : Fin n, (∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inr <| .inl (i, x))) =
      ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) := by
    intro i
    unfold slE
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    rcases x with ⟨g, h⟩
    rfl
  have hsplit : (∏ a, ψ a) =
      (∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inl x)) *
        ((∏ i : Fin n, ∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inr <| .inl (i, x))) *
          ∏ i : Fin (n + 1), ∏ x : P.BigGroup × Fin B, ψ (.inr <| .inr (i, x))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    congr 2
    · exact Fintype.prod_prod_type fun y => ψ <| .inr <| .inl y
    · exact Fintype.prod_prod_type fun z => ψ <| .inr <| .inr z
  rw [hU, hsplit, hI]
  simp only [hG, hE]
  have hle1 : (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) ≤
      ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) :=
    Finset.prod_le_prod₀ (fun x _ => h0 _ _) fun x _ => by linarith [h0 x.1 (valsI F J tgt x)]
  have hle2 : (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) ≤
      ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x) :=
    Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun x _ => h0 _ _)
      fun i _ => Finset.prod_le_prod₀ (fun x _ => h0 _ _)
        fun x _ => by linarith [h0 x.1 (valsG F J tgt i x)]
  have hn1 : 0 ≤ ∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x) :=
    Finset.prod_nonneg fun x _ => h0 _ _
  have hn2 : 0 ≤ ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ => h0 _ _
  have hn3 : 0 ≤ ∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ =>
      mul_nonneg two_pos.le <| h0 _ _
  have hn1' : 0 ≤ ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) := hn1.trans hle1
  calc _ ≤ (∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x)) *
        (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x)) *
        (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 hn2 hn1') hn3
    _ = _ := by ring

/-- The prescribed truncated absolute history sum, for fixed prescribed values. -/
theorem prescribed_sum_le (A : Model F P J m) (n B : ℕ) (rho theta v CG CE : ℝ)
    (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset <| P.Prime g.val), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter fun p => p ∉ forb, tiltedMu F P n g.val p)
    (hG : ∀ (i : Fin <| n + 1) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 1 i s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 1 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t *
        P.memoryWeight v t) ≤ CE * P.memoryWeight v s)
    (U : Finset <| AddrIdx P (J + F.ell) n B) (tgt : AddrIdx P (J + F.ell) n B → ℕ) :
    ∑' H : MemoryHistory A n,
        (if H.Valid ∧ H.Truncated B ∧ Prescribed B H U tgt then ‖H.Weight rho theta‖ else 0) ≤
      CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n *
        ∏ j ∈ U, 2 * muHat F P n (birthAddressGroup <| Fintype.equivFin _ |>.symm j) (tgt j) := by
  have hv0 : 0 ≤ v := le_trans zero_le_one hv
  have hw0 : ∀ t : P.MemoryState <| J + F.ell, 0 ≤ P.memoryWeight v t := fun t => pow_nonneg hv0 _
  have hw1 : ∀ t : P.MemoryState <| J + F.ell, 1 ≤ P.memoryWeight v t := fun t => one_le_pow₀ hv
  have h0 := muHat_nonneg F P n hμ
  let Φ0 := initMult (F := F) (J := J) U tgt
  let φG : Fin (n + 1) → (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℝ :=
    fun i => ghostMult (slG F J U i) <| valsG F J tgt i
  let φE : Fin n → (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℝ :=
    fun i => edgeMult A (slE F J U i) <| valsE F J tgt i
  let cG : Fin (n + 1) → ℝ := fun i =>
    (∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) * CG
  let cE : Fin n → ℝ := fun i =>
    (∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) * CE
  have hcG : ∀ i, 0 ≤ cG i := fun i =>
    mul_nonneg (Finset.prod_nonneg fun x _ => h0 _ _) hCG
  have hcE : ∀ i, 0 ≤ cE i := fun i =>
    mul_nonneg (Finset.prod_nonneg fun x _ => mul_nonneg two_pos.le <| h0 _ _) hCE
  have step1 : ∑' H : MemoryHistory A n,
      (if H.Valid ∧ H.Truncated B ∧ Prescribed B H U tgt then ‖H.Weight rho theta‖ else 0) ≤
      ∑ d : BoundedHistoryData A n B,
        (if mkH d |>.Valid then ‖mkH d |>.Weight rho theta‖ * localFactorR A n Φ0 φG φE (mkH d)
          else 0) := by
    rw [tsum_truncR A n B _ fun H hH => ite_eq_right fun h => hH h.2.1]
    apply Finset.sum_le_sum
    intro d _
    by_cases hc : (mkH d).Valid ∧ (mkH d).Truncated B ∧ Prescribed B (mkH d) U tgt
    · rw [ite_eq_left hc, ite_eq_left hc.1, prescribed_local (mkH d) U tgt hc.2.2, mul_one]
    · rw [ite_eq_right hc]
      split_ifs
      · exact mul_nonneg (norm_nonneg _) <| localFactor_nonneg (mkH d) U tgt
      · exact le_rfl
  rw [history_sum_eq] at step1
  have hrowG : ∀ (i : Fin <| n + 1) (s : BoundedMemoryState P (J + F.ell) B),
      ∑ t : BoundedMemoryState P (J + F.ell) B,
        ghostK F J n rho i (φG i) s.val t.val * P.memoryWeight v t.val ≤
          cG i * P.memoryWeight v s.val := by
    intro i s
    have h1 := ghost_row_constrained F J n rho i B v hv0 hμ hmass1 (slG F J U i)
      (valsG F J tgt i) s.val
    have h2 := bms_sum_le_tsum (B := B)
      (fun t => absoluteScaledMemoryGhostKernel F J n rho 1 i s.val t * P.memoryWeight v t)
      (fun t => mul_nonneg (by
        unfold absoluteScaledMemoryGhostKernel
        split_ifs
        · exact Finset.sum_nonneg fun c _ => by split_ifs <;> positivity
        · exact le_rfl) <| hw0 t) (hG i s.val).1
    have hP : 0 ≤ ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
      Finset.prod_nonneg fun x _ => h0 _ _
    calc _ ≤ _ := h1
      _ ≤ (∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
            (CG * P.memoryWeight v s.val) :=
          mul_le_mul_of_nonneg_left (h2.trans (hG i s.val).2) hP
      _ = _ := by simp only [cG]; ring
  have hrowE : ∀ (i : Fin n) (s : BoundedMemoryState P (J + F.ell) B),
      ∑ t : BoundedMemoryState P (J + F.ell) B,
        edgeK A n rho theta i (φE i) s.val t.val * P.memoryWeight v t.val ≤
          cE i * P.memoryWeight v s.val := by
    intro i s
    have h1 := edge_row_constrained A n rho theta i B v hv0 hμ hmassJ (slE F J U i)
      (valsE F J tgt i) s.val
    have h2 := bms_sum_le_tsum (B := B)
      (fun t => absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s.val t *
        P.memoryWeight v t)
      (fun t => mul_nonneg (Erdos821.P3Tail.edgeKernel_nonneg _ n rho theta i _ _) <| hw0 t)
      (hE i s.val).1
    have hP : 0 ≤ ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) :=
      Finset.prod_nonneg fun x _ => mul_nonneg two_pos.le <| h0 _ _
    calc _ ≤ _ := h1
      _ ≤ (∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) *
            (CE * P.memoryWeight v s.val) :=
          mul_le_mul_of_nonneg_left (h2.trans (hE i s.val).2) hP
      _ = _ := by simp only [cE]; ring
  have hpath := pathSumR_le (fun s : BoundedMemoryState P (J + F.ell) B => P.memoryWeight v s.val)
    n
    (fun i (s t : BoundedMemoryState P (J + F.ell) B) => ghostK F J n rho i (φG i) s.val t.val)
    (fun i (s t : BoundedMemoryState P (J + F.ell) B) => edgeK A n rho theta i (φE i) s.val t.val)
    cG cE
    (fun i s t => ghostK_nonneg F J n rho i _ (fun s t c => by
      simp only [φG, ghostMult]; split_ifs <;> norm_num) _ _)
    (fun i s t => edgeK_nonneg A n rho theta i _ (fun s t c => by
      simp only [φE, edgeMult]; split_ifs <;> norm_num) _ _)
    hcG hcE hrowG hrowE
    (fun s => if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0)
    (fun s => if ∀ g, s.val.2.2 g = 0 then 1 else 0)
    (fun s => by
      split_ifs
      · exact mul_nonneg (abs_nonneg _) <| by simp only [Φ0, initMult]; split_ifs <;> norm_num
      · exact le_rfl)
    (fun s => by split_ifs <;> norm_num)
    (fun s => by
      split_ifs
      · exact hw1 s.val
      · exact hw0 s.val)
  have hstart : ∑ s : BoundedMemoryState P (J + F.ell) B,
      (if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0) *
        P.memoryWeight v s.val ≤
      (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) * initialMemoryBoundaryMass A n := by
    have hrw : ∀ s : BoundedMemoryState P (J + F.ell) B,
        (if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0) *
          P.memoryWeight v s.val =
        (if ∀ x ∈ slI F J U, (s.val.2.1 x.1.val x.2).val = valsI F J tgt x
          then initTerm F J n s.val else 0) := by
      intro s
      by_cases hem : ∀ g, s.val.2.2 g = 0
      · have hsz : P.memorySize s.val = 0 := by
          simp [PrimeGroups.memorySize, hem]
        have hw : P.memoryWeight v s.val = 1 := by
          simp [PrimeGroups.memoryWeight, hsz]
        rw [ite_eq_left hem, hw, mul_one]
        simp only [Φ0, initMult, initTerm, ite_eq_left hem]
        split_ifs <;> ring
      · rw [ite_eq_right hem, zero_mul]
        simp only [initTerm, ite_eq_right hem]
        split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun s _ => hrw s]
    have hI0 : 0 ≤ ∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x) :=
      Finset.prod_nonneg fun x _ => h0 _ _
    exact init_slots F J n B hμ hmass1 (valsI F J tgt) (slI F J U) |>.trans
      <| mul_le_mul_of_nonneg_left (initTerm_sum_le A n B) hI0
  have hIBM : 0 ≤ initialMemoryBoundaryMass A n :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprodG : (∏ i, cG i) = (∏ i : Fin (n + 1),
      ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) * CG ^ (n + 1) := by
    simp only [cG, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprodE : (∏ i, cE i) = (∏ i : Fin n,
      ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) * CE ^ n := by
    simp only [cE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hslots := prod_slots_le n B U tgt hμ
  have hK : 0 ≤ CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n :=
    mul_nonneg (mul_nonneg (pow_nonneg hCG _) <| pow_nonneg hCE _) hIBM
  have hn2 : 0 ≤ ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ => h0 _ _
  have hn3 : 0 ≤ ∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ =>
      mul_nonneg two_pos.le <| h0 _ _
  have hcGE : 0 ≤ (∏ i, cG i) * (∏ i, cE i) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hcG i) <| Finset.prod_nonneg fun i _ => hcE i
  calc _ ≤ _ := step1
    _ ≤ _ := hpath
    _ ≤ (∏ i, cG i) * (∏ i, cE i) *
          ((∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) *
            initialMemoryBoundaryMass A n) := mul_le_mul_of_nonneg_left hstart hcGE
    _ = CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n *
          ((∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) *
            (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
            (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x))) := by
        rw [hprodG, hprodE]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hslots hK

end

/-! A birth event is covered by the prescriptions of block values (one value per block, in
its pivot's group); summing the prescription bounds over the block values gives one tilted
moment per block, hence `(C / Pstar) ^ rank`. -/

open Erdos821.Blueprint.Graph hiding permuteActive
open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High
attribute [local instance] Classical.propDecidable
attribute [local instance] bmsFintype ghostChoiceFintype edgeChoiceFintype
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

instance pivotAssignmentFintype {n B : ℕ} (pi : Finset <| Finset <| AddrIdx P (J + F.ell) n B)
    (hpi : BirthCollection pi) : Fintype <| PivotAssignment pi hpi := by
  unfold PivotAssignment
  infer_instance

section
variable {A : Model F P J m} {n B : ℕ} (H : MemoryHistory A n)
  (pi : Finset <| Finset <| AddrIdx P (J + F.ell) n B) (hpi : BirthCollection pi)
  (values : PivotAssignment pi hpi)

/-- The prescribed value of an address of the collection: its block's value. -/
def blockTarget (j : AddrIdx P (J + F.ell) n B) : ℕ :=
  if hj : j ∈ performedAddressSet pi then (values <| blockContaining pi j hj).val else 0

theorem prescribed_of_compatible (hc : PivotCompatible H pi hpi values) :
    Prescribed B H (performedAddressSet pi) <| blockTarget pi hpi values := by
  intro j hj
  have hmem := blockContaining_mem pi j hj
  have h := hc (blockContaining pi j hj) j hmem
  refine ⟨h.1, ?_⟩
  rw [h.2]
  unfold blockTarget
  rw [dite_eq_left hj]

end

/-- The literal high-rank expression is covered by the prescriptions of block values. -/
theorem highRank_le_assign (A : Model F P J m) (n B : ℕ) (rho theta : ℝ)
    (pi : Finset <| Finset <| AddrIdx P (J + F.ell) n B) (hpi : BirthCollection pi) :
    highRankHistoryExpression A n B rho theta pi ≤
      ∑ values : PivotAssignment pi hpi, ∑' H : MemoryHistory A n,
        (if H.Valid ∧ H.Truncated B ∧
            Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖H.Weight rho theta‖ else 0) := by
  unfold highRankHistoryExpression
  rw [tsum_truncR A n B _ fun H hH => ite_eq_right fun h => hH h.2.1]
  have htr : ∀ values : PivotAssignment pi hpi, (∑' H : MemoryHistory A n,
      (if H.Valid ∧ H.Truncated B ∧
          Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values)
        then ‖H.Weight rho theta‖ else 0)) =
      ∑ d : BoundedHistoryData A n B,
        (if (mkH d).Valid ∧ (mkH d).Truncated B ∧
            Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖mkH d |>.Weight rho theta‖ else 0) :=
    fun values => tsum_truncR A n B _ fun H hH => ite_eq_right fun h => hH h.2.1
  rw [Finset.sum_congr rfl fun v _ => htr v, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  by_cases hc : (mkH d).Valid ∧ (mkH d).Truncated B ∧
      birthEvent (mkH d |>.performedFin B) (mkH d |>.valueFin B) pi
  · rw [ite_eq_left hc]
    obtain ⟨values, hv⟩ := birthEvent_iff_exists_pivotAssignment (mkH d) pi hpi |>.mp hc.2.2
    have hpre := prescribed_of_compatible (mkH d) pi hpi values hv
    calc ‖mkH d |>.Weight rho theta‖
        = (if (mkH d).Valid ∧ (mkH d).Truncated B ∧
            Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖mkH d |>.Weight rho theta‖ else 0) := by rw [ite_eq_left ⟨hc.1, hc.2.1, hpre⟩]
      _ ≤ _ := Finset.single_le_sum (f := fun values : PivotAssignment pi hpi =>
            if (mkH d).Valid ∧ (mkH d).Truncated B ∧
              Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
            then ‖mkH d |>.Weight rho theta‖ else 0)
          (fun v _ => by split_ifs <;> simp) <| Finset.mem_univ values
  · rw [ite_eq_right hc]
    exact Finset.sum_nonneg fun v _ => by split_ifs <;> simp

variable {n B : ℕ} (x : ℝ) (hP : P.Admissible F x)
  (hcut : (n + 1 : ℝ) ≤ Real.exp (L x ^ F.c) / 2)
  (pi : Finset <| Finset <| AddrIdx P (J + F.ell) n B) (hpi : BirthCollection pi)

theorem muHat_le_block (C : {C // C ∈ pi}) (p : P.Prime (blockPivotGroup pi hpi C).val)
    (hμ : ∀ (g : P.BigGroup) (q : P.Prime g.val), 0 < tiltedMu F P n g.val q)
    (j : AddrIdx P (J + F.ell) n B) :
    muHat F P n (birthAddressGroup <| Fintype.equivFin _ |>.symm j) p.val ≤
      tiltedMu F P n (blockPivotGroup pi hpi C).val p := by
  by_cases hg : birthAddressGroup (Fintype.equivFin (BirthAddress P (J + F.ell) n B) |>.symm j) =
      blockPivotGroup pi hpi C
  · rw [hg, muHat_of_mem]
  · have h0 : muHat F P n (birthAddressGroup <| Fintype.equivFin _ |>.symm j) p.val = 0 := by
      unfold muHat
      rw [dite_eq_right]
      intro hmem
      exact hg <| big_groups_eq_of_common_prime _ _ p.val hmem p.property
    rw [h0]
    exact hμ _ _ |>.le

include hP hcut in
/-- Summing the prescription products over the block values: one tilted moment per block. -/
theorem assign_sum_le :
    ∑ values : PivotAssignment pi hpi, ∏ j ∈ performedAddressSet pi,
        2 * muHat F P n (birthAddressGroup <| Fintype.equivFin _ |>.symm j)
          (blockTarget pi hpi values j) ≤
      (16 / (F.vMin * Real.exp (L x ^ F.c))) ^ birthRank pi := by
  have hμ :=
    fun g q => tiltedMu_group_mass_bounds F P x n hP hcut g |>.1 q |>.1
  set X : ℝ := 2 / (F.vMin * Real.exp (L x ^ F.c)) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact div_nonneg (by norm_num) <| mul_nonneg F.vMin_pos.le (Real.exp_pos _).le
  have hY : 16 / (F.vMin * Real.exp (L x ^ F.c)) = 8 * X := by rw [hX]; ring
  let H : (C : {C // C ∈ pi}) → P.Prime (blockPivotGroup pi hpi C).val → ℝ := fun C p =>
    ∏ j ∈ C.val, 2 * muHat F P n (birthAddressGroup <| Fintype.equivFin _ |>.symm j) p.val
  have hstep1 : ∀ values : PivotAssignment pi hpi,
      (∏ j ∈ performedAddressSet pi,
        2 * muHat F P n (birthAddressGroup <| Fintype.equivFin _ |>.symm j)
          (blockTarget pi hpi values j)) = ∏ C : {C // C ∈ pi}, H C (values C) := by
    intro values
    unfold performedAddressSet
    rw [Finset.prod_biUnion (s := pi) (t := id) hpi.2, ← Finset.prod_coe_sort pi]
    apply Finset.prod_congr rfl
    intro C _
    apply Finset.prod_congr rfl
    intro j hj
    have hjU : j ∈ performedAddressSet pi := Finset.mem_biUnion.2 ⟨C.val, C.property, hj⟩
    rw [show blockTarget pi hpi values j = (values C).val by
      unfold blockTarget
      rw [dite_eq_left hjU, blockContaining_eq pi hpi j hjU C.val C.property hj]]
  rw [Finset.sum_congr rfl fun v _ => hstep1 v]
  have hstep2 : (∑ values : PivotAssignment pi hpi, ∏ C : {C // C ∈ pi}, H C (values C)) =
      ∏ C : {C // C ∈ pi}, ∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [hstep2, hY]
  have hblock : ∀ C : {C // C ∈ pi},
      (∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p) ≤ (8 * X) ^ (C.val.card - 1) := by
    intro C
    have hk : 2 ≤ C.val.card := hpi.1 C.val C.property
    have hle : ∀ p, H C p ≤ (2 * tiltedMu F P n (blockPivotGroup pi hpi C).val p) ^ C.val.card := by
      intro p
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod₀
      · intro j _
        exact mul_nonneg two_pos.le <| muHat_nonneg F P n hμ _ _
      · intro j _
        exact mul_le_mul_of_nonneg_left (muHat_le_block pi hpi C p hμ j) two_pos.le
    have hmom := tiltedMu_power_sum_bound F P x n hP hcut (blockPivotGroup pi hpi C)
      C.val.card <| by omega
    obtain ⟨r, hr⟩ : ∃ r, C.val.card = r + 1 := ⟨C.val.card - 1, by omega⟩
    have hr1 : 1 ≤ r := by omega
    calc _
        ≤ _ :=
          Finset.sum_le_sum fun p _ => hle p
      _ ≤ 2 ^ C.val.card * (2 * X ^ (C.val.card - 1)) :=
        le_of_eq_of_le (by
          rw [Finset.mul_sum]
          ring) <| mul_le_mul_of_nonneg_left hmom <| by positivity
      _ = 4 * (2 * X) ^ r := by rw [hr, Nat.add_sub_cancel, pow_succ, mul_pow]; ring
      _ ≤ 4 ^ r * (2 * X) ^ r := by
          bound
      _ = _ := by rw [hr, Nat.add_sub_cancel, ← mul_pow]; ring
  exact le_of_le_of_eq (Finset.prod_le_prod₀ (fun C _ => Finset.sum_nonneg fun p _ =>
          Finset.prod_nonneg fun j _ => mul_nonneg two_pos.le <| muHat_nonneg F P n hμ _ _)
          fun C _ => hblock C) (by
        rw [Finset.prod_pow_eq_pow_sum, birthRank]
        congr 1
        exact Finset.sum_coe_sort pi (·.card - 1))

end Erdos821.P3High
