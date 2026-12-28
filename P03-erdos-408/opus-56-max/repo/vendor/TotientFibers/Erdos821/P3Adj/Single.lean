module

public import Erdos821.P3Adj.Factor
public import Erdos821.P3Adj.Basic
public import Erdos821.P3Adj.Weight
public import Erdos821.P3Adj.FiberA
public import Erdos821.P3Adj.FiberP
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Adj

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {P : PrimeGroups} {F : FixedData} {n : ℕ} {rho d : ℝ} {i : Fin (n + 1)}

variable {g : P.BigGroup} {s0 t0 : P.Memory g.val}

/-- Per-group reversal factor: `(d * V) ^ (card t - card s)` as in `ghostReversalFactor`. -/
def singleReversal (P : PrimeGroups) (d) (g : P.BigGroup)
    (s0 t0 : P.Memory g.val)  :=
  (d * P.V g.val) ^ (t0.card - (s0.card : ℤ))

/-- A birth batch contains only zero-residue particles. -/
lemma birth_batch_zero {b : ℕ} (p : Fin b → P.Prime g.val)
    (v) (hv : v.2 ≠ 0) :
    (zeroBirthBatch (P := P) (g := g.val) p).count v = 0 := by
  rw [Multiset.count_eq_zero_of_notMem]
  intro hmem
  unfold zeroBirthBatch at hmem
  rw [Multiset.mem_coe] at hmem
  grind

/-- A valid single transition preserves all nonzero counts. -/
lemma singleValid_preserves_nonzero {A } {b }
    {p }
    (hvalid : singleValid (P := P) (g := g) s0 t0 A b p)
    (v) (hv : ¬ isZeroParticle (P := P) (g := g) v) :
    s0.count v = t0.count v := by
  obtain ⟨hsub, heq⟩ := hvalid
  have hdel : (deleteMemoryIndices s0 A).count v = s0.count v :=
    by rw [delete_count_Sv s0 A v, Finset.sdiff_eq_self_of_disjoint ((Sv_disjoint_zero (P := P) (g := g) s0 v hv).mono_right hsub), Sv_card s0 v]
  have hbirth : (zeroBirthBatch (P := P) (g := g.val) p).count v = 0 := birth_batch_zero p v hv
  have hcount : (deleteMemoryIndices s0 A + zeroBirthBatch (P := P) (g := g.val) p).count v =
      t0.count v := by grind
  have hadd : (deleteMemoryIndices s0 A + zeroBirthBatch (P := P) (g := g.val) p).count v =
      (deleteMemoryIndices s0 A).count v + (zeroBirthBatch (P := P) (g := g.val) p).count v :=
    Multiset.count_add _ _ _
  omega

/-- Single kernel vanishes on nonzero mismatch. -/
lemma singleKernel_eq_zero_of_mismatch
    (hmis : ∃ v, ¬ isZeroParticle v ∧ s0.count v ≠ t0.count v)
    (F) (n) (rho d) (i) :
    singleKernel F n rho d i g s0 t0 = 0 := by
  unfold singleKernel
  apply Finset.sum_eq_zero
  intro A _
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro p _
  rw [ite_eq_right]
  intro hvalid
  grind [singleValid_preserves_nonzero]

/-- Cancellation for multiset addition via counts. -/
lemma add_cancel_left (u a b : P.Memory g.val) (h : u + a = u + b) : a = b := by
  apply Multiset.ext.mpr
  intro v
  have hc := congrArg (Multiset.count v) h
  simp only [Multiset.count_add] at hc
  omega

/-- Surviving plus birth equals target iff birth is the difference. -/
lemma birth_eq_diff_iff (u t m : P.Memory g.val) (hle : u ≤ t) (hmd : m = t - u)
    (birth) : u + birth = t ↔ birth = m := by
  have h2 : u + m = t := by
    rw [hmd, add_comm]
    exact Multiset.add_sub_cancel hle
  grind [add_cancel_left]

/-- Sum over birth batches for fixed deletion and birth size, assuming deletion is
zero-contained and survivor lies below target. -/
lemma sum_p_eq (F) (n) (rho d) (i)
    (g) (s0 t0) (A)
    (b)
    (hA_sub : A ⊆ zeroMemoryIndices s0)
    (hrho : 0 < rho) (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val)
    (hle_t : deleteMemoryIndices s0 A ≤ t0) :
    (∑ p : Fin b.val → P.Prime g.val,
      if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) =
    (eta F n i / rho) ^ A.card *
      (visitQ F.q n i / rho ^ 2) ^
        ((zeroMemoryIndices s0).card - A.card) *
    ((b.val.factorial : ℝ)⁻¹ *
      ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) *
    ((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card *
      ((t0 - deleteMemoryIndices s0 A).map
        (fun w => tiltedMu F P n g.val w.1)).prod) := by
  have hvalid_iff : ∀ p : Fin b.val → P.Prime g.val,
      singleValid (P := P) (g := g) s0 t0 A b p ↔
        zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A := by
    intro p
    constructor
    · intro h
      exact (birth_eq_diff_iff _ t0 _ hle_t rfl _).mp h.2
    · intro h
      have hbase_eq : deleteMemoryIndices s0 A + (t0 - deleteMemoryIndices s0 A) = t0 := by
        rw [add_comm]
        exact Multiset.add_sub_cancel hle_t
      exact ⟨hA_sub, by grind⟩
  have habs : ∀ p : Fin b.val → P.Prime g.val,
      |singleWeight F n rho i g s0 t0 A b p| =
      (eta F n i / rho) ^ A.card *
      (visitQ F.q n i / rho ^ 2) ^
        ((zeroMemoryIndices s0).card - A.card) *
      (b.val.factorial : ℝ)⁻¹ *
      (eta F n i * P.V g.val / rho) ^ b.val *
      ∏ h : Fin b.val, tiltedMu F P n g.val (p h) :=
    fun p => by
        unfold singleWeight
        have heta : 0 < eta F n i := eta_pos F n i
        rw [show -eta F n i / rho = -(eta F n i / rho) by ring, show -eta F n i * P.V g.val / rho = -(eta F n i * P.V g.val / rho) by ring]
        simp only [abs_mul, abs_pow, abs_neg, abs_of_pos (div_pos heta hrho), abs_of_pos (show 0 < eta F n i * P.V g.val / rho by positivity),
          abs_of_pos (div_pos (show 0 < visitQ F.q n i by
              unfold visitQ
              by_cases h : i.val = 0 ∨ i.val = n
              · rw [ite_eq_left h]
                exact Real.sqrt_pos.mpr F.q_pos
              · rw [ite_eq_right h]
                exact F.q_pos) (pow_pos hrho 2)), abs_of_pos (show 0 < (b.val.factorial : ℝ)⁻¹ by positivity), abs_of_pos (show 0 < ∏ h : Fin b.val, tiltedMu F P n g.val (p h) by
              apply Finset.prod_pos
              intro h _
              unfold tiltedMu
              apply inv_pos.mpr
              apply mul_pos
              apply mul_pos
              · exact hV
              · exact Nat.cast_pos.mpr (P.prime (↑g) (p h).val (p h).property).pos
              · exact hbase _)]
  have hterm : ∀ p : Fin b.val → P.Prime g.val,
      (if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) =
      (eta F n i / rho) ^ A.card *
        (visitQ F.q n i / rho ^ 2) ^
          ((zeroMemoryIndices s0).card - A.card) *
        ((b.val.factorial : ℝ)⁻¹ *
          (eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
      if zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A then
        ∏ h : Fin b.val, tiltedMu F P n g.val (p h)
      else 0 := by
    grind
  have hconst : ∀ p : Fin b.val → P.Prime g.val,
      (if zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A then
        ∏ h : Fin b.val, tiltedMu F P n g.val (p h)
      else 0) =
      if zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A then
        ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod
      else 0 := by
    intro p
    by_cases h : zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A
    · simp only [ite_eq_left h]
      rw [← h]
      unfold zeroBirthBatch
      rw [Multiset.map_coe, Multiset.prod_coe, show (List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))).map (fun u => tiltedMu F P n g.val u.1) = List.ofFn (fun i => tiltedMu F P n g.val (p i)) by
          rw [List.map_ofFn]
          rfl, Fin.prod_ofFn]
    grind
  have hsum_congr : ∑ p : Fin b.val → P.Prime g.val,
      (if zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A then
        ∏ h : Fin b.val, tiltedMu F P n g.val (p h)
      else 0) =
      ∑ p : Fin b.val → P.Prime g.val,
      if zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A then
        ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod
      else 0 :=
    by grind
  have hsum : ∑ p : Fin b.val → P.Prime g.val,
      (if zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A then
        ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod
      else 0) =
      (fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card *
        ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod := by
    rw [show ∑ p : Fin b.val → P.Prime g.val, (if zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A then ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod else 0) = ∑ p ∈ fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val, ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod from (Finset.sum_filter _ _).symm, Finset.sum_const, nsmul_eq_mul]
  calc _
      = (eta F n i / rho) ^ A.card *
          (visitQ F.q n i / rho ^ 2) ^
            ((zeroMemoryIndices s0).card - A.card) *
          ((b.val.factorial : ℝ)⁻¹ *
            (eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
        ∑ p : Fin b.val → P.Prime g.val,
          if zeroBirthBatch (P := P) (g := g.val) p = t0 - deleteMemoryIndices s0 A then
            ∏ h : Fin b.val, tiltedMu F P n g.val (p h)
          else 0 := by
        rw [Finset.sum_congr rfl (fun p _ => hterm p)]
        rw [Finset.mul_sum]
    _ = (eta F n i / rho) ^ A.card *
          (visitQ F.q n i / rho ^ 2) ^
            ((zeroMemoryIndices s0).card - A.card) *
        ((b.val.factorial : ℝ)⁻¹ *
          ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) *
        ((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card *
          ((t0 - deleteMemoryIndices s0 A).map
            (fun w => tiltedMu F P n g.val w.1)).prod) := by
        grind

/-- Real form of the birth fiber cancellation. -/
lemma birth_fiber_real (m) (b)
    (hvalid : birthValid (P := P) (g := g) m b) :
    (b.factorial : ℝ) ⁻¹ * (fiberP (P := P) (g := g) m b).card =
      (∏ v : P.Particle g.val, ((m.count v).factorial : ℝ)) ⁻¹ := by
  have hcard_eq : (fiberP (P := P) (g := g) m b).card =
      if birthValid (P := P) (g := g) m b then
        b.factorial / ∏ v : P.Particle g.val, (m.count v).factorial
      else 0 := fiberP_card (P := P) (g := g) (b := b) m
  rw [ite_eq_left hvalid] at hcard_eq
  have hdvd := show ∏ v : P.Particle g.val, (m.count v).factorial ∣ b.factorial by
      have hsum : ∑ v ∈ Finset.univ, m.count v = b := by
        rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
        exact hvalid.1
      have h1 := Nat.prod_factorial_dvd_factorial_sum Finset.univ
        m.count
      grind
  have hbne : (b.factorial : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hcast : (b.factorial / ∏ v : P.Particle g.val, (m.count v).factorial : ℕ) =
      (b.factorial : ℝ) / ((∏ v : P.Particle g.val, (m.count v).factorial : ℕ) : ℝ) :=
    Nat.cast_div hdvd (by exact_mod_cast ne_of_gt (by positivity))
  have hprod : ∏ v : P.Particle g.val, (m.count v).factorial =
      ∏ v : P.Particle g.val, ((m.count v).factorial : ℝ) := by
    push_cast
    ring
  grind

/-- Card of birth difference is bounded by target. -/
lemma birthDiff_card_le (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card))
 :
    (t0 - deleteMemoryIndices s0 A).card ≤ t0.card := Multiset.card_le_card (by simp)

/-- Per-survivor term for the single-group kernel. -/
def perU_term (F) (n) (rho d) (i)
    (g : P.BigGroup) (s0 t0 u : P.Memory g.val)  :=
  if _ : u ≤ t0 then
    if _ : birthValid (P := P) (g := g) (t0 - u) (t0 - u).card then
      (eta F n i / rho) ^ (s0.card - u.card) *
        (visitQ F.q n i / rho ^ 2) ^
          ((zeroMemoryIndices s0).card - (s0.card - u.card)) *
      ((eta F n i * P.V g.val / rho) ^ (t0 - u).card *
        d ^ (t0 - u).card *
        (((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod *
          (∏ v : P.Particle g.val,
            (((t0 - u).count v).factorial : ℝ)) ⁻¹))
    else 0
  else 0

section
variable (s : P.Memory g.val)

/-- Zero-index count equals sum over zero particle counts. -/
lemma zeroCard_eq_sum :
    (zeroMemoryIndices s).card =
      ∑ v ∈ Finset.univ.filter (fun v => v.2 = 0),
        s.count v := by
  rw [show zeroMemoryIndices s = (Finset.univ.filter (fun v => v.2 = 0)).biUnion (Sv (P := P) (g := g) s) by
      apply Finset.ext
      intro k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hk
        have hk_mem : k ∈ Sv (P := P) (g := g) s (memoryEntry s k) :=
          mem_Sv_self s k
        have hz : (memoryEntry s k).2 = 0 := by
          unfold zeroMemoryIndices at hk
          grind
        grind
      · rintro ⟨v, hv_zero, hkv⟩
        have hv_eq : memoryEntry s k = v := by
          unfold Sv at hkv
          grind
        unfold zeroMemoryIndices
        grind, Finset.card_biUnion (by
    intro v hv w hw hvw
    exact Sv_disjoint s v w hvw)]
  apply Finset.sum_congr rfl
  intro v _
  rw [Sv_card s v]

/-- Nonzero total equals total minus zero count. -/
lemma card_sub_zero_eq_sum_nonzero :
    s.card - (zeroMemoryIndices s).card =
      ∑ v ∈ Finset.univ.filter (fun v => v.2 ≠ 0),
        s.count v := by
  have hsum_all : ∑ v ∈ Finset.univ, s.count v = s.card := by
    rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
  have hpart : Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0) ∪
      Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0) =
      Finset.univ :=
    Finset.filter_union_filter_not_eq _ _
  have hsum_split : ∑ v ∈ Finset.univ, s.count v =
      ∑ v ∈ Finset.univ.filter (fun v => v.2 = 0), s.count v +
      ∑ v ∈ Finset.univ.filter (fun v => ¬ v.2 = 0), s.count v := by
    have h1 : ∑ v ∈ Finset.univ.filter (fun v => v.2 = 0) ∪
        Finset.univ.filter (fun v => ¬ v.2 = 0), s.count v =
        ∑ v ∈ Finset.univ.filter (fun v => v.2 = 0), s.count v +
        ∑ v ∈ Finset.univ.filter (fun v => ¬ v.2 = 0), s.count v :=
      Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)
    grind
  grind [zeroCard_eq_sum]

end

/-- Single kernel as image sum over survivors. -/
lemma singleKernel_eq_image_sum (F) (n) (rho d) (i)
    (g) (s0 t0)
    (hrho : 0 < rho) (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val) :
    singleKernel F n rho d i g s0 t0 =
    ∑ u ∈ Finset.image (fun A => deleteMemoryIndices s0 A)
      (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0)),
      (fiberA (P := P) (g := g) s0 u).card *
        perU_term F n rho d i g s0 t0 u := by
  have hS_eq : ∀ A : Finset (Fin s0.card),
      (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
        if singleValid (P := P) (g := g) s0 t0 A b p then
          |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
        else 0) =
      if A ⊆ zeroMemoryIndices s0 then
        perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A)
      else 0 := by
    intro A
    by_cases hsub : A ⊆ zeroMemoryIndices s0
    · rw [ite_eq_left hsub]
      by_cases hle_t : deleteMemoryIndices s0 A ≤ t0
      · by_cases hvalid0 : birthValid (P := P) (g := g)
            (t0 - deleteMemoryIndices s0 A) (t0 - deleteMemoryIndices s0 A).card
        · have hsum := show (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val, if singleValid (P := P) (g := g) s0 t0 A b p then |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val else 0) = (eta F n i / rho) ^ A.card * (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices s0).card - A.card) * ((eta F n i * P.V g.val / rho) ^ (t0 - deleteMemoryIndices s0 A).card * d ^ (t0 - deleteMemoryIndices s0 A).card * (((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod * (∏ v : P.Particle g.val, (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)) ⁻¹)) by
            let b0 : Fin (t0.card + 1) :=
              ⟨(t0 - deleteMemoryIndices s0 A).card, Nat.lt_succ_of_le (birthDiff_card_le s0 t0 A)⟩
            have hb0_val : b0.val = (t0 - deleteMemoryIndices s0 A).card := rfl
            have hS_b : ∀ b : Fin (t0.card + 1),
                (∑ p : Fin b.val → P.Prime g.val,
                  if singleValid (P := P) (g := g) s0 t0 A b p then
                    |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
                  else 0) =
                (eta F n i / rho) ^ A.card *
                  (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                    ((zeroMemoryIndices s0).card - A.card) *
                ((b.val.factorial : ℝ)⁻¹ *
                  ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
                  (((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ) *
                    ((t0 - deleteMemoryIndices s0 A).map
                      (fun w => tiltedMu F P n g.val w.1)).prod)) := by
              intro b
              have h := sum_p_eq F n rho d i g s0 t0 A b hsub hrho hV hbase hle_t
              grind
            have hT_b : ∀ b : Fin (t0.card + 1),
                (b.val.factorial : ℝ)⁻¹ *
                  ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
                  (((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ) *
                    ((t0 - deleteMemoryIndices s0 A).map
                      (fun w => tiltedMu F P n g.val w.1)).prod) =
                ((t0 - deleteMemoryIndices s0 A).map
                  (fun w => tiltedMu F P n g.val w.1)).prod *
                if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
                  (eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val *
                    (∏ v : P.Particle g.val,
                      (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)) ⁻¹
                else 0 := by
              intro b
              by_cases hvalid : birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val
              · simp only [ite_eq_left hvalid]
                calc (b.val.factorial : ℝ)⁻¹ *
                      ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
                      (((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ) *
                        ((t0 - deleteMemoryIndices s0 A).map
                          (fun w => tiltedMu F P n g.val w.1)).prod)
                    = ((t0 - deleteMemoryIndices s0 A).map
                        (fun w => tiltedMu F P n g.val w.1)).prod *
                      ((b.val.factorial : ℝ)⁻¹ *
                        ((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ) *
                        ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) := by
                        ring
                  _ = ((t0 - deleteMemoryIndices s0 A).map
                        (fun w => tiltedMu F P n g.val w.1)).prod *
                      ((∏ v : P.Particle g.val,
                        (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)) ⁻¹ *
                        ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) := by
                        rw [birth_fiber_real  
                                _ b.val hvalid]
                  _ = _ := by ring
              · simp only [ite_eq_right hvalid, show (fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card = 0 by
                    have hcard_eq : (fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card =
                        if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
                          b.val.factorial / ∏ v : P.Particle g.val,
                            ((t0 - deleteMemoryIndices s0 A).count v).factorial
                        else 0 := fiberP_card (P := P) (g := g) (b := b.val) _
                    grind, Nat.cast_zero, mul_zero, zero_mul]
            have hS_eq : ∀ b : Fin (t0.card + 1),
                (∑ p : Fin b.val → P.Prime g.val,
                  if singleValid (P := P) (g := g) s0 t0 A b p then
                    |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
                  else 0) =
                (eta F n i / rho) ^ A.card *
                  (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                    ((zeroMemoryIndices s0).card - A.card) *
                  ((t0 - deleteMemoryIndices s0 A).map
                    (fun w => tiltedMu F P n g.val w.1)).prod *
                if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
                  (eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val *
                    (∏ v : P.Particle g.val,
                      (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)) ⁻¹
                else 0 := by
              grind
            have hsum_T : ∑ b : Fin (t0.card + 1),
                (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
                  (eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val *
                    (∏ v : P.Particle g.val,
                      (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)) ⁻¹
                else 0) =
                (eta F n i * P.V g.val / rho) ^ (t0 - deleteMemoryIndices s0 A).card *
                  d ^ (t0 - deleteMemoryIndices s0 A).card *
                  (∏ v : P.Particle g.val,
                    (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)) ⁻¹ := by
              have hsum_eq := Finset.sum_eq_single b0 (fun b _ hb => (show ∀ b : Fin (t0.card + 1), b ≠ b0 → (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) * (((∏ v : P.Particle g.val, (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹) else 0) = 0 by
                  intro b hb
                  have hnvalid : ¬ birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val := by
                    intro hv
                    exact (show b.val ≠ (t0 - deleteMemoryIndices s0 A).card by omega) hv.1.symm
                  grind) b hb)
                (absurd (Finset.mem_univ b0))
              grind
            calc _
                = (∑ b : Fin (t0.card + 1),
                  ((((eta F n i / rho) ^ A.card *
                    (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                      ((zeroMemoryIndices s0).card - A.card)) *
                    (((t0 - deleteMemoryIndices s0 A).map
                      (fun w => tiltedMu F P n g.val w.1)).prod)) *
                  (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
                    ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
                      (((∏ v : P.Particle g.val,
                        (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)
                  else 0))) := by
                  apply Finset.sum_congr rfl
                  grind
              _ = (((eta F n i / rho) ^ A.card *
                    (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                      ((zeroMemoryIndices s0).card - A.card)) *
                    (((t0 - deleteMemoryIndices s0 A).map
                      (fun w => tiltedMu F P n g.val w.1)).prod)) *
                  (∑ b : Fin (t0.card + 1),
                    (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
                      ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
                        (((∏ v : P.Particle g.val,
                          (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)
                    else 0)) := by
                  rw [Finset.mul_sum]
              _ = _ := by
                  grind
          have hcardA : A.card = s0.card - (deleteMemoryIndices s0 A).card :=
            by
                have hdel := show (deleteMemoryIndices s0 A).card = s0.card - A.card by
                    rw [(show (deleteMemoryIndices s0 A).card = (Finset.univ \ A).card by
                        unfold deleteMemoryIndices
                        simp)]
                    have huniv : (Finset.univ : Finset (Fin s0.card)).card = s0.card := by
                      simp
                    grind
                have hAle : A.card ≤ s0.card := by
                  have huniv : (Finset.univ : Finset (Fin s0.card)).card = s0.card := by
                    simp
                  have hle := Finset.card_le_card (Finset.subset_univ A)
                  omega
                omega
          have hperU : perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A) =
              ((eta F n i / rho) ^ A.card *
                (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                  ((zeroMemoryIndices s0).card - A.card)) *
              (((eta F n i * P.V g.val / rho) ^ (t0 - deleteMemoryIndices s0 A).card *
                d ^ (t0 - deleteMemoryIndices s0 A).card) *
                ((((t0 - deleteMemoryIndices s0 A).map
                  (fun w => tiltedMu F P n g.val w.1)).prod) *
                  (((∏ v : P.Particle g.val,
                    (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹))) := by
            unfold perU_term
            grind
          grind
        · have hsum0 := show (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val, if singleValid (P := P) (g := g) s0 t0 A b p then |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val else 0) = 0 by
            apply Finset.sum_eq_zero
            intro b _
            have hnvalid_b : ¬ birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val := by
              intro hv
              exact hvalid0 ⟨rfl, hv.2⟩
            rw [sum_p_eq F n rho d i g s0 t0 A b hsub hrho hV hbase hle_t]
            simp only [show (fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card = 0 by
                have hcard_eq : (fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card =
                    (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
                      b.val.factorial / ∏ v : P.Particle g.val,
                        ((t0 - deleteMemoryIndices s0 A).count v).factorial
                    else 0) := fiberP_card (P := P) (g := g) (b := b.val) _
                grind, Nat.cast_zero, mul_zero, zero_mul]
          have hperU0 : perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A) = 0 := by
            unfold perU_term
            grind
          grind
      · have hsum0 : (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
            if singleValid (P := P) (g := g) s0 t0 A b p then
              |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b _
          apply Finset.sum_eq_zero
          intro p _
          rw [ite_eq_right]
          intro hvalid
          exact hle_t (by rw [← hvalid.2]; simp)
        have hperU0 : perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A) = 0 := by
          unfold perU_term
          grind
        grind
    · rw [ite_eq_right hsub]
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro p _
      rw [ite_eq_right]
      intro hvalid
      exact hsub hvalid.1
  rw [show singleKernel F n rho d i g s0 t0 = ∑ A : Finset (Fin s0.card), (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val, if singleValid (P := P) (g := g) s0 t0 A b p then |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val else 0) by
      unfold singleKernel
      rfl]
  rw [← Finset.sum_subset (show (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0)) ⊆ Finset.univ from Finset.filter_subset _ _) (fun x _ hx => by
    grind), ← show (∑ A ∈ Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0), perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A)) = ∑ u ∈ Finset.image (deleteMemoryIndices s0) (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0)), ((fiberA (P := P) (g := g) s0 u).card) * perU_term F n rho d i g s0 t0 u by
      rw [← Finset.sum_fiberwise_of_maps_to' (show ∀ A ∈ Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0), (deleteMemoryIndices s0) A ∈ Finset.image (deleteMemoryIndices s0) (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0)) by grind)
            (perU_term F n rho d i g s0 t0)]
      apply Finset.sum_congr rfl
      intro u _
      rw [show (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0)).filter (fun A => deleteMemoryIndices s0 A = u) = fiberA (P := P) (g := g) s0 u by
          unfold fiberA
          grind, Finset.sum_const, nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  grind

/-- Real form of deletion fiber. -/
lemma fiberA_real (s u)
    (hvalid : nonzeroPreserved (P := P) (g := g) s u ∧ u ≤ s) :
    (fiberA (P := P) (g := g) s u).card =
      (∏ v : P.Particle g.val, ((s.count v).factorial : ℝ)) /
      ∏ v : P.Particle g.val,
        (u.count v).factorial * ((s.count v - u.count v).factorial : ℝ) := by
  rw [show (fiberA (P := P) (g := g) s u).card = ∏ v : P.Particle g.val, Nat.choose (s.count v) (u.count v) by
      have h := fiberA_card (P := P) (g := g) s u
      grind, show ∏ v : P.Particle g.val, Nat.choose (s.count v) (u.count v) = ∏ v : P.Particle g.val, (Nat.choose (s.count v) (u.count v) : ℝ) by
      push_cast
      ring]
  rw [Finset.prod_congr rfl (fun v _ => (show ∀ v : P.Particle g.val, Nat.choose (s.count v) (u.count v) = (s.count v).factorial / (((u.count v).factorial : ℝ) * ((s.count v - u.count v).factorial : ℝ)) by
      intro v
      have hmul := Nat.choose_mul_factorial_mul_factorial (Multiset.count_le_of_le v hvalid.2)
      have hDne : ((u.count v).factorial : ℝ) * ((s.count v - u.count v).factorial : ℝ) ≠ 0 :=
        by positivity
      have hcast : Nat.choose (s.count v) (u.count v) *
          (((u.count v).factorial : ℝ) * ((s.count v - u.count v).factorial : ℝ)) =
          (s.count v).factorial := by
        exact_mod_cast by grind
      grind) v), Finset.prod_div_distrib]

/-- Group mass denominator over univ equals over toFinset. -/
lemma mass_denom_eq_univ (g) (z : P.Memory g) :
    ∏ u ∈ z.toFinset, ((z.count u).factorial : ℝ) =
      ∏ v : P.Particle g, ((z.count v).factorial : ℝ) := by
  have h := Finset.prod_subset (Finset.subset_univ _) (fun v _ hv => (show ∀ v ∈ Finset.univ, v ∉ z.toFinset → (((z.count v).factorial : ℕ) : ℝ) = 1 by
      intro v _ hv
      have hmem : v ∉ z := by
        grind
      have hcount : z.count v = 0 :=
        Multiset.count_eq_zero_of_notMem hmem
      rw [hcount]
      simp) v (Finset.mem_univ v) hv)
  -- h : ∏ u ∈ toFinset, ... = ∏ v ∈ univ, ...? Actually prod_subset gives ∏ s = ∏ t when ...? Let's check direction: prod_subset (h : s ⊆ t) (hf : ∀ x ∈ t, x ∉ s → f x = 1) : ∏ x ∈ s, f x = ∏ x ∈ t, f x? Or opposite? Need to check: Finset.prod_subset : s ⊆ t → (∀ x ∈ t, x ∉ s → f x = 1) → ∏ x ∈ s, f x = ∏ x ∈ t, f x? Actually prod over smaller equals prod over larger when extra factors 1. Good. So h gives ∏ toFinset = ∏ univ. Good, which is exactly goal (LHS toFinset, RHS univ). Good.
  exact h

variable (F : FixedData) (n : ℕ)

/-- Symmetric factor (skeleton). -/
lemma Sym_eq_skeleton (g : P.BigGroup)
    (s0 t0 u : P.Memory g.val) (hu_s : u ≤ s0) (hu_t : u ≤ t0) :
    (s0.map (fun w => tiltedMu F P n g.val w.1)).prod /
      (∏ v : P.Particle g.val, ((s0.count v).factorial : ℝ)) *
      ((∏ v : P.Particle g.val, ((s0.count v).factorial : ℝ)) /
        ∏ v : P.Particle g.val,
          ((u.count v).factorial : ℝ) * ((s0.count v - u.count v).factorial : ℝ)) *
      (((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod /
        ∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ)) =
    (t0.map (fun w => tiltedMu F P n g.val w.1)).prod /
      (∏ v : P.Particle g.val, ((t0.count v).factorial : ℝ)) *
      ((∏ v : P.Particle g.val, ((t0.count v).factorial : ℝ)) /
        ∏ v : P.Particle g.val,
          ((u.count v).factorial : ℝ) * ((t0.count v - u.count v).factorial : ℝ)) *
      (((s0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod /
        ∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)) := by
  have hnum := by
      have hmult : s0 + (t0 - u) = t0 + (s0 - u) := by
        apply Multiset.ext.mpr
        intro v
        have hu_s_le : u.count v ≤ s0.count v :=
          Multiset.count_le_of_le v hu_s
        have hu_t_le : u.count v ≤ t0.count v :=
          Multiset.count_le_of_le v hu_t
        simp only [Multiset.count_add, Multiset.count_sub]
        omega
      have hmap : ((s0 + (t0 - u)).map (fun w => tiltedMu F P n g.val w.1)).prod =
          ((t0 + (s0 - u)).map (fun w => tiltedMu F P n g.val w.1)).prod := by
        grind
      rwa [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add] at hmap
  have hMs_ne : ∏ v : P.Particle g.val, (s0.count v).factorial ≠ 0 := by
    positivity
  have hMt_ne : ∏ v : P.Particle g.val, (t0.count v).factorial ≠ 0 := by
    positivity
  have hU_D_ne : ∏ v : P.Particle g.val,
      (u.count v).factorial * (s0.count v - u.count v).factorial ≠ 0 := by
    positivity
  have hU_M_ne : ∏ v : P.Particle g.val,
      (u.count v).factorial * (t0.count v - u.count v).factorial ≠ 0 := by
    positivity
  rw [show ∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ) = ∏ v : P.Particle g.val, ((s0.count v - u.count v).factorial : ℝ) from Finset.prod_congr rfl (fun v _ => by simp), show ∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ) = ∏ v : P.Particle g.val, ((t0.count v - u.count v).factorial : ℝ) from Finset.prod_congr rfl (fun v _ => by simp), show (s0.map (fun w => tiltedMu F P n g.val w.1)).prod / (∏ v : P.Particle g.val, ((s0.count v).factorial : ℝ)) * ((∏ v : P.Particle g.val, ((s0.count v).factorial : ℝ)) / ∏ v : P.Particle g.val, ((u.count v).factorial : ℝ) * ((s0.count v - u.count v).factorial : ℝ)) = (s0.map (fun w => tiltedMu F P n g.val w.1)).prod / ∏ v : P.Particle g.val, ((u.count v).factorial : ℝ) * ((s0.count v - u.count v).factorial : ℝ) by field_simp, show (t0.map (fun w => tiltedMu F P n g.val w.1)).prod / (∏ v : P.Particle g.val, ((t0.count v).factorial : ℝ)) * ((∏ v : P.Particle g.val, ((t0.count v).factorial : ℝ)) / ∏ v : P.Particle g.val, (u.count v).factorial * ((t0.count v - u.count v).factorial : ℝ)) = (t0.map (fun w => tiltedMu F P n g.val w.1)).prod / ∏ v : P.Particle g.val, (u.count v).factorial * ((t0.count v - u.count v).factorial : ℝ) by field_simp, div_mul_div_comm, div_mul_div_comm]
  have hDen : (∏ v : P.Particle g.val,
          (u.count v).factorial * ((s0.count v - u.count v).factorial : ℝ)) *
        ∏ v : P.Particle g.val, ((t0.count v - u.count v).factorial : ℝ) =
      (∏ v : P.Particle g.val,
          (u.count v).factorial * ((t0.count v - u.count v).factorial : ℝ)) *
        ∏ v : P.Particle g.val, ((s0.count v - u.count v).factorial : ℝ) :=
    by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        grind
  -- Rewrite to common denominator form
  grind

/-- Per-survivor mass identity. -/
lemma perU_mass_eq (rho d) (i)
    (g) (s0 t0 u)
    (hV : 0 < P.V g.val)
    (hd : 0 < d)
    (hagree_st : ∀ v, ¬ isZeroParticle v → s0.count v = t0.count v) :
    P.groupMemoryMass F n g.val s0 * (fiberA (P := P) (g := g) s0 u).card *
      perU_term F n rho d i g s0 t0 u =
      singleReversal P d g s0 t0 *
      (P.groupMemoryMass F n g.val t0 * (fiberA (P := P) (g := g) t0 u).card *
        perU_term F n rho d i g t0 s0 u) := by
  by_cases hu_s : u ≤ s0
  · by_cases hu_t : u ≤ t0
    · by_cases hagree_u : nonzeroPreserved (P := P) (g := g) s0 u
      · -- Valid case: agreement + ≤both, both sides given by formulas
        have hagree_tu : nonzeroPreserved (P := P) (g := g) t0 u := fun v hv =>
          (hagree_u v hv).trans (hagree_st v hv)
        have hvalid_s : nonzeroPreserved (P := P) (g := g) s0 u ∧ u ≤ s0 :=
          by grind
        have hvalid_t : nonzeroPreserved (P := P) (g := g) t0 u ∧ u ≤ t0 :=
          by grind
        have hfib_s := fiberA_real s0 u hvalid_s
        have hfib_t := fiberA_real t0 u hvalid_t
        have hfib_s' : (fiberA (P := P) (g := g) s0 u).card =
            (∏ v : P.Particle g.val, ((s0.count v).factorial : ℝ)) /
              ((∏ v : P.Particle g.val, ((u.count v).factorial : ℝ)) *
                ∏ v : P.Particle g.val, ((s0.count v - u.count v).factorial : ℝ)) := by
          rw [hfib_s, Finset.prod_mul_distrib]
        have hfib_t' : (fiberA (P := P) (g := g) t0 u).card =
            (∏ v : P.Particle g.val, ((t0.count v).factorial : ℝ)) /
              ((∏ v : P.Particle g.val, ((u.count v).factorial : ℝ)) *
                ∏ v : P.Particle g.val, ((t0.count v - u.count v).factorial : ℝ)) := by
          rw [hfib_t, Finset.prod_mul_distrib]
        have hbirth_Ms : birthValid (P := P) (g := g) (s0 - u) (s0 - u).card := by
          constructor
          · rfl
          · intro v hv
            have hu_eq := hagree_u v (by
                unfold isZeroParticle
                exact hv)
            have hcount : (s0 - u).count v = s0.count v - u.count v :=
              Multiset.count_sub v s0 u
            omega
        have hbirth_Mt : birthValid (P := P) (g := g) (t0 - u) (t0 - u).card := by
          constructor
          · rfl
          · intro v hv
            have hu_eq := hagree_tu v (by
                unfold isZeroParticle
                exact hv)
            have hcount : (t0 - u).count v = t0.count v - u.count v :=
              Multiset.count_sub v t0 u
            omega
        have hperU_fwd : perU_term F n rho d i g s0 t0 u =
            (eta F n i / rho) ^ (s0.card - u.card) *
              (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                ((zeroMemoryIndices s0).card - (s0.card - u.card)) *
            ((eta F n i * P.V g.val / rho) ^ (t0 - u).card *
              d ^ (t0 - u).card *
              (((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod *
                (∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ)) ⁻¹)) := by
          unfold perU_term
          grind
        have hperU_rev : perU_term F n rho d i g t0 s0 u =
            (eta F n i / rho) ^ (t0.card - u.card) *
              (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                ((zeroMemoryIndices t0).card - (t0.card - u.card)) *
            ((eta F n i * P.V g.val / rho) ^ (s0 - u).card *
              d ^ (s0 - u).card *
              (((s0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod *
                (∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)) ⁻¹)) := by
          unfold perU_term
          grind
        have hRev : singleReversal P d g s0 t0 =
            (d * P.V g.val) ^ t0.card / (d * P.V g.val) ^ s0.card := by
          unfold singleReversal
          rw [zpow_sub₀ (by positivity), zpow_natCast, zpow_natCast]
        have hSym := Sym_eq_skeleton F n g s0 t0 u hu_s hu_t
        have hCoeff := show (eta F n i / rho) ^ (s0.card - u.card) * (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices s0).card - (s0.card - u.card)) * ((eta F n i * P.V g.val / rho) ^ (t0 - u).card * d ^ (t0 - u).card) = (d * P.V g.val) ^ t0.card / (d * P.V g.val) ^ s0.card * ((eta F n i / rho) ^ (t0.card - u.card) * (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices t0).card - (t0.card - u.card)) * ((eta F n i * P.V g.val / rho) ^ (s0 - u).card * d ^ (s0 - u).card)) by
            rw [show (s0 - u).card = s0.card - u.card by
                have hadd : u.card + (s0 - u).card = s0.card := by
                  have hc := congrArg Multiset.card (show u + (s0 - u) = s0 by
                      rw [add_comm]
                      exact Multiset.add_sub_cancel hu_s)
                  simpa  using hc
                omega, show (t0 - u).card = t0.card - u.card by
                have hadd : u.card + (t0 - u).card = t0.card := by
                  have hc := congrArg Multiset.card (show u + (t0 - u) = t0 by
                      rw [add_comm]
                      exact Multiset.add_sub_cancel hu_t)
                  simpa  using hc
                omega, show (zeroMemoryIndices s0).card - (s0.card - u.card) = (zeroMemoryIndices t0).card - (t0.card - u.card) by
                    have hu_s_card : u.card ≤ s0.card := Multiset.card_le_card hu_s
                    have hu_t_card : u.card ≤ t0.card := Multiset.card_le_card hu_t
                    have hN_eq : s0.card - (zeroMemoryIndices s0).card =
                        t0.card - (zeroMemoryIndices t0).card :=
                      by
                          rw [card_sub_zero_eq_sum_nonzero   s0, card_sub_zero_eq_sum_nonzero   t0]
                          apply Finset.sum_congr rfl
                          intro v hv
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                          have hnz : ¬ isZeroParticle (P := P) (g := g) v := by
                            unfold isZeroParticle
                            exact hv
                          grind
                    have hD_card : (s0 - u).card = s0.card - u.card := by
                      have hadd : u.card + (s0 - u).card = s0.card := by
                        simpa only [Multiset.card_add] using congrArg Multiset.card (show u + (s0 - u) = s0 by
                                rw [add_comm]
                                exact Multiset.add_sub_cancel hu_s)
                      omega
                    have hM_card : (t0 - u).card = t0.card - u.card := by
                      have hadd : u.card + (t0 - u).card = t0.card := by
                        have h : u + (t0 - u) = t0 := by
                          rw [add_comm]
                          exact Multiset.add_sub_cancel hu_t
                        simpa only [Multiset.card_add] using congrArg Multiset.card h
                      omega
                    have hD_zero : ∀ v : P.Particle g.val, v.2 ≠ 0 → (s0 - u).count v = 0 := by
                      intro v hv
                      have hnz : ¬ isZeroParticle (P := P) (g := g) v := by
                        unfold isZeroParticle
                        exact hv
                      have hs_eq := hagree_st v hnz
                      have hu_eq := hagree_u v hnz
                      have hcount : (s0 - u).count v = s0.count v - u.count v :=
                        Multiset.count_sub v s0 u
                      omega
                    have hM_zero : ∀ v : P.Particle g.val, v.2 ≠ 0 → (t0 - u).count v = 0 := by
                      intro v hv
                      have hnz : ¬ isZeroParticle (P := P) (g := g) v := by
                        unfold isZeroParticle
                        exact hv
                      have hu_t_eq : u.count v = t0.count v := (hagree_u v hnz).trans (hagree_st v hnz)
                      have hcount : (t0 - u).count v = t0.count v - u.count v :=
                        Multiset.count_sub v t0 u
                      omega
                    have hD_le : (s0 - u).card ≤ (zeroMemoryIndices s0).card := by
                      have hD_eq : (s0 - u).card =
                          ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0),
                            (s0 - u).count v := by
                        have hsum_all : ∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), (s0 - u).count v =
                            (s0 - u).card := by
                          rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
                        have hsplit : ∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), (s0 - u).count v =
                            ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), (s0 - u).count v +
                            ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (s0 - u).count v := by
                          have hpart : Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0) ∪
                              Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0) =
                              (Finset.univ : Finset (P.Particle g.val)) :=
                            Finset.filter_union_filter_not_eq _ _
                          have hdisj : Disjoint
                              (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0))
                              (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)) :=
                            Finset.disjoint_filter_filter_not _ _ _
                          have h1 : ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0) ∪
                              Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (s0 - u).count v =
                              ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), (s0 - u).count v +
                              ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (s0 - u).count v :=
                            Finset.sum_union hdisj
                          grind
                        have hnonzero_zero : ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0),
                            (s0 - u).count v = 0 := by
                          apply Finset.sum_eq_zero
                          grind
                        omega
                      rw [hD_eq, zeroCard_eq_sum (P := P) (g := g) s0]
                      apply Finset.sum_le_sum
                      intro v _
                      simp
                    have hM_le : (t0 - u).card ≤ (zeroMemoryIndices t0).card := by
                      have hM_eq : (t0 - u).card =
                          ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0),
                            (t0 - u).count v := by
                        have hsum_all : ∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), (t0 - u).count v =
                            (t0 - u).card := by
                          rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
                        have hsplit : ∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), (t0 - u).count v =
                            ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), (t0 - u).count v +
                            ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (t0 - u).count v := by
                          have hpart : Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0) ∪
                              Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0) =
                              (Finset.univ : Finset (P.Particle g.val)) :=
                            Finset.filter_union_filter_not_eq _ _
                          have hdisj : Disjoint
                              (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0))
                              (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)) :=
                            Finset.disjoint_filter_filter_not _ _ _
                          have h1 : ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0) ∪
                              Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (t0 - u).count v =
                              ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), (t0 - u).count v +
                              ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (t0 - u).count v :=
                            Finset.sum_union hdisj
                          grind
                        have hnonzero_zero : ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0),
                            (t0 - u).count v = 0 := by
                          apply Finset.sum_eq_zero
                          grind
                        omega
                      omega
                    have hint : (zeroMemoryIndices s0).card - (s0.card - u.card) =
                        (zeroMemoryIndices t0).card - (t0.card - u.card) := by
                      have hs_sub : (s0.card - (zeroMemoryIndices s0).card : ℕ) =
                          s0.card - ((zeroMemoryIndices s0).card : ℤ) := by
                        apply Nat.cast_sub (show (zeroMemoryIndices s0).card ≤ s0.card by exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq (by simp)))
                      have ht_sub : (t0.card - (zeroMemoryIndices t0).card : ℕ) =
                          t0.card - ((zeroMemoryIndices t0).card : ℤ) := by
                        apply Nat.cast_sub (by exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq (by simp)))
                      omega
                    omega]
            have hDV_s_ne : (d * P.V g.val) ^ s0.card ≠ 0 := pow_ne_zero _ (ne_of_gt (mul_pos hd hV))
            have hs_eq : u.card + (s0.card - u.card) = s0.card :=
              Nat.add_sub_cancel' (Multiset.card_le_card hu_s)
            have ht_eq : u.card + (t0.card - u.card) = t0.card :=
              Nat.add_sub_cancel' (Multiset.card_le_card hu_t)
            have hMain : (eta F n i / rho) ^ (s0.card - u.card) *
                  ((eta F n i * P.V g.val / rho) ^ (t0.card - u.card) * d ^ (t0.card - u.card)) *
                  (d * P.V g.val) ^ s0.card =
                (d * P.V g.val) ^ t0.card *
                  ((eta F n i / rho) ^ (t0.card - u.card) *
                    ((eta F n i * P.V g.val / rho) ^ (s0.card - u.card) * d ^ (s0.card - u.card))) := by
              rw [show (d * P.V g.val) ^ s0.card = (d * P.V g.val) ^ u.card * (d * P.V g.val) ^ (s0.card - u.card) by grind, show (d * P.V g.val) ^ t0.card = (d * P.V g.val) ^ u.card * (d * P.V g.val) ^ (t0.card - u.card) by grind]
              ring
            have hdiv : (d * P.V g.val) ^ t0.card / (d * P.V g.val) ^ s0.card *
                  ((eta F n i / rho) ^ (t0.card - u.card) *
                    (visitQ F.q n i / rho ^ 2) ^
                      ((zeroMemoryIndices t0).card - (t0.card - u.card)) *
                    ((eta F n i * P.V g.val / rho) ^ (s0.card - u.card) *
                      d ^ (s0.card - u.card))) =
                (d * P.V g.val) ^ t0.card *
                  ((eta F n i / rho) ^ (t0.card - u.card) *
                    (visitQ F.q n i / rho ^ 2) ^
                      ((zeroMemoryIndices t0).card - (t0.card - u.card)) *
                    ((eta F n i * P.V g.val / rho) ^ (s0.card - u.card) * d ^ (s0.card - u.card))) /
                  (d * P.V g.val) ^ s0.card := by
              ring
            grind
        rw [show P.groupMemoryMass F n g.val s0 = (s0.map (fun w => tiltedMu F P n g.val w.1)).prod / ∏ v : P.Particle g.val, ((s0.count v).factorial : ℝ) by
            unfold PrimeGroups.groupMemoryMass
            rw [mass_denom_eq_univ _ _], show P.groupMemoryMass F n g.val t0 = (t0.map (fun w => tiltedMu F P n g.val w.1)).prod / ∏ v : P.Particle g.val, ((t0.count v).factorial : ℝ) by
            unfold PrimeGroups.groupMemoryMass
            rw [mass_denom_eq_univ _ _], hfib_s', hfib_t', hperU_fwd, hperU_rev, hRev]
        have hLHS_factor :
            (s0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, ((s0.count v).factorial : ℝ)) *
              ((∏ v : P.Particle g.val, ((s0.count v).factorial : ℝ)) /
                ((∏ v : P.Particle g.val, ((u.count v).factorial : ℝ)) *
                  ∏ v : P.Particle g.val, ((s0.count v - u.count v).factorial : ℝ))) *
              ((eta F n i / rho) ^ (s0.card - u.card) *
                (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                  ((zeroMemoryIndices s0).card - (s0.card - u.card)) *
                ((eta F n i * P.V g.val / rho) ^ (t0 - u).card * d ^ (t0 - u).card *
                  (((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod *
                    (∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ)) ⁻¹))) =
            (s0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, ((s0.count v).factorial : ℝ)) *
              ((∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) /
                (((∏ v : P.Particle g.val, (((u.count v).factorial : ℝ))) *
                  (∏ v : P.Particle g.val, (((s0.count v - u.count v).factorial : ℝ)))))) *
              ((((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod) /
                (∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ))) *
            (((eta F n i / rho) ^ (s0.card - u.card) *
              (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                ((zeroMemoryIndices s0).card - (s0.card - u.card))) *
              (((eta F n i * P.V g.val / rho) ^ (t0 - u).card * d ^ (t0 - u).card))) := by
          ring
        have hRHS_factor :
            (t0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) *
              ((∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) /
                ((∏ v : P.Particle g.val, (((u.count v).factorial : ℝ))) *
                  (∏ v : P.Particle g.val, (((t0.count v - u.count v).factorial : ℝ))))) *
              (((eta F n i / rho) ^ (t0.card - u.card) *
                (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                  ((zeroMemoryIndices t0).card - (t0.card - u.card))) *
                (((eta F n i * P.V g.val / rho) ^ (s0 - u).card * d ^ (s0 - u).card) *
                  (((s0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod *
                    ((∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)))⁻¹))) =
            (((t0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) *
              (((∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) /
                (((∏ v : P.Particle g.val, (((u.count v).factorial : ℝ))) *
                  (∏ v : P.Particle g.val, (((t0.count v - u.count v).factorial : ℝ))))))) *
              ((((s0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod) /
                (∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)))) *
            (((eta F n i / rho) ^ (t0.card - u.card) *
              (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                ((zeroMemoryIndices t0).card - (t0.card - u.card))) *
              (((eta F n i * P.V g.val / rho) ^ (s0 - u).card * d ^ (s0 - u).card)))) := by
          ring
        grind
      · -- Invalid: u disagrees, both fiberAs zero
        have hnpres_t : ¬ nonzeroPreserved (P := P) (g := g) t0 u := by
          intro ht
          apply hagree_u
          intro v hv
          exact (ht v hv).trans (hagree_st v hv).symm
        simp only [show (fiberA (P := P) (g := g) s0 u).card = 0 by
            have hcard : (fiberA (P := P) (g := g) s0 u).card =
                (if nonzeroPreserved (P := P) (g := g) s0 u ∧ u ≤ s0 then
                  ∏ v : P.Particle g.val, Nat.choose (s0.count v) (u.count v)
                else 0) := fiberA_card (P := P) (g := g) s0 u
            grind, show (fiberA (P := P) (g := g) t0 u).card = 0 by
            have hcard : (fiberA (P := P) (g := g) t0 u).card =
                (if nonzeroPreserved (P := P) (g := g) t0 u ∧ u ≤ t0 then
                  ∏ v : P.Particle g.val, Nat.choose (t0.count v) (u.count v)
                else 0) := fiberA_card (P := P) (g := g) t0 u
            grind, Nat.cast_zero, mul_zero, zero_mul]
    · -- Invalid: ¬(u≤t0), forward perU=0, reverse fiberA=0
      simp only [show perU_term F n rho d i g s0 t0 u = 0 by
          unfold perU_term
          grind, show (fiberA (P := P) (g := g) t0 u).card = 0 by
          have hcard : (fiberA (P := P) (g := g) t0 u).card =
              (if nonzeroPreserved (P := P) (g := g) t0 u ∧ u ≤ t0 then
                ∏ v : P.Particle g.val, Nat.choose (t0.count v) (u.count v)
              else 0) := fiberA_card (P := P) (g := g) t0 u
          grind, Nat.cast_zero, mul_zero, zero_mul]
  · -- Invalid: ¬(u≤s0), forward fiberA=0, reverse perU=0
    simp only [show (fiberA (P := P) (g := g) s0 u).card = 0 by
        have hcard : (fiberA (P := P) (g := g) s0 u).card =
            (if nonzeroPreserved (P := P) (g := g) s0 u ∧ u ≤ s0 then
              ∏ v : P.Particle g.val, Nat.choose (s0.count v) (u.count v)
            else 0) := fiberA_card (P := P) (g := g) s0 u
        grind, show perU_term F n rho d i g t0 s0 u = 0 by
        unfold perU_term
        grind, Nat.cast_zero, mul_zero, zero_mul]
