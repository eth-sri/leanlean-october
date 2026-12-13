module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Contracts
public import ThreeSumApsp.Spec.Sec2.Theorem5.SubsetTable

@[expose] public section

open ThreeSumApsp.Spec.Subsets

namespace Light.Sec2.Subsets

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

def firstRowRound : Stmt :=
  .ite (v 9 <' v 1) (.store (v 5 +' v 9) (k 1)) (.store (v 5 +' v 9) (k 0))

def scanRound : Stmt :=
  .ite (v 6 <' k 1)
    (.ite (M (v 5 -' k 1 -' v 9) <' k 1) (.set 6 (k 1)) (.set 7 (v 7 +' k 1)))
    (.ite (v 6 <' k 2)
      (.ite (M (v 5 -' k 1 -' v 9) <' k 1) .skip (.set 6 (k 2) ;; .set 8 (v 0 -' k 1 -' v 9))) .skip)

def writeRound : Stmt :=
  .ite (v 9 <' v 8) (.store (v 5 +' v 9) (M (v 5 -' v 0 +' v 9)))
    (.ite (v 9 <' v 8 +' k 1) (.store (v 5 +' v 9) (k 0))
      (.ite (v 9 <' v 8 +' k 2 +' v 7) (.store (v 5 +' v 9) (k 1)) (.store (v 5 +' v 9) (k 0))))

def tableRow : Stmt :=
  .ite (v 4 <' k 1) (.for 9 (v 0) firstRowRound)
    ((.set 6 (k 0) ;; .set 7 (k 0) ;; .set 8 (k 0) ;; .for 9 (v 0) scanRound) ;; .for 9 (v 0) writeRound) ;;
  .set 4 (v 4 +' k 1) ;; .set 5 (v 5 +' v 0)

def subsetTableBody : Stmt :=
  .set 4 (k 0) ;; .set 5 (v 3) ;; .while (v 4 <' v 2) tableRow

private abbrev locals (L m KK mask s a : ℕ) (S : Scan) (j : ℤ) : List ℤ :=
  [L, m, KK, mask, s, a, S.phase, S.ones, S.pos, j]

private abbrev prevRow (μ : ℕ → ℤ) (a L : ℕ) : ℕ → ℤ := fun q => μ (a - L + q)
private abbrev newRow (μ : ℕ → ℤ) (a L : ℕ) (S : Scan) : ℕ → ℤ := fun r => newCell S (prevRow μ a L r) r

private def RowsDone (μ : ℕ → ℤ) (L m KK mask s : ℕ) (σ : State) : Prop :=
  ∃ (S : Scan) (j : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (locals L m KK mask s (mask + s * L) S j), μ'⟩ ∧
    (∀ t < s, SegB μ' (mask + t * L) (Spec.unrank L m t)) ∧ SameOutside μ μ' mask (KK * L)

private theorem rowDone_spec {μ μ' : ℕ → ℤ} {L m KK mask s T : ℕ} {S : Scan} {j : ℤ} {f : ℕ → ℤ}
    (std : Std lim) (hmask : mask + KK * L ≤ lim.space) (hKK : (KK : ℤ) ≤ lim.word) (hs : s < KK)
    (hrows : ∀ t < s, SegB μ' (mask + t * L) (Spec.unrank L m t)) (same : SameOutside μ μ' mask (KK * L))
    (hf : ∀ r < L, f r = bit ((Spec.unrank L m s).getD r false)) (hT : 8 ≤ T := by light_time) :
    Ends lim P d (.set 4 (v 4 +' k 1) ;; .set 5 (v 5 +' v 0))
      ⟨frame (locals L m KK mask s (mask + s * L) S j), wrote μ' (mask + s * L) f L⟩ T
      (RowsDone μ L m KK mask (s + 1)) := by
  light_facts std; have hroom : s * L + L ≤ KK * L := Nat.mul_add_le_mul hs le_rfl
  light_set (s + 1 : ℕ); light_set (mask + (s + 1) * L : ℕ) using Nat.succ_mul
  refine ⟨S, j, _, rfl, fun t ht => ?_, same.trans ((sameOutside_wrote le_rfl).mono (by omega) (by omega))⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
  · have := Nat.mul_add_le_mul ht (le_refl L)
    exact Seg.of_sameOutside (hrows t ht) (sameOutside_wrote le_rfl) (Or.inl (by rw [List.length_map, Spec.length_unrank]; omega))
  · intro r hr; rw [List.length_map, Spec.length_unrank] at hr
    rw [wrote_done hr, hf r hr, List.getElem_map, List.getD_eq_getElem _ _ (by rwa [Spec.length_unrank])]; rfl

theorem subsetTable_spec {μ : ℕ → ℤ} {L m KK mask : ℕ} (std : Std lim) (hmask : mask + KK * L ≤ lim.space)
    (hm : m ≤ L) (hKK : KK ≤ L.choose m) (hKL : ((KK + L : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d subsetTableBody ⟨frame [L, m, KK, mask], μ⟩ (64 * ((KK + 1) * (L + 1))) fun σ' =>
      (∀ s < KK, SegB σ'.mem (mask + s * L) (Spec.unrank L m s)) ∧ SameOutside μ σ'.mem mask (KK * L) := by
  light_facts std; push_cast at hKL
  light_set 0; light_set mask
  refine Ends.whileConst (RowsDone μ L m KK mask) KK (64 * L + 30)
    ⟨⟨0, 0, 0⟩, 0, μ, by simp only [setLocal, Nat.zero_mul, Nat.add_zero]; rw [← frame_append_zeros _ 4]; rfl,
     fun _ ht => absurd ht (by omega), .refl⟩
    (fun s σ hs h => ?_) (fun _ ⟨_, _, _, hσ, hrows, same⟩ => by subst hσ; exact ⟨by light_side, by light_side, hrows, same⟩)
    (by simp; ring_nf; omega)
  obtain ⟨S, j, μ', rfl, hrows, same⟩ := h
  have hroom : s * L + L ≤ KK * L := Nat.mul_add_le_mul hs le_rfl
  refine ⟨by light_side, by light_side, ?_⟩
  unfold tableRow
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · obtain rfl : s = 0 := by simp at hc; omega
    refine Ends.next (17 * L + 6) (Ends.forFrame (fun j μ₁ => μ₁ = wrote μ' (mask + 0 * L) (fun r => if r < m then 1 else 0) j) L
      wrote_zero.symm (fun k _ hk hμ => by
        subst hμ; unfold firstRowRound
        exact Ends.iteLast
          (fun c => by light_store (mask + 0 * L + k) 1; exact ⟨rfl, by rw [← wrote_succ, if_pos (by simpa using c)]⟩)
          (fun c => by light_store (mask + 0 * L + k) 0; exact ⟨rfl, by rw [← wrote_succ, if_neg (by simpa using c)]⟩))
      (fun _ hμ => hμ ▸ rowDone_spec std hmask (by omega) hs hrows same fun r hr => (bit_unrank_zero hm hr).symm)
      (hT := by simp [firstRowRound]; omega))
  · obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by simp at hc; omega⟩
    have hsucc : (p + 1) * L = p * L + L := Nat.succ_mul p L
    have hprev : ∀ q < L, prevRow μ' (mask + (p + 1) * L) L q = bit ((Spec.unrank L m p).getD q false) := fun q hq => by
      rw [prevRow, show mask + (p + 1) * L - L + q = mask + p * L + q by omega]
      exact SegB.get (hrows p (by omega)) (by rwa [Spec.length_unrank])
    have hnext : p + 1 < L.choose m := by omega
    have hS : (scanAt (prevRow μ' (mask + (p + 1) * L) L) L L).Fits L := scanAt_fits hnext hprev
    unfold Scan.Fits at hS
    set a := mask + (p + 1) * L with ha
    have hLa : L ≤ a := by omega
    refine Ends.next (64 * L + 18) (Ends.next (33 * L + 12) ?_)
    light_set 0; light_set 0; light_set 0
    refine Ends.for (fun k σ => σ = ⟨frame (locals L m KK mask (p + 1) a (scanAt (prevRow μ' a L) L k) k), μ'⟩)
      L _ (by simp [locals, update_frame_setLocal, scanAt])
      (fun k _ hk _ hσ => Ends.block (by
        subst hσ
        have hones := scanAt_ones_le (prevRow μ' a L) L k
        have haddr : ((a : ℤ) - 1 - k).toNat = a - 1 - k := by omega
        set Sc := scanAt (prevRow μ' a L) L k
        refine (show scanRound.Runs lim ⟨frame (locals L m KK mask (p + 1) a Sc k), μ'⟩
            (· = ⟨frame (locals L m KK mask (p + 1) a (scanStep (μ' (a - 1 - k)) ((L : ℤ) - 1 - k) Sc) k), μ'⟩) by
          unfold scanRound scanStep
          by_cases hc1 : Sc.phase < 1
          · rw [if_pos hc1]; refine .ite_pos ?_
            by_cases hx : μ' (a - 1 - k) < 1
            · rw [if_pos hx]; exact .ite_pos ⟨by light_side, by simp [locals, update_frame_setLocal]⟩ (by simpa [haddr] using hx)
            · rw [if_neg hx]; exact .ite_neg ⟨by light_side, by simp [locals, update_frame_setLocal]⟩ (by simpa [haddr] using hx)
          · rw [if_neg hc1]; refine .ite_neg ?_
            by_cases hc2 : Sc.phase < 2
            · rw [if_pos hc2]; refine .ite_pos ?_
              by_cases hx : μ' (a - 1 - k) < 1
              · rw [if_pos hx]; exact .ite_pos ⟨trivial, rfl⟩ (by simpa [haddr] using hx)
              · rw [if_neg hx]; exact .ite_neg ⟨by light_side, by simp [locals, update_frame_setLocal]⟩ (by simpa [haddr] using hx)
            · rw [if_neg hc2]; exact .ite_neg ⟨trivial, rfl⟩).mono fun _ h => by
          subst h; rw [scanAt, prevRow, show a - L + (L - 1 - k) = a - 1 - k by omega]; simp [locals, update_frame_setLocal, Sc]) le_rfl)
      (fun _ _ hσ => hσ ▸ Ends.forFrame
        (fun k μ₁ => μ₁ = wrote μ' a (newRow μ' a L (scanAt (prevRow μ' a L) L L)) k) L wrote_zero.symm
        (fun k _ hk hμ => by
          subst hμ; have haddr : ((a : ℤ) - L + k).toNat = a - L + k := by omega
          have hold : wrote μ' a (newRow μ' a L (scanAt (prevRow μ' a L) L L)) k (a - L + k) = μ' (a - L + k) := wrote_rest (Or.inl (by omega))
          unfold writeRound; rw [← wrote_succ, newRow, newCell]
          exact Ends.iteLast
            (fun c₁ => by light_store (a + k) (μ' (a - L + k)) using haddr, hold; exact ⟨rfl, by rw [if_pos (by simpa using c₁)]⟩)
            fun c₁ => Ends.iteLast
              (fun c₂ => by light_store (a + k) 0; exact ⟨rfl, by rw [if_neg (by simpa using c₁), if_pos (by simpa using c₂)]⟩)
              fun c₂ => Ends.iteLast
                (fun c₃ => by light_store (a + k) 1; exact ⟨rfl, by rw [if_neg (by simpa using c₁), if_neg (by simpa using c₂), if_pos (by simpa using c₃)]⟩)
                (fun c₃ => by light_store (a + k) 0; exact ⟨rfl, by rw [if_neg (by simpa using c₁), if_neg (by simpa using c₂), if_neg (by simpa using c₃)]⟩))
        (fun _ hμ => hμ ▸ rowDone_spec std hmask (by omega) hs hrows same fun r hr => (bit_unrank_succ hnext hprev hr).symm)
        (hT := by simp [writeRound]; omega))
      (fun _ _ _ _ hσ => by subst hσ; light_side) (hT := by simp [scanRound]; omega)

end Light.Sec2.Subsets

namespace Light.Sec2

theorem subsets_entry {lim : Limits} {P : Program} (std : Std lim) (hP : P[pSubsets]? = some Subsets.subsetTableBody) {c : ℕ}
    (hc : 64 ≤ c) : SubsetsSpec lim P c :=
  fun _ _ _ _ _ hmask hm hKK hKL _ _ => .mono_const (.of_body hP (Subsets.subsetTable_spec std hmask hm hKK hKL)) hc

end Light.Sec2
