module

public import ThreeSumApsp.Programs.Sec4.Theorem30.QuerySum
public import ImprovedExponents.PrunedProgram.Query.Contracts

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec Query

theorem queryCoreP_spec {lim : Limits} {P : Program}
    (hP : P[Proc.queryCore]? = some queryCoreBody) (K : Callees lim P) : QueryCoreSpecP lim P := by
  intro x μ C d hd
  refine ⟨queryCoreBody, hP, ?_⟩
  have htm := C.t_le; light_facts C C.std
  have hcount : (digitsO x.η).count 9 = x.m := by rw [← card_innerSetO, C.card]
  have hscatter : ∀ {lo hi i} {μ₀} (star : Bool), i < (nineStrs x.m lo hi).length →
      SegN μ₀ x.ss (nineStr x.m lo hi i) → SameOutside2 μ μ₀ x.ss x.m x.box x.L →
      Meets lim P Proc.scatter (d + 1) [x.wd, x.ss, x.box, x.L, if star then 1 else 0] μ₀
        (tScatter x.L) fun _ μ₁ =>
        SegN μ₁ x.box (scatter (digitsO x.η) (starRunIf star (nineStr x.m lo hi i))) ∧
        SegN μ₁ x.ss (nineStr x.m lo hi i) ∧ SameOutside2 μ μ₁ x.ss x.m x.box x.L := by
    intro lo hi i μ₀ star hstr hss same
    obtain ⟨hlen, -⟩ := (mem_nineStrs _).mp (nineStr_mem hstr)
    have hdig : SegN μ₀ x.wd (digitsO x.η) := seg_of_same same C.segDigits
      (by simpa [length_digits] using C.ss_wd) (by simpa [length_digits] using C.box_wd)
    refine (K.scatter x.wd x.ss x.box x.L star (digitsO x.η) _ μ₀ hdig hss (length_digits x)
      (by rw [hlen, hcount]) C.box_wd (by omega) C.wd_lt (by rw [hlen]; exact C.ss_lt)
      C.box_lt _ (by omega)).mono le_rfl fun _ μ₁ ⟨hbox, same₁⟩ =>
      ⟨hbox, hss.of_sameOutside same₁ (by omega), same_of_box same same₁⟩
  have hnext : ∀ {lo hi i} {μ₀}, i < (nineStrs x.m lo hi).length →
      SegN μ₀ x.ss (nineStr x.m lo hi i) → SameOutside2 μ μ₀ x.ss x.m x.box x.L →
      Meets lim P Proc.nineNext (d + 1) [x.ss, x.m, lo, hi] μ₀ (tNineNext x.m) fun r μ₁ =>
        r = (if i + 1 < (nineStrs x.m lo hi).length then 1 else 0) ∧
        SegN μ₁ x.ss (nineStr x.m lo hi (i + 1)) ∧ SameOutside2 μ μ₁ x.ss x.m x.box x.L := by
    intro lo hi i μ₀ hstr hss same
    refine (K.nineNext x.ss x.m lo hi _ μ₀ hss (nineStr_mem hstr) C.ss_lt _ (by omega)).mono le_rfl
      fun r μ₁ ⟨hss₁, hr, same₁⟩ => ⟨by rw [hr, isSome_nineNext_nineStr hstr]; simp,
        nineStr_succ .. ▸ hss₁, same_of_ss same same₁⟩
  have hloop : ∀ {round : Stmt} {lo hi base b : ℕ} {σ},
      (∀ i σ, i < (nineStrs x.m lo hi).length → Inv μ x lo hi base i σ →
        Ends lim P d round σ (b + 31) (Inv μ x lo hi base (i + 1))) →
      Inv μ x lo hi base 0 σ →
      Ends lim P d (.while (v More =' k 1) round) σ ((nineStrs x.m lo hi).length * (b + 90) + 4)
        (Inv μ x lo hi base (nineStrs x.m lo hi).length) := by
    intro round lo hi base b σ hround h
    have htime := Nat.mul_le_mul_left (nineStrs x.m lo hi).length
      (show 1 + 1 + 1 + 1 + (b + 31) ≤ b + 90 by omega)
    refine Ends.whileConst (Inv μ x lo hi base) (nineStrs x.m lo hi).length (b + 31) h
      (fun i σ hi hI => by
        have hends := hround i σ hi hI; obtain ⟨_, _, _, rfl, -⟩ := hI
        exact ⟨by simp; omega, by simp [hi], hends⟩)
      (fun σ hI => by have hI' := hI; obtain ⟨_, _, _, rfl, -⟩ := hI'; exact ⟨by simp; omega, by simp, hI⟩)
      (by simp only [Cond.cost, Expr.cost]; omega)
  have htail : ∀ {σ}, Mid μ x (lowCount x) σ →
      Ends lim P d (queryBoxes ;; .set EncA (v Sum)) σ
        (tNineFirst x.m + boxCount x * (tScatter x.L + tLookup x.L + tNineNext x.m + 90) + 18)
        fun σ' => σ'.loc 0 = trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) ∧
          SameOutside2 μ σ'.mem x.ss x.m x.box x.L := by
    rintro _ ⟨more, code, value, μ₀, rfl, same⟩
    have hpos : 0 < boxCount x := length_nineStrs_pos (by omega) le_rfl
    refine Ends.next (tNineFirst x.m + boxCount x * (tScatter x.L + tLookup x.L + tNineNext x.m + 90) + 16) ?_
    refine (?_ : Ends lim P d queryBoxes _ _ (Mid μ x (lowCount x + boxCount x))).mono le_rfl ?_
    · light_call (K.nineFirst x.ss x.m (x.m - x.t) μ₀ (by omega) C.ss_lt _ (by omega))
        with _ μ₁ ⟨hss, same₁⟩
      light_set 1
      refine (hloop (lo := x.m - x.t) (hi := x.m - x.t) (base := lowCount x)
        (b := tScatter x.L + tLookup x.L + tNineNext x.m) (fun i _ hi hI => ?_)
        ⟨code, value, μ₁, by simp [hpos], hss, same_of_ss same same₁⟩).mono (by simp [boxCount]; omega)
        fun _ hI => hI.mid
      obtain ⟨code, value, μ₀, rfl, hss, same⟩ := hI
      obtain ⟨hbox, hsum⟩ := box_term hi
      obtain ⟨π, -, hπ⟩ := exists_of_mem_boxesOf C.t_le C.card _ hbox
      have hlen : (boxAt x i).length = x.L := by rw [boxAt, length_scatter, length_digits]
      light_call (hscatter true hi hss same) with void μ₁ ⟨hbox₁, hss₁, same₁⟩
      light_call (K.lookup x.tr x.root x.box x.L x.T (boxAt x i) μ₁
        (seg_of_same same₁ C.segT C.ss_tr C.box_tr) hbox₁ hlen (hπ ▸ digitsC_lt π) (C.walk _ hbox)
        C.tr_lt C.box_lt _ (by omega)) with _ μ' ⟨rfl, hμ'⟩
      obtain rfl : μ₁ = μ' := hμ'.symm
      have hfits := abs_le.1 (C.sums (lowCount x + (i + 1))); rw [hsum] at hfits
      generalize trieLookup x.T x.root (boxAt x i) = val at *
      light_set ((x.terms.take (lowCount x + i)).sum + val)
      light_call (hnext hi hss₁ same₁) with _ μ₂ ⟨rfl, hss₂, same₂⟩
      exact ⟨void, val, μ₂, by simp [hsum], hss₂, same₂⟩
    · rintro _ ⟨more, code, value, μ', rfl, same'⟩
      have hlen : x.terms.length = lowCount x + boxCount x := by
        simp [QueryCoreArgs.terms, queryTerms, lowList, boxesOf]
      have hall : (x.terms.take (lowCount x + boxCount x)).sum =
          trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) := by
        rw [← hlen, List.take_length, QueryCoreArgs.terms, trieQuery]
      rw [hall]; generalize trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) = res
      light_set res; exact ⟨rfl, same'⟩
  have hlows : (lowList x.m x.t ([] : List ℕ)).length = lowCount x := by simp [lowList]
  have hboxes : (boxesOf x.m x.t ([] : List ℕ)).length = boxCount x := by simp [boxesOf]
  unfold tQueryCore; rw [hlows, hboxes]
  light_set (x.m - x.t : ℕ)
  have hstart : Mid μ x 0 ⟨frame (setLocal [(x.aA : ℤ), x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L,
      x.m, x.t] Nines (x.m - x.t : ℕ)), μ⟩ := ⟨0, 0, 0, μ, by simp, .refl⟩
  light_if ht0 ht1 : x.t = 0
  · have hnone : lowCount x = 0 := by
      rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      intro l hl; obtain ⟨-, -, hmin, hmax⟩ := (mem_nineStrs l).mp hl; omega
    light_piece (htail (hnone ▸ hstart))
  · refine Ends.next (tNineFirst x.m + lowCount x * (tScatter x.L + tHorner x.L + tNineNext x.m + 90) + 16) ?_
    refine (?_ : Ends lim P d queryLow _ _ (Mid μ x (lowCount x))).mono le_rfl fun _ hmid =>
      (htail hmid).mono (by light_time) fun _ h => h
    obtain ⟨more, code, value, μ₀, heq, same⟩ := hstart
    rw [heq]; have hpos : 0 < lowCount x := length_nineStrs_pos (by omega) (by omega)
    light_call (K.nineFirst x.ss x.m (x.m - x.t + 1) μ₀ (by omega) C.ss_lt _ (by omega))
      with _ μ₁ ⟨hss, same₁⟩
    light_set 1
    refine (hloop (lo := x.m - x.t + 1) (hi := x.m) (base := 0)
      (b := tScatter x.L + tHorner x.L + tNineNext x.m) (fun i _ hi hI => ?_)
      ⟨code, value, μ₁, by simp [hpos], hss, same_of_ss same same₁⟩).mono (by simp [lowCount]; omega)
      fun _ hI => by simpa using hI.mid
    obtain ⟨code, value, μ₀, rfl, hss, same⟩ := hI
    have hleaf : leafAt x i ∈ lowList x.m x.t (digitsO x.η) := List.mem_map.mpr ⟨_, nineStr_mem hi, rfl⟩
    obtain ⟨τ, hlow', hτ⟩ := exists_of_mem_lowList C.card _ hleaf
    have hfew : (P0Levels τ).card ≤ x.m := by
      simp only [lowLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at hlow'
      rw [← C.card]; exact card_P0Levels_le_of_contributes hlow'.1
    have hlen : i < (lowList x.m x.t (digitsO x.η)).length := by simpa [lowList] using hi
    have hmember : (lowList x.m x.t (digitsO x.η))[i] = digitsT τ := by
      rw [hτ]; refine Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans ?_)
      rw [lowList, List.getElem?_map, List.getElem?_eq_getElem hi, getElem_nineStrs hi]; rfl
    have hsum : (x.terms.take (i + 1)).sum = (x.terms.take i).sum + x.encA τ * x.encB τ := by
      rw [List.sum_take_succ_getD, QueryCoreArgs.terms, queryTerms,
        List.getD_append _ _ _ _ (by rwa [List.length_map]),
        List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, hmember,
        leafProduct_digitsT]
    light_call (hscatter false hi hss same) with _ μ₁ ⟨hbox, hss₁, same₁⟩
    replace hbox : SegN μ₁ x.box (digitsT τ) := hτ.symm ▸ hbox
    light_call (K.horner x.box x.L (digitsT τ) μ₁ hbox (length_digitsT τ) (digitsT_lt τ)
      C.box_lt C.pow _ (by omega)) with _ μ' ⟨rfl, hμ'⟩
    obtain rfl : μ₁ = μ' := hμ'.symm; rw [ofDigitList_digitsT]
    have hcode : codeT τ < 10 ^ x.L := codeT_lt τ
    have hreadA : μ₁ (x.aA + codeT τ) = x.encA τ :=
      (C.segA.congr fun k hk => same₁ _ ⟨by omega, by omega⟩).get hfew
    have hreadB : μ₁ (x.aB + codeT τ) = x.encB τ :=
      (C.segB.congr fun k hk => same₁ _ ⟨by omega, by omega⟩).get hfew
    have hprod := abs_le.1 (C.prod τ)
    have hfits := abs_le.1 (C.sums (i + 1)); rw [hsum] at hfits
    light_set ((x.terms.take i).sum + x.encA τ * x.encB τ) using hreadA, hreadB
    light_call (hnext hi hss₁ same₁) with _ μ₂ ⟨rfl, hss₂, same₂⟩
    exact ⟨codeT τ, value, μ₂, by simp [hsum], hss₂, same₂⟩

end Light.Sec4
