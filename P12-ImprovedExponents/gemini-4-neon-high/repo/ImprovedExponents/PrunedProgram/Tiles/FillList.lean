module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.FillList
public import ImprovedExponents.PrunedProgram.Tiles.Contracts
import all ThreeSumApsp.Programs.Sec4.Theorem30.FillList

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec FillList

open private fillAt_zero fillAt_length fillAt_succ fillAt_rep length_fillAt_le abs_getD_arrT_le
  exists_starBox from ThreeSumApsp.Programs.Sec4.Theorem30.FillList

theorem fillListP_meets {lim : Limits} {P : Program} (hP : P[Proc.fillList]? = some fillListBody)
    (hFirst : NineFirstSpec lim P) (hNext : NineNextSpec lim P) (hStar : StarFirstSpec lim P)
    (hHorner : HornerSpec lim P) (hInsert : InsertSpec lim P) (hBox : SumTenSpec lim P) :
    FillListSpecP lim P := by
  intro x μ H d hd
  rw [FillListArgs.boxes, length_starBoxes_eq_length_nineStrs, ← fillAt_length]
  refine .of_body hP ?_
  have C := H.ctx; have hword := C.std.const_le; have hw := C.std.space_le; have hlayout := C.layout
  have heL : x.e ≤ x.L := by have := C.ht; have := C.hmL; have := H.stars_le; omega
  have hpos := length_nineStrs_pos heL H.stars_le
  have hfirst : (nineStrs x.L x.e (x.m - x.t))[0] = nineFirst x.L x.e := getElem_nineStrs hpos
  let Inv : ℕ → State → Prop := fun i σ =>
    ∃ (star value code junk : ℤ) (ν : ℕ → ℤ),
      σ = ⟨x.locals (if i < x.leaves.length then 1 else 0) star value code junk, ν⟩ ∧
      (∀ h : i < x.leaves.length, SegN ν x.cur x.leaves[i]) ∧
      TrieMem ν x.tr x.cap x.fp (x.trieAt i) ∧ SegOn x.m ν x.aA x.encA ∧ SegOn x.m ν x.aB x.encB ∧
      SameOutsideTile μ ν x.L x.tr x.cap x.fp x.cur x.box
  unfold tFillList
  light_call (hFirst x.cur x.L x.e μ heL (by omega) _ (by omega)) with res ν ⟨hleaf, hsame⟩
  light_set (1 : ℕ)
  refine Ends.whileConst Inv x.leaves.length (tFillRound x.L) ?start ?round ?done ?time
  case start =>
    refine ⟨0, 0, 0, res, ν, by rw [ite_eq_left hpos]; rfl, fun _ => hfirst ▸ hleaf,
      by rw [FillListArgs.trieAt, fillAt_zero]; exact H.trie.keep, H.segA.keep, H.segB.keep, by light_keep⟩
  case round =>
    rintro i _ hi ⟨star, value, code, junk, ν, rfl, hIleaf, hItrie, hIA, hIB, hsame₀⟩
    refine ⟨by simp; omega, by simp [hi], ?_⟩
    have hroom : (x.trieAt i).length + 11 * x.L ≤ x.cap := by
      have hlen : (x.trieAt i).length ≤ x.T.length + 11 * x.L * i := length_fillAt_le x.root i
      have hmul : 11 * x.L * (i + 1) ≤ 11 * x.L * x.leaves.length := Nat.mul_le_mul_left _ hi
      have hcap : x.T.length + 11 * x.L * x.leaves.length ≤ x.cap := by
        have hroom := H.room; rwa [FillListArgs.boxes, length_starBoxes_eq_length_nineStrs] at hroom
      rw [Nat.mul_add_one] at hmul; omega
    have hmem := List.getElem_mem hi
    have hlen := length_of_mem_nineStrs hmem
    unfold tFillRound
    light_call (hStar x.cur x.box x.L x.e _ ν (hIleaf hi) hlen (by omega) (by omega)
      (by omega) _ (by omega)) with _ νbox ⟨hbox, rfl, hsame⟩
    have hbox_mem := starFirst_mem_starBoxes hi
    have hnext := nineNext_getElem x.L x.e (x.m - x.t) i hi
    have hsucc : x.trieAt (i + 1) = trieInsert (x.trieAt i) x.root (starFirst x.e x.leaves[i])
        (x.value (x.trieAt i) (starFirst x.e x.leaves[i])) := fillAt_succ x.root hi
    have hrep := fillAt_rep H.root_ne H.rep i
    have htr : TrieMem νbox x.tr x.cap x.fp (x.trieAt i) := hItrie.keep
    have hsegA : SegOn x.m νbox x.aA x.encA := hIA.keep
    have hsegB : SegOn x.m νbox x.aB x.encB := hIB.keep
    have hlf : SegN νbox x.cur x.leaves[i] := (hIleaf hi).keep
    have hsame1 : SameOutsideTile μ νbox x.L x.tr x.cap x.fp x.cur x.box := by light_keep
    have hval : Ends lim P d fillValue
        ⟨x.locals (if i < x.leaves.length then 1 else 0) ((lastStar (starFirst x.e x.leaves[i])).getD 0 : ℕ)
          value code junk, νbox⟩ (tHorner x.L + tSumTen x.L + 18) fun σ' => ∃ code' : ℤ,
        σ' = ⟨x.locals (if i < x.leaves.length then 1 else 0)
          ((lastStar (starFirst x.e x.leaves[i])).getD 0 : ℕ)
          (x.value (x.trieAt i) (starFirst x.e x.leaves[i])) code' junk, νbox⟩ := by
      refine Ends.iteLast (fun hz => ?_) (fun hz => ?_)
      · have he : x.e = 0 := by simpa using hz
        have hdigits := ((mem_nineStrs _).1 hmem).2.1
        have hnines : x.leaves[i].count 9 ≤ x.m := ((mem_nineStrs _).1 hmem).2.2.2.trans (Nat.sub_le x.m x.t)
        obtain ⟨A, B, hA, hB, hwd⟩ := C.value_le
        have hvalue : x.value (x.trieAt i) (starFirst x.e x.leaves[i]) =
            (arrT x.encA).getD (ofDigitList 10 x.leaves[i]) 0 *
            (arrT x.encB).getD (ofDigitList 10 x.leaves[i]) 0 := by
          rw [FillListArgs.value, he, starFirst_zero, boxValue_zero _ _ _ x.root hdigits, leafProduct]
        rw [he, starFirst_zero] at hbox; rw [hvalue]
        have hcode : ofDigitList 10 x.leaves[i] < 10 ^ x.L := hlen ▸ ofDigitList_lt _ hdigits
        obtain ⟨τ, hτ⟩ := exists_digitsT x.leaves[i] hlen hdigits
        have hcellA : νbox (x.aA + ofDigitList 10 x.leaves[i]) =
            (arrT x.encA).getD (ofDigitList 10 x.leaves[i]) 0 := by
          rw [← hτ, ofDigitList_digitsT, getD_arrT]; exact hsegA.get (by rwa [card_P0Levels, hτ])
        have hcellB : νbox (x.aB + ofDigitList 10 x.leaves[i]) =
            (arrT x.encB).getD (ofDigitList 10 x.leaves[i]) 0 := by
          rw [← hτ, ofDigitList_digitsT, getD_arrT]; exact hsegB.get (by rwa [card_P0Levels, hτ])
        refine (?_ : Ends lim P d fillValueZero _ (tHorner x.L + 14) _).mono (by light_time) fun _ h => h
        light_call (hHorner x.box x.L x.leaves[i] νbox hbox hlen hdigits (by omega) C.pow_le _
          (by omega)) with _ ν' ⟨rfl, hν'⟩
        obtain rfl : νbox = ν' := hν'.symm
        generalize ofDigitList 10 x.leaves[i] = c at hcode hcellA hcellB
        have hprod : |(arrT x.encA).getD c 0 * (arrT x.encB).getD c 0| ≤ lim.word := by
          have hAc := abs_getD_arrT_le x.encA hA hcode
          rw [abs_mul]
          exact ((mul_le_mul hAc (abs_getD_arrT_le x.encB hB hcode) (abs_nonneg _)
            ((abs_nonneg _).trans hAc)).trans (le_mul_of_one_le_left (mul_nonneg_of_abs_le hA hB)
              (one_le_pow₀ (by norm_num)))).trans hwd
        generalize (arrT x.encA).getD c 0 = y at hcellA hprod
        generalize (arrT x.encB).getD c 0 = z at hcellB hprod
        light_set (y * z) using hcellA, hcellB, abs_le.mp hprod
        exact ⟨c, rfl⟩
      · have he : x.e ≠ 0 := by simpa using hz
        obtain ⟨hbox_len, hbox_digits⟩ := starBoxes_digits hbox_mem
        obtain ⟨A, B, hA, hB, hwd⟩ := C.value_le
        obtain ⟨e', he'⟩ : ∃ e', x.e = e' + 1 := ⟨x.e - 1, by omega⟩
        have hstars := H.stars_le; have hle := htr.le_cap
        generalize starFirst x.e x.leaves[i] = bx at hbox_mem hbox hbox_len hbox_digits ⊢
        rw [he'] at hrep hbox_mem
        obtain ⟨p, hstar⟩ := exists_starBox hA hB hrep hbox_mem
        have hbound : (10 : ℤ) ^ (e' + 1) * (A * B) ≤ lim.word :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
            (mul_nonneg_of_abs_le hA hB)).trans hwd
        have hvalue : x.value (x.trieAt i) bx =
            ((List.range 10).map fun d => trieLookup (x.trieAt i) x.root (bx.set p d)).sum := by
          rw [FillListArgs.value, FillListArgs.trieAt, he']; exact hstar.value
        rw [hvalue, hstar.last]
        refine (?_ : Ends lim P d _ _ (tSumTen x.L + 7) _).mono (by light_time) fun _ h => ⟨code, h⟩
        light_call (hBox { tr := x.tr, root := x.root, box := x.box, L := x.L, p := p, T := x.trieAt i, l := bx }
          νbox {
            area := htr.seg, seg := hbox, len := hbox_len, star := hbox_len ▸ hstar.lt
            digits := hbox_digits
            walk := (by dsimp [FillListArgs.trieAt]; rw [he']; exact hstar.walk)
            sums := fun j _ => by
              dsimp [SumTenArgs.values, FillListArgs.trieAt]; rw [he']; exact (hstar.sums j).trans hbound }
          _ (by omega)) with _ ν' ⟨rfl, hν'⟩
        rw [hν']; rfl
    light_piece hval with _ ⟨code', rfl⟩
    obtain ⟨hbox_len, hbox_digits⟩ := starBoxes_digits hbox_mem
    change (starFirst x.e x.leaves[i]).length = x.L at hbox_len
    have hmore : (if (nineNext x.e (x.m - x.t) x.leaves[i]).isSome then (1 : ℤ) else 0) =
        if i + 1 < x.leaves.length then 1 else 0 := by rw [hnext]; simp
    light_call (hInsert {
      tr := x.tr, root := x.root, key := x.box, L := x.L,
      val := x.value (x.trieAt i) (starFirst x.e x.leaves[i]), fp := x.fp, cap := x.cap,
      T := x.trieAt i, kl := starFirst x.e x.leaves[i] } νbox {
        trie := htr, seg := hbox, len := hbox_len, digits := hbox_digits
        walk := hrep.insertOK x.tile H.root_ne _ hbox_len hbox_digits
        room := hbox_len ▸ hroom } _ (by omega)) with _ νins ⟨htrie, hins⟩
    dsimp only at htrie hins
    light_call (hNext x.cur x.L x.e (x.m - x.t) x.leaves[i] νins hlf.keep hmem (by omega) _
      (by omega)) with res νnext ⟨hnextLeaf, hres, hnext'⟩
    rw [hmore] at hres; rw [hnext] at hnextLeaf
    refine ⟨_, _, _, _, νnext, by rw [hres]; rfl, fun h => by rwa [List.getElem?_eq_getElem h] at hnextLeaf,
      by rw [hsucc]; exact htrie.keep, hsegA.keep, hsegB.keep, by light_keep⟩
  case done => rintro _ ⟨_, _, _, _, _, rfl, -, htrie, -, -, hsame⟩; exact ⟨by simp; omega, by simp, htrie, hsame⟩
  case time =>
    have hstep : (v More =' k 1).cost + 1 + tFillRound x.L = tFillStep x.L := by simp [tFillStep]; omega
    rw [hstep]; light_time

end Light.Sec4
