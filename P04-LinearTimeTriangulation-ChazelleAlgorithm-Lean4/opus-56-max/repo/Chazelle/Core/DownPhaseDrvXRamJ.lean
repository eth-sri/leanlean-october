module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXRamI

/-!
# Down phase, extraction (D6), RAM part 10: the loop over the chord records

`xL P v NR i`: the interior triples of the kept chord records among the first `i`.
`loopS_exec`: after the loop, the triples of all kept records are stored (`ChordListAt`) and the
buckets of their ends (`keyBkt … (endPos …)`); memory below the entry allocator is unchanged.
-/

namespace Chazelle.Core.DrvX

open Machine Programs BuildRam
open DrvR (ivB qE keyBkt endPos)

@[expose] public section

variable {i q : ℕ}

/-- The kept chord records among the first `i`. -/
noncomputable def kl (P : Polygon) (v : XV) (NR : NF) (i : ℕ) : List ℕ :=
  (List.range i).filter fun t => decide (kR P v (NR.chord t))

/-- The interior triple of chord record `t`. -/
noncomputable def xT (P : Polygon) (v : XV) (NR : NF) (t : ℕ) : ℕ × ℕ × ℕ :=
  xTriple P.sheared.n v.H v.li v.m v.T v.β (NR.chord t).h (NR.chord t).lp (NR.chord t).rp

/-- **The triples of the kept records** among the first `i`. -/
noncomputable def xL (P : Polygon) (v : XV) (NR : NF) (i : ℕ) : List (ℕ × ℕ × ℕ) :=
  (kl P v NR i).map (xT P v NR)

theorem kl_succ (P : Polygon) (v : XV) (NR : NF) (i : ℕ) :
    kl P v NR (i + 1) = kl P v NR i ++ (if kR P v (NR.chord i) then [i] else []) := by
  unfold kl
  rw [List.range_succ, List.filter_append]
  grind

theorem xL_kept {P : Polygon} {v : XV} {NR : NF} (h : kR P v (NR.chord i)) :
    xL P v NR (i + 1) = xL P v NR i ++ [xT P v NR i] := by
  unfold xL; grind [kl_succ]

theorem xL_not {P : Polygon} {v : XV} {NR : NF} (h : ¬ kR P v (NR.chord i)) :
    xL P v NR (i + 1) = xL P v NR i := by
  unfold xL; grind [kl_succ]

theorem xL_length_le (P : Polygon) (v : XV) (NR : NF) (i : ℕ) : (xL P v NR i).length ≤ i := by
  grind [kl, xL]

theorem endPos_append {L M : List (ℕ × ℕ × ℕ)} (hq : q < 2 * L.length) :
    endPos (L ++ M) q = endPos L q := by
  grind [endPos]

section
variable (L : List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ)

theorem endPos_last_l :
    endPos (L ++ [x]) (2 * L.length) = (recOf x).lpos := by
  grind [endPos]

theorem endPos_last_r :
    endPos (L ++ [x]) (2 * L.length + 1) = (recOf x).rpos := by
  grind [endPos]

end

theorem stMem_apply (P : Polygon) (v : XV) (N : NF) (mm : ℕ → ℕ) (cnt : ℕ) (c : CRec) (a : ℕ) :
    stMem P v N mm cnt c a =
      if a = v.BkB + 2 * cnt + 1 then keyBkt P.sheared N (xP P v c.h c.rp)
      else if a = v.BkB + 2 * cnt then keyBkt P.sheared N (xP P v c.h c.lp)
      else if a = v.LxB + 3 * cnt + 2 then (xP P v c.h c.rp).edge
      else if a = v.LxB + 3 * cnt + 1 then (xP P v c.h c.lp).edge
      else if a = v.LxB + 3 * cnt then c.h else mm a := by
  unfold stMem
  grind

section loop

variable {P : Polygon} {W : ℕ} {v : XV} {N NR : NF} {ras : ℕ → ℕ} {A0 : ℕ} {mem0 : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
/-- **The loop over the chord records.** -/
theorem loopS_exec (E : XE P W v N NR ras A0 mem0) (d : Config) (hw : WordsBounded W d)
    (hmem : sameBelow A0 d.nmem mem0) (hg : XG P v d) (h39 : d.nreg 217039 = 0)
    (h40 : d.nreg 217040 = v.CB) (h38 : d.nreg 217038 = 0) (h45 : d.nreg 217045 = v.LxB)
    (h46 : d.nreg 217046 = v.BkB) :
    runs P W loopS d (24002 * v.K + 2) d', XG P v d' ∧
      d'.nreg 217038 = (xL P v NR v.K).length ∧ sameBelow A0 d'.nmem mem0 ∧
      ChordListAt d'.nmem v.LxB (xL P v NR v.K) ∧
      (∀ q, q < 2 * (xL P v NR v.K).length →
        d'.nmem (v.BkB + q) = keyBkt P.sheared N (endPos (xL P v NR v.K) q)) ∧
      FrameM Bch d d' := by
  have hLx := E.hLx
  have hBk := E.hBk
  let Inv : ℕ → Config → Prop := fun i c => WordsBounded W c ∧ c.nreg 217039 = i ∧
    c.nreg 217028 = v.K ∧ XG P v c ∧ c.nreg 217040 = v.CB + 5 * i ∧
    c.nreg 217038 = (xL P v NR i).length ∧ c.nreg 217045 = v.LxB + 3 * (xL P v NR i).length ∧
    c.nreg 217046 = v.BkB + 2 * (xL P v NR i).length ∧ sameBelow A0 c.nmem mem0 ∧
    ChordListAt c.nmem v.LxB (xL P v NR i) ∧
    (∀ q, q < 2 * (xL P v NR i).length →
      c.nmem (v.BkB + q) = keyBkt P.sheared N (endPos (xL P v NR i) q)) ∧ FrameM Bch d c
  have hI0 : Inv 0 d := ⟨hw, h39, hg.r28, hg, by omega,
    by simp [h38, xL, kl], by simp [h45, xL, kl], by simp [h46, xL, kl], hmem,
    fun q hq => by simp [xL, kl] at hq, fun q hq => by simp [xL, kl] at hq, FrameM.refl _ _⟩
  obtain ⟨d', k', e', ⟨-, -, -, g', -, c38, -, -, cm, cl, cb, f'⟩, hk'⟩ := DrvR.forLoop (P := P)
    (W := W) (ir := 217039) (nr := 217028) (body := chS) Inv 24000 v.K
    (by grind)
    (fun i c hi hc => by
      obtain ⟨hwc, c39, c28, cg, c40, c38, c45, c46, cmem, clist, cbkt, cf⟩ := hc
      have hlen := xL_length_le P v NR i
      obtain ⟨c', kc, ec, hkc, b39, b40, bk, bn, bf⟩ := auto chS_exec E c
      refine ⟨c', kc, ec, ⟨ec.wb_right, b39, by grind, auto cg.frameM, b40, ?_⟩, hkc⟩
      by_cases hk : kR P v (NR.chord i)
      · obtain ⟨m', d38, d45, d46⟩ := bk hk
        rw [xL_kept hk]
        simp only [List.length_append, List.length_singleton]
        have hK := E.hK
        refine ⟨d38, d45, d46, fun a ha => ?_, fun q hq => ?_, fun q hq => ?_, cf.trans bf⟩
        · rw [m', stMem_apply]
          grind
        · rw [m']
          simp only [List.length_append, List.length_singleton] at hq
          rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq' | hq'
          · grind [ChordListAt, stMem_apply]
          · subst hq'
            rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
            refine_script
            · rw [stMem_apply]; split_ifs <;> first | omega | rfl
            · rw [stMem_apply]; split_ifs <;> first | omega | rfl
            · rw [stMem_apply]; split_ifs <;> first | omega | rfl
        · rw [m']
          by_cases hq' : q < 2 * (xL P v NR i).length
          · rw [endPos_append hq', ← cbkt q hq', stMem_apply]
            grind
          · rcases (show q = 2 * (xL P v NR i).length ∨ q = 2 * (xL P v NR i).length + 1 by omega)
              with hq'' | hq''
            · subst hq''
              rw [endPos_last_l, stMem_apply]
              split_ifs <;> first | omega | rfl
            · subst hq''
              rw [endPos_last_r, stMem_apply]
              split_ifs <;> first | omega | rfl
      grind [xL_not])
    hI0 (Nat.zero_le _)
  exact ⟨d', k', e', by
      omega, g', c38, cm, cl, cb, f'⟩
