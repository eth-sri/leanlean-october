module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvHEmit

/-!
# Down-phase driver, host RAM (D3a), part 5: the partner search

`partS_exec`: `partS` computes `partner N r x` (the other end of the first exit chord of region
`r` attached at `x`, or `x`) by a loop over the region's chord list with a found bit, as
`List.find?` (`partner_eq`, `find_take_succ`); one chord is tested by `chTest_exec`.
-/

namespace Chazelle.Core.DrvH

open Machine Machine.Stmt Programs BuildRam DrvR

@[expose] public section

section exec

variable {c : CRec} {x : WPos} {li : Bool} {n i v r : ℕ} {N : NF}

variable {P : Polygon} {W : ℕ}

theorem lpos_eq_iff : c.lpos = x ↔ c.lp = x.edge ∧ c.h + 1 = x.hgt := by
  cases x; simp [CRec.lpos]

theorem rpos_eq_iff : c.rpos = x ↔ c.rp = x.edge ∧ c.h + 1 = x.hgt := by
  cases x; simp [CRec.rpos]

theorem chTest_exec (d : Config) (hw : WordsBounded W d)
 (hK : Kst n li d) (h46 : d.nreg 215046 = x.edge) (h47 : d.nreg 215047 = x.hgt)
    (h55 : d.nreg 215055 = v) (hi : d.nmem (d.nreg 215027 + (d.nreg 215029 + v)) = i)
    (hiW : d.nreg 215027 + (d.nreg 215029 + v) ≤ W)
    (hh : d.nmem (d.nreg 215025 + 5 * i) = (N.chord i).h)
    (hlp : d.nmem (d.nreg 215025 + 5 * i + 1) = (N.chord i).lp)
    (hrp : d.nmem (d.nreg 215025 + 5 * i + 2) = (N.chord i).rp)
    (hcW : d.nreg 215025 + 5 * i + 2 ≤ W) (hxe : x.edge < n) (hxh : x.hgt ≤ n)
    (hl : (N.chord i).lp < n) (hr : (N.chord i).rp < n) (hhn : (N.chord i).h + 1 ≤ n)
    (hW : 4 * n + 4 ≤ W) :
    runs P W chTest d 30 d', (if (N.chord i).lpos = x then
        d'.nreg 215052 = (N.chord i).rpos.edge ∧ d'.nreg 215053 = (N.chord i).rpos.hgt ∧
          d'.nreg 215054 = 1
      else if (N.chord i).rpos = x then
        d'.nreg 215052 = (N.chord i).lpos.edge ∧ d'.nreg 215053 = (N.chord i).lpos.hgt ∧
          d'.nreg 215054 = 1
      else d'.nreg 215052 = d.nreg 215052 ∧ d'.nreg 215053 = d.nreg 215053 ∧
        d'.nreg 215054 = d.nreg 215054) ∧
      d'.nmem = d.nmem ∧ FrameM (fun q => decide (q = 215045) || decide (215052 ≤ q ∧ q ≤ 215054) ||
        decide (215056 ≤ q ∧ q ≤ 215063)) d d' := by

  have e5 : ∀ a b : ℕ, a + (b + b + (b + b) + b) = a + 5 * b := by omega
  obtain ⟨d', k, ex, hk, hpost, hm⟩ : runs P W chTest d 30 d', (if (N.chord i).lpos = x then
        d'.nreg 215052 = (N.chord i).rpos.edge ∧ d'.nreg 215053 = (N.chord i).rpos.hgt ∧
          d'.nreg 215054 = 1
      else if (N.chord i).rpos = x then
        d'.nreg 215052 = (N.chord i).lpos.edge ∧ d'.nreg 215053 = (N.chord i).lpos.hgt ∧
          d'.nreg 215054 = 1
      else d'.nreg 215052 = d.nreg 215052 ∧ d'.nreg 215053 = d.nreg 215053 ∧
        d'.nreg 215054 = d.nreg 215054) ∧ d'.nmem = d.nmem := by
    refine spec_seq ?_
    exec_block
    all_goals try (config_simp; (try simp only [h55, hi, hK.one, e5, hh, hlp, hrp, h46, h47]); omega)
    by_cases hL : (N.chord i).lpos = x
    · have hL' := lpos_eq_iff.1 hL
      refine spec_ifLtN_true (by config_simp; simp only [h55, hi, hK.one, e5, hh, hlp, h46, h47]; omega) ?_
      exec_block
      · omega
      refine ⟨by omega, ?_, rfl⟩
      simp only [hL, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩ <;> config_simp <;>
        (try simp only [h55, hi, hK.one, e5, hh, hrp]) <;> rfl
    · have hL' : ¬ ((N.chord i).lp = x.edge ∧ (N.chord i).h + 1 = x.hgt) := fun h => hL (lpos_eq_iff.2 h)
      refine spec_ifLtN_false (by config_simp; simp only [h55, hi, hK.one, e5, hh, hlp, h46, h47]; omega) ?_
      by_cases hR : (N.chord i).rpos = x
      · have hR' := rpos_eq_iff.1 hR
        refine spec_ifLtN_true (by config_simp; simp only [h55, hi, hK.one, e5, hh, hrp, h46, h47]; omega) ?_
        exec_block
        · omega
        refine ⟨by omega, ?_, rfl⟩
        simp only [hL, hR, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩ <;> config_simp <;>
          (try simp only [h55, hi, hK.one, e5, hh, hlp]) <;> rfl
      · have hR' : ¬ ((N.chord i).rp = x.edge ∧ (N.chord i).h + 1 = x.hgt) := fun h => hR (rpos_eq_iff.2 h)
        refine spec_ifLtN_false (by config_simp; simp only [h55, hi, hK.one, e5, hh, hrp, h46, h47]; omega) ?_
        refine spec_skip ‹_› ⟨by omega, ?_, rfl⟩
        simp only [hL, hR, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩ <;> config_simp
  exact ⟨d', k, ex, hk, hpost, hm, auto exec_frameM⟩


/-- The search predicate of `partner`. -/
def pmatch (N : NF) (x : WPos) (i : ℕ) : Bool := decide ((N.chord i).lpos = x ∨ (N.chord i).rpos = x)

attribute [grind =] pmatch

/-- The result of the partner search for a search outcome. -/
def resOf (N : NF) (x : WPos) : Option ℕ → WPos
  | some i => if (N.chord i).lpos = x then (N.chord i).rpos else (N.chord i).lpos
  | none => x

theorem partner_eq (N : NF) (r : ℕ) (x : WPos) :
    N.partner r x = resOf N x ((N.region r).chords.find? (pmatch N x)) := by
  rfl

theorem find_take_succ {l : List ℕ} {p : ℕ → Bool} (hv : v < l.length) :
    (l.take (v + 1)).find? p =
      ((l.take v).find? p).or (if p (l.getD v 0) then some (l.getD v 0) else none) := by
  rw [List.take_add_one, List.find?_append, List.getElem?_eq_getElem hv, Option.toList_some,
    List.find?_singleton, auto List.getD_eq_getElem]

/-- **The partner search.** -/
theorem partS_exec (d : Config) (hw : WordsBounded W d)
 (hK : Kst n li d) (hF : HFacts n N r)
    (h46 : d.nreg 215046 = x.edge) (h47 : d.nreg 215047 = x.hgt) (hxe : x.edge < n)
    (hxh : x.hgt ≤ n) (h31 : d.nreg 215031 = (N.region r).chords.length)
    (hch : ∀ v, v < (N.region r).chords.length →
      d.nmem (d.nreg 215027 + (d.nreg 215029 + v)) = (N.region r).chords.getD v 0 ∧
      d.nreg 215027 + (d.nreg 215029 + v) ≤ W)
    (hrec : ∀ i, i < N.nChords → d.nmem (d.nreg 215025 + 5 * i) = (N.chord i).h ∧
      d.nmem (d.nreg 215025 + 5 * i + 1) = (N.chord i).lp ∧
      d.nmem (d.nreg 215025 + 5 * i + 2) = (N.chord i).rp ∧ d.nreg 215025 + 5 * i + 2 ≤ W)
    (hW : 4 * n + 4 ≤ W) :
    runs P W partS d 150 d', d'.nreg 215052 = (N.partner r x).edge ∧
      d'.nreg 215053 = (N.partner r x).hgt ∧ d'.nmem = d.nmem ∧ FrameM Bpart d d' := by
  set cs := (N.region r).chords with hcs
  have hKc : cs.length ≤ 4 := hF.hK
  -- initialisation
  obtain ⟨d₀, k₀, e₀, hk₀, a52, a53, a54, a55, m₀, f₀⟩ : runsEq P W (block [.copyN 215052 215046, .copyN 215053 215047, .constN 215054 0, .constN 215055 0]) d 4 d₀,
    d₀.nreg 215052 = x.edge ∧ d₀.nreg 215053 = x.hgt ∧ d₀.nreg 215054 = 0 ∧
      d₀.nreg 215055 = 0 ∧ d₀.nmem = d.nmem ∧ FrameM Bpart d d₀ := by
    obtain ⟨d₀, k₀, e₀, hk₀, a52, a53, a54, a55, m₀⟩ : runsEq P W (block [.copyN 215052 215046, .copyN 215053 215047, .constN 215054 0, .constN 215055 0]) d 4 d₀,
      d₀.nreg 215052 = x.edge ∧ d₀.nreg 215053 = x.hgt ∧
        d₀.nreg 215054 = 0 ∧ d₀.nreg 215055 = 0 ∧ d₀.nmem = d.nmem := by
      exec_block
      all_goals grind
    exact ⟨d₀, k₀, e₀, hk₀, a52, a53, a54, a55, m₀, auto exec_frameM⟩
  -- the loop
  let Inv : ℕ → Config → Prop := fun v e => WordsBounded W e ∧ e.nreg 215055 = v ∧
    e.nreg 215031 = cs.length ∧
    e.nreg 215052 = (resOf N x ((cs.take v).find? (pmatch N x))).edge ∧
    e.nreg 215053 = (resOf N x ((cs.take v).find? (pmatch N x))).hgt ∧
    e.nreg 215054 = (if ((cs.take v).find? (pmatch N x)).isSome then 1 else 0) ∧
    FrameM Bpart d e ∧ e.nmem = d.nmem
  obtain ⟨d', k, ex, ⟨w', -, -, v52, v53, -, f', m'⟩, hk⟩ := DrvR.forLoop (P := P) (W := W)
    (ir := 215055) (nr := 215031) Inv 33 cs.length
    (by grind)
    (fun v e hv ⟨hwe, e55, e31, e52, e53, e54, fe, me⟩ => by
      have g := fe.1
      have Ke := auto hK.frame
      have hfs := find_take_succ (p := pmatch N x) hv
      obtain ⟨hi1, hil, hir, hih⟩ := hF.hch _ (show cs.getD v 0 ∈ cs by
          grind)
      have Ke' := Ke.one
      obtain ⟨e', k, ex, hk, p55, p52, p53, p54, pm⟩ : runs P W chBody e 33 e',
        e'.nreg 215055 = v + 1 ∧
          e'.nreg 215052 = (resOf N x ((cs.take (v + 1)).find? (pmatch N x))).edge ∧
          e'.nreg 215053 = (resOf N x ((cs.take (v + 1)).find? (pmatch N x))).hgt ∧
          e'.nreg 215054 = (if ((cs.take (v + 1)).find? (pmatch N x)).isSome then 1 else 0) ∧
          e'.nmem = e.nmem := by
        refine spec_seq ?_
        cases hfound : (cs.take v).find? (pmatch N x) with
        | some i₀ =>
          rw [hfound] at e52 e53 e54
          simp only [Option.isSome_some, ↓reduceIte] at e54
          refine spec_ifLtN_false (by omega) ?_
          refine spec_skip hwe ?_
          exec_block
          all_goals grind
        | none =>
          rw [hfound] at e52 e53 e54
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, resOf] at e52 e53 e54
          refine spec_ifLtN_true (by omega) ?_
          set i := cs.getD v 0 with hidef
          refine spec_use (chTest_exec e hwe Ke (by grind) (by grind) e55 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hxe hxh
            hil hir hih hW) ?_
          intro c₁ k₁ hk₁ hw₁ ⟨hpost, hm₁, hf₁⟩
          exec_block
          all_goals grind [resOf]
      have fe' := exec_frameM ex wrM_chBody
      exact ⟨e', k, ex, ⟨ex.wb_right, p55, by grind, p52, p53, p54,
        fe.trans fe', pm.trans me⟩, hk⟩)
    (j := 0) ⟨e₀.wb_right, a55, by grind, by simp [resOf, a52],
      by simp [resOf, a53], by grind, f₀, m₀⟩ (Nat.zero_le _)
  refine ⟨d', k₀ + k, .seq e₀ ex, by omega, ?_, ?_, m', f'⟩
  all_goals grind [partner_eq]
