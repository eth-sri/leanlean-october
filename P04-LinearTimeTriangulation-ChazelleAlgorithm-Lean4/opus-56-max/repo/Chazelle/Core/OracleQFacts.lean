module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleMainAns

/-!
# Lemma 3.6 (WP-H), part 23: the proof contexts from the structure

From `QAt` (the structure of Lemma 3.6 in memory) and a good environment: the chain data of the
values (`TopOK`), the chord table (`ChordRecOK`) and the context of the main phase (`MainCtx`).
-/

namespace Chazelle.Core.OracleR

open OracleQ OracleBook

@[expose] public section

variable {P : Polygon} {m : ℕ → ℕ} {O E : ℕ} {V : QV} {H : Host} {C : Chain} {N : NF}
  {B : BookData} {k : ℕ}

theorem distinctHeights_of_goodEnv (hG : P.GoodEnv) : P.sheared.DistinctHeights :=
  (goodShear_epsOf hG.2).2.1

section
variable (h : QAt P m O E V H C N B k)
include h

theorem QAt.topOK (hG : P.GoodEnv) (hv : QVOK P C V) :
    TopOK P C V := by
  obtain ⟨-, -, -, -, hd3, -⟩ := h.desc
  refine ⟨hv, ?_, by rw [h.tv]; exact Nat.mod_lt _ (by
                                    have := C.n_pos; rw [h.CQ, show P.sheared.n = P.n from shear_n _ _] at this; omega), distinctHeights_of_goodEnv hG⟩
  rw [h.tv, ← h.dt, hd3]
  unfold Chain.top
  rw [vertex_eq hv]

theorem QAt.chordRec (hT : TopOK P C V) : ChordRecOK P C V m N :=
  ⟨hT, h.isNF, h.nf, h.nCB, h.hK, h.ch_lt, h.ch_inj, h.ch_sorted⟩

theorem QAt.mainCtx (hT : TopOK P C V) : MainCtx P C V N B m :=
  ⟨h.chordRec hT, h.simple, h.nodeMem, h.gOK, h.μ, h.hlab, h.dl, h.dl_all⟩

end

open Chazelle.Visibility (rayPt) in
/-- **The answer of the query** from the trace of its phases after loading. -/
theorem rest_answer {B : BookData} (X : MainCtx P C V N B m) {z : Point} (hs : SemOK P C V z)
    {c' : Config} (tr : RestTrace P C V N z m c') :
    Answer P C z (sgnOf V.σb) (c'.nreg 120005) (c'.nreg 120006) := by
  have hT := X.ch.hT
  have_hQn
  rcases tr with ⟨hab, h0⟩ | ⟨hab, t, hpart, hf, hdg, h1, h2⟩ |
      ⟨hab, t, hpart, hnd, bD, hD, hbD, pk, hloc, hbest, hb, o5, o6⟩
  · refine ⟨by omega, fun _ => noHit_of_above C ?_ _⟩
    rw [hs.zy, ← hT.top]; omega
  · exact auto deg_answer X.ch
  · obtain ⟨q1, q2⟩ := auto main_answer
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · rw [o5] at hf
      obtain ⟨he, hlt⟩ := hb2 hf
      have hfh := q1 _ (show bestOf c' = some (c'.nreg 120052) by grind [bestOf])
      refine ⟨_, hfh, ?_, ?_⟩
      · rw [o6, he]; exact Nat.mod_lt _ (by have := hT.tv_lt; omega)
      · rw [o6, he]
        have hsp := spans_of_vOf_pos hfh.1
        rw [vOf_of_spans hsp]
        have hσ2 : sgnOf V.σb * sgnOf V.σb = 1 := by
          grind [sgnOf]
        rw [show rayPt z (sgnOf V.σb) (sgnOf V.σb *
            (xe P.sheared (eIdx P.sheared.n V.s (c'.nreg 120052)) V.hz - z.1)) =
            ((xe P.sheared (eIdx P.sheared.n V.s (c'.nreg 120052)) V.hz, (P.sheared.vtx V.hz).2) : Point) by
            simp only [rayPt]
            ext
            · grind
            · rw [hs.zy]]
        rw [hQn] at hsp ⊢
        have hn2 : 2 ≤ P.n := by
          have := C.add_one_le; have := C.one_le; rw [hT.hv.CQ, hQn] at *; omega
        exact xe_mem_edge hT (auto Nat.mod_lt) hsp hn2
    grind [bestOf]
