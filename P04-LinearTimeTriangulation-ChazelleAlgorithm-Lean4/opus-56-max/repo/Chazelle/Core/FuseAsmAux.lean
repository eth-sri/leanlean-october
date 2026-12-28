module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmBuild
public import Chazelle.Core.FuseAsmCost
public import Chazelle.Core.FuseAsmDedupRun

/-!
# WP-F fusion assembly, part 27: auxiliary facts of the driver

* `frame_side`: the frame of a side stage.
* `junction_eq`, `chords_eq_of_nfAt`: the junction and the chords of a normal form are fixed by
  their descriptors.
* `tlist_eq`: the stored triples of a chord list are the list.
* `side₀_ok`, `side₁_ok`, `capAns_of`: the validity of the query lists and the cap queries.
-/

namespace Chazelle.Core.FuseAsm

open Programs SweepPrim

@[expose] public section

variable {S r k x bl br bw B T : ℕ} {m : ℕ → ℕ} {N N' : NF}
  {C v₁ v₀ t₁ t₀ k₀ k₁ : List (ℕ × ℕ × ℕ)}

section
variable (hS : S = 70150 ∨ S = 70151)
include hS

theorem bside_of_band (hr : bandOf r ∉ FB)
    (ha : r ≠ ALLOC) : Bside S r = false := by
  have h1 : bandOf r ≠ 1 := by grind
  have h5 : bandOf r ≠ 5 := fun h => auto hr
  have h7 : bandOf r ≠ 7 := by grind
  unfold bandOf at h1 h5 h7
  unfold ALLOC at ha
  simp only [Bside, Bend, Bpt, Bcs, Bprim, ALLOC, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  omega

theorem bside_lo (h1 : 70000 ≤ r) (h2 : r < 70100) :
    Bside S r = false := by
  grind

end

theorem br_of_band (hr : bandOf r ∉ FB) : BR r = false := by
  have h1 : bandOf r ≠ 1 := by grind
  have h5 : bandOf r ≠ 5 := fun h => auto hr
  unfold bandOf at h1 h5
  simp only [BR, Btp, Bprim, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  omega

/-- **The frame of a side stage.** -/
theorem frame_side (hS : S = 70150 ∨ S = 70151) {c c' : Config}
    (hr : agreesOn r c' c, Bside S r = false)
    (hrr : ∀ r, BR r = false → c'.rreg r = c.rreg r)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hrm : c'.rmem = c.rmem)
    (ho : c'.output = c.output) (ha : c'.nreg ALLOC = c.nreg ALLOC + x) (hk : x ≤ k) :
    Frame FB c c' k :=
  ⟨fun r h1 h2 => hr r (auto bside_of_band), fun r h1 => hrr r (br_of_band h1), hm,
    by grind, ho, by omega, by omega⟩

theorem junction_eq {Q : Polygon} {H H' : Host}
    {J J' : Merge.Junction} (h : JunctionAt m bl br bw Q H J) (h' : JunctionAt m bl br bw Q H' J') :
    J = J' := by
  have e1 := NFLoc.chain_eq_of_desc h.1 h'.1
  have e2 := NFLoc.chain_eq_of_desc h.2.1 h'.2.1
  obtain ⟨P⟩ := J
  obtain ⟨P'⟩ := J'
  grind [Merge.Junction.right, Merge.Junction.left]

theorem chords_eq_of_nfAt (h : NFAt m B N) (h' : NFAt m B N') :
    N.chords = N'.chords := by
  obtain ⟨hl, -, -, -, -, hc, -⟩ := h
  obtain ⟨hl', -, -, -, -, hc', -⟩ := h'
  have hext : ∀ r r' : CRec, r.h = r'.h → r.lp = r'.lp → r.rp = r'.rp → r.up = r'.up →
      r.dn = r'.dn → r = r' := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5; simp_all
  apply List.ext_getElem (by omega)
  grind [NF.chord]

theorem tlist_eq (h : ChordListAt m T C) :
    tlist m T C.length = C := by
  apply List.ext_getElem (by simp [tlist])
  intro j h1 h2
  simp only [tlist, List.getElem_map, List.getElem_range, trip]
  obtain ⟨a⟩ := h j h2
  grind

section
variable (J : Merge.Junction) (Q : Polygon)

theorem side₀_ok
    (hN : J.left.model.IsNF Q N)
    (pv₁ : PtAns J Q 0 (J.whole.vertex J.m₁) 1 v₁)
    (pv₀ : PtAns J Q 0 (J.whole.vertex J.m₁) (-1) v₀)
    (pt₁ : PtAns J Q 0 (J.whole.vertex J.left.topIdx) 1 t₁)
    (pt₀ : PtAns J Q 0 (J.whole.vertex J.left.topIdx) (-1) t₀)
    (pk : SharedExtremum J → ¬ NearU J → PtAns J Q 0 J.capOrigin J.capDir k₀)
    (nk : ¬ (SharedExtremum J ∧ ¬ NearU J) → k₀ = []) :
    ∀ q ∈ endQL N.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀), QueryOK J Q 0 q ∧ HeightOK J Q 0 q := by
  intro_q
  · exact ⟨(endQL_ok J Q 0 hN).1 q h, endQL_height J Q 0 hN q h⟩
  · exact ok_ptAns J Q pv₁ q h
  · exact ok_ptAns J Q pv₀ q h
  · exact ok_ptAns J Q pt₁ q h
  · exact ok_ptAns J Q pt₀ q h
  · by_cases hx : SharedExtremum J ∧ ¬ NearU J
    · exact ok_ptAns J Q (pk hx.1 hx.2) q h
    grind

theorem side₁_ok
    (hN : J.right.model.IsNF Q N)
    (pt₁ : PtAns J Q 1 (J.whole.vertex (J.m₁ + J.right.topIdx)) 1 t₁)
    (pt₀ : PtAns J Q 1 (J.whole.vertex (J.m₁ + J.right.topIdx)) (-1) t₀)
    (pk : SharedExtremum J → NearU J → PtAns J Q 1 J.capOrigin J.capDir k₁)
    (nk : ¬ (SharedExtremum J ∧ NearU J) → k₁ = []) :
    ∀ q ∈ endQL N.chords ++ (t₁ ++ t₀ ++ k₁), QueryOK J Q 1 q ∧ HeightOK J Q 1 q := by
  intro q hq
  simp only [List.mem_append] at hq
  rcases hq with h | ((h | h) | h)
  · exact ⟨(endQL_ok J Q 1 hN).1 q h, endQL_height J Q 1 hN q h⟩
  · exact ok_ptAns J Q pt₁ q h
  · exact ok_ptAns J Q pt₀ q h
  · by_cases hx : SharedExtremum J ∧ NearU J
    · exact ok_ptAns J Q (pk hx.1 hx.2) q h
    grind

theorem capAns_of
    (pk₀ : SharedExtremum J → ¬ NearU J → PtAns J Q 0 J.capOrigin J.capDir k₀)
    (nk₀ : ¬ (SharedExtremum J ∧ ¬ NearU J) → k₀ = [])
    (pk₁ : SharedExtremum J → NearU J → PtAns J Q 1 J.capOrigin J.capDir k₁)
    (nk₁ : ¬ (SharedExtremum J ∧ NearU J) → k₁ = []) (h₀ : k₀.length ≤ 1)
    (h₁ : k₁.length ≤ 1) :
    CapAns J Q k₀ k₁ ∧ k₀.length + k₁.length ≤ 1 := by
  grind [CapAns, NearU]
