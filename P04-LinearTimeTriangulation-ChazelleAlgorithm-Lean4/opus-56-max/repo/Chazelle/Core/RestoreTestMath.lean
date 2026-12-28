module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTProg
public import Chazelle.Core.FactsArcs

/-!
# WP-E, the candidate test: the mathematics of a hit

For a valid candidate (`ValidB`), the shot of the test runs on the arcs of its region
(`nArc`), cut by holes near the candidate:

* `arcs_listed`: every arc of the region is listed in the arc array;
* `hit_math`: a first hit is the first exit of the ray, the open stretch before it is in the
  region, the chord to it is admissible, and some position of the far end attaches the chord;
* `noHit_false`: if the ray leaves the domain, the shot hits.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt)
open ShotList Machine

variable {Q : Polygon} {x : WPos} {reg : ℕ → Set Point} {r B σb W : ℕ} {m F : ℕ → ℕ}
  {hs : List (WPos × WPos)} {A : Set Point} {t T : ℝ} {c₀ : Config}

variable {P : Polygon} {M : Model} {N : NF}

/-- **A point of a proper position is off the domain.** -/
theorem pos_off (hGM : M.GoodModel) (hxe : x.edge < M.W.n)
    (hx0 : 0 ≤ M.param Q x) (hx1 : M.param Q x ≤ 1) : M.pos Q x ∉ M.D :=
  (walkAx_of_goodModel hGM).trace x.edge hxe _ hx0 hx1

/-- **Every arc of the region is listed** in an array holding the normalised arcs of the
region record. -/
theorem arcs_listed (hNF : M.IsNF P.sheared N)
    (hregs : M.NFRegs P.sheared N reg) (hr : r < N.nRegions)
    (harr : ∀ j, j < (N.region r).arcs.length → ShotList.arcAt m B j = nArc M P.sheared N r j) :
    ∀ a b, M.IsArc (N.F M P.sheared) (reg r) a b →
      ∃ j < (N.region r).arcs.length, M.key P.sheared (ShotList.arcAt m B j).1 = a ∧
        M.key P.sheared (ShotList.arcAt m B j).2 = b := by
  intro a b hab
  obtain ⟨-, -, hArcs, -⟩ := hregs
  obtain ⟨i, hi⟩ := hArcs.2.2.1 r hr a b hab
  obtain ⟨j⟩ := List.getElem_of_mem (auto (hArcs.2.2.2 r hr i).2)
  grind [Model.key, nArc, Model.param, Core.Model.normOf, arcAt]

/-- The direction of a bit is `± 1`. -/
theorem dir_pm (v : ℕ) : dirOf v = 1 ∨ dirOf v = -1 := dirOf_pm v

section
variable (hGM : M.GoodModel) (hNF : M.IsNF P.sheared N) (hregs : M.NFRegs P.sheared N reg)
  (hr : r < N.nRegions) (hx : M.ProperPos P.sheared P.n x) (hxe : x.edge < M.W.n)
  (hv : ValidB M P N r x σb) (htop : ∀ C : Chain, M = C.model → (M.pos P.sheared x).2 ≤ C.top.2)
  (harr : ∀ j, j < (N.region r).arcs.length → ShotList.arcAt m B j = nArc M P.sheared N r j)
  (hnear : Near M P.sheared hs (M.pos P.sheared x))
  (hlo : loSet M P.sheared m B (N.region r).arcs.length hs ⊆ A)
include hGM hNF hregs hr hx hxe hv htop harr hnear hlo

/-- **The mathematics of a hit.** -/
theorem hit_math
    (hhi : A ⊆ hiSet M P.sheared m B (N.region r).arcs.length)
    (hfh : FirstHit A (M.pos P.sheared x) (dirOf σb) t) :
    rayPt (M.pos P.sheared x) (dirOf σb) t ∉ M.D ∧
      (∀ s, 0 < s → s < t → rayPt (M.pos P.sheared x) (dirOf σb) s ∈ reg r) ∧
      chordOf (M.pos P.sheared x) (dirOf σb) t ∈ M.Adm ∧
      (∃ p t', M.W.SideAttach (chordOf (M.pos P.sheared x) (dirOf σb) t) p t' ∧
        M.W.sidePt p t' = rayPt (M.pos P.sheared x) (dirOf σb) t) :=
  firstHit_exit hGM hNF.1 (hregs.1.1 r hr) (dir_pm σb) (pos_off hGM hxe hx.1 hx.2.1.le)
    (valid_sound hGM hNF hregs hr hx hxe hv) htop (arcs_listed hNF hregs hr harr) hnear hlo hhi hfh

/-- **The shot hits** when the ray from a valid candidate leaves the domain. -/
theorem noHit_false
    (hT : 0 < T)
    (hout : rayPt (M.pos P.sheared x) (dirOf σb) T ∉ M.D)
    (hno : NoHit A (M.pos P.sheared x) (dirOf σb)) : False :=
  not_noHit hGM hNF.1 (hregs.1.1 r hr) (dir_pm σb) (pos_off hGM hxe hx.1 hx.2.1.le)
    (valid_sound hGM hNF hregs hr hx hxe hv) htop (arcs_listed hNF hregs hr harr) hnear hlo hT
    hout hno

end


/-! ## Sizes of the region records -/

/-- A duplicate-free list mapped injectively into a finite set is no longer than the set. -/
theorem length_le_ncard {α β : Type*} {L : List α} (hL : L.Nodup) {f : α → β} {S : Set β}
    (hS : S.Finite) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) (hmem : ∀ a ∈ L, f a ∈ S) :
    L.length ≤ S.ncard := by
  classical
  rw [show L.length = (L.map f).toFinset.card by
      rw [List.toFinset_card_of_nodup (auto List.Nodup.map_on), List.length_map], ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun y hy => by
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hy
    grind) hS

/-- **A region has at most as many exit-chord records as its degree.** -/
theorem chords_le_deg (hNF : M.IsNF Q N)
    (hregs : M.NFRegs Q N reg) (hr : r < N.nRegions) :
    (N.region r).chords.length ≤ M.deg (N.F M Q) (reg r) := by
  obtain ⟨-, -, -, hRg⟩ := hregs
  obtain ⟨hmem, hnd, -⟩ := hRg r hr
  refine length_le_ncard (f := fun i => (N.chord i).toSet M Q) hnd (auto hNF.1.1.subset)
    (fun a ha b hb h => auto hNF.2.1 a b) fun a ha => ?_
  grind [NF.chord, NF.nChords, NF.F]

/-- **A region has at most one more arc record than its degree.** -/
theorem arcs_le_deg (hGM : M.GoodModel) (hNF : M.IsNF Q N)
    (hregs : M.NFRegs Q N reg) (hr : r < N.nRegions) :
    (N.region r).arcs.length ≤ M.deg (N.F M Q) (reg r) + 1 := by
  obtain ⟨hRC, -, hArcs, hRg⟩ := hregs
  obtain ⟨-, -, hnd, -⟩ := hRg r hr
  obtain ⟨hfin, hcard⟩ := arcsPerRegion M Q (N.F M Q) hGM hNF.1 (reg r) (hRC.1 r hr)
  refine le_trans (length_le_ncard (f := fun j => (M.key Q (N.arc j).s, M.key Q (N.arc j).e))
    hnd hfin (fun a ha b hb h => ?_) fun a ha => ?_) hcard
  · obtain ⟨haN, har⟩ := (hArcs.2.2.2 r hr a).1 ha
    obtain ⟨hbN, hbr⟩ := (hArcs.2.2.2 r hr b).1 hb
    exact auto hArcs.2.1 a b haN hbN (har.trans hbr.symm)
  · obtain ⟨haN, har⟩ := (hArcs.2.2.2 r hr a).1 ha
    have := (hArcs.1 a haN).2
    grind


/-! ## The run of the test -/

/-- The cost of a run of the test for a region with `A` arcs and `D` exit chords. -/
def testK (A D Fg : ℕ) : ℕ :=
  4 + (2 + (validK 11010 20000 5200 A D + ((shotAK Fg A + (postHitK D + 2)) + 2)))

attribute [grind =] testK

/-- **The facts of a run of the test** from `c₀` at its end `c'`. -/
def TestFacts (P : Polygon) (M : Model) (N : NF) (c₀ c' : Config) : Prop :=
  c'.nreg 83010 ≤ 1 ∧
  (c'.nreg 83010 = 1 ↔ ValidB M P N (c₀.nreg 83002) c₀.xOf (c₀.nreg 83008)) ∧
  c'.nreg 83011 ≤ 1 ∧ c'.nreg 83014 ≤ 1 ∧
  (c'.nreg 83011 = 1 → c'.nreg 83010 = 1) ∧ (c'.nreg 83014 = 1 → c'.nreg 83011 = 1) ∧
  (c'.nreg 83010 = 1 → ∃ (m : ℕ → ℕ) (B : ℕ) (hs : List (WPos × WPos)) (A : Set Point),
    (∀ j, j < (N.region (c₀.nreg 83002)).arcs.length →
      ShotList.arcAt m B j = nArc M P.sheared N (c₀.nreg 83002) j) ∧
    Near M P.sheared hs (M.pos P.sheared c₀.xOf) ∧
    loSet M P.sheared m B (N.region (c₀.nreg 83002)).arcs.length hs ⊆ A ∧
    A ⊆ hiSet M P.sheared m B (N.region (c₀.nreg 83002)).arcs.length ∧
    (c'.nreg 83011 = 1 → ∃ (t : ℝ) (f₀ : WPos),
      FirstHit A (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) t ∧
      M.ProperPos P.sheared P.n f₀ ∧ f₀.edge < M.W.n ∧
      M.pos P.sheared f₀ = rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) t ∧
      M.ProperPos P.sheared P.n ⟨c'.nreg 83012, c'.nreg 83013⟩ ∧ c'.nreg 83012 < M.W.n ∧
      M.pos P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩ = M.pos P.sheared f₀ ∧
      (∀ C : Chain, M = C.model → Sweep.Arrival M.W (M.pos P.sheared f₀)
        (dirOf (c₀.nreg 83008)) (c'.nreg 83012)
        (M.param P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩)) ∧
      (M = P.sheared.interiorModel → c'.nreg 83012 = f₀.edge ∧ c'.nreg 83013 = f₀.hgt) ∧
      (c'.nreg 83014 = 1 ↔
        2 ≤ cntP (fun t => SideHit M P N (M.key P.sheared c₀.xOf)
          (M.key P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩) (N.chordAt (c₀.nreg 83002) t))
          (N.region (c₀.nreg 83002)).chords.length ∧
        2 ≤ cntP (fun t => SideHit M P N (M.key P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩)
          (M.key P.sheared c₀.xOf) (N.chordAt (c₀.nreg 83002) t))
          (N.region (c₀.nreg 83002)).chords.length) ∧
      (c'.nreg 83014 = 1 → c'.nreg 83015 = c₀.nreg 83007 ∧
        (c₀.nreg 83008 = 1 → c'.nreg 83016 = c₀.nreg 83005 ∧ c'.nreg 83017 = c'.nreg 83012) ∧
        (c₀.nreg 83008 ≠ 1 → c'.nreg 83016 = c'.nreg 83012 ∧ c'.nreg 83017 = c₀.nreg 83005))) ∧
    (c'.nreg 83011 ≠ 1 → NoHit A (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008))))

/-- The candidate of a chain model is at most at the height of the top. -/
theorem TGood.x_top (hE : TGood P W M N c₀) :
    ∀ C : Chain, M = C.model → (M.pos P.sheared c₀.xOf).2 ≤ C.top.2 := fun C hM =>
  C.snd_le_top_of_mem_set (hE.hxC C hM)


/-- A region with an exit chord record has a nonempty chord family. -/
theorem family_ne (hNF : M.IsNF Q N) (hr : r < N.nRegions)
    (hch : (N.region r).chords ≠ []) : (N.F M Q).Nonempty := by
  obtain ⟨-, -, -, reg, -, -, -, hRg, -⟩ := hNF
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hch
  exact ⟨_, chord_toSet_mem' (((hRg r hr).1 i).1 hi).1⟩

/-- The validity bit of a run: an `NFRegs` correspondence of the normal form. -/
theorem TGood.regs (hE : TGood P W M N c₀) :
    ∃ reg, M.NFRegs P.sheared N reg := by
  obtain_reg_4

/-- **A run of the test.** -/
theorem testS_rsb {X : MemCtx} {Ok : Polygon → Model → Prop} {sh : Stmt} {Bs Bo : Finset ℕ}
 (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ Bo) (hXl : X.CapLocal)
    (hB8 : bRestore ∉ Bo) (hBo : oracleBands ⊆ Bo)
    (hw : WordsBounded W c₀) (hE : TGood P W M N c₀)
    (hX : X.holds P c₀.nmem (c₀.nreg 83004) (c₀.nreg ALLOC))
    (hcap : c₀.nreg 83003 ≤ X.cap P c₀.nmem (c₀.nreg 83004)) (hOk : Ok P M)
    (hsg : M.Semigranular (N.F M P.sheared) (c₀.nreg 83003))
    (hroom : c₀.nreg ALLOC + testK (N.region (c₀.nreg 83002)).arcs.length
      (N.region (c₀.nreg 83002)).chords.length (F (c₀.nreg 83003)) ≤ W) :
    RSB (dBands ∪ Bo) P W c₀ (testS sh) c₀ (testK (N.region (c₀.nreg 83002)).arcs.length
      (N.region (c₀.nreg 83002)).chords.length (F (c₀.nreg 83003))) (TestFacts P M N c₀) := by
  obtain ⟨c₁', k₁', ex₁, hk₁, hI₁', rf₁⟩ := tSetup_exec (P := P) hw hE.hwfMD.1
  have S1 : RSB (dBands ∪ Bo) P W c₀ tSetup c₀ 4 (fun _ => True) :=
    ⟨c₁', k₁', ex₁, by omega, hI₁', rf₁.mono Finset.subset_union_left le_rfl, trivial⟩
  unfold testK at hroom ⊢
  refine RSB.seq S1 fun c₁ hI₁ hA₁ _ => ?_
  refine RSB.seq (RSB.of_RS Finset.subset_union_left (tInit_rs hE hI₁)) fun c₂ hI₂ hA₂ h₂ => ?_
  obtain ⟨z11, z14, ag₂⟩ := h₂
  refine RSB.seq (RSB.of_RS Finset.subset_union_left
    (valid_rs gKey_ok gLeft_ok turn_ok hE hI₂ (by omega))) fun c₃ hI₃ hA₃ h₃ => ?_
  obtain ⟨b10, i10, ag₃⟩ := h₃
  have y11 : c₃.nreg 83011 = 0 := by
    rw [ag₃ _ (by norm_num) (by norm_num) (by simp [validScr]), z11]
  have y14 : c₃.nreg 83014 = 0 := by
    rw [ag₃ _ (by norm_num) (by norm_num) (by simp [validScr]), z14]
  by_cases hv : c₃.nreg 83010 = 1
  · have hV := i10.1 hv
    obtain ⟨reg, hregs⟩ := hE.regs
    refine RSB.ifT (by rw [hI₃.h22, hv]; omega) (RSB.seq (auto shotA_rsb hE hI₃ hX hcap hXl hOk (family_ne hE.hNF hE.hr hV.1)) fun c₄ hI₄ hA₄ h₄ => ?_)
    obtain ⟨⟨h11, m, B, hs, A, harr, hnear, hlo, hhi, hyes, hno⟩, e10⟩ := h₄
    by_cases hh : c₄.nreg 83011 = 1
    · obtain ⟨t, hfh, hpp, hpe, hpos⟩ := hyes hh
      obtain ⟨-, -, -, p', t', hatt, hw'⟩ := auto hit_math hE.hGM hE.hNF hregs hE.hr hE.hxp hE.hxe hV
        hE.x_top
      have harrival := arrival_of_attach (dir_pm _) hfh.1 hatt hw'
      refine RSB.ifT (by rw [hI₄.h22, hh]; omega) (RSB.of_RS Finset.subset_union_left
        (postHit_rs hE hI₄ hpp hpe (fun C hM => by
          rw [hpos, Visibility.rayPt_snd]
          exact lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set (hE.hxC C hM)).2
            C.coordBound_lt_radius) (fun _ _ => ⟨p', t', by rwa [hpos]⟩) (by omega))) |>.mono le_rfl fun c₅ h₅ => ?_
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := h₅
      refine ⟨by omega, by grind, by omega, q6, fun _ => (by omega), fun _ => (by omega),
        fun _ => ⟨m, B, hs, A, harr, hnear, hlo, hhi, fun _ => ⟨t, _, hfh, hpp, hpe, hpos, q1, q2,
          q3, q4, q5, q7, q8⟩, by omega⟩⟩
    · have h0 : c₄.nreg 83011 = 0 := by omega
      refine (RSB.ifF (by omega) (RSB.skip
        (Q := fun c' => c' = c₄) hI₄ rfl)).mono le_rfl fun c₅ h₅ => ?_
      grind [TestFacts]
  · refine (RSB.ifF (by omega) (RSB.skip
      (Q := fun c' => c' = c₃) hI₃ rfl)).mono le_rfl fun c₅ h₅ => ?_
    rw [h₅]
    refine ⟨b10, i10, by grind⟩
