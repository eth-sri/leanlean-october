module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvOrgDo
public import Chazelle.Core.SweepEvTasks3

/-!
# The sweep (WP-D), stage 3: a batch of origins (the invariant)

`BatchInv P J N₂ cs lo O c`: after the endpoint queries `O` of one iteration (started at `cs`, with
the best candidate cleared, gathered arcs `lo`), there is a set `A` of accepted triples
`(j, e, h)` (`CandOK`) such that

* the table slots are those of `cs` or hold an accepted triple, the rest of the memory below the
  allocator of `cs` is unchanged;
* every valid query of `O` whose chord ends on the `C₁` part beyond the start with its hit on `lo`
  is accepted at its attachment (`comp`);
* the best candidate is an accepted triple of least offset beyond the key, and its label list
  (without repetitions) holds the labels of the accepted triples at its offset (up to four).

`batch_step`: one origin (`orgDo_irs`'s post) keeps the invariant.
-/

namespace Chazelle.Core.SweepEv

open Set Programs SweepIo SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {l : List ℕ} {v x T j e h k s : ℕ} {cs c c' : Config} {lo : Set Point} {O : Set ℕ}

/-- A valid origin: a point of `C₂` other than the shared vertex and the top of `C₂`. -/
def ValidJ (J : Merge.Junction) (Q : Polygon) (N : NF) (j : ℕ) : Prop :=
  J.endOrigin Q N j ∈ J.right.set ∧ J.endOrigin Q N j ≠ J.shared ∧ J.endOrigin Q N j ≠ J.right.top

/-- The offset of an accepted triple. -/
noncomputable def offT (P : Polygon) (J : Merge.Junction) (t : ℕ × ℕ × ℕ) : ℝ :=
  P.offK J t.2.1 t.2.2

/-- The labels of the chord of query `j`. -/
def upOf (N : NF) (j : ℕ) : ℕ := (N.chord (j / 2)).up
def dnOf (N : NF) (j : ℕ) : ℕ := (N.chord (j / 2)).dn

/-- **The facts of a batch** for the accepted triples `A`. -/
structure BatchA (P : Polygon) (J : Merge.Junction) (N₂ : NF) (cs : Config) (lo : Set Point)
    (O : Set ℕ) (c : Config) (A : Set (ℕ × ℕ × ℕ)) : Prop where
  acc : ∀ t ∈ A, t.1 ∈ O ∧ t.1 < 2 * N₂.nChords ∧
    CandOK P J (N₂.F J.right.model P.sheared) (J.endOrigin P.sheared N₂ t.1) (endDir t.1)
      t.2.1 t.2.2
  memT : ∀ x, x < cs.nreg ALLOC → (x < cs.nreg cTB ∨ cs.nreg cTB + 6 * N₂.nChords ≤ x) →
    c.nmem x = cs.nmem x
  slot : ∀ j, j < 2 * N₂.nChords →
    (c.nmem (cs.nreg cTB + 3 * j) = cs.nmem (cs.nreg cTB + 3 * j) ∧
      c.nmem (cs.nreg cTB + 3 * j + 1) = cs.nmem (cs.nreg cTB + 3 * j + 1) ∧
      c.nmem (cs.nreg cTB + 3 * j + 2) = cs.nmem (cs.nreg cTB + 3 * j + 2)) ∨
    ∃ e h, (j, e, h) ∈ A ∧ c.nmem (cs.nreg cTB + 3 * j) = 1 ∧
      c.nmem (cs.nreg cTB + 3 * j + 1) = e ∧ c.nmem (cs.nreg cTB + 3 * j + 2) = h
  flag : ∀ t ∈ A, c.nmem (cs.nreg cTB + 3 * t.1) = 1
  comp : ∀ j ∈ O, j < 2 * N₂.nChords → ValidJ J P.sheared N₂ j → ∀ (p : ℕ) (t : ℝ),
    J.whole.model.W.SideAttach
      (J.whole.shoot (J.endOrigin P.sheared N₂ j) (endDir j)) p t →
    J.whole.model.W.sidePt p t = rayPt (J.endOrigin P.sheared N₂ j) (endDir j)
      (J.whole.hitParam (J.endOrigin P.sheared N₂ j) (endDir j)) →
    (Lst J : ℝ) < J.oW (p + t) → J.whole.model.W.sidePt p t ≠ J.shared →
    J.whole.hitParam (J.endOrigin P.sheared N₂ j) (endDir j) <
      J.right.hitParam (J.endOrigin P.sheared N₂ j) (endDir j) →
    rayPt (J.endOrigin P.sheared N₂ j) (endDir j)
      (J.whole.hitParam (J.endOrigin P.sheared N₂ j) (endDir j)) ∈ lo →
    ∃ h, J.whole.model.param P.sheared ⟨p, h⟩ = t ∧ (j, p, h) ∈ A
  fF : c.nreg bF ≤ 1
  fN : c.nreg bN ≤ 4
  bAcc : c.nreg bF = 1 → (∃ j, (j, c.nreg bE, c.nreg bH) ∈ A) ∧
    P.offK J (cs.nreg kE) (cs.nreg kH) < P.offK J (c.nreg bE) (c.nreg bH)
  bMin : ∀ t ∈ A, P.offK J (cs.nreg kE) (cs.nreg kH) < offT P J t →
    c.nreg bF = 1 ∧ P.offK J (c.nreg bE) (c.nreg bH) ≤ offT P J t
  lNd : c.nreg bF = 1 → (c.lblOf bN bL).Nodup
  lSrc : c.nreg bF = 1 → ∀ x ∈ c.lblOf bN bL, ∃ t ∈ A,
    offT P J t = P.offK J (c.nreg bE) (c.nreg bH) ∧ (x = upOf N₂ t.1 ∨ x = dnOf N₂ t.1)
  lCov : c.nreg bF = 1 → ∀ t ∈ A, offT P J t = P.offK J (c.nreg bE) (c.nreg bH) →
    (upOf N₂ t.1 ∈ c.lblOf bN bL ∨ (c.lblOf bN bL).length = 4) ∧
      (dnOf N₂ t.1 ∈ c.lblOf bN bL ∨ (c.lblOf bN bL).length = 4)
  val : ∀ t ∈ A, ValidJ J P.sheared N₂ t.1

/-- **The invariant of a batch of origins** (started at `cs`). -/
def BatchInv (P : Polygon) (J : Merge.Junction) (N₂ : NF) (cs : Config) (lo : Set Point)
    (O : Set ℕ) (c : Config) : Prop :=
  (agreesOn r c cs, bandOf r ∉ oracleBands → ¬ OrgR r → ¬ LR r → r ≠ ALLOC) ∧
    cs.nreg ALLOC ≤ c.nreg ALLOC ∧ ∃ A, BatchA P J N₂ cs lo O c A

/-! ## Label lists -/

theorem addL_nodup (h : l.Nodup) (v : ℕ) : (addL l v).Nodup := by
  grind [addL]

theorem mem_addL_of_mem (h : x ∈ l) : x ∈ addL l v := by
  grind [addL]

theorem addL_self (h : l.length ≤ 4) (v : ℕ) :
    v ∈ addL l v ∨ (addL l v).length = 4 := by
  grind [addL]

theorem lblOf_len (c : Config) : (c.lblOf bN bL).length ≤ 4 := by
  grind [Config.lblOf]

/-- Membership or fullness survives `addL`. -/
theorem memOrFull_addL (h : x ∈ l ∨ l.length = 4) (v : ℕ) :
    x ∈ addL l v ∨ (addL l v).length = 4 := by
  grind [addL]

theorem addL_len_le (h : l.length ≤ 4) (v : ℕ) : (addL l v).length ≤ 4 :=
  addL_length_le h v

/-! ## The table -/

section
variable (m : ℕ → ℕ)

theorem tabUpd_0 (T j e h : ℕ) : tabUpd m T j e h (T + 3 * j) = 1 := by
  unfold tabUpd; grind

theorem tabUpd_1 (T j e h : ℕ) : tabUpd m T j e h (T + 3 * j + 1) = e := by
  unfold tabUpd; grind

theorem tabUpd_2 (T j e h : ℕ) : tabUpd m T j e h (T + 3 * j + 2) = h := by
  unfold tabUpd; grind

theorem tabUpd_o (h0 : x ≠ T + 3 * j) (h1 : x ≠ T + 3 * j + 1)
    (h2 : x ≠ T + 3 * j + 2) : tabUpd m T j e h x = m x := by
  unfold tabUpd; grind

end

variable {P : Polygon} {J : Merge.Junction} {N₂ : NF}

/-- **The start of a batch.** -/
theorem batch_base (hbF : cs.nreg bF = 0) (hbN : cs.nreg bN ≤ 4) :
    BatchInv P J N₂ cs lo ∅ cs := by
  refine ⟨by omega, le_rfl, ∅, ⟨by grind,
    by omega, by omega, by grind,
    by grind,
    by omega, hbN, by omega, by grind,
    by omega, by omega, by omega,
    by grind⟩⟩

/-- **The invariant ignores the loop registers.** -/
theorem batch_stable
    (h : BatchInv P J N₂ cs lo O c) (hr : agreesOn r c' c, ¬ LR r)
    (hm : c'.nmem = c.nmem) : BatchInv P J N₂ cs lo O c' := by
  obtain ⟨hreg, hA, A, hB⟩ := h
  have nLR : ∀ q, LblR bN bL q ∨ q = bF ∨ q = bE ∨ q = bH → ¬ LR q := fun q hq => by
    unfold LR LblR oK oS bN bL bF bE bH sw at *; omega
  have eF := hr bF (nLR _ (Or.inr (Or.inl rfl)))
  have eE := hr bE (nLR _ (Or.inr (Or.inr (Or.inl rfl))))
  have eH := hr bH (nLR _ (Or.inr (Or.inr (Or.inr rfl))))
  have eN := hr bN (nLR _ (Or.inl (Or.inl rfl)))
  have eL : c'.lblOf bN bL = c.lblOf bN bL := auto lblOf_congr
  have eA := auto hr ALLOC
  refine ⟨by grind, by omega, A,
    ⟨hB.acc, fun x h1 h2 => by rw [hm]; exact hB.memT x h1 h2,
    fun j hj => by rw [hm]; exact hB.slot j hj, fun t ht => by rw [hm]; exact hB.flag t ht, hB.comp, by grind [BatchA.fF],
    by grind [BatchA.fN], ?_, ?_, ?_, ?_, ?_, hB.val⟩⟩
  · intro h; rw [eE, eH]; rw [eF] at h; exact hB.bAcc h
  · grind [BatchA.bMin]
  · grind [BatchA.lNd]
  · grind [BatchA.lSrc]
  · intro h; rw [eL, eE, eH]; rw [eF] at h; exact hB.lCov h

set_option hygiene false

local macro "by_cases_hnb" : tactic => `(tactic| (
    by_cases hnb : c.nreg bF ≠ 1 ∨ P.offK J e h < P.offK J (c.nreg bE) (c.nreg bH)))

local macro "rcases_hmA" : tactic => `(tactic| (
    rcases hmA t ht with ht | rfl))

set_option maxHeartbeats 4000000 in
/-- **One origin keeps the invariant of the batch.** -/
theorem batch_step
    (hInv : BatchInv P J N₂ cs lo O c) (hj : 2 * k + s < 2 * N₂.nChords) (hs : s ≤ 1)
    (hud : (N₂.chord k).up ≠ (N₂.chord k).dn)
    (hT : cs.nreg cTB + 6 * N₂.nChords ≤ cs.nreg ALLOC)
    (hres : CandRes P J (N₂.F J.right.model P.sheared) (c.nreg cTB) (2 * k + s)
      (N₂.chord k).up (N₂.chord k).dn (J.endOrigin P.sheared N₂ (2 * k + s)) (endDir (2 * k + s))
      c c')
    (hcomp : ValidJ J P.sheared N₂ (2 * k + s) →
      CandComp P J (N₂.F J.right.model P.sheared) (c.nreg cTB) (2 * k + s)
        (N₂.chord k).up (N₂.chord k).dn (J.endOrigin P.sheared N₂ (2 * k + s)) (endDir (2 * k + s))
        lo c c')
    (hval : ¬ ValidJ J P.sheared N₂ (2 * k + s) → RejAt c c')
    (hfr : agreesOn r c' c, bandOf r ∉ oracleBands → ¬ OrgR r → r ≠ ALLOC)
    (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    BatchInv P J N₂ cs lo (insert (2 * k + s) O) c' := by
  obtain ⟨hreg, hAc, A, hB⟩ := hInv
  have hk2 : (2 * k + s) / 2 = k := by omega
  have hup : upOf N₂ (2 * k + s) = (N₂.chord k).up := by grind [upOf]
  have hdn : dnOf N₂ (2 * k + s) = (N₂.chord k).dn := by grind [dnOf]
  have keepS : agreesOn r c cs, 240000 ≤ r → r < 250000 → ¬ OrgR r → ¬ LR r :=
    fun r h1 h2 h3 h4 => auto hreg r (band_sw_not (by omega))
  have hkE : c.nreg kE = cs.nreg kE :=
    auto keepS _ _ _
      (by unfold OrgR CandR BestR LblR kE bF bE bH bN bL sw; omega)
  have hkH : c.nreg kH = cs.nreg kH :=
    auto keepS _ _ _
      (by unfold OrgR CandR BestR LblR kH bF bE bH bN bL sw; omega)
  rw [auto keepS _ _ _
        (by unfold OrgR CandR BestR LblR cTB bF bE bH bN bL sw; omega)] at hres hcomp
  set j := 2 * k + s with hjd
  set a := J.endOrigin P.sheared N₂ j
  set σ := endDir j
  set S₂ := N₂.F J.right.model P.sheared
  set oL := P.offK J (cs.nreg kE) (cs.nreg kH) with hoL
  have hTA : (cs.nreg cTB) + 6 * N₂.nChords ≤ c.nreg ALLOC := by omega
  -- the new set of accepted triples
  set A' := A ∪ {t | t.1 = j ∧ ValidJ J P.sheared N₂ j ∧
    AccAt P J S₂ (cs.nreg cTB) j (N₂.chord k).up (N₂.chord k).dn a σ c c' t.2.1 t.2.2} with hA'd
  refine ⟨by grind, by omega, A', ?_⟩
  -- common fields
  have acc' : ∀ t ∈ A', t.1 ∈ insert j O ∧ t.1 < 2 * N₂.nChords ∧
      CandOK P J S₂ (J.endOrigin P.sheared N₂ t.1) (endDir t.1) t.2.1 t.2.2 := by
    rintro t (ht | ⟨ht1, -, ht2⟩)
    · obtain ⟨h1⟩ := hB.acc t ht
      grind
    · rw [ht1]; exact ⟨Set.mem_insert _ _, hj, ht2.1⟩
  have comp' : ∀ j' ∈ insert j O, j' < 2 * N₂.nChords → ValidJ J P.sheared N₂ j' →
      ∀ p t,
      J.whole.model.W.SideAttach
        (J.whole.shoot (J.endOrigin P.sheared N₂ j') (endDir j')) p t →
      J.whole.model.W.sidePt p t = rayPt (J.endOrigin P.sheared N₂ j') (endDir j')
        (J.whole.hitParam (J.endOrigin P.sheared N₂ j') (endDir j')) →
      (Lst J) < J.oW (p + t) → J.whole.model.W.sidePt p t ≠ J.shared →
      J.whole.hitParam (J.endOrigin P.sheared N₂ j') (endDir j') <
        J.right.hitParam (J.endOrigin P.sheared N₂ j') (endDir j') →
      rayPt (J.endOrigin P.sheared N₂ j') (endDir j')
        (J.whole.hitParam (J.endOrigin P.sheared N₂ j') (endDir j')) ∈ lo →
      ∃ h, J.whole.model.param P.sheared ⟨p, h⟩ = t ∧ (j', p, h) ∈ A' := by
    intro j' hj' hj'n hv p t h1 h2 h3 h4 h5 h6
    rcases Set.mem_insert_iff.1 hj' with rfl | hj'
    · obtain ⟨h⟩ := auto hcomp hv p t
      grind
    · obtain ⟨h⟩ := auto hB.comp j' hj' hj'n hv p t
      grind
  have val' : ∀ t ∈ A', ValidJ J P.sheared N₂ t.1 := by
    rintro t (ht | ⟨ht1, hv, -⟩)
    all_goals grind [BatchA.val]
  by_cases hacc : ∃ e h, ValidJ J P.sheared N₂ j ∧
    AccAt P J S₂ (cs.nreg cTB) j (N₂.chord k).up (N₂.chord k).dn a σ c c' e h
  · obtain ⟨e, h, hvj, hAcc⟩ := hacc
    obtain ⟨hok, hmem, hoff⟩ := hAcc
    -- uniqueness of the new triple
    have huq : ∀ t ∈ A', t ∉ A → t = (j, e, h) := by
      rintro ⟨j₁⟩ (ht | ⟨ht1, -, -, hmem₁, -⟩) hn
      · grind
      · simp only at ht1 hmem₁
        subst ht1
        have w1 := auto hmem₁ ((cs.nreg cTB) + 3 * j + 1)
        have w2 := auto hmem₁ ((cs.nreg cTB) + 3 * j + 2)
        rw [auto hmem ((cs.nreg cTB) + 3 * j + 1), tabUpd_1, tabUpd_1] at w1
        rw [auto hmem ((cs.nreg cTB) + 3 * j + 2), tabUpd_2, tabUpd_2] at w2
        grind
    have hnew : (j, e, h) ∈ A' := Or.inr ⟨rfl, hvj, hok, hmem, hoff⟩
    have hmA : ∀ t ∈ A', t ∈ A ∨ t = (j, e, h) := by grind
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hoff
    rw [hkE, hkH] at o3 o4 o5 o6
    have hoffN : offT P J (j, e, h) = P.offK J e h := rfl
    refine ⟨acc', fun x h1 h2 => ?_, fun j' hj' => ?_, fun t ht => ?_, comp', o1, o2, ?_, ?_, ?_, ?_, ?_, val'⟩
    · rwd [hmem, tabUpd_o]
      exact hB.memT x h1 h2
    · by_cases hjj : j' = j
      · subst hjj
        refine Or.inr ⟨e, h, hnew, ?_, ?_, ?_⟩
        · rwd [hmem, tabUpd_0]
        · rwd [hmem, tabUpd_1]
        · rwd [hmem, tabUpd_2]
      · rw [show c'.nmem ((cs.nreg cTB) + 3 * j') = c.nmem ((cs.nreg cTB) + 3 * j') by
            rwd [hmem, tabUpd_o], show c'.nmem ((cs.nreg cTB) + 3 * j' + 1) = c.nmem ((cs.nreg cTB) + 3 * j' + 1) by
            rwd [hmem, tabUpd_o], show c'.nmem ((cs.nreg cTB) + 3 * j' + 2) = c.nmem ((cs.nreg cTB) + 3 * j' + 2) by
            rwd [hmem, tabUpd_o]]
        rcases hB.slot j' hj' with h' | ⟨e'⟩
        all_goals grind
    · rcases_hmA
      · by_cases hjj : t.1 = j
        · rwd [hjj, hmem, tabUpd_0]
        · rw [auto hmem, auto tabUpd_o]
          exact hB.flag t ht
      · rwd [hmem, tabUpd_0]
    -- the best candidate: four cases of the offer
    · intro hF'
      by_cases hlt : oL < P.offK J e h
      · by_cases_hnb
        · grind
        · push Not at hnb
          rcases hnb.2.lt_or_eq with hlt2 | heq
          · have hs' := o6 hlt hnb.1 hlt2
            rw [hs'.2.1, hs'.2.2.1]; rw [hs'.1] at hF'
            obtain ⟨⟨j₁⟩, hh⟩ := hB.bAcc hF'
            grind
          · obtain ⟨w1, w2, w3, -⟩ := o5 hlt hnb.1 heq.symm
            rw [w2, w3]
            obtain ⟨⟨j₁⟩, hh⟩ := hB.bAcc hnb.1
            grind
      · have hs' := o3 hlt
        rw [hs'.2.1, hs'.2.2.1]; rw [hs'.1] at hF'
        obtain ⟨⟨j₁⟩, hh⟩ := hB.bAcc hF'
        grind
    · intro t ht hlt
      rcases_hmA
      · obtain ⟨hF⟩ := hB.bMin t ht hlt
        have hlt' : oL < P.offK J e h ∨ ¬ oL < P.offK J e h := em _
        rcases hlt' with hl | hl
        · by_cases_hnb
          · grind
          · push Not at hnb
            rcases hnb.2.lt_or_eq with hlt2 | heq
            all_goals grind [BestSame]
        grind [BestSame]
      · rw [hoffN] at hlt ⊢
        by_cases_hnb
        · grind
        · push Not at hnb
          rcases hnb.2.lt_or_eq with hlt2 | heq
          all_goals grind [BestSame]
    · -- no repetitions
      intro hF'
      by_cases hlt : oL < P.offK J e h
      · by_cases_hnb
        · grind
        · push Not at hnb
          rcases hnb.2.lt_or_eq with hlt2 | heq
          all_goals grind [addL_nodup, BatchA.lNd, BestSame]
      grind [BatchA.lNd, BestSame]
    · -- the sources of the labels
      intro hF' x hx
      by_cases hlt : oL < P.offK J e h
      · by_cases_hnb
        · grind
        · push Not at hnb
          rcases hnb.2.lt_or_eq with hlt2 | heq
          · have hs' := o6 hlt hnb.1 hlt2
            rw [hs'.2.2.2.1] at hx; rw [hs'.2.1, hs'.2.2.1]
            obtain ⟨t⟩ := hB.lSrc hnb.1 x hx
            grind
          · obtain ⟨-, w2, w3, w4⟩ := o5 hlt hnb.1 heq.symm
            rw [w4] at hx; rw [w2, w3]
            rcases mem_addL hx with hx | hx
            · rcases mem_addL hx with hx | hx
              · obtain ⟨t⟩ := hB.lSrc hnb.1 x hx
                grind
              grind
            grind
      · have hs' := o3 hlt
        rw [hs'.2.2.2.1] at hx; rw [hs'.2.1, hs'.2.2.1]; rw [hs'.1] at hF'
        obtain ⟨t⟩ := hB.lSrc hF' x hx
        grind
    · -- the coverage of the labels
      intro hF' t ht hto
      by_cases hlt : oL < P.offK J e h
      · by_cases_hnb
        · obtain ⟨-, w2, w3, w4, -⟩ := o4 hlt hnb
          rw [w4]; rw [w2, w3] at hto
          rcases_hmA
          all_goals grind [BatchA.bMin]
        · push Not at hnb
          rcases hnb.2.lt_or_eq with hlt2 | heq
          · have hs' := o6 hlt hnb.1 hlt2
            rw [hs'.2.2.2.1]; rw [hs'.2.1, hs'.2.2.1] at hto
            rcases_hmA
            · exact hB.lCov hnb.1 t ht hto
            grind
          · obtain ⟨-, w2, w3, w4⟩ := o5 hlt hnb.1 heq.symm
            rw [w4]; rw [w2, w3] at hto
            have hl := lblOf_len c
            rcases_hmA
            · obtain ⟨h1, h2⟩ := hB.lCov hnb.1 t ht hto
              exact ⟨memOrFull_addL (memOrFull_addL h1 _) _, memOrFull_addL (memOrFull_addL h2 _) _⟩
            · rw [hup, hdn]
              exact ⟨memOrFull_addL (addL_self hl _) _, addL_self (addL_len_le hl _) _⟩
      · have hs' := o3 hlt
        rw [hs'.2.2.2.1]; rw [hs'.2.1, hs'.2.2.1] at hto; rw [hs'.1] at hF'
        rcases_hmA
        · exact hB.lCov hF' t ht hto
        grind [BatchA.bAcc]
  · -- no acceptance: the rejection
    have hrej : RejAt c c' := by
      by_cases hv : ValidJ J P.sheared N₂ j
      · rcases hres with h | ⟨e⟩
        all_goals grind
      grind
    obtain ⟨hmem, hbs⟩ := hrej
    have hA'A : ∀ t ∈ A', t ∈ A := by
      grind
    obtain ⟨eF, eE, eH, eL, eN⟩ := hbs
    refine ⟨acc', fun x h1 h2 => by grind [BatchA.memT],
      fun j' hj' => ?_, fun t ht => ?_, comp', by grind [BatchA.fF], by grind [BatchA.fN], fun h => ?_,
      by grind [BatchA.bMin],
      fun h => by grind [BatchA.lNd], fun h x hx => ?_, fun h t ht h1 => ?_, val'⟩
    · rwd [hmem, hmem, hmem]
      rcases hB.slot j' hj' with h' | ⟨e'⟩
      all_goals grind
    · rw [auto hmem]
      exact hB.flag t (hA'A t ht)
    · rw [eF] at h; rw [eE, eH]
      obtain ⟨⟨j₁⟩, hh⟩ := hB.bAcc h
      grind
    · rw [eF] at h; rw [eL] at hx; rw [eE, eH]
      obtain ⟨t⟩ := hB.lSrc h x hx
      grind
    · rw [eF] at h; rw [eL]; rw [eE, eH] at h1
      exact hB.lCov h t (hA'A t ht) h1
