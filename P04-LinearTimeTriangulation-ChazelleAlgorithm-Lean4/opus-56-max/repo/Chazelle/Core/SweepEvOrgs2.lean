module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvOrgs

/-!
# The sweep (WP-D), stage 3: the origin enumeration (task E), part 2

`orgs od`: the regions of the label list (`kL … kL + 3`, up to `kN`), the gap regions (`gR`,
`gR + 1`, up to `gN`), each by `regDo`, then the parents of the stops `sP` and `sP + 1`
(`parDo`).  The steps are composed with `StepOK` (a run step adding a set of queries to the
invariant and keeping the read registers and the auxiliary array of the entry configuration).

**`orgsTask : OrgsTask`** (`κO = 200`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam

@[expose] public section

variable {ci : Config} {Inv : Set ℕ → Config → Prop} {od : Stmt} {Kod ka cnt src i q : ℕ}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

/-! ## Steps -/

/-- **A step of the enumeration** relative to the entry `ci`: it adds the queries `S` to the
invariant and keeps the read registers and the auxiliary array of `ci`. -/
def StepOK (P : Polygon) (W : ℕ) (c₀ ci : Config) (Inv : Set ℕ → Config → Prop) (s : Stmt)
    (S : Set ℕ) (K : ℕ) : Prop :=
  ∀ (O : Set ℕ) (c : Config), IInv W c₀ c → (agreesOn q c ci, ER q) → AuxKeep ci c →
    Inv O c → c.nreg ALLOC + K ≤ W →
    IRS P W c₀ s c K fun c' => Inv (O ∪ S) c' ∧ (agreesOn q c' ci, ER q) ∧
      AuxKeep ci c'

theorem StepOK.seq {ci : Config} {Inv : Set ℕ → Config → Prop} {s t : Stmt} {S T : Set ℕ}
    {K K' : ℕ} (h₁ : StepOK P W c₀ ci Inv s S K) (h₂ : StepOK P W c₀ ci Inv t T K') :
    StepOK P W c₀ ci Inv (s ;; t) (S ∪ T) (K + K') := by
  intro O c hI he ha hinv hroom
  refine IRS.seq (auto h₁ O c) ?_
  rintro c₁ hI₁ - hA1 ⟨inv1, he1, ha1⟩
  refine (auto h₂ (O ∪ S) c₁).mono le_rfl ?_
  grind

/-- Chaining the read registers and the auxiliary array. -/
theorem keep_chain {c c' : Config} (he : agreesOn q c ci, ER q) (ha : AuxKeep ci c)
    (he' : agreesOn q c' c, ER q) (ha' : AuxKeep c c') :
    (agreesOn q c' ci, ER q) ∧ AuxKeep ci c' := by
  grind [AuxKeep]

/-! ## A region step -/

/-- **A region step**: if `i < cnt` (`ka` holds `i`), the region in register `src`. -/
def rStep (ka cnt src : ℕ) (od : Stmt) : Stmt :=
  .ifLtN ka cnt (block [.copyN uR src] ;; regDo od) .skip

theorem copyR_lr (src : ℕ) : ∀ i ∈ [Instr.copyN uR src], LR (dstI i) := by
  simp [dstI, LR, uR, oK, oS, sw]

theorem rStep_ok (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂)
 (hod : OdOK P W c₀ N₂ od Kod Inv) (hst : InvStab Inv)
 (hka : ∀ c, IInv W c₀ c → c.nreg ka = i) (hcnt : ER cnt)
    (hsrc : ER src) (hval : i < ci.nreg cnt → ci.nreg src < N₂.nRegions) :
    StepOK P W c₀ ci Inv (rStep ka cnt src od)
      {j | i < ci.nreg cnt ∧ j ∈ regO N₂ (ci.nreg src)} (regK Kod (c₀.nreg (sw 6)) + 3) := by
  intro O c hI he ha hinv hroom
  refine IRS.mono (K := 1 + regK Kod (c₀.nreg (sw 6)) + 2) (IRS.ite ?_ ?_) (by omega)
    fun _ h => h
  · intro hlt
    rw [hka c hI, he _ hcnt] at hlt
    refine IRS.seq (IRS.block [.copyN uR src] hI ⟨auto iscr_sw, trivial⟩) ?_
    rintro c₁ hI₁ - hA1 hc1
    have r1 : c₁.nreg = regB c.nmem [.copyN uR src] c.nreg := by grind
    have_m1
    have he1 : agreesOn q c₁ c, ER q := fun q h => by
      rw [r1]; exact er_blk (copyR_lr src) h
    refine (auto regDo_irs E hod hst hI₁ (by rw [hc1]; exact inv_blk hst (copyR_lr src) hinv) (by rw [r1]; simp [regB, regI, upd_same]; grind) (hval hlt)).mono le_rfl ?_
    grind [regO, AuxKeep]
  · intro hlt
    exact IRS.skip hI ⟨by rw [show {j | i < ci.nreg cnt ∧ j ∈ regO N₂ (ci.nreg src)} = ∅ by
                              grind, Set.union_empty]; omega, he, ha⟩

/-! ## A parent step -/

/-- The parent of the stop `uI`: its auxiliary word `aB + 5 uI + 4`. -/
def parBody : List Instr :=
  [.copyN uA aB, .addN uA uA uI, .addN uA uA uI, .addN uA uA uI, .addN uA uA uI, .addN uA uA uI,
    .addN uA uA K4, .loadN uK uA]

def uDec : List Instr := [.subN uK uK K1]

/-- **The parent of the stop `uI`** (if `uI < sC` and it has one). -/
def parDo (od : Stmt) : Stmt :=
  .ifLtN uI sC (block parBody ;; .ifLtN K0 uK (block uDec ;; odPair od) .skip) .skip

/-- The queries of the parent of stop `i`. -/
def parS (ci : Config) (i : ℕ) : Set ℕ :=
  {j | i < ci.nreg sC ∧ 0 < parOf ci i ∧ ∃ s, s ≤ 1 ∧ j = 2 * (parOf ci i - 1) + s}

theorem parBody_lr : ∀ i ∈ parBody, LR (dstI i) := by
  simp [parBody, dstI, LR, uA, uK, oK, oS, sw]

theorem uDec_lr : ∀ i ∈ uDec, LR (dstI i) := by
  simp [uDec, dstI, LR, uK, oK, oS, sw]

section
variable (m f : ℕ → ℕ)

theorem parBody_val (k4 : f K4 = 4) :
    regB m parBody f uK = m (f aB + 5 * f uI + 4) := by
  simp only [K4, sw] at k4
  simp [parBody, regB, regI, upd, uA, uK, uI, aB, K4, sw, k4]
  ring_nf

theorem parBody_other (h1 : q ≠ uA) (h2 : q ≠ uK) :
    regB m parBody f q = f q :=
  regB_other _ _ _ fun i hi he => by
    simp only [parBody, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]

theorem parBody_ok (k4 : f K4 = 4) (hb : f aB + 5 * f uI + 4 ≤ W) :
    okB W m parBody f := by
  simp only [K4, aB, uI, sw, Nat.reduceAdd] at k4 hb
  simp [parBody, okB, okI, regI, upd, uA, uK, uI, aB, K4, sw, k4, IScr]
  omega

end

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hod : OdOK P W c₀ N₂ od Kod Inv)
  (hst : InvStab Inv) (hpar : ∀ i, i < ci.nreg sC → parOf ci i ≤ N₂.nChords)
  (haux : ci.nreg aB + 5 * ci.nreg sC ≤ ci.nreg ALLOC) (hA : ci.nreg ALLOC ≤ W)
include E hod hst hpar haux hA

theorem parDo_ok
    {O : Set ℕ} (hI : IInv W c₀ c) (he : agreesOn q c ci, ER q) (ha : AuxKeep ci c)
    (hinv : Inv O c) (hi : c.nreg uI = i) (hroom : c.nreg ALLOC + (2 * Kod + 17) ≤ W) :
    IRS P W c₀ (parDo od) c (2 * Kod + 17) (fun c' => Inv (O ∪ parS ci i) c' ∧
      (agreesOn q c' ci, ER q) ∧ AuxKeep ci c') := by
  have hK := E.hK.fix hI
  have esC : c.nreg sC = ci.nreg sC := by grind
  have eaB : c.nreg aB = ci.nreg aB := by grind
  refine IRS.mono (K := 8 + (1 + (2 * Kod + 4) + 2) + 2) (IRS.ite ?_ ?_) (by omega)
    (fun _ h => h)
  swap
  · intro hlt
    rw [hi, esC] at hlt
    exact IRS.skip hI ⟨by rw [show parS ci i = ∅ by grind [parS], Set.union_empty]; omega, he, ha⟩
  intro hlt
  rw [hi, esC] at hlt
  have hadr : ci.nreg aB + 5 * i + 4 < ci.nreg aB + 5 * ci.nreg sC := by omega
  refine IRS.seq (K₁ := parBody.length) (IRS.block parBody hI
    (auto parBody_ok _ _ hK.2.2.2.1)) ?_
  rintro c₁ hI₁ - hA1 hc1
  have r1 : c₁.nreg = regB c.nmem parBody c.nreg := by grind
  have_m1
  have vK : c₁.nreg uK = parOf ci i := by
    rwd [r1, parBody_val _ _ hK.2.2.2.1, eaB, hi, ha]; rfl
  have inv1 : Inv O c₁ := by rw [hc1]; exact inv_blk hst parBody_lr hinv
  have he1 : agreesOn q c₁ c, ER q := fun q h => by
    rw [r1]; exact er_blk parBody_lr h
  have ha1 : AuxKeep c c₁ := fun x _ _ => by grind
  have nA : ALLOC ≠ uA ∧ ALLOC ≠ uK := by grind
  have eA1 : c₁.nreg ALLOC = c.nreg ALLOC := by rw [r1]; grind [parBody_other]
  have hK1 := E.hK.fix hI₁
  refine IRS.ite ?_ ?_
  swap
  · intro hn
    rw [hK1.1, vK] at hn
    obtain ⟨he', ha'⟩ := keep_chain he ha he1 ha1
    exact IRS.skip hI₁ ⟨by rw [show parS ci i = ∅ by grind [parS], Set.union_empty]; omega, he', ha'⟩
  intro hp
  refine IRS.seq (IRS.block uDec hI₁ ⟨auto iscr_sw, trivial⟩) ?_
  rintro c₂ hI₂ - hA2 hc2
  have r2 : c₂.nreg = regB c₁.nmem uDec c₁.nreg := by grind
  have m2 : c₂.nmem = c₁.nmem := by grind
  have vK2 : c₂.nreg uK = parOf ci i - 1 := by
    rw [r2]; simp [uDec, regB, regI, upd_same]; rw [vK, hK1.2.1]
  have inv2 : Inv O c₂ := by rw [hc2]; exact inv_blk hst uDec_lr inv1
  have he2 : agreesOn q c₂ c₁, ER q := fun q h => by
    rw [r2]; exact er_blk uDec_lr h
  have eA2 : c₂.nreg ALLOC = c₁.nreg ALLOC := by
    rw [r2]; simp only [uDec, regB, regI]; grind
  have hkn : parOf ci i - 1 < N₂.nChords := by grind
  refine (auto odPair_irs).mono le_rfl ?_
  rintro c' ⟨inv'⟩
  have hS : parS ci i = pairS (parOf ci i - 1) := by
    grind [parS, pairS]
  grind [AuxKeep]

/-- The parent of the stop `sP`. -/
def pStep0 (od : Stmt) : Stmt := block [.copyN uI sP] ;; parDo od

/-- The parent of the stop `sP + 1` (if `sP < sC`). -/
def pStep1 (od : Stmt) : Stmt :=
  .ifLtN sP sC (block [.addN uI sP K1] ;; parDo od) .skip

theorem pStep0_ok :
    StepOK P W c₀ ci Inv (pStep0 od) (parS ci (ci.nreg sP)) (1 + (2 * Kod + 17)) := by
  intro O c hI he ha hinv hroom
  have hlr : ∀ i ∈ [Instr.copyN uI sP], LR (dstI i) := by simp [dstI, LR, uI, oK, oS, sw]
  refine IRS.seq (IRS.block [.copyN uI sP] hI ⟨auto iscr_sw, trivial⟩) ?_
  rintro c₁ hI₁ - hA1 hc1
  have r1 : c₁.nreg = regB c.nmem [.copyN uI sP] c.nreg := by grind
  have_m1
  obtain ⟨he1, ha1⟩ := keep_chain he ha (fun q h => by rw [r1]; exact er_blk hlr h)
    fun x _ _ => by grind
  exact auto parDo_ok E hod hst hpar haux hA hI₁ he1 ha1 (by rw [hc1]; exact auto inv_blk) (by rw [r1]; simp [regB, regI, upd_same]; grind)

theorem pStep1_ok :
    StepOK P W c₀ ci Inv (pStep1 od) (parS ci (ci.nreg sP + 1)) (1 + (2 * Kod + 17) + 2) := by
  intro O c hI he ha hinv hroom
  have eC : c.nreg sC = ci.nreg sC := by grind
  refine IRS.ite ?_ ?_
  swap
  · intro hn
    exact IRS.skip hI ⟨by rw [show parS ci (ci.nreg sP + 1) = ∅ by grind [parS], Set.union_empty]; omega, he, ha⟩
  intro hlt
  have hK := E.hK.fix hI
  refine IRS.seq (IRS.block [.addN uI sP K1] hI ⟨⟨by grind, by rw [hK.2.1]; omega⟩, trivial⟩) ?_
  rintro c₁ hI₁ - hA1 hc1
  have r1 : c₁.nreg = regB c.nmem [.addN uI sP K1] c.nreg := by grind
  have_m1
  obtain ⟨he1, ha1⟩ := keep_chain he ha (fun q h => by rw [r1]; exact er_blk (by simp [dstI, LR, uI, oK, oS, sw]) h)
    fun x _ _ => by grind
  exact auto parDo_ok E hod hst hpar haux hA hI₁ he1 ha1 (by rw [hc1]; exact inv_blk hst (by simp [dstI, LR, uI, oK, oS, sw]) hinv) (by
      rw [r1]; simp [regB, regI, upd_same]; rw [show c.nreg sP = ci.nreg sP by grind, hK.2.1])

end

/-! ## The enumeration -/

/-- **The origin enumeration of one iteration.** -/
def orgs (od : Stmt) : Stmt :=
  rStep K0 kN kL od ;; rStep K1 kN (kL + 1) od ;; rStep K2 kN (kL + 2) od ;;
    rStep K3 kN (kL + 3) od ;; rStep K0 gN gR od ;; rStep K1 gN (gR + 1) od ;;
      pStep0 od ;; pStep1 od

/-- The queries of the steps are those of `iterO`. -/
theorem iter_eq (N : NF) (c : Config) :
    {j | 0 < c.nreg kN ∧ j ∈ regO N (c.nreg kL)} ∪
      ({j | 1 < c.nreg kN ∧ j ∈ regO N (c.nreg (kL + 1))} ∪
      ({j | 2 < c.nreg kN ∧ j ∈ regO N (c.nreg (kL + 2))} ∪
      ({j | 3 < c.nreg kN ∧ j ∈ regO N (c.nreg (kL + 3))} ∪
      ({j | 0 < c.nreg gN ∧ j ∈ regO N (c.nreg gR)} ∪
      ({j | 1 < c.nreg gN ∧ j ∈ regO N (c.nreg (gR + 1))} ∪
      (parS c (c.nreg sP) ∪ parS c (c.nreg sP + 1))))))) = iterO N c := by
  ext j
  simp only [iterO, parO, parS, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨h, hj⟩ | ⟨h, hj⟩ | ⟨h, hj⟩ | ⟨h, hj⟩ | ⟨h, hj⟩ | ⟨h, hj⟩ | ⟨h1, h2, hj⟩ |
      ⟨h1, h2, hj⟩)
    · exact Or.inl (Or.inl ⟨0, by grind⟩)
    · exact Or.inl (Or.inl ⟨1, by omega, hj⟩)
    · exact Or.inl (Or.inl ⟨2, by omega, hj⟩)
    · exact Or.inl (Or.inl ⟨3, by omega, hj⟩)
    · exact Or.inl (Or.inr ⟨0, by grind⟩)
    · exact Or.inl (Or.inr ⟨1, by omega, hj⟩)
    · exact Or.inr ⟨_, Or.inl rfl, h1, h2, hj⟩
    · exact Or.inr ⟨_, Or.inr rfl, h1, h2, hj⟩
  · rintro ((⟨i, hi, hj⟩ | ⟨i, hi, hj⟩) | ⟨i, hi | hi, h1, h2, hj⟩)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      all_goals grind
    · grind
    · subst hi
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hj⟩))))))
    · subst hi
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, hj⟩))))))

/-- **Task E: the origin enumeration.** -/
theorem orgsTask : OrgsTask := by
  refine ⟨orgs, 200, ?_⟩
  intro sh Bs F X Ok P W c₀ J N₁ N₂ E od Kod Inv hod hst O c hI hinv hkL hgR hpar haux hroom
  have hod' : OdOK P W c₀ N₂ od Kod Inv := hod
  have hst' : InvStab Inv := hst
  have hA := hI.hw.1 ALLOC
  have kv : ∀ c', IInv W c₀ c' → c'.nreg K0 = 0 ∧ c'.nreg K1 = 1 ∧ c'.nreg K2 = 2 ∧
      c'.nreg K3 = 3 := fun c' h => by
    obtain ⟨a, b, -, -, -, f⟩ := E.hK.fix h; omega
  have h := (rStep_ok E hod' hst' (ci := c) (ka := K0) (cnt := kN) (src := kL) (i := 0)
      (by grind) (by grind) (by grind) fun h => by simpa using auto hkL 0).seq
    ((rStep_ok E hod' hst' (ci := c) (ka := K1) (cnt := kN) (src := kL + 1) (i := 1)
      (by grind) (by grind) (by grind) fun h => auto hkL 1).seq
    ((rStep_ok E hod' hst' (ci := c) (ka := K2) (cnt := kN) (src := kL + 2) (i := 2)
      (by grind) (by grind) (by grind) fun h => auto hkL 2).seq
    ((rStep_ok E hod' hst' (ci := c) (ka := K3) (cnt := kN) (src := kL + 3) (i := 3)
      (by grind) (by grind) (by grind) fun h => auto hkL 3).seq
    ((rStep_ok E hod' hst' (ci := c) (ka := K0) (cnt := gN) (src := gR) (i := 0)
      (by grind) (by grind)
      (by grind) fun h => by simpa using auto hgR 0).seq
    ((rStep_ok E hod' hst' (ci := c) (ka := K1) (cnt := gN) (src := gR + 1) (i := 1)
      (by grind) (by grind)
      (by grind) fun h => auto hgR 1).seq
    ((pStep0_ok E hod' hst' hpar haux hA).seq (pStep1_ok E hod' hst' hpar haux hA)))))))
  rw [iter_eq] at h
  set D := c₀.nreg (sw 6) with hD
  refine (h O c hI (by omega) (fun _ _ _ => rfl) hinv ?_).mono ?_ (by grind)
  all_goals grind
