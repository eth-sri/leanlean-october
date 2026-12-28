module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFDecompRamInit

/-!
# Tree decomposition (WP-C), part 14: the search on the RAM

* `InEnv`: the input records the search reads (chord endpoints, exit-chord lists), below `A`;
* `BEnc`: the memory holds a search state `BS` in the fields `ord`, `vis`, `prg`, `pch`, `isdn`,
  `chOf`;
* `bfsInner_exec`: one chord scan realises `bstep`;
* `bfsS_exec`: the whole search realises the iteration of `bouter` until the queue is empty.
-/

namespace Chazelle.Core.DecR

open Machine Machine.Stmt Programs Chazelle.Core.Dec

@[expose] public section

variable {l l' : List ℕ} {c c' : Config} {lo hi x v L t i sv tl r u d h len D : ℕ} {st : BS}

/-- The input records read by the search, below `A`: chord endpoints at `CB + 5 i + 3, 4`,
region list lengths at `RB + 5 r + 2`, offsets at `RB + 5 r + 3`, entries at `LB + off + t`. -/
structure InEnv (m : ℕ → ℕ) (A R K CB RB LB : ℕ) (up dn : ℕ → ℕ) (lst : ℕ → List ℕ) : Prop where
  hup : ∀ i, i < K → m (CB + 5 * i + 3) = up i ∧ m (CB + 5 * i + 4) = dn i ∧ CB + 5 * i + 4 < A
  hlen : ∀ r, r < R → m (RB + 5 * r + 2) = (lst r).length ∧ RB + 5 * r + 3 < A
  hent : ∀ r, r < R → ∀ t, t < (lst r).length →
    m (LB + m (RB + 5 * r + 3) + t) = (lst r).getD t 0 ∧ LB + m (RB + 5 * r + 3) + t < A

theorem InEnv.transport {m m' : ℕ → ℕ} {A R K CB RB LB : ℕ} {up dn : ℕ → ℕ} {lst : ℕ → List ℕ}
    (h : InEnv m A R K CB RB LB up dn lst) (hm : sameBelow A m' m) :
    InEnv m' A R K CB RB LB up dn lst := by
  refine ⟨fun i hi => ?_, fun r hr => ?_, fun r hr t ht => ?_⟩
  · grind [hup]
  · obtain ⟨a1⟩ := h.hlen r hr
    grind
  grind [hent, hlen]

/-- The memory holds the search state `st` (on the `R` entries of its fields). -/
def BEnc (m : ℕ → ℕ) (A R : ℕ) (st : BS) : Prop :=
  ∀ j, j < R → fv m A R 1 j = st.ord j ∧ fv m A R 2 j = st.vis j ∧ fv m A R 3 j = st.prg j ∧
    fv m A R 4 j = st.pch j ∧ fv m A R 5 j = st.isdn j ∧ fv m A R 6 j = st.chOf j

/-- The fields outside `S` are those of `m₀`. -/
def FFix (S : ℕ → Prop) (m₀ m : ℕ → ℕ) (A R : ℕ) : Prop :=
  ∀ f, f < 19 → ¬ S f → ∀ j, j < R → fv m A R f j = fv m₀ A R f j

/-- The fields written by the search. -/
def BFields (f : ℕ) : Prop := 1 ≤ f ∧ f ≤ 6

attribute [grind =] BFields

section inner

variable {P : Polygon} {W : ℕ}

/-- The registers outside `l` (and the real state and output) are unchanged. -/
def Same (l : List ℕ) (c c' : Config) : Prop :=
  (agreesOn x c' c, x ∉ l) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧ c'.output = c.output

theorem Same.trans {l : List ℕ} {c₁ c₂ c₃ : Config} (h₁ : Same l c₁ c₂) (h₂ : Same l c₂ c₃) :
    Same l c₁ c₃ :=
  ⟨fun x hx => (h₂.1 x hx).trans (h₁.1 x hx), h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

theorem Same.mono (h : Same l c c') (hl : ∀ x ∈ l, x ∈ l') :
    Same l' c c' :=
  ⟨fun x hx => auto h.1 x, h.2.1, h.2.2.1, h.2.2.2⟩

theorem DRegs.of_same {A R K CB RB LB : ℕ}
    (h : DRegs A R K CB RB LB c) (hs : Same l c c') (hl : ∀ x ∈ l, ¬ Prot x) :
    DRegs A R K CB RB LB c' :=
  h.of_regs fun x hx _ => auto hs.1 x

/-- A step writing only non-protected registers and memory in `[lo, hi)` is in the frame. -/
theorem DFr.of_same (hs : Same l c c')
    (hl : ∀ x ∈ l, ¬ Prot x) (hm : ∀ a, (a < lo ∨ hi ≤ a) → c'.nmem a = c.nmem a) :
    DFr lo hi c c' :=
  ⟨fun x hx _ => auto hs.1 x, hs.2.1, hs.2.2.1, hs.2.2.2, hm⟩

theorem Same.upd1 (hx : x ∈ l) :
    Same l c { c with nreg := upd c.nreg x v } :=
  ⟨by grind, rfl, rfl, rfl⟩

section
variable (hw : WordsBounded W c)
include hw

/-- `ldF`, relationally. -/
theorem ldF_rel (d f x : ℕ)
    (hb : c.nreg (fb f) + c.nreg x ≤ W) :
    runsEq P W (ldF d f x) c 2 c', c'.nmem = c.nmem ∧ Same [60030, d] c c' ∧
      c'.nreg d = c.nmem (c.nreg (fb f) + c.nreg x) := by
  obtain ⟨c', k, e, hk, rfl⟩ := ldF_exec (P := P) hw d f x hb
  grind [Same]

/-- `stF`, relationally. -/
theorem stF_rel (f x v : ℕ) (hv : v ≠ 60030)
    (hb : c.nreg (fb f) + c.nreg x ≤ W) :
    runsEq P W (stF f x v) c 2 c',
      c'.nmem = upd c.nmem (c.nreg (fb f) + c.nreg x) (c.nreg v) ∧ Same [60030] c c' := by
  obtain ⟨c', k, e, hk, rfl⟩ := stF_exec (P := P) hw f x v hv hb
  grind [Same]

/-- **Reading a chord of the current list** and its endpoints. -/
theorem bfsRead_exec {A R K CB RB LB : ℕ} {up dn : ℕ → ℕ}
    (hR : DRegs A R K CB RB LB c) (hAW : A ≤ W) (h28 : c.nreg 60028 = L)
    (h21 : c.nreg 60021 = t) (hLt : LB + L + t < A) (hi : c.nmem (LB + L + t) = i)
    (hup : c.nmem (CB + 5 * i + 3) = up i) (hdn : c.nmem (CB + 5 * i + 4) = dn i)
    (hCB : CB + 5 * i + 4 < A) :
    runsEq P W bfsRead c 12 c', c'.nmem = c.nmem ∧
      Same [60030, 60032, 60033, 60034, 60035] c c' ∧ c'.nreg 60032 = i ∧
      c'.nreg 60034 = up i ∧ c'.nreg 60035 = dn i := by
  have o := hR.one; have tw := hR.two; have hcb := hR.rCB; have hlb := hR.rLB
  have hi' : c.nmem (LB + (L + t)) = i := by rw [← Nat.add_assoc]; exact hi
  unfold bfsRead
  exec_block
  all_goals first
    | (config_simp; simp (config := { failIfUnchanged := false }) only [h28, h21, hi', hcb, hlb, o, tw]
       omega)
    | skip
  refine ⟨rfl, rfl, ⟨fun x hx => ?_, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    config_simp
    simp only [Machine.upd_other _ _ _ hx.1, Machine.upd_other _ _ _ hx.2.1,
      Machine.upd_other _ _ _ hx.2.2.1, Machine.upd_other _ _ _ hx.2.2.2.1,
      Machine.upd_other _ _ _ hx.2.2.2.2]
  · config_simp; rw [h28, h21, hlb, hi']
  · config_simp; simp only [h28, h21, hi', hcb, hlb, o, tw]; convert hup using 2; ring
  · config_simp; simp only [h28, h21, hi', hcb, hlb, o, tw]; convert hdn using 2; ring

/-- **Discovering a region**: the six stores of `bfsNew`. -/
theorem bfsNew_exec {A R K CB RB LB : ℕ}
    (hR : DRegs A R K CB RB LB c) (hAW : A + 12 + 20 * R ≤ W)
    (h36 : c.nreg 60036 = sv) (h26 : c.nreg 60026 = tl) (h29 : c.nreg 60029 = r)
    (h32 : c.nreg 60032 = i) (h37 : c.nreg 60037 = v) (hs : sv < R) (htl : tl < R) (hi : i < R) :
    runsEq P W bfsNew c 13 c', DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      Same [60030, 60026] c c' ∧ c'.nreg 60026 = tl + 1 ∧
      ∀ j, j < R → fv c'.nmem A R 1 j = (if j = tl then sv else fv c.nmem A R 1 j) ∧
        fv c'.nmem A R 2 j = (if j = sv then 1 else fv c.nmem A R 2 j) ∧
        fv c'.nmem A R 3 j = (if j = sv then r else fv c.nmem A R 3 j) ∧
        fv c'.nmem A R 4 j = (if j = sv then i else fv c.nmem A R 4 j) ∧
        fv c'.nmem A R 5 j = (if j = sv then v else fv c.nmem A R 5 j) ∧
        fv c'.nmem A R 6 j = (if j = i then sv else fv c.nmem A R 6 j) ∧
        ∀ f, f < 19 → ¬ BFields f → fv c'.nmem A R f j = fv c.nmem A R f j := by
  have b1 := auto hR.b 1; have b2 := auto hR.b 2; have b3 := auto hR.b 3
  have b4 := auto hR.b 4; have b5 := auto hR.b 5; have b6 := auto hR.b 6
  exec_block
  all_goals first
    | (config_simp; simp (config := { failIfUnchanged := false }) only [b1, b2, b3, b4, b5, b6,
        h36, h26, h32, hR.one]; omega)
    | skip
  refine ⟨rfl, ⟨fun x hx hxa => ?_, rfl, rfl, rfl, fun a ha => ?_⟩, ⟨fun x hx => ?_, rfl, rfl, rfl⟩,
    ?_, fun j hj => ?_⟩
  · grind
  · simp only [b1, b2, b3, b4, b5, b6, h36, h26, h32]
    simp_disch
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp only [Machine.upd_other _ _ _ hx.1, Machine.upd_other _ _ _ hx.2]
  · config_simp; rw [h26, hR.one]
  · simp only [b1, b2, b3, b4, b5, b6, h36, h26, h29, h32, h37, hR.one]
    simp only [fv_store hi hj, fv_store hs hj, fv_store htl hj]
    grind

/-- The other endpoint of the chord and the side bit. -/
theorem bfsSel_exec (h34 : c.nreg 60034 = u)
    (h35 : c.nreg 60035 = d) (h29 : c.nreg 60029 = r) (o : c.nreg 60011 = 1) (z : c.nreg 60010 = 0) :
    runs P W (ifEqN 60034 60029 (block [.copyN 60036 60035, .copyN 60037 60011])
        (block [.copyN 60036 60034, .copyN 60037 60010])) c 6 c', c'.nmem = c.nmem ∧
      Same [60036, 60037] c c' ∧ c'.nreg 60036 = (if u = r then d else u) ∧
      c'.nreg 60037 = (if u = r then 1 else 0) := by
  have hsame : ∀ (a b), Same [60036, 60037] c
      { c with nreg := upd (upd c.nreg 60036 a) 60037 b } := fun a b =>
    ⟨by grind, rfl, rfl, rfl⟩
  by_cases hu : u = r
  · refine ifEqN_eq (by omega) ?_
    exec_block
    grind
  · refine ifEqN_ne (by omega) ?_
    exec_block
    grind

/-- **One chord scan** of the search realises `bstep`. -/
theorem bfsInner_exec {A R K CB RB LB : ℕ} {up dn : ℕ → ℕ}
    (hR : DRegs A R K CB RB LB c) (hAW : A + 12 + 20 * R ≤ W) (hE : BEnc c.nmem A R st)
 (h29 : c.nreg 60029 = r) (h28 : c.nreg 60028 = L)
    (h21 : c.nreg 60021 = t) (hLt : LB + L + t < A) (hi : c.nmem (LB + L + t) = i)
    (hiK : i < K) (hup : c.nmem (CB + 5 * i + 3) = up i) (hdn : c.nmem (CB + 5 * i + 4) = dn i)
    (hCB : CB + 5 * i + 4 < A) (hends : up i < R ∧ dn i < R)
    (h26 : c.nreg 60026 = st.tl)
    (htl : st.vis (if up i = r then dn i else up i) ≠ 1 → st.tl < R)
    (hKR : K < R) :
    runs P W bfsInner c 40 c', DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      BEnc c'.nmem A R (bstep up dn r st i) ∧ FFix BFields c.nmem c'.nmem A R ∧
      c'.nreg 60026 = (bstep up dn r st i).tl ∧ c'.nreg 60021 = t + 1 ∧
      (agreesOn x c' c, (x = 60025 ∨ x = 60027 ∨ x = 60028 ∨ x = 60029)) := by
  set s := (if up i = r then dn i else up i) with hsdef
  have hsR : s < R := by grind
  have b2 := auto hR.b 2
  unfold bfsInner
  obtain ⟨c1, k1, e1, rfl, m1, s1, r32, r34, r35⟩ :=
    auto bfsRead_exec (P := P)
  have hR1 := auto hR.of_same
  obtain ⟨c2, k2, e2, hk2, m2, s2, r36, r37⟩ := bfsSel_exec (P := P) e1.wb_right r34 r35
    ((s1.1 _ (by simp)).trans h29) hR1.one hR1.zero
  have hR2 := auto hR1.of_same
  have hw2 := e2.wb_right
  rw [← hsdef] at r36
  obtain ⟨c3, k3, e3, rfl, m3, s3, r38⟩ := ldF_rel (P := P) hw2 60038 2 60036
    (by rw [show fb 2 = 60102 from rfl, auto hR2.b 2, r36]; omega)
  have hw3 := e3.wb_right
  have hR3 := auto hR2.of_same
  rw [show fb 2 = 60102 from rfl, auto hR2.b 2, r36, m2, m1] at r38
  have hvis : c3.nreg 60038 = st.vis s := by rw [r38]; exact (hE s hsR).2.1
  have s13 : Same [60030, 60032, 60033, 60034, 60035, 60036, 60037, 60038] c c3 :=
    ((s1.mono (by simp)).trans (s2.mono (by simp))).trans (s3.mono (by simp))
  refine spec_seq ⟨c1, 12, e1, spec_seq ⟨c2, k2, e2, spec_seq ⟨c3, 2, e3, ?_⟩⟩⟩
  by_cases hv : st.vis s = 1
  · -- `s` was already visited
    rw [show bstep up dn r st i = st by grind [bstep]]
    refine spec_seq (ifEqN_eq (by rw [hvis, hv, hR3.one]) (spec_skip hw3 ?_))
    refine spec_instr (Exec.addN hw3 _ _ _ (by
      rw [s13.1 _ (by simp), h21, hR3.one]; omega)) fun hw4 => ?_
    have s4 : Same [60030, 60032, 60033, 60034, 60035, 60036, 60037, 60038, 60021] c
        { c3 with nreg := upd c3.nreg 60021 (c3.nreg 60021 + c3.nreg 60011) } :=
      (s13.mono (by simp)).trans (Same.upd1 (by simp))
    refine ⟨by omega, auto DFr.of_same s4 (by simp [Prot]),
      by grind, fun f _ _ j _ => by grind,
      by config_simp; rwd [s13.1, h26], ?_, fun x hx => ?_⟩
    · config_simp; rwd [s13.1, h21, hR3.one]
    · config_simp
      rwd [Machine.upd_other]
      exact s13.1 x (by simp; omega)
  · -- `s` is new
    refine spec_seq (ifEqN_ne (by rw [hvis, hR3.one]; omega) ?_)
    obtain ⟨c4, k4, e4, rfl, hf4, s4, r26, hv4⟩ := auto bfsNew_exec (P := P) hw3 hR3 hAW
      (by rwd [s3.1, r36]) (by rwd [s13.1, h26])
      (by rwd [s13.1, h29]) (by rwd [s3.1, s2.1, r32])
      (by rwd [s3.1, r37]) hsR (htl hv)
    refine ⟨c4, 13, e4, fun k' hk' => ?_⟩
    refine spec_instr (Exec.addN e4.wb_right _ _ _ (by
      rw [s4.1 _ (by simp), s13.1 _ (by simp), h21, (hR3.frame hf4).one]; omega)) fun hw5 => ?_
    unfold bstep
    rw [← hsdef, ite_eq_right hv]
    have s45 : Same [60030, 60026, 60021] c4
        { c4 with nreg := upd c4.nreg 60021 (c4.nreg 60021 + c4.nreg 60011) } :=
      Same.upd1 (by simp)
    refine ⟨by omega, (DFr.of_same s13 (by simp [Prot]) (by grind)).trans
          (hf4.trans (auto DFr.of_same)), fun j hj => ?_, fun f hf hnf j hj => ?_, ?_, ?_, fun x hx => ?_⟩
    · config_simp
      obtain ⟨o1⟩ := hE j hj
      obtain ⟨v1, v2, v3, v4, v5, v6, -⟩ := hv4 j hj
      grind
    · grind
    · grind
    · config_simp; rwd [s4.1, s13.1, h21, (hR3.frame hf4).one]
    · config_simp
      rw [auto Machine.upd_other, auto s4.1]
      exact s13.1 x (by simp; omega)

end

end inner




section loops

variable {P : Polygon} {W : ℕ}
variable {A R K CB RB LB : ℕ} {up dn : ℕ → ℕ} {lst : ℕ → List ℕ}

theorem take_succ_foldl (l : List ℕ) (f : BS → ℕ → BS) (st : BS) (ht : t < l.length) :
    (l.take (t + 1)).foldl f st = f ((l.take t).foldl f st) (l.getD t 0) := by
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem ht]
  grind

section
variable (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c) (hAW : A + 12 + 20 * R ≤ W)
include hw hR hAW

/-- **The scan of the list of the head region.** -/
theorem bfsInnerLoop_exec
    (hEnv : InEnv c.nmem A R K CB RB LB up dn lst)
    (hends : ∀ i, i < K → up i < R ∧ dn i < R ∧ up i ≠ dn i)
    (hlists : ∀ r, r < R → ∀ i, i ∈ lst r ↔ i < K ∧ (up i = r ∨ dn i = r)) (hKR : K < R)
 (hI : BInv R K up dn lst h [] st) (hh : h < st.tl) (hE : BEnc c.nmem A R st)
    (h29 : c.nreg 60029 = st.ord h)
    (h28 : c.nreg 60028 = c.nmem (RB + 5 * st.ord h + 3))
    (h27 : c.nreg 60027 = (lst (st.ord h)).length) (h21 : c.nreg 60021 = 0)
    (h26 : c.nreg 60026 = st.tl) :
    runs P W (.whileLtN 60021 60027 bfsInner) c (42 * (lst (st.ord h)).length + 2) c',
      WordsBounded W c' ∧
      DFr (A + 12) (A + 12 + 19 * R) c c' ∧ BEnc c'.nmem A R (bouter up dn lst st h) ∧
      FFix BFields c.nmem c'.nmem A R ∧ c'.nreg 60026 = (bouter up dn lst st h).tl ∧
      c'.nreg 60025 = c.nreg 60025 := by
  set r := st.ord h with hrdef
  set l := lst r with hldef
  have hr : r < R := (hI.ord_lt h hh).1
  let F : ℕ → BS := fun t => (l.take t).foldl (bstep up dn r) st
  obtain ⟨c', k, e, ⟨hw'⟩, htest⟩ :=
    auto Exec.whileLtN_potential (W := W) (a := 60021)
    (fun d => WordsBounded W d ∧ DFr (A + 12) (A + 12 + 19 * R) c d ∧ d.nreg 60021 ≤ l.length ∧
      BEnc d.nmem A R (F (d.nreg 60021)) ∧ FFix BFields c.nmem d.nmem A R ∧
      d.nreg 60026 = (F (d.nreg 60021)).tl ∧
      (agreesOn x d c, (x = 60025 ∨ x = 60027 ∨ x = 60028 ∨ x = 60029)))
    (fun d => 42 * (l.length - d.nreg 60021)) _
    (fun d ⟨hwd, hfd, htd, hEd, hFd, h26d, hxd⟩ htest => by
      have hRd := hR.frame hfd
      rw [hxd 60027 (by simp), h27] at htest
      set t := d.nreg 60021 with htdef
      have hEnvd := hEnv.transport fun a ha => auto hfd.2.2.2.2 a
      obtain ⟨hlen⟩ := hEnvd.hlen r hr
      obtain ⟨hent⟩ := hEnvd.hent r hr t htest
      have hRBd : d.nmem (RB + 5 * r + 3) = c.nmem (RB + 5 * r + 3) :=
        auto hfd.2.2.2.2
      set i := l.getD t 0 with hidef
      obtain ⟨hiK, -⟩ := auto (hlists r hr i).1
      obtain ⟨u1, u2, u3⟩ := hEnvd.hup i hiK
      -- the invariant of the partial fold
      have hIt := auto fold_inv hends hlists hh (l.take t) []
      obtain ⟨-, mo⟩ := fold_mono hends hlists r (l.take t) st
      have hstep := auto bstep_inv hends hlists (show BInv R K up dn lst h (l.take t).reverse (F t) by grind) (lt_of_lt_of_le hh (fold_mono hends hlists r (l.take t) st).1) (i := i)
      rw [show (F t).ord h = r from mo h hh] at hstep
      obtain ⟨d', k', e', hk', hf'', hE''⟩ :=
        auto bfsInner_exec (P := P) hwd hRd hAW hEd (r := r) (L := c.nmem (RB + 5 * r + 3)) _
          _ rfl _ _
          hiK u1 u2 u3 _ h26d (by
          intro hv
          have := hstep.tl_le
          unfold bstep at this
          grind)
      have hFs : F (t + 1) = bstep up dn r (F t) i := take_succ_foldl l _ st htest
      refine ⟨d', k', e', ⟨e'.wb_right, hfd.trans hf'', by omega, ?_, ?_, ?_,
        by grind⟩, by omega⟩
      all_goals grind [FFix])
    ⟨hw, DFr.refl _ _ c, by omega, by rw [h21]; simpa [F] using hE,
      fun f _ _ j _ => rfl, by rw [h26, h21]; rfl, fun _ _ => rfl⟩
  grind [bouter]

/-- **Dequeuing** the head region and locating its list. -/
theorem bfsDeq_exec
    (h25 : c.nreg 60025 = h) (hh : h < R)
    (hr : fv c.nmem A R 1 h = r) (hlen : c.nmem (RB + 5 * r + 2) = len) (hRB : RB + 5 * r + 3 < A) :
    runsEq P W bfsDeq c 12 c', c'.nmem = c.nmem ∧
      Same [60030, 60029, 60025, 60033, 60027, 60028, 60021] c c' ∧ c'.nreg 60029 = r ∧
      c'.nreg 60025 = h + 1 ∧ c'.nreg 60027 = len ∧ c'.nreg 60028 = c.nmem (RB + 5 * r + 3) ∧
      c'.nreg 60021 = 0 := by
  have b1 := auto hR.b 1
  have o := hR.one; have tw := hR.two; have hrb := hR.rRB
  have hr' : c.nmem (A + 12 + 1 * R + h) = r := hr
  exec_block
  all_goals first
    | (config_simp; simp (config := { failIfUnchanged := false }) only [b1, h25, hr', hrb, o, tw]
       omega)
    | skip
  refine ⟨rfl, rfl, ⟨by grind, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals grind

/-- **The search**: from the initialised fields, the queue is run to exhaustion; the memory then
holds a search state with an empty queue. -/
theorem bfsS_exec
    (hEnv : InEnv c.nmem A R K CB RB LB up dn lst)
    (hends : ∀ i, i < K → up i < R ∧ dn i < R ∧ up i ≠ dn i)
    (hlists : ∀ r, r < R → ∀ i, i ∈ lst r ↔ i < K ∧ (up i = r ∨ dn i = r)) (hKR : K < R)
 (hdeg : ∀ r, r < R → (lst r).length ≤ D)
    (hvis : ∀ j, j < R → fv c.nmem A R 2 j = if j = 0 then 1 else 0)
    (hord : fv c.nmem A R 1 0 = 0) :
    runs P W bfsS c ((42 * D + 16) * R + 6) c', WordsBounded W c' ∧
      DFr (A + 12) (A + 12 + 19 * R) c c' ∧ FFix BFields c.nmem c'.nmem A R ∧
      ∃ st, BInv R K up dn lst st.tl [] st ∧ BEnc c'.nmem A R st := by
  obtain ⟨c1, k1, e1, rfl, hc1⟩ : runsEq P W (block [.constN 60025 0, .constN 60026 1]) c 2 c1,
    c1 = { c with nreg := upd (upd c.nreg 60025 0) 60026 1 } := by
    exec_block
    all_goals grind
  let st0 : BS := ⟨fv c.nmem A R 2, fv c.nmem A R 1, fv c.nmem A R 3, fv c.nmem A R 4,
    fv c.nmem A R 5, fv c.nmem A R 6, 1⟩
  have hI0 : BInv R K up dn lst 0 [] st0 := auto binv_start hends hlists _ hvis hord rfl
  obtain ⟨c', k, e, ⟨hw', hf', st, hI, hE, h26, hF⟩, htest, hk⟩ :=
    auto Exec.whileLtN_potential (W := W) (b := 60026) (body := bfsOuter)
    (fun d => WordsBounded W d ∧ DFr (A + 12) (A + 12 + 19 * R) c d ∧ ∃ st : BS,
      BInv R K up dn lst (d.nreg 60025) [] st ∧ BEnc d.nmem A R st ∧ d.nreg 60026 = st.tl ∧
      FFix BFields c.nmem d.nmem A R)
    (fun d => (42 * D + 16) * (R - d.nreg 60025)) _
    (fun d ⟨hwd, hfd, st, hId, hEd, h26d, hFd⟩ htest => by
      have hRd := hR.frame hfd
      set h := d.nreg 60025 with hhdef
      rw [h26d] at htest
      have htlR := hId.tl_le
      obtain ⟨hr, -⟩ := hId.ord_lt h htest
      have hEnvd := hEnv.transport fun a ha => auto hfd.2.2.2.2 a
      obtain ⟨hlen, hRB⟩ := hEnvd.hlen _ hr
      obtain ⟨d1, k1, e1, rfl, m1, s1, r29, r25, r27, r28, r21⟩ :=
        bfsDeq_exec hwd hRd hAW (h := h) rfl (by omega) (auto hEd h).1
          hlen hRB
      obtain ⟨d2, k2, e2, hk2, hw2, hf2, hE2, hF2, h262, h252⟩ :=
        bfsInnerLoop_exec (P := P) e1.wb_right (auto hRd.of_same) hAW (by grind) hends hlists hKR
          hId htest (by grind) r29 (by grind) r27 r21
          (by rw [s1.1 _ (by simp)]; omega)
      have hdg := hdeg _ hr
      refine ⟨d2, 12 + k2, .seq e1 e2, ⟨hw2, ?_, bouter up dn lst st h, ?_, hE2, h262, ?_⟩, ?_⟩
      · exact hfd.trans ((DFr.of_same s1 (by grind) (by grind)).trans hf2)
      · rw [h252, r25]; exact auto bouter_inv
      · grind [FFix]
      · rw [h252, r25]
        have h1 : (42 * D + 16) * (R - (h + 1)) + (42 * D + 16) = (42 * D + 16) * (R - h) := by
          rw [← Nat.mul_succ]; grind
        omega)
    ⟨e1.wb_right, by
      rw [hc1]
      grind [DFr], st0, by rw [hc1]; grind,
      by grind [BEnc], by rw [hc1]; grind,
      by grind [FFix]⟩
  have hl := hI.h_lt
  rw [h26] at htest
  rw [show c'.nreg 60025 = st.tl by
      omega] at hI
  unfold bfsS
  simp only [show c1.nreg 60025 = 0 by rw [hc1]; config_simp, Nat.sub_zero] at hk
  refine ⟨c', 2 + k, .seq e1 e, by omega, hw', hf', hF, st, hI, hE⟩
