module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTNorm
public import Chazelle.Core.RestoreTShotOps
public import Chazelle.Core.RestoreTPos

/-!
# WP-E, the candidate test on the RAM: the arc array of the region

The shot wrapper reads the arcs to shoot at from a contiguous array of 4-word records below the
allocator.  `arcBuild` copies the arcs of the region `r` there, each end normalised (`tNorm`):
record `j` at `base + 4 j` holds `normOf` of the ends of the `j`-th arc of the region, where
`base` (register `83081`) is the allocator on entry; the allocator ends at `base + 4 K`.

Registers: `83030` the place, `83031` the number `K` of arcs, `83033 … 83036` the ends read,
`83060 … 83064` and `83070 … 83074` the two ends being normalised.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim SignK

variable {s : Stmt} {K a j base t v0 v1 v2 v3 : ℕ} {Q : Config → Prop} {C C' : Chain} {m : ℕ → ℕ}

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-! ## Programs without stores keep the memory -/

/-- A run step of a program without memory writes keeps the memory. -/
theorem RS.nomem (hs : wr (fun _ => true) s = true)
    (h : RS P W c₀ s c K Q) : RS P W c₀ s c K (fun c' => Q c' ∧ c'.nmem = c.nmem) := by
  obtain_c_2
  exact ⟨c', k, ex, hk, hI, hrf, hq, (exec_frameB ex hs).2.2.1⟩

/-- Registers other than the allocator. -/
def NotA (r : ℕ) : Bool := decide (r ≠ ALLOC)

attribute [grind =] NotA

/-- A run step of a program that writes neither the memory nor the allocator keeps both. -/
theorem RS.keepA (hs : wr NotA s = true)
    (h : RS P W c₀ s c K Q) :
    RS P W c₀ s c K (fun c' => Q c' ∧ c'.nmem = c.nmem ∧ c'.nreg ALLOC = c.nreg ALLOC) := by
  obtain ⟨c', k, ex, hk⟩ := h
  have f := exec_frameB ex hs
  grind [RS]

theorem wr_notA_gKey (a b d e : ℕ) : wr NotA (gKey a b d e) = true :=
  auto wr_mono (wr_gKey a b d e)

theorem wr_notA_tNorm {s : ℕ} (hs : s + 4 < ALLOC ∨ ALLOC < s) : wr NotA (tNorm s) = true := by
  simp only [tNorm, tNormK, cp2, wr, wrOK, wr_notA_gKey, Bool.and_true, Bool.true_and, NotA,
    ALLOC]
  simp only [Bool.and_eq_true]
  grind

theorem wr_notA_arcRead : wr NotA arcRead = true := by decide

/-! ## Storing a record -/

/-- Store the two ends `83060, 83061` and `83070, 83071` at the allocator and advance it. -/
def storeRec : Stmt := block [.storeN ALLOC 83060, .addN ALLOC ALLOC 83023,
  .storeN ALLOC 83061, .addN ALLOC ALLOC 83023, .storeN ALLOC 83070, .addN ALLOC ALLOC 83023,
  .storeN ALLOC 83071, .addN ALLOC ALLOC 83023]

theorem storeRec_exec (c : Config) (hw : WordsBounded W c) (hA : c.nreg ALLOC = a)
    (h23 : c.nreg 83023 = 1) (ha : a + 4 ≤ W) :
    runsEq P W storeRec c 8 c', c'.nreg ALLOC = a + 4 ∧
      c'.nmem = upd (upd (upd (upd c.nmem a (c.nreg 83060)) (a + 1) (c.nreg 83061))
        (a + 2) (c.nreg 83070)) (a + 3) (c.nreg 83071) ∧
      keeps c' c [ALLOC] ∧
      sameRest c' c := by
  exec_block
  all_goals grind

/-- **Storing a record** as a run step. -/
theorem storeRec_rs (hI : TInv W c₀ c) (hroom : c.nreg ALLOC + 8 ≤ W) :
    RS P W c₀ storeRec c 8 (fun c' => c'.nreg ALLOC = c.nreg ALLOC + 4 ∧
      c'.nmem = upd (upd (upd (upd c.nmem (c.nreg ALLOC) (c.nreg 83060)) (c.nreg ALLOC + 1)
        (c.nreg 83061)) (c.nreg ALLOC + 2) (c.nreg 83070)) (c.nreg ALLOC + 3) (c.nreg 83071) ∧
      keeps c' c [ALLOC]) := by
  obtain ⟨c', k, ex, hk, hA', hm, hr, hrr, hrm, ho⟩ := auto storeRec_exec (P := P) c hI.hw rfl hI.h23
  have hA0 := hI.hA
  have mlow : sameBelow (c.nreg ALLOC) c'.nmem c.nmem := fun a ha => by
    rw [hm]; grind
  refine ⟨c', k, ex, by omega, ⟨ex.wb_right, fun q h1 h2 => by
      rw [auto hr q]; exact hI.hin q h1 h2, by omega,
      fun a ha => by rwd [mlow]; exact hI.hm a ha,
      by rwd [hr]; exact hI.h20,
      by rwd [hr]; exact hI.h21,
      by rwd [hr]; exact hI.h22,
      by rwd [hr]; exact hI.h23⟩,
    ⟨by grind, by grind, by grind,
      by grind, ho, by grind⟩, hA', hm, hr⟩

/-! ## The arc ends of a chain model are inside the box band -/

/-- The box radius is determined by the chain model. -/
theorem radius_eq_of_model (h : C.model = C'.model) :
    C.radius = C'.radius := by
  have := congrArg (fun M : Model => (M.W.vtx 1).2) h
  simp only [Chain.model, Chain.sideWalk_vtx_one] at this
  omega

/-- **The ends of the arc records** of a nonempty family of a chain model are strictly inside the
height band of the box. -/
theorem arc_abs_lt (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
    (hne : (N.F C.model P.sheared).Nonempty) (hj : j < N.arcs.length) :
    |(C.model.pos P.sheared (N.arc j).s).2| < C.radius ∧
      |(C.model.pos P.sheared (N.arc j).e).2| < C.radius := by
  obtain_hFam
  have key : ∀ x : WPos, C.model.ProperPos P.sheared P.sheared.n x →
      C.model.IsCut (N.F C.model P.sheared) (C.model.key P.sheared x) →
      |(C.model.pos P.sheared x).2| < C.radius := by
    intro x hx hcut
    obtain ⟨c, hc, p, t, hA, hk⟩ := hcut
    obtain ⟨hpp, htt⟩ := Chazelle.Chain.sideKey_inj hx.1 hx.2.1 hA.2.1 hA.2.2.1 hk
    rw [← hpp, ← htt] at hA
    exact chord_height_lt hP (hFam.2.1 hc) hA.2.2.2.1
  grind

/-- The arc ends of a run are inside the box band, for every chain of the model. -/
theorem TGood.arc_abs (hE : TGood P W M N c₀) (hne : (N.F M P.sheared).Nonempty)
    (hj : j < N.arcs.length) :
    (∀ C : Chain, M = C.model → |(M.pos P.sheared (N.arc j).s).2| < C.radius) ∧
      (∀ C : Chain, M = C.model → |(M.pos P.sheared (N.arc j).e).2| < C.radius) := by
  refine ⟨fun C hM => ?_, fun C hM => ?_⟩ <;>
  · obtain ⟨C', hs, hM'⟩ := hE.chain_simple hM
    have hNF := hE.hNF
    rw [hM'] at hNF hne
    have := auto arc_abs_lt
    grind [radius_eq_of_model]

/-! ## The loop -/

/-- The normalised ends of the arc at place `t` of region `r`. -/
noncomputable def nArc (M : Model) (Q : Polygon) (N : NF) (r t : ℕ) : WPos × WPos :=
  (M.normOf Q (N.arc (arcAt N r t)).s, M.normOf Q (N.arc (arcAt N r t)).e)

/-- **One arc**: read, normalise, store, advance. -/
def buildBody : Stmt :=
  arcRead ;; .instr (.copyN 83060 83033) ;; .instr (.copyN 83061 83034) ;;
    .instr (.copyN 83070 83035) ;; .instr (.copyN 83071 83036) ;;
      tNorm 83060 ;; tNorm 83070 ;; storeRec ;;
        .instr (.addN 83030 83030 83023)

/-- The cost of one arc. -/
def bodyK : ℕ := 80 + 4 + 2 * normK + 8 + 1

attribute [grind =] bodyK

/-- The scratch registers of the arc loop. -/
def buildL : List ℕ := [83030, 83032, 83033, 83034, 83035, 83036, 83060, 83061, 83062, 83063,
  83064, 83070, 83071, 83072, 83073, 83074]

/-- The loop invariant: `t = 83030` records written at `base`. -/
def BuildI (M : Model) (Q : Polygon) (N : NF) (r K base : ℕ) (cB c : Config) : Prop :=
  c.nreg 83031 = K ∧ c.nreg 83081 = base ∧ c.nreg 83030 ≤ K ∧
    c.nreg ALLOC = base + 4 * c.nreg 83030 ∧
    (∀ j, j < c.nreg 83030 → ShotList.arcAt c.nmem base j = nArc M Q N r j) ∧
    Agr cB c buildL

theorem arcAt_upd4 (hj : j < t) :
    ShotList.arcAt (upd (upd (upd (upd m (base + 4 * t) v0) (base + 4 * t + 1) v1)
      (base + 4 * t + 2) v2) (base + 4 * t + 3) v3) base j = ShotList.arcAt m base j := by
  grind [ShotList.arcAt]

theorem arcAt_upd4_new :
    ShotList.arcAt (upd (upd (upd (upd m (base + 4 * t) v0) (base + 4 * t + 1) v1)
      (base + 4 * t + 2) v2) (base + 4 * t + 3) v3) base t = (⟨v0, v1⟩, ⟨v2, v3⟩) := by
  grind [ShotList.arcAt]

section
variable (hE : TGood P W M N c₀) (hne : (N.F M P.sheared).Nonempty) (hI : TInv W c₀ c)
include hE hne hI

set_option maxHeartbeats 1000000 in
/-- **One arc of the loop.** -/
theorem buildBody_rs
    {cB : Config}
    (hB : BuildI M P.sheared N (c₀.nreg 83002) K base cB c)
    (hK : K = (N.region (c₀.nreg 83002)).arcs.length) (hlt : c.nreg 83030 < c.nreg 83031)
    (hroom : c.nreg ALLOC + bodyK ≤ W) :
    RS P W c₀ buildBody c bodyK (fun c' => BuildI M P.sheared N (c₀.nreg 83002) K base cB c' ∧
      c'.nreg 83030 = c.nreg 83030 + 1) := by
  obtain ⟨h31, h81, htK, hA, hrec, hag⟩ := hB
  set t := c.nreg 83030 with ht
  set r := c₀.nreg 83002
  have htl : t < (N.region r).arcs.length := by omega
  obtain ⟨hjl, -⟩ := arcAt_lt hE htl
  set j := arcAt N r t with hj
  obtain ⟨hps, hpe⟩ : M.ProperPos P.sheared P.sheared.n (N.arc j).s ∧
      M.ProperPos P.sheared P.sheared.n (N.arc j).e := by
    obtain ⟨-, -, -, reg, -, -, -, -, -, -, hpp⟩ := hE.hNF
    grind
  rw [show P.sheared.n = P.n from shear_n _ _] at hps hpe
  obtain ⟨gs, ge⟩ := hE.arcPosG hne hjl
  obtain ⟨ys⟩ := hE.arc_abs hne hjl
  have sc : ∀ q, q ∈ buildL → Scr q := by
    intro q hq; simp only [buildL, List.mem_cons, List.not_mem_nil, or_false] at hq
    unfold Scr; omega
  unfold bodyK at hroom ⊢
  refine RS.mono (K := 80 + (1 + (1 + (1 + (1 + (normK + (normK + (8 + 1)))))))) ?_
    (by omega) fun _ h => h
  refine RS.seq (RS.keepA wr_notA_arcRead (arcRead_rs hE hI (by omega) (by omega)))
    fun c₁ hI₁ hA₁ ⟨⟨v33, v34, v35, v36, a₁⟩, m₁, al₁⟩ => ?_
  have cp : ∀ {cc : Config} (r a), TInv W c₀ cc → r ∈ buildL →
      RS P W c₀ (.instr (.copyN r a)) cc 1 (fun c' => (c'.nreg = upd cc.nreg r (cc.nreg a)) ∧
        c'.nmem = cc.nmem ∧ c'.nreg ALLOC = cc.nreg ALLOC) := fun r a hIc hr =>
    (RS.keepA (by
      simp [wr, wrOK, NotA, show r ≠ ALLOC by
          grind]) (RS.copy hIc (sc r hr)))
  refine RS.seq (cp 83060 83033 hI₁ (by simp [buildL])) fun c₂ hI₂ hA₂ ⟨hc₂, m₂, al₂⟩ => ?_
  refine RS.seq (cp 83061 83034 hI₂ (by simp [buildL])) fun c₃ hI₃ hA₃ ⟨hc₃, m₃, al₃⟩ => ?_
  refine RS.seq (cp 83070 83035 hI₃ (by simp [buildL])) fun c₄ hI₄ hA₄ ⟨hc₄, m₄, al₄⟩ => ?_
  refine RS.seq (cp 83071 83036 hI₄ (by simp [buildL])) fun c₅ hI₅ hA₅ ⟨hc₅, m₅, al₅⟩ => ?_
  -- the registers after the copies
  have v60 : c₅.nreg 83060 = (N.arc j).s.edge := by
    rwd [hc₅, upd_ne, hc₄, upd_ne, hc₃, upd_ne, hc₂, upd_eq, v33]
  have v70 : c₅.nreg 83070 = (N.arc j).e.edge := by
    rwd [hc₅, upd_ne, hc₄, upd_eq, hc₃, upd_ne, hc₂, upd_ne, v35]
  have ag5 : Agr c c₅ [83032, 83033, 83034, 83035, 83036, 83060, 83061, 83070, 83071] :=
    ((((a₁.trans (Agr.of_upd hc₂)).trans (Agr.of_upd hc₃)).trans (Agr.of_upd hc₄)).trans
      (Agr.of_upd hc₅)).mono (by simp)
  -- normalise the start
  have ps : (⟨c₅.nreg 83060, c₅.nreg 83061⟩ : WPos) = (N.arc j).s := by rw [v60, show c₅.nreg 83061 = (N.arc j).s.hgt by
                                                                            rwd [hc₅, upd_ne, hc₄, upd_ne, hc₃, upd_eq, hc₂, upd_ne, v34]]
  refine RS.seq (RS.keepA (auto wr_notA_tNorm) (auto tNorm_rs
    _ hE hI₅ _
    (by rw [v60]; exact gs.1)))
    fun c₆ hI₆ hA₆ ⟨⟨n60, n6, a₆⟩, m₆, al₆⟩ => ?_
  have k6 : agreesOn q c₆ c₅, 80000 ≤ q → q < 90000 → q ≠ 83061 → q ≠ 83062 → q ≠ 83063 → q ≠ 83064 := fun q h1 h2 h3 h4 h5 h6 => auto a₆ q
  have pe : (⟨c₆.nreg 83070, c₆.nreg 83071⟩ : WPos) = (N.arc j).e := by
    rwd [k6,
      k6, v70, show c₅.nreg 83071 = (N.arc j).e.hgt by
        rwd [hc₅, upd_eq, hc₄, upd_ne, hc₃, upd_ne, hc₂, upd_ne, v36]]
  refine RS.seq (RS.keepA (auto wr_notA_tNorm) (auto tNorm_rs
    _ hE hI₆ _
    (by rwd [k6,
      v70]; exact ge.1)))
    fun c₇ hI₇ hA₇ ⟨⟨n70, n7, a₇⟩, m₇, al₇⟩ => ?_
  have k7 : agreesOn q c₇ c₆, 80000 ≤ q → q < 90000 → q ≠ 83071 → q ≠ 83072 → q ≠ 83073 → q ≠ 83074 := fun q h1 h2 h3 h4 h5 h6 => auto a₇ q
  have w60 : c₇.nreg 83060 = c₆.nreg 83060 :=
    by grind
  have w61 : c₇.nreg 83061 = c₆.nreg 83061 :=
    by grind
  refine RS.seq (auto storeRec_rs)
    fun c₈ hI₈ hA₈ ⟨A8, M8, R8⟩ => ?_
  have k8 : c₈.nreg 83030 = t := by
    rwd [R8, k7, k6, ag5]
  refine (RS.nomem rfl (auto RS.add hI₈ _
    (by rw [k8, hI₈.h23]; omega))).mono le_rfl fun c₉ ⟨hc₉, M9⟩ => ?_
  have ag9 : Agr c c₉ buildL := by
    have a78 : Agr c₇ c₈ [] := fun q h1 h2 _ => by grind
    exact ((((ag5.trans a₆).trans a₇).trans a78).trans (Agr.of_upd hc₉)).mono (by
      intro q hq; simp only [buildL, List.mem_cons, List.not_mem_nil, or_false]; grind)
  have q30 : c₉.nreg 83030 = t + 1 := by rw [hc₉, upd_eq, k8, hI₈.h23]
  have hA9 : c₉.nreg ALLOC = c.nreg ALLOC + 4 := by
    rwd [hc₉, upd_ne, A8, show c₇.nreg ALLOC = c.nreg ALLOC by omega]
  refine ⟨⟨by rw [auto ag9 _ _ _ (by simp [buildL]), h31],
    by rw [auto ag9 _ _ _ (by simp [buildL]), h81], by omega,
    by omega, fun j' hj' => ?_, (hag.trans ag9).mono (by simp)⟩, q30⟩
  rw [q30] at hj'
  rw [show c₉.nmem = upd (upd (upd (upd c.nmem (base + 4 * t) (c₇.nreg 83060))
      (base + 4 * t + 1) (c₇.nreg 83061)) (base + 4 * t + 2) (c₇.nreg 83070))
      (base + 4 * t + 3) (c₇.nreg 83071) by grind]
  rcases Nat.lt_or_ge j' t with hl | hg
  · rw [arcAt_upd4 hl]; exact hrec j' hl
  · have : j' = t := by omega
    subst this
    rw [arcAt_upd4_new]
    unfold nArc
    rw [← show (⟨c₇.nreg 83060, c₇.nreg 83061⟩ : WPos) = M.normOf P.sheared (N.arc j).s by
        grind, ← show (⟨c₇.nreg 83070, c₇.nreg 83071⟩ : WPos) = M.normOf P.sheared (N.arc j).e by
        grind]

/-- **The arc array of the region** at the allocator. -/
def arcBuild : Stmt :=
  .instr (.constN 83030 0) ;; .instr (.copyN 83081 ALLOC) ;;
    tRegLen 0 ;; .instr (.copyN 83031 50210) ;; .whileLtN 83030 83031 buildBody

/-- The cost of the arc array for `K` arcs. -/
def buildK (K : ℕ) : ℕ := 20 + (bodyK + 2) * K

attribute [grind =] buildK

/-- **The arc array.** -/
theorem arcBuild_rs
    (hroom : c.nreg ALLOC + buildK (N.region (c₀.nreg 83002)).arcs.length ≤ W) :
    RS P W c₀ arcBuild c (buildK (N.region (c₀.nreg 83002)).arcs.length) (fun c' =>
      c'.nreg 83081 = c.nreg ALLOC ∧
      c'.nreg ALLOC = c.nreg ALLOC + 4 * (N.region (c₀.nreg 83002)).arcs.length ∧
      c'.nreg 83031 = (N.region (c₀.nreg 83002)).arcs.length ∧
      (∀ j, j < (N.region (c₀.nreg 83002)).arcs.length →
        ShotList.arcAt c'.nmem (c.nreg ALLOC) j = nArc M P.sheared N (c₀.nreg 83002) j) ∧
      Agr c c' (83031 :: 83081 :: 50210 :: buildL)) := by
  set K := (N.region (c₀.nreg 83002)).arcs.length with hKd
  set base := c.nreg ALLOC with hbase
  unfold buildK at hroom ⊢
  refine RS.mono (K := 1 + (1 + (13 + (1 + ((bodyK + 2) * K + 2))))) ?_ (by omega) fun _ h => h
  refine RS.seq (auto RS.const hI _ (Nat.zero_le _))
    fun c₁ hI₁ hA₁ hc₁ => ?_
  have A1 : c₁.nreg ALLOC = base := by rwd [hc₁, upd_ne]
  refine RS.seq (auto RS.copy)
    fun c₂ hI₂ hA₂ hc₂ => ?_
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, st₃⟩ := auto tRegLen_exec (Or.inl rfl)
  refine RS.seq (auto RS.keepA _ (RS.op (Q := fun c' => c'.nreg 50210 = K)
    ⟨c₃, k₃, e₃, hk₃, v₃, st₃⟩)) fun c₃ hI₃ hA₃ ⟨⟨v3, h83⟩, _, A3⟩ => ?_
  refine RS.seq (auto RS.copy)
    fun c₄ hI₄ hA₄ hc₄ => ?_
  have A4 : c₄.nreg ALLOC = base := by rwd [hc₄, upd_ne, A3, show c₂.nreg ALLOC = base by rwd [hc₂, upd_ne, A1]]
  have ag4 : Agr c c₄ [83030, 83081, 83031] :=
    (((Agr.of_upd hc₁).trans (Agr.of_upd hc₂)).trans ((Agr.of_band h83 []).trans
      (Agr.of_upd hc₄))).mono (by simp)
  have q30 : c₄.nreg 83030 = 0 := by
    rwd [hc₄, upd_ne, h83, hc₂, upd_ne, hc₁,
      upd_eq]
  refine (auto RS.while (BuildI M P.sheared N (c₀.nreg 83002) K base c₄)
    (fun cc => K - cc.nreg 83030) bodyK
    (by grind [BuildI])
    (fun cc hIc hcc hlt hr => (auto buildBody_rs).mono le_rfl
      (by grind [BuildI]))
    hI₄ ⟨by rw [hc₄, upd_eq, v3], by
        rwd [hc₄, upd_ne, h83, hc₂, upd_eq, A1], by omega, by omega, by omega, Agr.refl _ _⟩).mono (by grind)
    fun c' ⟨hB, hnlt⟩ => ?_
  grind [buildL, Agr, BuildI]
