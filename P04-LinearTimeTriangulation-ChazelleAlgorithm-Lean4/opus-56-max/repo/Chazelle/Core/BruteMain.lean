module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.BruteRam8
public import Chazelle.Core.Granularize
public import Chazelle.Core.NFBuildMain

/-!
# WP-K: brute-force canonical submaps (`BruteSpec`)

The procedure `bruteStmt sB sG`:

1. `setupS`: constants, top index, orientation bit, tour start, the host and the model descriptor
   of the chain `v_a … v_{a+m}` at the allocator `A₀`;
2. `loopS`: the full vertex-chord map as the chord list `bruteList C` at `A₀ + 10` (naive
   `O(m)` scans per chord, `O(m²)` in all);
3. `finS`: the allocator past the list, and the arguments of the normal-form construction;
4. `sB` (`BuildNFSpec`): the normal form of the full map;
5. `midS`, `sG` (`GranularizeSpec`, degree cap `4`, target `γ`): a `γ`-canonical normal form
   (the full map has degree `≤ 4`, `fullDegLe_chain`, and is `γ`-semigranular,
   `fullMap_semigranular`, for `m = 1` or `γ ≥ 2`);
6. `outS`: the handle to register `3` of band `bBrute`.

Main result: **`brute : BruteSpec`**.
-/

namespace Chazelle.Core

namespace Brute

open Machine Machine.Stmt Programs

@[expose] public section

variable {r W m K κB κG : ℕ} {P Q : Polygon}

/-- The allocator past the list, and the arguments of the normal-form construction. -/
def finS : Stmt :=
  block [.copyN 9999 180024, .copyN 40000 180017, .copyN 40001 180018, .copyN 40002 180019]

/-- The arguments of granularity enforcement. -/
def midS : Stmt := block [.copyN 90000 180017, .copyN 90001 40003, .constN 90002 4, .copyN 90003 180002]

/-- The output. -/
def outS : Stmt := .instr (.copyN 180003 90004)

/-- **The brute-force procedure.** -/
def bruteStmt (sB sG : Stmt) : Stmt :=
  (setupS ;; loopS ;; finS) ;; sB ;; midS ;; sG ;; outS

theorem bm_false_of_band (h : bandOf r ∉ bruteBands) : Bm r = false := by
  grind

theorem bbd_bm (h : Bm r = false) : Bbd r = false := by
  grind

/-- **Set-up, loop and hand-over.** -/
theorem prep_exec (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) {C : Chain}
    (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (c : Config) (hw : WordsBounded W c)
    (h0 : c.nreg 180000 = C.s) (h1 : c.nreg 180001 = C.m)
    (hroom : c.nreg ALLOC + 10 + 6 * (2 * C.m + 1) + 3 ≤ W) :
    ∃ c' k, Exec P W (setupS ;; loopS ;; finS) c c' k ∧
      k ≤ 260 * C.m + 1900 + ((3300 * C.m + 1402) * (2 * C.m + 1) + 10) + 4 ∧
      c'.nreg 40000 = c.nreg ALLOC + 4 ∧ c'.nreg 40001 = c.nreg ALLOC + 10 ∧
      c'.nreg 40002 = C.bruteList.length ∧ c'.nreg 180017 = c.nreg ALLOC + 4 ∧
      c'.nreg 180002 = c.nreg 180002 ∧
      c'.nreg ALLOC = c.nreg ALLOC + 10 + 3 * C.bruteList.length ∧
      ChordListAt c'.nmem (c.nreg ALLOC + 10) C.bruteList ∧
      DescMem P C c'.nmem (c.nreg ALLOC) ∧ Frame bruteBands c c' k := by
  have hWn : P.n + 2 * C.m + 8 ≤ W := by grind
  set A₀ := c.nreg ALLOC with hA₀
  obtain ⟨c₁, k₁, e₁, hk₁, lb₁, X₁, D₁, low₁, s19, s24, R₁⟩ := auto setup_exec hG
    _ _ hC hsn c hw h0 h1
  obtain ⟨c₂, k₂, e₂, hk₂, lb₂, X₂, t19⟩ := auto loopS_exec hG
    hWn _ hC hsn (A₀ := A₀) _ c₁
    e₁.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, q9999, q0, q1, q2, R₃, RR₃⟩ : runsEq P W finS c₂ 4 c₃,
    c₃.nreg 9999 = A₀ + 10 + 3 * C.bruteList.length ∧ c₃.nreg 40000 = A₀ + 4 ∧
      c₃.nreg 40001 = A₀ + 10 ∧ c₃.nreg 40002 = C.bruteList.length ∧
      keeps c₃ c₂ [9999, 40000, 40001, 40002] ∧
      c₃.rreg = c₂.rreg ∧ c₃.nmem = c₂.nmem ∧ c₃.rmem = c₂.rmem ∧ c₃.output = c₂.output := by
    have w := e₂.wb_right
    exec_block
    refine ⟨rfl, ?_, ?_, ?_, ?_, by grind, rfl, rfl, rfl, rfl⟩ <;>
      simp (disch := omega) only [Config.nreg_mk, Machine.upd_same, Machine.upd_other]
    · omega
    · exact X₂.2.2.2.2.2.2.2.2.2.1
    · exact X₂.2.2.2.2.2.2.2.2.2.2.1
    omega
  have x17 := X₂.2.2.2.2.2.2.2.2.2.1
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, q0, q1, q2, ?_, ?_, q9999, ?_, ?_, ?_⟩
  · grind
  · rwd [R₃, X₂.2.2.1]
  all_goals grind [bbd_bm, bm_false_of_band, DescMem]

/-! ## Cost arithmetic -/

section
variable (hK : K ≤ 2 * (2 * m + 1))
include hK

theorem f_le :
    K * (Nat.clog 2 K + 1) + 1 ≤ 30 * (m + 1) ^ 2 := by
  have hc := Cost.clog_two_le_self K
  nlinarith

theorem cost_ok :
    260 * m + 1900 + ((3300 * m + 1402) * (2 * m + 1) + 10) + 4 + 10 + 3 * K +
      κB * (K * (Nat.clog 2 K + 1) + 1) + 4 + κG * (K * (Nat.clog 2 K + 1) + 1) + 1 ≤
      (20000 + 30 * κB + 30 * κG) * (m + 1) ^ 3 := by
  have hf := f_le hK
  have hB : κB * (K * (Nat.clog 2 K + 1) + 1) ≤ 30 * κB * (m + 1) ^ 3 := by
    calc κB * (K * (Nat.clog 2 K + 1) + 1) ≤ κB * (30 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ hf
      _ ≤ κB * (30 * (m + 1) ^ 3) := by grind
      _ = 30 * κB * (m + 1) ^ 3 := by ring
  have hG : κG * (K * (Nat.clog 2 K + 1) + 1) ≤ 30 * κG * (m + 1) ^ 3 := by
    calc κG * (K * (Nat.clog 2 K + 1) + 1) ≤ κG * (30 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ hf
      _ ≤ κG * (30 * (m + 1) ^ 3) := by grind
      _ = 30 * κG * (m + 1) ^ 3 := by ring
  grind

end

/-- The chord family of a normal form built from a list is the family of the list. -/
theorem nfF_eq {M : Model} {N : NF} {L : List (ℕ × ℕ × ℕ)}
    (h : N.chords.map (fun r => (r.h, r.lp, r.rp)) = L) :
    N.F M Q = {c | ∃ x ∈ L, c = (recOf x).toSet M Q} := by
  ext c
  simp only [NF.F, Set.mem_ofPred_eq, ← h, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, rfl⟩

end

end Brute

open Brute Machine Machine.Stmt Programs in
set_option maxHeartbeats 8000000 in
/-- **WP-K: `BruteSpec`** — brute-force `γ`-canonical normal forms of chains. -/
public theorem brute : BruteSpec := by
  obtain ⟨sB, κB, hB⟩ := buildNF
  obtain ⟨sG, κG, hGr⟩ := granularize
  refine ⟨bruteStmt sB sG, 20000 + 30 * κB + 30 * κG 4, ?_⟩
  intro P W c hw ⟨hG, hWh, hm1, hsn, hγ1, hγ⟩ hroom
  beta_reduce at hroom
  have r1 : rd c bBrute 1 = c.nreg 180001 := rfl
  have r2 : rd c bBrute 2 = c.nreg 180002 := rfl
  rw [show rd c bBrute 0 = c.nreg 180000 from rfl, r1] at hsn
  rw [r1] at hm1 hroom
  rw [r1] at hγ
  rw [r2] at hγ1 hγ
  have_hQn
  let C : Chain := ⟨P.sheared, c.nreg 180000, c.nreg 180001, hm1, by omega⟩
  have hC : C.P = P.sheared := rfl
  have hP : C.P.Simple := (shearInvariance P.epsOf P).1 hG.1
  have hDH : C.P.DistinctHeights := (goodShear_epsOf hG.2).2.1
  have hsnC : C.s + C.m + 1 ≤ P.n := hsn
  set A₀ := c.nreg ALLOC with hA₀
  set m := c.nreg 180001 with hmd
  set γ := c.nreg 180002 with hγd
  set K := C.bruteList.length with hKd
  set f := K * (Nat.clog 2 K + 1) + 1 with hfd
  have hcost := cost_ok (κB := κB) (κG := κG 4) (show K ≤ 2 * (2 * m + 1) by
      have := pre_length_le C (2 * C.m + 1); rw [pre_full] at this; omega)
  rw [← hfd] at hcost
  have_hWn_2
  -- 1. set-up, loop, hand-over
  obtain ⟨c₃, k₃, e₃, hk₃, q0, q1, q2, q17, q2γ, qA, qL, qD, F₃⟩ := prep_exec (P := P) hG hWh hC
    hsnC c hw rfl rfl (by nlinarith)
  obtain ⟨hMD₃⟩ := auto descMem_model hC _ _ qD (E := c₃.nreg ALLOC)
  obtain ⟨c₄, k₄, e₄, hk₄, post₄, F₄⟩ := hB P W c₃ e₃.wb_right
    ⟨hG, hWh, by show ModelDescWF P (c₃.nreg ALLOC) c₃.nmem (c₃.nreg 40000); grind,
      C.model, C.bruteList, by show ModelDescAt c₃.nmem (c₃.nreg 40000) _ _; grind,
      auto Or.inl, q2, by show c₃.nreg 40001 + 3 * K ≤ c₃.nreg ALLOC; omega,
      by show ChordListAt c₃.nmem (c₃.nreg 40001) _; grind, bruteList_ok hP hDH⟩
    (by show c₃.nreg ALLOC + κB * (c₃.nreg 40002 * (Nat.clog 2 (c₃.nreg 40002) + 1) + 1) ≤ W
        grind)
  obtain ⟨N, hA₄, hNW₄, hNF, hmap, -⟩ := post₄ C.model C.bruteList
    (by show ModelDescAt c₃.nmem (c₃.nreg 40000) _ _; grind) q2
    (by show ChordListAt c₃.nmem (c₃.nreg 40001) _; grind)
  have k17 : c₄.nreg 180017 = A₀ + 4 := by
    rwd [F₄.1, q17]
  have k2 : c₄.nreg 180002 = γ := by rwd [F₄.1, q2γ]
  have hk4 : k₄ ≤ κB * f := by
    beta_reduce at hk₄
    have : rd c₃ bBuild 2 = K := q2
    grind
  have hA4 : c₄.nreg ALLOC ≤ c₃.nreg ALLOC + κB * f := by grind
  -- 3. the arguments of granularity enforcement
  obtain ⟨c₅, k₅, e₅, hk₅, p0, p1, p2, p3, R₅, RR₅, M₅, RM₅, O₅⟩ : runsEq P W midS c₄ 4 c₅,
    c₅.nreg 90000 = A₀ + 4 ∧ c₅.nreg 90001 = rd c₄ bBuild 3 ∧ c₅.nreg 90002 = 4 ∧
      c₅.nreg 90003 = γ ∧
      keeps c₅ c₄ [90000, 90001, 90002, 90003] ∧
      c₅.rreg = c₄.rreg ∧ c₅.nmem = c₄.nmem ∧ c₅.rmem = c₄.rmem ∧ c₅.output = c₄.output := by
    have w := e₄.wb_right
    exec_block
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 => ?_, rfl, rfl, rfl, rfl⟩ <;>
        simp (disch := omega) only [Config.nreg_mk, Machine.upd_same, Machine.upd_other]
      · omega
      · rfl
      omega
  have A₅ : c₅.nreg ALLOC = c₄.nreg ALLOC := auto R₅
  have hlow₅ : sameBelow (c₃.nreg ALLOC) c₅.nmem c₃.nmem := by grind
  have qD₅ : DescMem P C c₅.nmem A₀ := auto descMem_agree
  obtain ⟨hMD₅⟩ := auto descMem_model hC _ _ qD₅ (E := c₅.nreg ALLOC)
  have hNW₅ : NFWithin c₅.nmem (c₅.nreg 90001) (c₅.nreg ALLOC) N := by
    grind
  have hF : N.F C.model P.sheared = C.chords := by rw [nfF_eq hmap]; exact bruteList_set hP hDH
  have hdeg : C.model.DegLe (N.F C.model P.sheared) 4 := by
    rw [hF]
    have := fullDegLe_chain hP hDH P.sheared ∅ ⟨Set.finite_empty, Set.empty_subset _,
      by grind⟩
    rwa [Set.union_empty] at this
  have hsemi : C.model.Semigranular (N.F C.model P.sheared) γ := by
    rw [hF]
    exact fullMap_semigranular hP hDH (by grind)
  have hK₅ : c₅.nmem (c₅.nreg 90001) = K := by rw [← show N.chords.length = K by
                                                   grind]; exact hNW₅.nfAt.1
  -- 4. granularity enforcement
  obtain ⟨c₆, k₆, e₆, hk₆, post₆, F₆⟩ := hGr P W c₅ e₅.wb_right
    ⟨hG, hWh, by show 1 ≤ c₅.nreg 90002; omega,
      by show ModelDescWF P (c₅.nreg ALLOC) c₅.nmem (c₅.nreg 90000); grind,
      C.model, N, by show ModelDescAt c₅.nmem (c₅.nreg 90000) _ _; grind, auto Or.inl,
      hNW₅, hNF, by show C.model.DegLe _ (c₅.nreg 90002); grind,
      by show C.model.Semigranular _ (c₅.nreg 90003); grind⟩
    (by show c₅.nreg ALLOC + κG (c₅.nreg 90002) * (c₅.nmem (c₅.nreg 90001) *
          (Nat.clog 2 (c₅.nmem (c₅.nreg 90001)) + 1) + 1) ≤ W
        grind)
  obtain ⟨N', hA₆, hNW₆, -, hcan⟩ := post₆ C.model N
    (by show ModelDescAt c₅.nmem (c₅.nreg 90000) _ _; grind) hNW₅.nfAt
  have hk6 : k₆ ≤ κG 4 * f := by
    have e : rd c₅ bGran 2 = 4 := p2
    have e' : c₅.nmem (rd c₅ bGran 1) = K := hK₅
    grind
  -- 5. the output
  have e₇ := Exec.copyN (P := P) e₆.wb_right 180003 90004
  set c₇ := { c₆ with nreg := upd c₆.nreg 180003 (c₆.nreg 90004) } with hc₇
  refine ⟨c₇, _, e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, ?_, ⟨C, N', rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · grind
  · show Robust (c₇.nreg ALLOC) c₇.nmem fun m' => NFAt m' (c₇.nreg 180003) N'
    exact hNW₆
  · have e3 : rd c₅ bGran 3 = γ := p3
    have e2 : rd c₅ bGran 2 = 4 := p2
    grind
  · -- the frame
    have F₅ : Frame {bGran} c₄ c₅ k₅ := ⟨fun r hr _ => auto R₅ r, by grind, by grind,
      (by grind), O₅, by grind⟩
    have F₇ : Frame {bBrute} c₆ c₇ 1 := ⟨fun r hr _ => by
        rw [hc₇]; simp only [Config.nreg_mk]; rw [auto upd_other],
      by grind, by grind, by grind, rfl, by rw [hc₇]; simp [ALLOC],
      by rw [hc₇]; simp [ALLOC]⟩
    have := auto ((((F₃.trans F₄).trans F₅).trans F₆).trans F₇).mono (B' := bruteBands) _
      (k' := k₃ + (k₄ + (k₅ + (k₆ + 1))))
    omega
