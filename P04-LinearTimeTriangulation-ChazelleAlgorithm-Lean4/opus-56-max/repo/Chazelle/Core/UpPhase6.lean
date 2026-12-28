module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase5
public import Chazelle.Core.UpPhaseGran

/-!
# WP-J up phase, part 6: coarsening a short last chain

`granCall`: write the model descriptor `[0, descriptor words]` of the chain described at
`170030` at the allocator, and coarsen the normal form in `170031` (canonical at `γ'_{g-1}`) to
granularity `γ'_g` (`170011`) by `GranularizeSpec` (`granCall_exec`).

Registers: `170070 … 170074` scratch; constants `170020 = 1`, `170025 = 4`, `170026 = 6`,
`170029 = 0`.
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {c : Config} {MD B F γ γ0 hp : ℕ}

/-- The model descriptor `[0, d, d+1, …, d+4]` at the allocator. -/
def mdB : Stmt := block [.copyN 170070 9999, .addN 9999 9999 170026, .storeN 170070 170029,
  .copyN 170072 170030, .addN 170073 170070 170020,
  .loadN 170074 170072, .storeN 170073 170074,
  .addN 170072 170072 170020, .addN 170073 170073 170020,
  .loadN 170074 170072, .storeN 170073 170074,
  .addN 170072 170072 170020, .addN 170073 170073 170020,
  .loadN 170074 170072, .storeN 170073 170074,
  .addN 170072 170072 170020, .addN 170073 170073 170020,
  .loadN 170074 170072, .storeN 170073 170074,
  .addN 170072 170072 170020, .addN 170073 170073 170020,
  .loadN 170074 170072, .storeN 170073 170074]

/-- **Coarsening.** -/
def granCall (sG : Stmt) : Stmt :=
  mdB ;; block [.copyN 90000 170070, .copyN 90001 170031, .copyN 90002 170025,
    .copyN 90003 170011] ;; sG ;; block [.copyN 170031 90004]

/-- The registers written by `mdB`. -/
def MdRG (r : ℕ) : Prop := 170070 ≤ r ∧ r ≤ 170074

attribute [grind =] MdRG

section proofs

variable {P : Polygon} {W : ℕ}

theorem mdB_exec (hw : WordsBounded W c) (hA : c.nreg ALLOC = MD)
    (h30 : c.nreg 170030 = B) (h20 : c.nreg 170020 = 1) (h26 : c.nreg 170026 = 6)
    (h29 : c.nreg 170029 = 0) (hB : B + 5 ≤ MD) (hW : MD + 6 ≤ W) :
    runsEq P W mdB c 23 c', WordsBounded W c' ∧
      c'.nreg ALLOC = MD + 6 ∧ c'.nreg 170070 = MD ∧ c'.nmem MD = 0 ∧
      (∀ j, j < 5 → c'.nmem (MD + 1 + j) = c.nmem (B + j)) ∧
      (∀ a, (a < MD ∨ MD + 6 ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ MdRG r → r ≠ ALLOC) ∧
      sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals try (config_simp; (try simp only [hA, h30, h20, h26, h29]); omega)
  refine ⟨rfl, ‹_›, ?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_, fun r h1 h2 => ?_, rfl, rfl, rfl⟩
  · config_simp; omega
  · config_simp; omega
  · simp only [hA, h29, h30, h20, Machine.upd_apply]; grind
  · interval_cases j <;> grind
  · simp only [hA, h30, h20, Machine.upd_apply]; grind
  · unfold MdRG at h1
    simp only
    repeat (rw [auto Machine.upd_other])

set_option maxHeartbeats 16000000 in
/-- **Coarsening, called from the up phase.** -/
theorem granCall_exec {sG : Stmt} {κG : ℕ → ℕ}
    (hGr : GranularizeOn sG κG)
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hw : WordsBounded W c)
 {C : Chain} {N : NF}
    (hA : c.nreg ALLOC = MD) (h30 : c.nreg 170030 = B) (h31 : c.nreg 170031 = F)
    (h11 : c.nreg 170011 = γ) (h20 : c.nreg 170020 = 1) (h25 : c.nreg 170025 = 4)
    (h26 : c.nreg 170026 = 6) (h29 : c.nreg 170029 = 0)
    (hd : ChainDescAt c.nmem B P.sheared (Host.whole P.n) C) (hBh : c.nmem B = hp)
    (hB5 : B + 5 ≤ MD) (hhp : hp + 7 ≤ MD) (hCP : C.P = P.sheared) (hCn : C.s + C.m + 1 ≤ P.n)
    (hNW : NFWithin c.nmem F MD N) (hc : IsCanonicalNF C.model P.sheared N γ0 4)
    (hγ : γ0 ≤ γ)
    (hbud : MD + 6 + κG 4 * (c.nmem F * (Nat.clog 2 (c.nmem F) + 1) + 1) ≤ W) :
    ∃ c' k, Exec P W (granCall sG) c c' k ∧
      k ≤ κG 4 * (c.nmem F * (Nat.clog 2 (c.nmem F) + 1) + 1) + 30 ∧
      WordsBounded W c' ∧ MD ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ MD + k ∧
      (∃ N', NFWithin c'.nmem (c'.nreg 170031) (c'.nreg ALLOC) N' ∧
        IsCanonicalNF C.model P.sheared N' γ 4) ∧
      sameBelow MD c'.nmem c.nmem ∧
      sameBelow MD c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, bandOf r ∉ granBands → ¬ MdRG r → r ≠ 170031 → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ granBands → c'.rreg r = c.rreg r) := by
  have_hQn
  obtain ⟨c1, k1, e1, hk1, hw1, m1A, m170, m1z, m1w, m1out, fr1, hrr1, hrm1, ho1⟩ :=
    auto mdB_exec (P := P)
  obtain ⟨c2, k2, e2, hk2, hw2, i0, i1, i2, i3, fr2, hm2, hrr2, hrm2, ho2⟩ : runsEq P W (block [.copyN 90000 170070, .copyN 90001 170031, .copyN 90002 170025,
        .copyN 90003 170011]) c1 4 c2,
    WordsBounded W c2 ∧
      c2.nreg 90000 = MD ∧ c2.nreg 90001 = F ∧ c2.nreg 90002 = 4 ∧ c2.nreg 90003 = γ ∧
      keeps c2 c1 [90000, 90001, 90002, 90003] ∧
      c2.nmem = c1.nmem ∧ sameRest c2 c1 := by
    exec_block
    grind
  have hA2 : c2.nreg ALLOC = MD + 6 := by
    grind
  -- memory facts at `c2`
  have mem2 : sameBelow MD c2.nmem c.nmem := by grind
  have hHA2 : HostAt c2.nmem hp (Host.whole P.n) :=
    auto hostAt_agree (by have := hd.1; grind) rfl _ mem2
  obtain ⟨-, d1, d2⟩ := hd
  have w : ∀ j, j < 5 → c2.nmem (MD + 1 + j) = c.nmem (B + j) := by grind
  have hdesc : ChainDescAt c2.nmem (MD + 1) P.sheared (Host.whole P.n) C := by
    refine ⟨?_, d1, ?_, ?_, ?_, ?_⟩
    · have := auto w 0; grind
    all_goals grind
  have hwf : ModelDescWF P (c2.nreg ALLOC) c2.nmem MD := by
    rw [hA2]
    refine ⟨le_rfl, fun _ => ⟨by omega, fun H C' hC' => ?_⟩⟩
    have e0 : c2.nmem (MD + 1) = hp := by
      have := auto w 0; grind
    have hH : H = Host.whole P.n := auto hostAt_unique hC'.1
    subst hH
    refine ⟨by simp [Host.whole], hostWF_whole (by omega), by grind [Host.whole], ?_⟩
    have hs' : C'.s = C.s := by rw [← hC'.2.2.1, ← hdesc.2.2.1]
    have hP' : C'.P = P.sheared := by
      rw [hC'.2.1]; grind
    grind
  have_hQ
  have hNW2 : NFWithin c2.nmem F (c2.nreg ALLOC) N := by
    exact (hNW.transport mem2).mono (by omega)
  have hFlt := nfWithin_lt hNW
  have q3 : ModelDescAt c2.nmem (rd c2 bGran 0) P.sheared C.model := by
    show ModelDescAt c2.nmem (c2.nreg 90000) P.sheared C.model
    grind [ModelDescAt]
  have q4 : NFWithin c2.nmem (rd c2 bGran 1) (c2.nreg ALLOC) N := by
    grind [rd]
  obtain ⟨c3, k3, e3, hk3, hpost, fr3⟩ := hGr P W c2 hw2
    ⟨hG, hWh, by grind [rd], by
      grind [rd], C.model, N, q3, auto Or.inl, q4, hc.1, by
      show C.model.DegLe _ (c2.nreg 90002); rw [i2]; exact hc.2.1,
      by
      show C.model.Semigranular _ (c2.nreg 90003)
      rw [i3]; exact Model.Granular.semigranular_of_le _ hc.2.2.1 hγ⟩ (by grind [rd])
  replace hk3 : k3 ≤ κG (c2.nreg 90002) * (c2.nmem (c2.nreg 90001) *
      (Nat.clog 2 (c2.nmem (c2.nreg 90001)) + 1) + 1) := hk3
  have hF2 : c2.nmem F = c.nmem F := by grind
  rw [i1, i2, hF2] at hk3
  obtain ⟨N', -, hNW', -, hc'⟩ := hpost _ N q3 q4.holds
  replace hc' : IsCanonicalNF C.model P.sheared N' (c2.nreg 90003) (c2.nreg 90002) := hc'
  rw [i2, i3] at hc'
  obtain ⟨fr3r, fr3rr, fr3m, fr3rm, fr3o⟩ := fr3
  have hw3 := e3.wb_right
  obtain ⟨c4, k4, e4, hk4, hw4, o31, fr4, hm4, hrr4, hrm4, ho4⟩ : runsEq P W (block [.copyN 170031 90004]) c3 1 c4,
    WordsBounded W c4 ∧
      c4.nreg 170031 = c3.nreg 90004 ∧ keeps c4 c3 [170031] ∧
      c4.nmem = c3.nmem ∧ sameRest c4 c3 := by
    exec_block
    grind
  have hA4 : c4.nreg ALLOC = c3.nreg ALLOC := by grind
  refine ⟨c4, k1 + (k2 + (k3 + k4)), e1 ;; e2 ;; e3 ;; e4, by omega, hw4,
    by omega,
    by omega,
    ⟨N', by rwa [o31, hm4, hA4], hc'⟩,
    fun a ha => by rwd [hm4, fr3m, mem2 a ha],
    fun a ha => by rwd [hrm4, fr3rm, hrm2, hrm1],
    by grind, fun r h1 h2 h3 h4 => ?_,
    by grind⟩
  rw [fr4 r h3, fr3r r h1 h4, auto fr2 r, fr1 r h2 h4]
