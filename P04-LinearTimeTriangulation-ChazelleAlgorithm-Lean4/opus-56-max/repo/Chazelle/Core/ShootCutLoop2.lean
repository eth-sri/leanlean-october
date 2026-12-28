module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutLoop

/-!
# WP-G, part 23: the main loop on the RAM

`LoopI`: the invariant of the main loop.  The current walk vertex `c` (register `150040`) has the
unwrapped position `U = Uof U₀ n c` (`n = 2m + 7`) with `U₀ ≤ U ≤ F`, the loop flag is `[U < F]`,
the pieces handed to `emit` since `U₀` form a path from `U₀` to `U` (`UPath`) of valid pieces,
and their number plus `G` times the potential is at most `G μ₀` (`G = 2 (log₂ γ + 1)`).

`loopBody_exec`: one iteration keeps the invariant and lowers the potential;
`mainLoop_exec`: the loop ends at `U = F`.
-/

namespace Chazelle.Core.ShootCut

open Machine Programs SignK

@[expose] public section

variable {U₀ n c U' F K MD mode μ₀ : ℕ} {emit : Stmt} {I : List Pc → Config → Prop}
  {ps₀ : List Pc} {s e : WPos}

section
variable (hn : 0 < n)
include hn

theorem Uof_mod (hc : c < n) : Uof U₀ n c % n = c := by
  unfold Uof
  have ha := Nat.mod_lt U₀ hn
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases h : c + n - U₀ % n < n
  · rw [Nat.mod_eq_of_lt h, show U₀ % n + (c + n - U₀ % n) = c + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hc]
  · rw [Nat.mod_eq_sub_mod (show n ≤ c + n - U₀ % n by omega),
      Nat.mod_eq_of_lt (show c + n - U₀ % n - n < n by omega),
      Nat.mod_eq_of_lt (show U₀ % n + (c + n - U₀ % n - n) < n by omega)]
    omega

theorem Uof_lt : Uof U₀ n c < U₀ + n := by
  unfold Uof; have := Nat.mod_lt (c + n - U₀ % n) hn; omega

end

/-- The static facts of the main loop: the first and the final unwrapped positions are less
than a lap apart, the final vertex lies on the double boundary below the top, and every stretch
of the double boundary between them is at most `γ` long. -/
structure LStat (C : Chain) (U₀ F γ : ℕ) : Prop where
  hU₀F : U₀ ≤ F
  hUF : F < U₀ + (2 * C.m + 7)
  hF6 : 6 ≤ F % (2 * C.m + 7)
  hF5 : F % (2 * C.m + 7) ≤ 2 * C.m + 5
  hΓ : ∀ v L, U₀ ≤ v → v + L ≤ F → 6 ≤ v % (2 * C.m + 7) → v % (2 * C.m + 7) + L ≤ 2 * C.m + 6 →
    L ≤ γ

/-- **The invariant of the main loop.** -/
def LoopI (P : Polygon) (C : Chain) (H : Host) (Hh MD h γ mode : ℕ) (s e : WPos)
    (m₀ : ℕ → ℕ) (A₀ W : ℕ) (I : List Pc → Config → Prop) (ps₀ : List Pc) (U₀ F μ₀ : ℕ)
    (dI d : Config) : Prop :=
  WordsBounded W d ∧ CoreRegs P C H Hh MD h γ mode s e m₀ d ∧
    sameBelow A₀ d.nmem m₀ ∧
    (agreesOn r d dI, 150000 ≤ r → r < 150044 → r ≠ 150040 → r ≠ 150042) ∧
    6 ≤ d.nreg 150040 ∧ d.nreg 150040 ≤ 2 * C.m + 6 ∧
    Uof U₀ (2 * C.m + 7) (d.nreg 150040) ≤ F ∧
    d.nreg 150042 = (if Uof U₀ (2 * C.m + 7) (d.nreg 150040) < F then 1 else 0) ∧
    ∃ ps', UPath (2 * C.m + 7) U₀ ps' (Uof U₀ (2 * C.m + 7) (d.nreg 150040)) ∧
      I (ps₀ ++ ps') d ∧ (∀ pc ∈ ps', PcOK P C m₀ h γ pc) ∧
      ps'.length + 2 * (Nat.log 2 γ + 1) *
        mu C P.sheared.n H F (Uof U₀ (2 * C.m + 7) (d.nreg 150040)) ≤
        2 * (Nat.log 2 γ + 1) * μ₀

variable {O : OracleIface} {P : Polygon} {C : Chain} {H : Host} {Hh h γ : ℕ} {m₀ : ℕ → ℕ}
  {A₀ W : ℕ}

/-- The flag after a step to the unwrapped position `U'`. -/
theorem flag_of (hn : 0 < n) (hU' : U' ≤ F) (hF : F < U' + n) :
    (if U' % n = F % n then 0 else 1) = (if U' < F then 1 else 0) := by
  by_cases h : U' < F
  · rw [ite_eq_right (auto resid_gap).1, ite_eq_left h]
  grind

section
variable (S : SEnv O P C H Hh h γ m₀ A₀ W) (hE : EmitOK P W emit A₀ (PcOK P C m₀ h γ) I K)
  (L : LStat C U₀ F γ) (dI : Config) (h41 : dI.nreg 150041 = F % (2 * C.m + 7)) (d : Config)
  (hL : LoopI P C H Hh MD h γ mode s e m₀ A₀ W I ps₀ U₀ F μ₀ dI d)
include S hE L h41 hL

/-- **One iteration of the main loop.** -/
theorem loopBody_exec
    (ht : d.nreg 150090 < d.nreg 150042) :
    ∃ d' k, Exec P W (.ifLtN 150040 150032 (cStep emit) (uStep emit) ;; setFlag) d d' k ∧
      LoopI P C H Hh MD h γ mode s e m₀ A₀ W I ps₀ U₀ F μ₀ dI d' ∧
      k ≤ (2 * K + 90) * (Nat.log 2 γ + 1) + 1700 ∧
      mu C P.sheared.n H F (Uof U₀ (2 * C.m + 7) (d'.nreg 150040)) <
        mu C P.sheared.n H F (Uof U₀ (2 * C.m + 7) (d.nreg 150040)) := by
  obtain ⟨hw, R, hm, hkI, h6, h2m, hUF', h42, ps', hpath, hI, hok⟩ := hL
  set_n
  have hn0 : 0 < n := by omega
  set c := d.nreg 150040 with hc
  set U := Uof U₀ n c with hUdef
  have hU0 : U₀ ≤ U := by grind
  have hmod : U % n = c := Uof_mod hn0 (by omega)
  have hFU := L.hUF
  have hFn : F < U + n := by omega
  obtain ⟨hne, hgap⟩ := resid_gap hn0 (by grind) hFn
  rw [hmod] at hne hgap
  have hf41 : d.nreg 150041 = F % n := by grind
  have hF6 := L.hF6
  have hF5 := L.hF5
  set f := F % n with hfdef
  have hW1 : 1 ≤ W := by have := S.hW; grind
  by_cases hc2 : d.nreg 150040 < d.nreg 150032
  · -- a step on the double boundary
    have hc' : c < 2 * C.m + 6 := by rw [R.h32] at hc2; omega
    have hlimF : U + limOf C c f ≤ F := by
      grind [limOf]
    have hlimγ := L.hΓ U _ hU0 hlimF (by grind)
      (by grind [limOf])
    obtain ⟨d₁, k₁, Lc, ps'', ex₁, hk₁, post⟩ := cStep_exec S (hE.mono fun pc hp => hp.1) d hw R hm hc.symm hf41 h6 hc' hF5 hne hlimγ hI
    have hLlim := post.Llim
    have hL1 := post.L1
    have hcL : c + Lc ≤ 2 * C.m + 6 := by
      grind [limOf]
    obtain ⟨d₂, k₂, ex₂, hk₂, o42, r₂, m₂⟩ := setFlag_exec (P := P) d₁ post.wb hW1
    have a40 : d₂.nreg 150040 = c + Lc := by rwd [r₂, post.r40]
    have hmod' : (U + Lc) % n = c + Lc := by
      have := mod_shift (x := c + Lc) hmod (by omega) (by omega)
      grind
    have hU' : Uof U₀ (2 * C.m + 7) (d₂.nreg 150040) = U + Lc := by
        rwd [a40, ← hmod', Uof_eq]
    have hkeep : agreesOn r d₂ d, 150000 ≤ r → r < 150044 → r ≠ 150040 → r ≠ 150042 := fun r h1 h2 h3 h4 => by
      rw [r₂ r h4, auto post.keep r]
    have hμ : mu C P.sheared.n H F (U + Lc) < mu C P.sheared.n H F U := by
      refine mu_lt (by omega) (by omega) ?_
      rcases post.brk with hb | hb | ⟨-, hb⟩
      all_goals grind [BrkRes, limOf, BrkU]
    have hpath' : UPath n U₀ (ps' ++ ps'') (U + Lc) := by
      have := chained_upath post.ch (fun pc hp => (post.pv pc hp).2) (by omega) U hmod
      rw [show U + (c + Lc - c) = U + Lc by omega] at this
      exact hpath.append ps'' this
    refine ⟨d₂, k₁ + 1 + k₂, .ifLtN_true hc2 ex₁ ;; ex₂, ⟨ex₂.wb_right,
      R.of_frame' hkeep (by rwd [r₂]; exact post.k90)
        (by rwd [r₂]; exact post.k91) (by rwd [r₂]; exact post.k92)
        (by rwd [r₂]; exact post.k93) (by rwd [r₂]; exact post.k96),
      fun a ha => by rw [m₂]; exact post.mem a ha,
      by grind,
      by omega, by omega, by omega, ?_,
      ps' ++ ps'', by grind,
      hE.stable _ _ _ (by rw [← List.append_assoc]; exact post.hI) (auto exec_frameB),
      fun pc hp => by
        rcases List.mem_append.1 hp with hp | hp
        · grind
        · exact (post.pv pc hp).1, ?_⟩, by grind⟩
    · rwd [o42, hU', post.r40, post.keep, hf41, ← hmod']
      exact auto flag_of
    · rw [hU', List.length_append]
      have hlen := post.len
      have hlog : Nat.log 2 Lc ≤ Nat.log 2 γ := auto Nat.log_mono_right
      have e1 : 2 * (Nat.log 2 γ + 1) * mu C P.sheared.n H F (U + Lc) + 2 * (Nat.log 2 γ + 1) ≤
          2 * (Nat.log 2 γ + 1) * mu C P.sheared.n H F U := by
        exact Nat.mul_le_mul_left (2 * (Nat.log 2 γ + 1)) (show
            mu C P.sheared.n H F (U + Lc) + 1 ≤ mu C P.sheared.n H F U by omega)
      omega
  · -- through the uncounted block
    have hc' : c = 2 * C.m + 6 := by rw [R.h32] at hc2; omega
    obtain ⟨d₁, k₁, ex₁, hk₁, hI₁, o40, kp, mem₁⟩ := uStep_exec hE
      d hw R.h32 R.chain.h96 hI (uPc_ok P C m₀ h γ)
    obtain ⟨d₂, k₂, ex₂, hk₂, o42, r₂⟩ := setFlag_exec (P := P) d₁ ex₁.wb_right hW1
    have hmod' : (U + 7) % n = 6 := by
      rw [auto add_mod_split, hmod, auto ite_eq_right]; omega
    have hF7 : U + 7 ≤ F := by
      grind
    have a40 : d₂.nreg 150040 = 6 := by grind
    have hU₀ : Uof U₀ n (d₂.nreg 150040) = U + 7 := by
      rwd [a40, ← hmod', Uof_eq]
    have hU' : Uof U₀ (2 * C.m + 7) (d₂.nreg 150040) = U + 7 := hU₀
    have kk : agreesOn r d₂ d, 150089 ≤ r → r < 150100 := by grind
    have hμ : mu C P.sheared.n H F (U + 7) < mu C P.sheared.n H F U := by
      refine mu_lt (by omega) hF7 (Or.inl ?_)
      grind [BrkRes, BrkU]
    have hKc : 2 * K + 90 ≤ (2 * K + 90) * (Nat.log 2 γ + 1) :=
      by grind
    have hpath' : UPath n U₀ (ps' ++ [uPc C.m]) (U + 7) :=
      hpath.append [uPc C.m] (by grind [uPc, UPath])
    refine ⟨d₂, k₁ + 2 + k₂, .ifLtN_false hc2 ex₁ ;; ex₂, ⟨ex₂.wb_right,
      auto R.of_frame' _ _
        (by rwd [kk]; exact R.chain.h91)
        (by rwd [kk]; exact R.h92)
        (by rwd [kk]; exact R.chain.h93)
        (by rwd [kk]; exact R.chain.h96),
      fun a ha => by grind,
      by grind,
      by omega, by omega, by omega, ?_,
      ps' ++ [uPc C.m], by grind,
      auto hE.stable _ _ _ _ (auto exec_frameB),
      fun pc hp => by
        rcases List.mem_append.1 hp with hp | hp
        · grind
        · simp only [List.mem_singleton] at hp; rw [hp]; exact uPc_ok P C m₀ h γ, ?_⟩,
      by grind⟩
    · rw [o42, hU', o40, auto kp _ (auto Or.inl), hf41, ← hmod']
      exact auto flag_of
    · rw [hU', List.length_append]
      have e1 : 2 * (Nat.log 2 γ + 1) * mu C P.sheared.n H F (U + 7) + 2 * (Nat.log 2 γ + 1) ≤
          2 * (Nat.log 2 γ + 1) * mu C P.sheared.n H F U := by
        exact Nat.mul_le_mul_left (2 * (Nat.log 2 γ + 1)) (show
            mu C P.sheared.n H F (U + 7) + 1 ≤ mu C P.sheared.n H F U by omega)
      grind

/-- **The main loop**, from the first walk vertex (unwrapped `U₀`) to the final one (`F`). -/
theorem mainLoop_exec :
    ∃ d' k, Exec P W (mainLoop emit) d d' k ∧
      LoopI P C H Hh MD h γ mode s e m₀ A₀ W I ps₀ U₀ F μ₀ dI d' ∧
      Uof U₀ (2 * C.m + 7) (d'.nreg 150040) = F ∧
      k ≤ ((2 * K + 90) * (Nat.log 2 γ + 1) + 1702) *
        mu C P.sheared.n H F (Uof U₀ (2 * C.m + 7) (d.nreg 150040)) + 2 := by
  obtain ⟨d', k, ex, hL', hx, hk⟩ := Exec.whileLtN_bounded
    (LoopI P C H Hh MD h γ mode s e m₀ A₀ W I ps₀ U₀ F μ₀ dI)
    (fun d => mu C P.sheared.n H F (Uof U₀ (2 * C.m + 7) (d.nreg 150040)))
    ((2 * K + 90) * (Nat.log 2 γ + 1) + 1700) (fun d hd => hd.1)
    (loopBody_exec S hE L dI h41) hL
  refine ⟨d', k, ex, hL', ?_, hk⟩
  obtain ⟨-, R', -, -, -, -, hUF, h42, -⟩ := hL'
  rw [R'.h90, h42] at hx
  grind
