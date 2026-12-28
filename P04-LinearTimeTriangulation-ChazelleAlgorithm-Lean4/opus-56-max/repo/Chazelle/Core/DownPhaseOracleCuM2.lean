module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleCuM
public import Chazelle.Core.ShootCutKey
public import Chazelle.Core.ShootCutGen

/-!
# WP-M (E7-B, part 14): the pieces of the chain cutter along a stretch

The chain cutter answers a chain arc `[sa, ea]` with pieces whose ends go through increasing keys
from `sa` to `ea` (`chain_mono`, from the tiling conjunct of `CutterOK`).  Translated along the
stretch (`trPc`), the pieces form a path of unwrapped keys of the interior walk (`KPath`,
`slot_kpath`), from `e₁ + off - g₀ + key sa` to `e₁ + off - g₀ + key ea` when the stretch starts at
the interior vertex `u₀ = (e₁ + off) mod n`.

* `kpath_of_idx`: a path of unwrapped keys from facts indexed by the pieces.
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open ShootCut (Pc KPath)

/-! ## Paths of unwrapped keys from indexed facts -/

variable {Q P : Polygon} {ps : List Pc} {sa ea x : WPos} {m m' : ℕ → ℕ}
  {E E' Hγ u₀ g₀ ℓ e₁ off : ℕ} {pc : Pc} {C : Chain}

/-- **A path of unwrapped keys** from facts indexed by the pieces. -/
theorem kpath_of_idx {M : Model} {Q : Polygon} {n : ℝ} :
    ∀ (ps : List Pc) (Vs Ve : ℕ → ℝ), ps ≠ [] →
      (∀ i (hi : i < ps.length), (∃ k : ℤ, Vs i = M.key Q (ps[i]'hi).s + k * n) ∧
        (∃ k : ℤ, Ve i = M.key Q (ps[i]'hi).e + k * n) ∧ Vs i < Ve i) →
      (∀ i, i + 1 < ps.length → Vs (i + 1) = Ve i) →
      KPath M Q n (Vs 0) ps (Ve (ps.length - 1))
  | [], _, _, hne, _, _ => absurd rfl hne
  | [pc], Vs, Ve, _, h, _ => by
    grind [KPath]
  | pc :: q :: qs, Vs, Ve, _, h, hc => by
    obtain ⟨h1, h2, h3⟩ := h 0 (by simp)
    refine ⟨h1, Ve 0, h3, h2, ?_⟩
    have ih := auto kpath_of_idx (q :: qs) (fun i => Vs (i + 1)) (fun i => Ve (i + 1))
      (List.cons_ne_nil q qs) fun i hi => auto h (i + 1)
    grind

/-! ## The chain pieces go through increasing keys -/

/-- **The keys of the chain pieces increase** from the start of the arc to its end. -/
theorem chain_mono {K : WPos → ℝ} (hne : ps ≠ [])
    (hlt : K sa < K ea) (h0 : K (ps[0]'(List.length_pos_iff.2 hne)).s = K sa)
    (hl : K (ps[ps.length - 1]'(by grind)).e = K ea)
    (hc : ∀ i (hi : i + 1 < ps.length), K (ps[i]'(by omega)).e = K (ps[i + 1]'hi).s)
    (ht : ∀ i (hi : i + 1 < ps.length), sideInArc (K (ps[i]'(by omega)).s) (K ea)
      (K (ps[i]'(by omega)).e)) :
    ∀ i (hi : i < ps.length), K sa ≤ K (ps[i]'hi).s ∧ K (ps[i]'hi).s < K (ps[i]'hi).e ∧
      K (ps[i]'hi).e ≤ K ea := by
  have hs : ∀ i (hi : i < ps.length), K sa ≤ K (ps[i]'hi).s ∧ K (ps[i]'hi).s < K ea := by
    intro i
    induction i with
    | zero => grind
    | succ i ih =>
      grind [sideInArc]
  grind [sideInArc]

/-! ## Pieces in memory -/

/-- **The piece `i` of the list at `L`** in the memory `m` (the descriptor and normal-form
handles in the fields `entry` and `x0`). -/
def rdPc (m : ℕ → ℕ) (L i : ℕ) : Pc :=
  ⟨⟨m (L + 1 + 7 * i), m (L + 1 + 7 * i + 1)⟩, ⟨m (L + 1 + 7 * i + 2), m (L + 1 + 7 * i + 3)⟩,
    m (L + 1 + 7 * i + 4), m (L + 1 + 7 * i + 5), m (L + 1 + 7 * i + 6), 0, 0⟩

/-- **The translation of a piece** along a stretch. -/
def trPc (n u₀ g₀ : ℕ) (pc : Pc) : Pc :=
  { pc with s := trP n u₀ g₀ pc.s, e := trP n u₀ g₀ pc.e }

/-- **The facts `CutterOK` asks of one piece** in the model `M` (memory `m`, bound `E`,
granularity bound `Hγ`). -/
def PcV (P : Polygon) (M : Model) (m : ℕ → ℕ) (E Hγ : ℕ) (pc : Pc) : Prop :=
  M.ProperPos P.sheared P.n pc.s ∧ M.ProperPos P.sheared P.n pc.e ∧ pc.s.edge < M.W.n ∧
    pc.e.edge < M.W.n ∧ pc.kind ≤ 1 ∧
    (pc.kind = 0 → M.arcWt (M.key P.sheared pc.s) (M.key P.sheared pc.e) ≤ 1) ∧
    (pc.kind = 1 → ChainWF P E m pc.entry ∧ ∃ Hs Cα N, ChainDescAt m pc.entry P.sheared Hs Cα ∧
      NFWithin m pc.x0 E N ∧ (∃ γ', γ' ≤ Hγ ∧ IsCanonicalNF Cα.model P.sheared N γ' 4) ∧
      M.arcSet (M.key P.sheared pc.s) (M.key P.sheared pc.e) = Cα.set ∧
      M.arcWt (M.key P.sheared pc.s) (M.key P.sheared pc.e) = Cα.m ∧
      PieceWalk M Cα pc.s pc.e ∧ Cα.P = P.sheared ∧
      ((∀ d, d ≤ Cα.m → M.W.vtx ((pc.s.edge + d) % M.W.n) = Cα.vertex d) ∨
        (∀ d, d ≤ Cα.m → M.W.vtx ((pc.s.edge + d) % M.W.n) = Cα.vertex (Cα.m - d))))

/-- **The facts of a piece survive** memory changes at or above their bound. -/
theorem PcV.keep {M : Model}
    (h : PcV P M m E Hγ pc) (he : sameBelow E m' m) (hE : E ≤ E') :
    PcV P M m' E' Hγ pc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun hk => ?_⟩
  obtain ⟨hwf, Hs, Cα, N, hCD, hNF, hrest⟩ := h7 hk
  obtain ⟨hlen, hHwf, hEb, hs⟩ := hwf.2 Hs Cα hCD
  have hb5 := hwf.1
  refine ⟨?_, Hs, Cα, N, auto ShotList.chainDescAt_copy, (hNF.transport he).mono hE, hrest⟩
  refine ⟨by omega, fun H' C' hC' => ?_⟩
  have hH := NFLoc.hostAt_unique hC'.1 (ShotList.chainDescAt_copy hCD hEb he (by grind)).1
  grind [ChainDescAt]

/-- **A chain piece inside the stretch, translated, is a piece of the interior walk.** -/
theorem pcV_tr (S : Stretch P.sheared C u₀ g₀ ℓ)
 (hv : PcV P C.model m E Hγ pc)
    (hs0 : g₀ ≤ C.model.key P.sheared pc.s)
    (he1 : C.model.key P.sheared pc.e ≤ g₀ + ℓ)
    (hse : C.model.key P.sheared pc.s < C.model.key P.sheared pc.e) :
    PcV P P.sheared.interiorModel m E Hγ (trPc P.sheared.n u₀ g₀ pc) := by
  have_hQ_2
  obtain ⟨sP, eP, sE, eE, hk, h0, h1⟩ := hv
  obtain ⟨-, sPI, sEI, -⟩ := auto trP_spec S _ hs0 (hse.le.trans he1)
  obtain ⟨-, ePI, eEI, -⟩ := auto trP_spec S _ (hs0.trans hse.le)
  obtain ⟨hset⟩ := auto trP_arc S _ _ hs0 he1 hse
  refine ⟨by rwa [← hQ], by rwa [← hQ], by rwa [mi_n],
    by rwa [mi_n], hk, fun hk0 => ?_, fun hk1 => ?_⟩
  · grind [trPc]
  · obtain ⟨hwf, Hs, Cα, N, hCD, hNF, hcan, hcs, hcw, hpw, hCαP, hvl⟩ := h1 hk1
    obtain ⟨hpw', hvl'⟩ := auto trP_pieceWalk
    refine ⟨hwf, Hs, Cα, N, hCD, hNF, hcan, ?_, ?_, hpw', hCαP, hvl'⟩
    all_goals grind [trPc]

section
variable (S : Stretch Q C u₀ g₀ ℓ) (hu₀ : u₀ = (e₁ + off) % Q.n)
include S hu₀

/-- **The unwrapped interior key** of a translated position. -/
theorem trP_cong
    (hx : C.model.ProperPos Q Q.n x)
    (hk0 : g₀ ≤ C.model.key Q x) (hk1 : C.model.key Q x ≤ g₀ + ℓ) :
    ∃ k : ℤ, e₁ + off - g₀ + C.model.key Q x =
      Q.interiorModel.key Q (trP Q.n u₀ g₀ x) + k * Q.n := by
  obtain ⟨hg1, -⟩ := auto str_edge
  rw [auto trP_key, key_eq, hu₀, Nat.mod_add_mod]
  set a := e₁ + off + (x.edge - g₀) with ha
  refine ⟨((a / Q.n : ℕ)), ?_⟩
  have e2 : ((a % Q.n : ℕ)) + Q.n * ((a / Q.n : ℕ) : ℝ) = a := by exact_mod_cast (Nat.mod_add_div a Q.n)
  have e3 : (a : ℝ) = e₁ + off + x.edge - g₀ := by
    rw [ha]; push_cast [Nat.cast_sub hg1]; ring
  simp only [Int.cast_natCast]
  linarith

/-- A default piece. -/
def pc0 : Pc := ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0, 0, 0⟩

/-- **The translated pieces of one chain arc** form a path of unwrapped interior keys. -/
theorem slot_kpath
    (hne : ps ≠ [])
    (hlt : C.model.key Q sa < C.model.key Q ea)
    (h0 : C.model.key Q (ps[0]'(List.length_pos_iff.2 hne)).s = C.model.key Q sa)
    (hl : C.model.key Q (ps[ps.length - 1]'(by
      grind)).e = C.model.key Q ea)
    (hc : ∀ i (hi : i + 1 < ps.length), C.model.key Q (ps[i]'(by omega)).e =
      C.model.key Q (ps[i + 1]'hi).s)
    (ht : ∀ i (hi : i + 1 < ps.length), sideInArc (C.model.key Q (ps[i]'(by omega)).s)
      (C.model.key Q ea) (C.model.key Q (ps[i]'(by omega)).e))
    (hpp : ∀ pc ∈ ps, C.model.ProperPos Q Q.n pc.s ∧ C.model.ProperPos Q Q.n pc.e)
    (hsa : (g₀ : ℝ) ≤ C.model.key Q sa) (hea : C.model.key Q ea ≤ g₀ + ℓ) :
    KPath Q.interiorModel Q Q.n ((e₁ : ℝ) + off - g₀ + C.model.key Q sa)
      (ps.map (trPc Q.n u₀ g₀)) ((e₁ : ℝ) + off - g₀ + C.model.key Q ea) := by
  have key := auto kpath_of_idx
    (ps.map (trPc Q.n u₀ g₀))
    (fun i => e₁ + off - g₀ + C.model.key Q (ps.getD i pc0).s)
    (fun i => e₁ + off - g₀ + C.model.key Q (ps.getD i pc0).e) (by simpa using hne)
    fun i hi => by
      rw [List.length_map _] at hi
      simp only [List.getElem_map, show ps.getD i pc0 = ps[i]'hi by grind]
      obtain ⟨m1, m2, m3⟩ := (chain_mono hne hlt h0 hl hc ht) i hi
      have hp := hpp _ (List.getElem_mem hi)
      exact ⟨auto trP_cong S hu₀ hp.1 (hsa.trans m1),
        auto trP_cong S hu₀ hp.2 _ (m3.trans hea), by linarith⟩
  grind
