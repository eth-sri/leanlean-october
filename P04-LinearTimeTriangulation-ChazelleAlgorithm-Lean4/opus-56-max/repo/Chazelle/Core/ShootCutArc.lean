module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutFirst2

/-!
# WP-G, part 31: the pieces tile the subarc

`ArcOK s e ps`: the pieces `ps` start at `s`, end at a position with the key of `e`, are
consecutive, satisfy the tiling conjunct of `CutterOK` (the end of every piece but the last lies
strictly inside the cyclic interval from its start to `e`), and form a path of increasing
unwrapped keys from `k_s` to `k_s + len (k_s, k_e)` (`KPath`, for the shooter).

* `arcOK_single`: the single piece `[s, e]`;
* `arcOK_general`: the first piece, a path of walk vertices (the main loop) and the last piece.
-/

namespace Chazelle.Core

@[expose] public section

open Chazelle.Chain (sideInArc)

namespace ShootCut

variable {x y s e : WPos} {ps loop fin : List Pc} {N h γ U₀ F : ℕ} {p pc p₁ : Pc} {P : Polygon}
  {m₀ : ℕ → ℕ}

/-- The list of pieces goes from `x` to `y` (consecutively). -/
theorem Chained.get (h : Chained x ps y) :
    ∀ i hi, (ps[i]'(by omega)).e = (ps[i + 1]'hi).s := by
  induction ps generalizing x with
  | nil => grind
  | cons p ps ih =>
    intro i hi
    obtain ⟨_, h2⟩ := h
    cases i with
    | zero =>
      cases ps with
      | nil => grind
      | cons q qs =>
        grind [Chained]
    | succ i =>
      grind

theorem Chained.append' : ∀ {x y z : WPos} {ps qs : List Pc}, Chained x ps y → Chained y qs z →
    Chained x (ps ++ qs) z
  | _, _, _, [], _, h, hq => by grind [Chained]
  | _, _, _, _ :: _, _, ⟨h1, h2⟩, hq => ⟨h1, Chained.append' h2 hq⟩

theorem Chained.last : ∀ {x y : WPos} {ps : List Pc}, Chained x ps y → (hne : ps ≠ []) →
    (ps.getLast hne).e = y
  | _, _, [], _, hne => absurd rfl hne
  | _, _, [_], ⟨_, h2⟩, _ => h2
  | _, _, _ :: q :: qs, ⟨_, h2⟩, _ => by
      exact Chained.last h2 (List.cons_ne_nil q qs)

theorem upath_chained {n : ℕ} : ∀ {u : ℕ} {ps : List Pc} {u' : ℕ}, UPath n u ps u' →
    Chained ⟨u % n, 0⟩ ps ⟨u' % n, 0⟩
  | _, [], _, h => by subst h; rfl
  | _, _ :: _, _, ⟨h1, _, _, h3, h4⟩ => ⟨h1, by rw [h3]; exact upath_chained h4⟩

variable (C : Chain) (Q : Polygon)

/-- **The pieces tile the subarc** from `s` to `e`. -/
structure ArcOK (s e : WPos) (ps : List Pc) : Prop where
  ne : ps ≠ []
  hs : (ps.head ne).s = s
  he : C.model.key Q (ps.getLast ne).e = C.model.key Q e
  ch : ∀ i (hi : i + 1 < ps.length), (ps[i]'(by omega)).e = (ps[i + 1]'hi).s
  e6 : ∀ i (hi : i + 1 < ps.length), sideInArc (C.model.key Q (ps[i]'(by omega)).s)
    (C.model.key Q e) (C.model.key Q (ps[i]'(by omega)).e)
  kp : KPath C.model Q ((2 * C.m + 7 : ℕ) : ℝ) (C.model.key Q s) ps
    (C.model.key Q s + len ((2 * C.m + 7 : ℕ) : ℝ) (C.model.key Q s)
      (C.model.key Q e))
  ends : ∀ pc ∈ ps, (pc.s = s ∨ pc.s.hgt = 0) ∧ (pc.e = e ∨ pc.e.hgt = 0)

variable {C Q}

theorem key_range (hx : C.model.ProperPos Q N x)
    (h1 : x.edge < 2 * C.m + 7) :
    0 ≤ C.model.key Q x ∧ C.model.key Q x < ((2 * C.m + 7 : ℕ)) := by
  have := key_bounds hx
  have e : x.edge + 1 ≤ ((2 * C.m + 7 : ℕ) : ℝ) := by exact_mod_cast h1
  grind

theorem T_unw (k k' : ℝ) (n : ℝ) : ∃ j : ℤ, k + len n k k' = k' + j * n := by
  unfold len
  split_ifs
  · exact ⟨0, by ring⟩
  · exact ⟨1, by grind⟩

/-- **A single piece** `[s, e]`. -/
theorem arcOK_single (hs : C.model.ProperPos Q N s)
    (he : C.model.ProperPos Q N e) (hs1 : s.edge < 2 * C.m + 7)
    (he1 : e.edge < 2 * C.m + 7) (hps : p.s = s) (hpe : p.e = e) :
    ArcOK C Q s e [p] := by
  refine ⟨by simp, hps, by grind, by grind, by grind, ?_,
    fun pc hpc => ?_⟩
  swap
  · grind
  have hl := len_pos ((2 * C.m + 7 : ℕ)) (C.model.key Q s) (C.model.key Q e)
    (key_range hs hs1).2 (key_range he he1).1
  refine ⟨⟨0, by grind⟩, C.model.key Q s + len ((2 * C.m + 7 : ℕ))
    (C.model.key Q s) (C.model.key Q e), by linarith, by rw [hpe]; exact T_unw _ _ _,
    rfl⟩

/-- The keys of a valid piece are keys of the walk. -/
theorem pcOK_keys (hp : PcOK P C m₀ h γ pc) :
    (0 ≤ C.model.key P.sheared pc.s ∧
      C.model.key P.sheared pc.s < ((2 * C.m + 7 : ℕ))) ∧
    (0 ≤ C.model.key P.sheared pc.e ∧
      C.model.key P.sheared pc.e < ((2 * C.m + 7 : ℕ))) :=
  ⟨key_range hp.1 hp.2.2.1, key_range hp.2.1 hp.2.2.2.1⟩

/-- The pieces of a path of walk vertices start and end at walk vertices. -/
theorem UPath.ends {n : ℕ} : ∀ {u : ℕ} {ps : List Pc} {u' : ℕ}, UPath n u ps u' →
    ∀ pc ∈ ps, pc.s.hgt = 0 ∧ pc.e.hgt = 0
  | _, [], _, _, _, h => by grind
  | _, _ :: _, _, ⟨h1, _, _, h2, h3⟩, pc, hpc => by
    rcases List.mem_cons.1 hpc with rfl | hpc
    · grind
    · exact UPath.ends h3 pc hpc

/-- **The general case**: the first piece to the walk vertex of `U₀`, the main loop from `U₀`
to `F`, and the last piece from the vertex of `F` to `e` (if `F < T`). -/
theorem arcOK_general
    (hs : C.model.ProperPos P.sheared P.n s) (he : C.model.ProperPos P.sheared P.n e)
    (hs1 : s.edge < 2 * C.m + 7) (he1 : e.edge < 2 * C.m + 7)
 (hp₁s : p₁.s = s) (hp₁e : p₁.e = ⟨U₀ % (2 * C.m + 7), 0⟩)
    (hks : C.model.key P.sheared s < U₀) (hloop : UPath (2 * C.m + 7) U₀ loop F)
    (hfin : (fin = [pVE (F % (2 * C.m + 7)) e] ∧ F < C.model.key P.sheared s +
        len ((2 * C.m + 7 : ℕ)) (C.model.key P.sheared s) (C.model.key P.sheared e)) ∨
      (fin = [] ∧ F = C.model.key P.sheared s +
        len ((2 * C.m + 7 : ℕ)) (C.model.key P.sheared s) (C.model.key P.sheared e)))
    (hok : ∀ pc ∈ p₁ :: (loop ++ fin), PcOK P C m₀ h γ pc) :
    ArcOK C P.sheared s e (p₁ :: (loop ++ fin)) := by
  set_n
  set M := C.model
  set Q := P.sheared
  set ks := M.key Q s
  set ke := M.key Q e
  set T := ks + len n ks ke with hT
  have kS := key_range hs hs1
  have kE := key_range he he1
  have hTle : T ≤ ks + n := by
    grind [len]
  have hTu := T_unw ks ke n
  -- the whole path of keys
  have hkU : ∀ u : ℕ, ∃ j : ℤ, u = M.key Q ⟨u % n, 0⟩ + j * n := fun u => by
    refine ⟨((u / n : ℕ)), ?_⟩
    rw [key_hgt0, Int.cast_natCast]
    have := Nat.mod_add_div u n
    have e : ((u % n : ℕ)) + ((u / n : ℕ)) * n = (u : ℝ) := by
      exact_mod_cast (by grind)
    linarith
  have hkp : KPath M Q n ks (p₁ :: (loop ++ fin)) T :=
    ⟨⟨0, by grind⟩, U₀, hks, by rw [hp₁e]; exact hkU U₀,
      (kpath_of_upath hloop).append fin (by
      rcases hfin with ⟨rfl, hlt⟩ | ⟨rfl, heq⟩
      · exact ⟨hkU F, T, hlt, hTu, rfl⟩
      · exact heq)⟩
  have hne : p₁ :: (loop ++ fin) ≠ [] := List.cons_ne_nil _ _
  -- the last key is the key of `e`
  have hlast : M.key Q ((p₁ :: (loop ++ fin)).getLast hne).e = ke := by
    obtain ⟨j, hj⟩ := KPath.last hkp hne
    obtain ⟨j', hj'⟩ := hTu
    exact auto key_eq_of_unw _ ((pcOK_keys (hok _ (List.getLast_mem hne))).2) kE (i := j) (j := j')
  -- consecutive
  refine ⟨hne, hp₁s, hlast, Chained.get (show Chained s (p₁ :: (loop ++ fin)) ((p₁ :: (loop ++ fin)).getLast hne).e by
      have hc : ∃ y, Chained s (p₁ :: (loop ++ fin)) y := by
        have hl := upath_chained hloop
        rcases hfin with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨e, hp₁s, by grind [Chained, pVE, Chained.append']⟩
        · exact ⟨_, hp₁s, by rw [hp₁e, List.append_nil]; omega⟩
      grind [Chained.last]), fun i hi => ?_, hkp, ?_⟩
  swap
  · grind [UPath.ends, pVE]
  have := auto e6_of_kpath _ hkp (by linarith) (fun pc hpc => pcOK_keys (hok pc hpc)) hne i
  grind
