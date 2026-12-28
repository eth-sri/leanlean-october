module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFComplete

/-!
# WP-E, the search: completeness (part 2)

The region faced just after a walk vertex (`faced_after`), and walk offsets inside a piece
(`unwrap_off`, `off_sideInArc`, `closed_offset`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc)
open DownHost

variable {p n s k m PR γ' d0 g g' L dX σb po : ℕ} {t ai bi aj bj σ T tq : ℝ}

/-- **The region faced just after a walk vertex.** -/
theorem faced_after {M : Model} (hGM : M.GoodModel) {Q : Polygon} {F : Set (Set Point)}
    (hF : M.ChordFamily Q F) (hp : p < M.W.n) :
    ∃ U ∈ M.regions F, ∀ᶠ ε in 𝓝[>] 0, M.Faces p ε U := by
  obtain ⟨t', ⟨ht0, ht1⟩, hfree⟩ := (walkAx_of_goodModel hGM).exists_after hF.2.1 hF.1 hp one_pos
  set x := p + t' / 2 with hx
  have hx0 : 0 < x := by grind
  obtain ⟨U, hU, l, r, harc, hin⟩ := auto WalkEmbed.exists_arc_around
  refine ⟨U, hU, ?_⟩
  -- the ends of the arc are not in `(p, p + t']`
  have hconst : ∀ z : ℝ, p < z → z ≤ p + t' → sideInArc l r z := by
    grind [sideInArc, Model.IsArc]
  filter_upwards [Ioo_mem_nhdsGT ht0] with ε hε
  exact auto harc.2.2.2.2.2.2 p ε hp hε.1

/-- **Unwrapped offsets**: from the walk vertex `s`, the key `k` steps and `t` further on. -/
theorem unwrap_off (hs : s < n) (ht0 : 0 ≤ t) (hkn : k + t < n) :
    unwrapK n s ((((s + k) % n : ℕ)) + t) = s + k + t := by
  have hk : k < n := by
    have : (k : ℝ) < n := by linarith
    exact_mod_cast this
  unfold unwrapK
  by_cases h : s + k < n
  · rw [Nat.mod_eq_of_lt h, auto ite_eq_left]; grind
  · rw [show (s + k) % n = s + k - n by
        rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt], ite_eq_right (by
      have : ((s + k - n : ℕ)) = (s : ℝ) + k - n := by rwd [Nat.cast_sub]; grind
      grind), auto Nat.cast_sub]; grind

set_option hygiene false

local macro "have_hb_3" : tactic => `(tactic| (
    have hb : 0 ≤ (((s + m) % n : ℕ) : ℝ) ∧ (((s + m) % n : ℕ) : ℝ) < n :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast auto Nat.mod_lt⟩))

section
variable (hs : s < n) (hmn : m < n)
include hs hmn

/-- **A key strictly inside a piece's walk.** -/
theorem off_sideInArc (ht0 : 0 ≤ t)
    (h0 : 0 < k + t) (hm : k + t < m) :
    sideInArc s (((s + m) % n : ℕ)) ((((s + k) % n : ℕ)) + t) := by
  have hnR : (m : ℝ) < n := by exact_mod_cast hmn
  have he := unwrap_off (k := m) hs le_rfl (by linarith)
  have hy := unwrap_off hs ht0 (by linarith)
  have_hb_3
  grind [sideInArc, unwrapK]

/-- **A walk vertex in the closed key interval of a piece** is `d ≤ m` steps from its start. -/
theorem closed_offset (hm : 0 < m) (hp : p < n)
    (h : ClosedArc s (((s + m) % n : ℕ)) p) :
    ∃ d, d ≤ m ∧ (s + d) % n = p := by
  have hsR : (s : ℝ) < n := by exact_mod_cast hs
  have he := unwrap_off hs le_rfl (by exact_mod_cast hmn)
  simp only [add_zero] at he
  have_hb_3
  have hpb : 0 ≤ (p : ℝ) ∧ (p : ℝ) < n := ⟨Nat.cast_nonneg p, by exact_mod_cast hp⟩
  obtain ⟨h1, h2⟩ := (closedArc_unwrap (by grind) hb hpb (by
      intro h'
      have h'' : s = (s + m) % n := by exact_mod_cast h'
      by_cases hw : s + m < n
      · rw [Nat.mod_eq_of_lt hw] at h''; omega
      · rw [auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_of_lt] at h''; omega)).1 h
  rw [he] at h2
  -- the unwrapped vertex is `p` or `p + n`
  obtain ⟨Pn, hPn, hPm⟩ : ∃ Pn : ℕ, Pn = unwrapK n s p ∧ Pn % n = p := by
    unfold unwrapK
    split_ifs
    · exact ⟨p, rfl, Nat.mod_eq_of_lt hp⟩
    · exact_p
  rw [← hPn] at h1 h2
  have h1' : s ≤ Pn := by exact_mod_cast h1
  have h2' : Pn ≤ s + m := by exact_mod_cast (by grind : Pn ≤ ((s + m : ℕ) : ℝ))
  exact ⟨Pn - s, by grind⟩

end


/-! ## The descent's facts for a stretch of a kind-1 piece -/

variable {E : FEnv} {c₀ : Config}

/-- **The facts of a stretch holding the good vertex.** -/
theorem descGood_mk (hE : FGood E c₀) {reg : ℕ → Set Point}
    (hregs : E.M.NFRegs E.P.sheared E.N reg) (hch : (E.N.region E.r).chords ≠ [])
 (hAi : E.M.IsArc (E.N.F E.M E.P.sheared) (reg E.r) ai bi)
    (hAj : E.M.IsArc (E.N.F E.M E.P.sheared) (reg E.r) aj bj) (hij : ai ≠ aj)
 {Hs : Host} {Cα : Chain} {N : NF} (hK : K1Hyp E c₀ PR Hs Cα N γ')
 (hcnt : ∀ d, d < Cα.m → E.M.counted ((s + d) % E.M.W.n))
    (hsetD : ∀ x ∈ Cα.set, x ∉ E.M.D) (hinB : ∀ C : Chain, E.M = C.model → Cα.set ⊆ C.set)
    (hin : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t < 1 → 0 < (k : ℝ) + t → (k : ℝ) + t < Cα.m →
      sideInArc ai bi ((((s + k) % E.M.W.n : ℕ) : ℝ) + t))
 (hg : g = (s + d0) % E.M.W.n) (hd0L : d0 + L ≤ Cα.m)
    (hg' : g' + dX < 2 * Cα.m + 7) (hX0 : 0 < dX) (hXL : dX < L)
 (hσb : σb ≤ 1) (hdσ : dirOf σb = σ)
    (hgc : GoodCand E.M E.P.sheared (E.N.F E.M E.P.sheared) (reg E.r)
      ⟨(g + dX) % E.M.W.n, 0⟩ σ T)
    (hXA : E.M.W.SideAttach (chordOf (E.M.pos E.P.sheared ⟨(g + dX) % E.M.W.n, 0⟩) σ T)
      ((g + dX) % E.M.W.n) 0)
    (hOA : E.M.W.SideAttach (chordOf (E.M.pos E.P.sheared ⟨(g + dX) % E.M.W.n, 0⟩) σ T) po tq)
    (hne : E.M.W.sidePt ((g + dX) % E.M.W.n) 0 ≠ E.M.W.sidePt po tq)
    (hXi : ClosedArc ai bi ((((g + dX) % E.M.W.n : ℕ) : ℝ) + 0))
    (hXj : ClosedArc aj bj ((po : ℝ) + tq))
    (hcount : CountOK E.M (E.N.F E.M E.P.sheared) (reg E.r)
      ((((g + dX) % E.M.W.n : ℕ) : ℝ) + 0) ((po : ℝ) + tq)) :
    ∃ regα Tα, DescGood E c₀ Cα N g g' L reg ai bi aj bj dX regα Tα := by
  have hcan := hK.hcan
  obtain ⟨-, -, -, regα, hRC, hCS, hArcs, hRg, -⟩ := hcan.1
  have hGα : Cα.model.GoodModel :=
    Or.inl ⟨Cα, by rw [hK.hQ]; exact qof_simple hE, rfl⟩
  have hn7 := chainModel_n Cα
  obtain ⟨U, hU, hfU⟩ := auto faced_after hGα hcan.1.1 (p := g' + dX)
  obtain ⟨Tα, hTα, hTU⟩ := hRC.2.2 U hU
  have hsn : ∀ d', (g + d') % E.M.W.n = (s + (d0 + d')) % E.M.W.n := fun d' => by
    rw [hg, Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨regα, Tα, ⟨hregs, hch, hAi, hAj, hij, fun d' hd' t ht0 ht1 hpos => ?_,
    fun d' hd' => ?_, hsetD, hinB, hX0, hXL, ⟨σb, hσb, T, by grind⟩,
    ⟨_, po, tq, hgc.2.2.2.2.2.2.2.1, hXA, hOA, hne, hXi, hXj, hcount⟩,
    ⟨hRC, hCS, hArcs, hRg⟩, ⟨4, Dec.recTree_of hGα hcan.1 hcan.2.1⟩, hTα,
    by rwa [hTU]⟩⟩
  · rw [hsn]
    exact auto hin _ t ht0 ht1 _
      (by have : ((d0 + d' : ℕ) : ℝ) + 1 ≤ Cα.m := by exact_mod_cast (by omega)
          grind)
  · rw [hsn]
    exact hE.ehc _ (Nat.mod_lt _ (by have := hK.hs; omega)) (auto hcnt)
