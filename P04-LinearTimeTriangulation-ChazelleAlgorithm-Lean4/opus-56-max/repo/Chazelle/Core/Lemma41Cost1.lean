module

public import Chazelle.Auto
public import Chazelle.Core.Lemma41Ram12

/-!
# WP-J, part 21: the cost of the merge tree, combinatorially

With `F, G, H` monotone and every merge at granularity `≤ Gλ`, one merge of nodes `x, y` costs at
most `(kb x + kb y + 1) · φ` (`pairCost_le`), where `φ = κ(4) F(Gλ) G(Gλ) (H(Gλ) + ⌈log₂(L+1)⌉ + 1)`.
The chord bounds `kb` of a level split into the leaves (granularity `≤ G₀`; these form a sublist
of the leaves of the first level, `leaves_pairUp_sublist`) and the merged nodes (granularity
`> G₀`, so `kb ≤ 60 (2m + 7) / (G₀ + 1)`).  Hence every level costs at most `lb` and the tree at
most `⌈log₂ j⌉ (lb + 2)` (`totCost_le`).
-/

namespace Chazelle.Core.L41

open Finset

@[expose] public section

variable {q γ₀ Gl G0 J L LS0 : ℕ}

/-- A leaf of the merge tree: granularity at most `G₀`. -/
def leafP (G0 : ℕ) (x : Shp) : Bool := decide (x.2.2 ≤ G0)

attribute [grind =] leafP

/-- The cost factor of one merge. -/
def phiL (κ F G H : ℕ → ℕ) (Gl L : ℕ) : ℕ :=
  κ 4 * F Gl * G Gl * (H Gl + Nat.clog 2 (L + 1) + 1)

/-- The cost bound of one level. -/
def lvBound (κ F G H : ℕ → ℕ) (Gl G0 J L LS0 : ℕ) : ℕ :=
  phiL κ F G H Gl L * (LS0 + (120 * L + 420 * J) / (G0 + 1) + J) + 344 * J + 40

theorem sum_range_nd (f : Shp → ℕ) : ∀ ns : List Shp,
    ∑ k ∈ range ns.length, f (nd ns k) = (ns.map f).sum
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [nd_cons_succ, nd_cons_zero]
    rw [sum_range_nd f l]; ring

theorem sum_pairs (g : ℕ → ℕ) : ∀ p : ℕ,
    ∑ q ∈ range p, (g (2 * q) + g (2 * q + 1)) = ∑ k ∈ range (2 * p), g k
  | 0 => by simp
  | p + 1 => by
    rw [Finset.sum_range_succ, sum_pairs g p, show 2 * (p + 1) = 2 * p + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring

theorem sublist_sum_le {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => grind
  | cons_cons a _ ih => grind

/-- Two entries weigh at most the total. -/
theorem pair_le_sum (ns : List Shp) (hq : q < ns.length / 2) :
    (nd ns (2 * q)).2.1 + (nd ns (2 * q + 1)).2.1 ≤ (ns.map fun x => x.2.1).sum := by
  rw [← sum_range_nd]
  have := Finset.sum_le_sum_of_subset (f := fun k => (nd ns k).2.1) (show ({2 * q, 2 * q + 1} : Finset ℕ) ⊆ range ns.length by
      grind)
  grind

section
variable (κ F G H : ℕ → ℕ) (hF : Monotone F) (hG : Monotone G) (hH : Monotone H) (ns : List Shp)
include hF hG hH

/-- **One merge.** -/
theorem pairCost_le
    (hq : q < ns.length / 2) (hγ : γ₀ + fuseLoss ≤ Gl) :
    pairCost κ F G H ns γ₀ q ≤ (kb (nd ns (2 * q)) + kb (nd ns (2 * q + 1)) + 1) *
      phiL κ F G H Gl (ns.map fun x => x.2.1).sum := by
  unfold pairCost mergeCostV phiL
  have h1 := hF hγ; have h2 := hG hγ; have h3 := hH hγ
  have h4 := Nat.clog_mono_right 2 (Nat.add_le_add_right (pair_le_sum ns hq) 1)
  calc κ 4 * (kb (nd ns (2 * q)) + kb (nd ns (2 * q + 1)) + 1) * F (γ₀ + fuseLoss) *
        G (γ₀ + fuseLoss) * (H (γ₀ + fuseLoss) +
          Nat.clog 2 ((nd ns (2 * q)).2.1 + (nd ns (2 * q + 1)).2.1 + 1) + 1)
      ≤ κ 4 * (kb (nd ns (2 * q)) + kb (nd ns (2 * q + 1)) + 1) * F Gl * G Gl *
        (H Gl + Nat.clog 2 ((ns.map fun x => x.2.1).sum + 1) + 1) := by gcongr
    _ = _ := by ring

/-- **One level.** -/
theorem lvCost_le
    (hγ : γ₀ + fuseLoss ≤ Gl) :
    lvCost κ F G H ns γ₀ ≤ phiL κ F G H Gl (ns.map fun x => x.2.1).sum *
      ((ns.map kb).sum + ns.length) + 344 * ns.length + 40 := by
  set Φ := phiL κ F G H Gl (ns.map fun x => x.2.1).sum with hΦ
  set p := ns.length / 2 with hp
  have h1 : ∑ q ∈ range p, (pairCost κ F G H ns γ₀ q + 331) ≤
      ∑ q ∈ range p, ((kb (nd ns (2 * q)) + kb (nd ns (2 * q + 1))) * Φ + (Φ + 331)) :=
    Finset.sum_le_sum fun q hq => by
      have := pairCost_le κ F G H hF hG hH ns (Finset.mem_range.mp hq) hγ
      grind
  have h2 : ∑ q ∈ range p, ((kb (nd ns (2 * q)) + kb (nd ns (2 * q + 1))) * Φ + (Φ + 331)) =
      (∑ k ∈ range (2 * p), kb (nd ns k)) * Φ + p * (Φ + 331) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_pairs fun k => kb (nd ns k),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h4 : (∑ k ∈ range (2 * p), kb (nd ns k)) * Φ ≤ (ns.map kb).sum * Φ :=
    Nat.mul_le_mul_right _ (by
      rw [← sum_range_nd]
      exact auto Finset.sum_le_sum_of_subset)
  have h5 : p * (Φ + 331) ≤ ns.length * Φ + 331 * ns.length := by
    have : p ≤ ns.length := by omega
    nlinarith
  grind [lvCost]

end

theorem kb_split (G0 : ℕ) : ∀ ns : List Shp, (ns.map kb).sum =
    ((ns.filter (leafP G0)).map kb).sum + ((ns.filter fun x => !leafP G0 x).map kb).sum
  | [] => by simp
  | a :: l => by
    rw [List.filter_cons, List.filter_cons, List.map_cons, List.sum_cons, kb_split G0 l]
    grind

theorem sum_lin : ∀ ns : List Shp, (ns.map fun x => 60 * (2 * x.2.1 + 7)).sum =
    120 * (ns.map fun x => x.2.1).sum + 420 * ns.length
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_lin l]; ring

/-- The merged nodes. -/
theorem nonleaf_le (G0 : ℕ) : ∀ ns : List Shp, (∀ x ∈ ns, leafP G0 x = false → G0 + 1 ≤ x.2.2) →
    ((ns.filter fun x => !leafP G0 x).map kb).sum ≤
      (ns.map fun x => 60 * (2 * x.2.1 + 7)).sum / (G0 + 1)
  | [], _ => by simp
  | a :: l, h => by
    have ih := auto nonleaf_le G0 l
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    have hsplit : 60 * (2 * a.2.1 + 7) / (G0 + 1) + (l.map fun x => 60 * (2 * x.2.1 + 7)).sum / (G0 + 1)
        ≤ (60 * (2 * a.2.1 + 7) + (l.map fun x => 60 * (2 * x.2.1 + 7)).sum) / (G0 + 1) :=
      Nat.div_add_div_le_add_div
    cases hl : leafP G0 a
    · simp only [Bool.not_false, ite_true, List.map_cons, List.sum_cons]
      have hk : kb a ≤ 60 * (2 * a.2.1 + 7) / (G0 + 1) := auto Nat.div_le_div_left (h a List.mem_cons_self hl)
      omega
    grind

/-- The leaves of the next level are leaves of this one. -/
theorem leaves_pairUp_sublist {G0 t : ℕ} (ht : G0 < t) : ∀ ns : List Shp,
    ((pairUp ns t).filter (leafP G0)).Sublist (ns.filter (leafP G0))
  | [] => by simp [pairUp]
  | [a] => by simp [pairUp]
  | a :: b :: rest => by
    have ih := leaves_pairUp_sublist ht rest
    grind [pairUp]

theorem mem_pairUp {t : ℕ} : ∀ {ns : List Shp} {x : Shp}, x ∈ pairUp ns t → x ∈ ns ∨ x.2.2 = t
  | [], _, h => by grind [pairUp]
  | [_], _, h => by grind [pairUp]
  | a :: b :: rest, x, h => by
    simp only [pairUp, List.mem_cons] at h
    rcases h with h | h
    · grind
    · rcases mem_pairUp h with h' | h'
      all_goals grind

/-- The invariant of the cost analysis along the levels. -/
def PInv (G0 Gl J L LS0 : ℕ) (ns : List Shp) (γ₀ : ℕ) : Prop :=
  1 ≤ ns.length ∧ ns.length ≤ J ∧ (ns.map fun x => x.2.1).sum = L ∧
    γ₀ + Nat.clog 2 ns.length ≤ Gl ∧ G0 ≤ γ₀ ∧ ((ns.filter (leafP G0)).map kb).sum ≤ LS0 ∧
    ∀ x ∈ ns, leafP G0 x = false → G0 + 1 ≤ x.2.2

/-- **The cost of the merge tree.** -/
theorem totCost_le (κ F G H : ℕ → ℕ) (hF : Monotone F) (hG : Monotone G) (hH : Monotone H)
 : ∀ f ns γ₀, ns.length ≤ f →
    PInv G0 Gl J L LS0 ns γ₀ →
    totCost κ F G H Gl f ns γ₀ ≤ Nat.clog 2 ns.length * (lvBound κ F G H Gl G0 J L LS0 + 2) := by
  intro f
  induction f with
  | zero => grind [totCost]
  | succ f ih =>
    intro ns γ₀ hf h
    obtain ⟨h1, hJ, hL, hcl, hG0, hLS, hnl⟩ := h
    by_cases hlen : ns.length ≤ 1
    · grind [totCost]
    · have hj2 : 2 ≤ ns.length := by omega
      set t := lvTgt Gl ns.length γ₀ with ht
      have hcl2 := clog_half hj2
      have hfl : fuseLoss = 1 := rfl
      have htγ : γ₀ + 1 ≤ t := by grind
      rw [totCost, ite_eq_right hlen, ← ht]
      -- this level
      have hlv := auto lvCost_le κ F G H hF hG hH ns (γ₀ := γ₀) (Gl := Gl)
      rw [hL] at hlv
      have hkb : (ns.map kb).sum ≤ LS0 + (120 * L + 420 * J) / (G0 + 1) := by
        rw [kb_split G0 ns]
        have := nonleaf_le G0 ns hnl
        rw [sum_lin, hL] at this
        have : (120 * L + 420 * ns.length) / (G0 + 1) ≤ (120 * L + 420 * J) / (G0 + 1) :=
          auto Nat.div_le_div_right
        omega
      have hlvb : lvCost κ F G H ns γ₀ ≤ lvBound κ F G H Gl G0 J L LS0 := by
        unfold lvBound
        have : phiL κ F G H Gl L * ((ns.map kb).sum + ns.length) ≤
            phiL κ F G H Gl L * (LS0 + (120 * L + 420 * J) / (G0 + 1) + J) :=
          auto Nat.mul_le_mul_left
        omega
      -- the next level
      have hlen' := pairUp_length ns t
      have := auto ih (pairUp ns t) t _ (by
          refine ⟨by omega, by omega, by rw [pairUp_sum]; omega, ?_, by omega,
            le_trans (sublist_sum_le ((leaves_pairUp_sublist (by omega) ns).map kb)) hLS,
            fun x hx hxl => ?_⟩
          · rw [hlen', ht]; unfold lvTgt; split_ifs with h3
            · rw [show (ns.length + 1) / 2 = 1 by omega, Nat.clog_one_right]; omega
            omega
          · rcases mem_pairUp hx with h' | h'
            · exact hnl x h' hxl
            · omega)
      rw [hlen'] at this
      rw [hcl2]
      nlinarith
