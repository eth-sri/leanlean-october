/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec3.Theorem21
public import ThreeSumApsp.Sec3.Theorem21b.RepeatedSquaring
public import ThreeSumApsp.Spec.Sec3.Problems

@[expose] public section

namespace ThreeSumApsp.Spec

def Encodes (n : ℕ) (INF : ℤ) (L : List ℤ) (D : Fin n → Fin n → WithTop ℤ) : Prop :=
  ∀ i j : Fin n, entry n L i j = (D i j).untopD INF

def clip (thr INF x : ℤ) : ℤ := if thr < x then INF else x

def weightList (n : ℕ) (INF : ℤ) (ADJ W : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q =>
    if q / n = q % n then 0 else if ADJ.getD q 0 = 1 then W.getD q 0 else INF

def squareList (n U : ℕ) (ADJ W : List ℤ) : ℕ → List ℤ
  | 0 => weightList n (3 * (n * U : ℕ)) ADJ W
  | t + 1 =>
    (minPlusList n (squareList n U ADJ W t) (squareList n U ADJ W t)).map
      (clip (n * U : ℕ) (3 * (n * U : ℕ)))

theorem length_squareList (n U : ℕ) (ADJ W : List ℤ) (t : ℕ) :
    (squareList n U ADJ W t).length = n * n := by
  cases t <;> simp [squareList, weightList, length_minPlusList]

theorem encodes_weightList (n : ℕ) (INF : ℤ) (ADJ W : List ℤ) :
    Encodes n INF (weightList n INF ADJ W) (weightMatrix (graphOf n ADJ W)) := fun i j => by
  rw [entry, weightList, List.getD_map_range _ (Nat.mul_add_lt_mul i.isLt j.isLt),
    Nat.mul_add_div_of_lt j.isLt, Nat.mul_add_mod_of_lt j.isLt]
  simp only [weightMatrix, Matrix.of_apply, graphOf, Fin.ext_iff]; split_ifs <;> rfl

theorem Encodes.square {n : ℕ} {B : ℤ} (hB : 1 ≤ B) {L : List ℤ}
    {D : Matrix (Fin n) (Fin n) (WithTop ℤ)} (hL : Encodes n (3 * B) L D)
    (hD : ∀ i j (x : ℤ), D i j = (x : WithTop ℤ) → |x| ≤ B)
    (hD' : ∀ i j (x : ℤ), minPlus D D i j = (x : WithTop ℤ) → |x| ≤ B) :
    Encodes n (3 * B) ((minPlusList n L L).map (clip B (3 * B))) (minPlus D D) := by
  have htop : ∀ {d d' : WithTop ℤ}, (∀ x : ℤ, d = x → |x| ≤ B) → (∀ x : ℤ, d' = x → |x| ≤ B) →
      d + d' = ⊤ → 2 * B ≤ d.untopD (3 * B) + d'.untopD (3 * B) := fun {d d'} hd hd' h => by
    have hlow : ∀ {e : WithTop ℤ}, (∀ x : ℤ, e = x → |x| ≤ B) → -B ≤ e.untopD (3 * B) :=
      fun {e} he => by cases e with | top => rw [WithTop.untopD_top]; omega | coe x => exact (abs_le.1 (he x rfl)).1
    have := hlow hd; have := hlow hd'
    rcases WithTop.add_eq_top.1 h with rfl | rfl <;> (rw [WithTop.untopD_top]; omega)
  intro i j
  rw [entry, minPlusList, List.map_map, List.getD_map_range _ (Nat.mul_add_lt_mul i.isLt j.isLt),
    Function.comp_apply, Nat.mul_add_div_of_lt j.isLt, Nat.mul_add_mod_of_lt j.isLt]
  obtain ⟨k₁, hk₁, hmin⟩ := exists_minPlusEntry_eq i.pos L L i j
  lift k₁ to Fin n using hk₁
  rw [hL i k₁, hL k₁ j] at hmin
  have hle : ∀ k : Fin n, minPlusEntry n L L i j ≤ (D i k).untopD (3 * B) + (D k j).untopD (3 * B) :=
    fun k => by rw [← hL i k, ← hL k j]; exact minPlusEntry_le n L L i j k.isLt
  generalize minPlusEntry n L L i j = m at hmin hle
  have hinf : ∀ k, minPlus D D i j ≤ D i k + D k j := fun k => Finset.inf_le (Finset.mem_univ k)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨i, Finset.mem_univ i⟩ fun k => D i k + D k j
  cases hx : minPlus D D i j with
  | top =>
    have := htop (hD i k₁) (hD k₁ j) (top_le_iff.1 (hx ▸ hinf k₁))
    rw [WithTop.untopD_top, clip, if_pos (by omega)]
  | coe x =>
    have := abs_le.1 (hD' i j x hx)
    obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.1 (hk₀.symm.trans hx)
    have hmx : m ≤ x := (hle k₀).trans_eq (by rw [← ha, ← hb]; exact hab)
    have hxm : x ≤ m := by
      cases hy : D i k₁ + D k₁ j with
      | top => have := htop (hD i k₁) (hD k₁ j) hy; omega
      | coe y =>
        obtain ⟨a', b', ha', hb', hab'⟩ := WithTop.add_eq_coe.1 hy
        rw [hmin, ← ha', ← hb']; exact (WithTop.coe_le_coe.1 (hx ▸ hy ▸ hinf k₁)).trans_eq hab'.symm
    rw [WithTop.untopD_coe, clip, if_neg (by omega)]; omega

theorem edgeWeightsBoundedBy_graphOf {n : ℕ} {ADJ W : List ℤ} {U : ℤ} (hU : 0 ≤ U)
    (hW : AbsLe W U) : EdgeWeightsBoundedBy (graphOf n ADJ W) U := fun i j x hx => by
  rw [graphOf] at hx; split_ifs at hx
  · obtain rfl := WithTop.coe_injective hx; exact AbsLe.abs_getD_le hU hW _
  · exact absurd hx WithTop.top_ne_coe

section
variable {n U : ℕ} {ADJ W : List ℤ}

theorem abs_minPlusSquares_le (hW : AbsLe W U) (hc : NoNegativeCycle (graphOf n ADJ W)) (t : ℕ)
    (i j : Fin n) (x : ℤ)
    (hx : minPlusSquares (graphOf n ADJ W) t i j = (x : WithTop ℤ)) : |x| ≤ ((n * U : ℕ) : ℤ) := by
  simpa using theorem_21b_entries_bounded (graphOf n ADJ W) hc (U : ℤ) (by positivity)
    (edgeWeightsBoundedBy_graphOf (by positivity) hW) t i j x hx

theorem encodes_squareList (hn : 1 ≤ n) (hU : 1 ≤ U) (hW : AbsLe W U)
    (hc : NoNegativeCycle (graphOf n ADJ W)) (t : ℕ) :
    Encodes n (3 * (n * U : ℕ)) (squareList n U ADJ W t) (minPlusSquares (graphOf n ADJ W) t) := by
  induction t with
  | zero => exact encodes_weightList _ _ _ _
  | succ t ih =>
    exact Encodes.square (by exact_mod_cast Nat.mul_pos hn hU) ih (abs_minPlusSquares_le hW hc t)
      (abs_minPlusSquares_le hW hc (t + 1))

theorem abs_squareList_le (hn : 1 ≤ n) (hU : 1 ≤ U) (hW : AbsLe W U)
    (hc : NoNegativeCycle (graphOf n ADJ W)) (t : ℕ) :
    AbsLe (squareList n U ADJ W t) (3 * (n * U) : ℕ) := fun x hx => by
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Nat.exists_eq_mul_add_of_lt_mul (length_squareList n U ADJ W t ▸ hq)
  rw [← List.getD_eq_getElem _ 0 hq, ← entry, encodes_squareList hn hU hW hc t ⟨a, ha⟩ ⟨b, hb⟩]
  cases hd : minPlusSquares (graphOf n ADJ W) t ⟨a, ha⟩ ⟨b, hb⟩ with
  | top => rw [WithTop.untopD_top, abs_of_nonneg (by positivity)]; exact le_of_eq (by push_cast; rfl)
  | coe y => have := abs_minPlusSquares_le hW hc t _ _ y hd; rw [WithTop.untopD_coe]; omega

theorem squareList_distances (hn : 1 ≤ n) (hU : 1 ≤ U) (hW : AbsLe W U)
    (hc : NoNegativeCycle (graphOf n ADJ W)) :
    ∃ dist : Fin n → Fin n → WithTop ℤ, IsDistanceMatrix (graphOf n ADJ W) dist ∧ ∀ i j : Fin n,
      (dist i j = ⊤ → entry n (squareList n U ADJ W (Nat.clog 2 n)) i j = 3 * (n * U : ℕ)) ∧
      ∀ z : ℤ, dist i j = (z : WithTop ℤ) →
        entry n (squareList n U ADJ W (Nat.clog 2 n)) i j = z ∧ z ≠ 3 * (n * U : ℕ) :=
  ⟨minPlusSquares (graphOf n ADJ W) (Nat.clog 2 n), theorem_21b_repeated_squaring _ hc,
    fun i j => ⟨fun h => by rw [encodes_squareList hn hU hW hc _ i j, h, WithTop.untopD_top],
      fun z h => by
        rw [encodes_squareList hn hU hW hc _ i j, h, WithTop.untopD_coe]
        have := abs_le.1 (abs_minPlusSquares_le hW hc _ i j z h); have := Nat.mul_pos hn hU
        exact ⟨rfl, by omega⟩⟩⟩
end

end ThreeSumApsp.Spec
