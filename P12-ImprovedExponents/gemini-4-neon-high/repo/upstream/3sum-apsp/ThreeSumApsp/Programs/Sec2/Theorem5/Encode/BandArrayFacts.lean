module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Contracts

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

def codeUpTo (bs : List Bool) (o i : List ℕ) (l : ℕ) : ℕ :=
  ThreeSumApsp.ofDigitList 7 ((Spec.gluedDigits bs o i).take l)

theorem codeUpTo_succ {bs : List Bool} {o i : List ℕ} {l : ℕ} (hl : l < bs.length) :
    codeUpTo bs o i (l + 1) = codeUpTo bs o i l * 7 +
      if bs.getD l false then (i.map (3 + ·)).getD ((bs.take l).count true) 0
      else o.getD ((bs.take l).count false) 0 := by
  rw [codeUpTo, ThreeSumApsp.ofDigitList_take_succ 7 _ (by rwa [Spec.length_gluedDigits]),
    Spec.gluedDigits, ThreeSumApsp.getD_weaveList, if_pos hl]; rfl

theorem codeUpTo_lt {bs : List Bool} {o i : List ℕ} {l : ℕ} (ho : ∀ x ∈ o, x < 3) (hi : ∀ x ∈ i, x < 4)
    (hl : l ≤ bs.length) : codeUpTo bs o i l < 7 ^ l := by
  have hlt := ThreeSumApsp.ofDigitList_lt ((Spec.gluedDigits bs o i).take l) fun d hd =>
    Spec.lt_of_mem_gluedDigits ho hi d (List.mem_of_mem_take hd)
  rwa [List.length_take, Spec.length_gluedDigits, Nat.min_eq_left hl] at hlt

theorem codeUpTo_unrank (L m s r k : ℕ) :
    codeUpTo (Spec.unrank L m s) (ThreeSumApsp.digitList 3 (L - m) r) (ThreeSumApsp.digitList 4 m k) L =
      Spec.gluedCode L m (Spec.unrank L m s) r k := by
  rw [codeUpTo, List.take_of_length_le (by simp [Spec.length_unrank]), Spec.gluedCode]

structure BandArgs where
  p : Par
  (β side aA sI sK mask dig3 dig4 arr : ℕ)

namespace BandArgs
variable (A : BandArgs)

def blockNo (g h : ℕ) : ℕ := A.β * A.p.K0 + if A.side = 0 then g else h
def rowNo (g h r : ℕ) : ℕ := A.blockNo g h * A.p.N0 + r
def maskRow (g h : ℕ) : ℕ := A.mask + (g * A.p.K0 + h) * A.p.L
def code (g h r k : ℕ) : ℕ := Spec.gluedCode A.p.L A.p.m (Spec.unrank A.p.L A.p.m (g * A.p.K0 + h)) r k

theorem code_lt (g h r k : ℕ) : A.code g h r k < A.p.S7 :=
  Spec.gluedCode_lt A.p.m (Spec.length_unrank ..) r k

theorem rowNo_lt {A : BandArgs} {g h r : ℕ} (hβ : A.β < A.p.nB) (hg : g < A.p.K0) (hh : h < A.p.K0)
    (hr : r < A.p.N0) :
    A.rowNo g h r < A.p.N + A.p.S7 ∧ A.blockNo g h * A.p.N0 < A.p.N + A.p.S7 ∧
      A.blockNo g h < A.p.N + A.p.S7 ∧ A.β * A.p.K0 < A.p.N + A.p.S7 := by
  have hpos : (if A.side = 0 then g else h) < A.p.K0 := by split <;> assumption
  have h1 := Nat.mul_add_le_mul hβ (le_refl A.p.K0)
  have h2 := Nat.mul_add_le_mul (show A.blockNo g h < A.p.nB * A.p.K0 by unfold blockNo; omega) (le_refl A.p.N0)
  have h3 : A.p.nB * A.p.K0 * A.p.N0 = numBands A.p.L A.p.m A.p.N * bandSize A.p.L A.p.m := by rw [Nat.mul_assoc]; rfl
  have h4 : numBands A.p.L A.p.m A.p.N * bandSize A.p.L A.p.m ≤ A.p.N + bandSize A.p.L A.p.m - 1 := Nat.div_mul_le_self _ _
  have hsize : bandSize A.p.L A.p.m ≤ 7 ^ A.p.L :=
    (Nat.mul_le_mul ((Nat.sqrt_le_self _).trans (Nat.choose_le_two_pow _ _))
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))).trans
      (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _)
  have h5 : 0 < bandSize A.p.L A.p.m := Nat.mul_pos (by change 0 < A.p.K0; omega) (N0_pos _ _)
  have h6 := Nat.le_mul_of_pos_right (A.blockNo g h) (by omega : 0 < A.p.N0)
  have h7 : A.p.S7 = 7 ^ A.p.L := rfl
  have h8 : A.β * A.p.K0 ≤ A.blockNo g h := Nat.le_add_right ..
  unfold rowNo; omega

theorem rowNo_mod (g h : ℕ) {r : ℕ} (hr : r < A.p.N0) : A.rowNo g h r % A.p.N0 = r := by
  unfold rowNo; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

end BandArgs

theorem subsetIndex_lt (p : Par) {g h : ℕ} (hg : g < p.K0) (hh : h < p.K0) :
    g * p.K0 + h < p.KK ∧ g * p.K0 + h < p.L.choose p.m :=
  ⟨Nat.mul_add_lt_mul hg hh, Spec.tableIndex_lt p.L p.m (⟨g, hg⟩, ⟨h, hh⟩)⟩

theorem Par.sizes_le_S7 (p : Par) : p.L.choose p.m ≤ p.S7 ∧ p.K0 ≤ p.S7 ∧ p.N0 ≤ p.S7 ∧ p.L < p.S7 := by
  have h1 : p.L.choose p.m ≤ 7 ^ p.L := (Nat.choose_le_two_pow p.L p.m).trans (Nat.pow_le_pow_left (by omega : 2 ≤ 7) _)
  have h2 : p.K0 ≤ p.L.choose p.m := Nat.sqrt_le_self _
  have h3 : p.N0 ≤ 7 ^ p.L := (Nat.pow_le_pow_right (by omega : 3 > 0) (Nat.sub_le p.L p.m)).trans (Nat.pow_le_pow_left (by omega : 3 ≤ 7) _)
  have h4 : p.L < 7 ^ p.L := Nat.lt_pow_self (a := 7) (n := p.L) (by omega)
  change _ ≤ 7 ^ p.L ∧ _ ≤ 7 ^ p.L ∧ _ ≤ 7 ^ p.L ∧ p.L < 7 ^ p.L; omega

def OverwrittenWith (T : List ℤ) (arr n : ℕ) (μ μ' : ℕ → ℤ) : Prop :=
  SameOutside μ μ' arr n ∧ ∀ c < n, μ' (arr + c) = μ (arr + c) ∨ μ' (arr + c) = T.getD c 0

namespace OverwrittenWith
variable {T : List ℤ} {arr n : ℕ} {μ μ' μ'' : ℕ → ℤ}
theorem refl : OverwrittenWith T arr n μ μ := ⟨.refl, fun _ _ => Or.inl rfl⟩
theorem trans (h₁ : OverwrittenWith T arr n μ μ') (h₂ : OverwrittenWith T arr n μ' μ'') : OverwrittenWith T arr n μ μ'' :=
  ⟨h₁.1.trans h₂.1, fun c hc => (h₂.2 c hc).elim (fun h => (h₁.2 c hc).imp h.trans h.trans) Or.inr⟩
theorem write {c : ℕ} (hc : c < n) : OverwrittenWith T arr n μ (Function.update μ (arr + c) (T.getD c 0)) :=
  ⟨SameOutside.refl.update ⟨by omega, by omega⟩ _, fun x _ =>
    if hx : x = c then Or.inr (hx ▸ Function.update_self ..) else Or.inl (Function.update_of_ne (by omega) _ _)⟩
theorem keep (h : OverwrittenWith T arr n μ μ') {c : ℕ} (hc : c < n) (hr : μ (arr + c) = T.getD c 0) :
    μ' (arr + c) = T.getD c 0 := (h.2 c hc).elim (·.trans hr) id
end OverwrittenWith

end Light.Sec2
