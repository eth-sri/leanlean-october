module

public import Mathlib

open Finset
open scoped ArithmeticFunction.Omega Classical

@[expose] public noncomputable section

namespace GoldbachLean

variable (A : Finset ℕ) (N : ℕ) (k1 k2 : ℝ)
local notation:max "ρ" x:arg => (N : ℝ) ^ (x : ℝ)
local notation:max "π₂" q:arg => q.1 * q.2
local notation:max "π₄" q:arg => q.1 * q.2.1 * q.2.2.1 * q.2.2.2

namespace Wu2008

namespace WuSieve

def Sifted (D : ℕ) (y : ℝ) (a : ℕ) :=
  ∀ q : ℕ, q.Prime → (q : ℝ) < y → ¬ q ∣ D → ¬ q ∣ a

def S (e D : ℕ) (y : ℝ) :=
  #{a ∈ A | e ∣ a ∧ Sifted D y a}

def PS (w z : ℝ) : Finset ℕ :=
  {p ∈ range ⌈z⌉₊ | p.Prime ∧ w ≤ p ∧ (p : ℝ) < z ∧ p.Coprime N}

end WuSieve

namespace WuReal

def wk1 : ℝ := 100 / 1327
def wk2 : ℝ := 100 / 824
def em := 1 / 2 - 3 * k1
def e13 : ℝ := 1 / 3

def Admissible :=
  1 / 18 ≤ k1 ∧ k1 < k2 ∧ 3 * k1 + k2 < 1 / 2 ∧ 3 * k1 - k2 ≤ 1 / 6

theorem wu_admissible : Admissible wk1 wk2 := by norm_num [Admissible, wk1, wk2]

end WuReal

namespace WuSum
open WuSieve WuReal

def P2 (C : ℕ → ℕ → Prop) :=
  {q ∈ range N ×ˢ range N | q.1.Prime ∧ q.2.Prime ∧ q.1.Coprime N ∧ q.2.Coprime N ∧ C q.1 q.2}

def P4 (C : ℕ → ℕ → ℕ → ℕ → Prop) :=
  {q ∈ range N ×ˢ range N ×ˢ range N ×ˢ range N | q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧
    q.2.2.2.Prime ∧ q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
    C q.1 q.2.1 q.2.2.1 q.2.2.2}

variable (p₁ p₂ p₃ p₄ : ℕ)

def Y1 := S A 1 N (ρ k1)
def Y2 := S A 1 N (ρ k2)
def Y3 := ∑ p ∈ PS N (ρ k1) (ρ e13), S A p N (ρ k1)
def Y4 := ∑ p ∈ PS N (ρ k1) (ρ (em k1)), S A p N (ρ k1)
def C5 := ρ k1 ≤ p₁ ∧ p₁ < p₂ ∧ (p₂ : ℝ) < ρ k2
def Y5 := ∑ q ∈ P2 N (C5 N k1 k2), S A (π₂ q) N (ρ k1)
def C6 := ρ k1 ≤ p₁ ∧ (p₁ : ℝ) < ρ k2 ∧ ρ k2 ≤ p₂ ∧ (p₂ : ℝ) < ρ (em k1)
def Y6 := ∑ q ∈ P2 N (C6 N k1 k2), S A (π₂ q) N (ρ k1)
def C7 := ρ (em k1) ≤ p₁ ∧ p₁ < p₂ ∧ p₁ * p₂ ^ 2 < N
def Y7 := ∑ q ∈ P2 N (C7 N k1), S A (π₂ q) (N * q.1) q.2
def C8 := ρ k1 ≤ p₁ ∧ (p₁ : ℝ) < ρ e13 ∧ ρ e13 ≤ p₂ ∧ p₁ * p₂ ^ 2 < N
def Y8 := ∑ q ∈ P2 N (C8 N k1), S A (π₂ q) (N * q.1) q.2
def C9 := ρ k2 ≤ p₁ ∧ (p₁ : ℝ) < ρ (em k1) ∧ ρ (em k1) ≤ p₂ ∧ p₁ * p₂ ^ 2 < N
def Y9 := ∑ q ∈ P2 N (C9 N k1 k2), S A (π₂ q) (N * q.1 * q.2) (Real.sqrt ((N : ℝ) / (q.1 * q.2)))
def C10 := ρ k1 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧ (p₄ : ℝ) < ρ k2
def Y10 := ∑ q ∈ P4 N (C10 N k1 k2), S A (π₄ q) (N * q.1) q.2.1
def C11 := ρ k1 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ (p₃ : ℝ) < ρ k2 ∧ ρ k2 ≤ p₄ ∧ (p₄ : ℝ) < ρ (em k1)
def Y11 := ∑ q ∈ P4 N (C11 N k1 k2), S A (π₄ q) (N * q.1) q.2.1
def D12 := #{a ∈ A | Ω a ≤ 2}
def Esq := #{a ∈ A | Sifted N (ρ k1) a ∧ ¬ Squarefree a}
def wuA := {p ∈ range N | p.Prime ∧ ¬ p ∣ N}.image (N - ·)

end WuSum
end Wu2008

open Wu2008.WuSieve Wu2008.WuReal Wu2008.WuSum

local macro "wuL" A:term:max k1:term:max k2:term:max T:term:max : term =>
  `((3 * Y1 $A N $k1 + Y2 $A N $k2 + Y5 $A N $k1 $k2 + Y6 $A N $k1 $k2 : $T)
    - Y3 $A N $k1 - Y4 $A N $k1 - 2 * Y7 $A N $k1 - Y8 $A N $k1
    - Y9 $A N $k1 $k2 - Y10 $A N $k1 $k2 - Y11 $A N $k1 $k2)

private lemma sum_S {ι} (I : Finset ι) (e D : ι → ℕ) (y : ι → ℝ) :
    ∑ i ∈ I, S A (e i) (D i) (y i) = ∑ a ∈ A, #{i ∈ I | e i ∣ a ∧ Sifted (D i) (y i) a} := by
  simp only [S, card_filter]; rw [sum_comm]

private lemma pairs_eq (s : Finset ℕ) : 2 * #{q ∈ s ×ˢ s | q.1 < q.2} + #s = #s ^ 2 := by
  have h := sum_congr (s₁ := s) rfl fun x _ => sum_congr (s₁ := s) rfl fun y _ =>
    show (if y < x then 1 else 0) + (if x < y then 1 else 0) + (if x = y then 1 else 0) = 1 by split_ifs <;> omega
  simp only [sum_add_distrib] at h
  rw [sum_comm] at h
  simp [-sum_boole, card_filter, sum_product, sq] at h ⊢; omega

theorem Wu2008.WuSum.lemma22_sum (hA : Admissible k1 k2) (hN : 1 < N)
    (hAN : ∀ a ∈ A, 0 < a ∧ a < N ∧ a.Coprime N) :
    wuL A k1 k2 ℤ ≤ 4 * D12 A + 4 * Esq A N k1 := by
  simp only [Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8, Y9, Y10, Y11, D12, Esq, WuReal.em, e13, sum_S]
  simp only [S, card_filter _ A]
  push_cast
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  set z1 := ρ k1; set z2 := ρ k2; set zm := ρ (1 / 2 - 3 * k1); set z3 := ρ (1 / 3)
  have hN0 : (0 : ℝ) < N := by positivity
  have hr {x y} (h : x ≤ y) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hN.le) h
  have hzm3 : zm ≤ z3 := by apply hr; linarith [hA.1]
  have hzprod : (N : ℝ) ≤ z2 * zm * z3 ^ 2 := by
    simp only [z2, zm, z3, sq, ← Real.rpow_add hN0]
    exact (Real.rpow_one _).symm.trans_le (hr (by linarith [hA.2.2.2]))
  have hz3 : (N : ℝ) = z3 * z3 * z3 := by simp [z3, ← Real.rpow_add hN0]; norm_num
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha0, haN, hcop⟩ := hAN a ha
  by_cases hs : Sifted N z1 a
  swap
  · simp [hs, show ¬ Sifted N z2 a from fun h => hs fun q hq hqz => h q hq (hqz.trans_le (hr hA.2.1.le))]
    split_ifs <;> omega
  simp only [one_dvd, true_and, and_true, hs, ite_true]
  set P := a.primeFactors
  refine le_trans ?_ (show (if #P ≤ 2 then (4 : ℤ) else 0) ≤ _ by
    by_cases hsq : Squarefree a
    · simp [hsq, ArithmeticFunction.cardFactors_apply, P,
        ← List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList ha0.ne').1 hsq)]
    · simp [hsq]; split_ifs <;> omega)
  have hP {p} (hp : p ∈ P) : p.Prime ∧ p ∣ a ∧ p < N ∧ p.Coprime N := by
    obtain ⟨hpr, hd, -⟩ := Nat.mem_primeFactors.1 hp
    exact ⟨hpr, hd, (Nat.le_of_dvd ha0 hd).trans_lt haN, hcop.coprime_dvd_left hd⟩
  have hsift_le {y} (h : Sifted N y a) {p} (hp : p ∈ P) : y ≤ p :=
    by_contra fun hlt => let ⟨hpr, hd, _, hc⟩ := hP hp; h p hpr (not_le.1 hlt) (hpr.coprime_iff_not_dvd.1 hc) hd
  have hmem {p} (hp : p.Prime) (hd : p ∣ a) : p ∈ P := Nat.mem_primeFactors.2 ⟨hp, hd, ha0.ne'⟩
  have hdvd (l : List ℕ) (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ P) : l.prod ∣ a := by
    simpa [List.prod_toFinset _ hnd] using
      (prod_dvd_prod_of_subset l.toFinset P id (by simpa [subset_iff])).trans (Nat.prod_primeFactors_dvd a)
  let f (z : ℝ) := P.filter fun p : ℕ => (p : ℝ) < z
  have f_mono {x y} (h : x ≤ y) : f x ⊆ f y := monotone_filter_right P fun _ _ hx => hx.trans_le h
  have hSgl (z) : #(f z) ≤ #{p ∈ PS N z1 z | p ∣ a} := card_le_card fun p hp => by
    obtain ⟨hp, hz⟩ := mem_filter.1 hp
    simp [PS, Nat.lt_ceil, Nat.Coprime, hP hp, hsift_le hs hp, hz]
  have hY3 := hSgl z3
  have hY4 := hSgl zm
  have h43 := card_le_card (f_mono hzm3)
  set A' := f z2
  set B' := f zm \ A'
  have hAB : #B' + #A' = #(f zm) := card_sdiff_add_card_eq_card (f_mono (by apply hr; linarith [hA.2.2.1]))
  have hP2_sub (C) (s) (h : ∀ {p₁ p₂}, p₁ ∈ P → p₂ ∈ P → C p₁ p₂ → (p₁, p₂) ∈ s) :
      #{q ∈ P2 N C | π₂ q ∣ a} ≤ #s := card_le_card fun ⟨_, _⟩ hq => by
    simp [P2] at hq
    exact h (hmem hq.1.2.1 (dvd_of_mul_right_dvd hq.2)) (hmem hq.1.2.2.1 (dvd_of_mul_left_dvd hq.2))
      hq.1.2.2.2.2.2
  have hY5 := hP2_sub (C5 N k1 k2) {q ∈ A' ×ˢ A' | q.1 < q.2} fun m1 m2 ⟨_, h12, h2z⟩ => by
    simp [A', f, z2, m1, m2, h12, h2z, (Nat.cast_lt.2 h12).trans h2z]
  have hY6 := (hP2_sub (C6 N k1 k2) (A' ×ˢ B') fun m1 m2 ⟨_, h1z, h2l, h2u⟩ => by
    simpa [A', B', f, z2, zm, WuReal.em, m1, m2, h1z, not_lt.2 h2l] using h2u).trans_eq (card_product ..)
  have hP_len := P.length_sort (· ≤ ·)
  have hpA := pairs_eq A'
  match hPs : P.sort (· ≤ ·) with
  | [] | [_] | [_, _] =>
    have hd : #P ≤ 2 := by rw [← hP_len, hPs]; simp
    have hP_le : #B' + #A' ≤ 2 := hAB.le.trans ((card_le_card (filter_subset ..)).trans hd)
    have : #{q ∈ A' ×ˢ A' | q.1 < q.2} + #A' * #B' ≤ #B' + #A' := by nlinarith only [hpA, hP_le]
    simp only [hd, ite_true]; split_ifs <;> omega
  | p₁ :: p₂ :: p₃ :: t =>
    simp only [show ¬ #P ≤ 2 by rw [← hP_len, hPs]; simp, ite_false]
    have hP_srt := P.sortedLT_sort.pairwise; simp [hPs] at hP_srt
    obtain ⟨⟨h12, -, -⟩, ⟨h23, -⟩, h3t, -⟩ := hP_srt
    have ⟨h1P, h2P, h3P⟩ : p₁ ∈ P ∧ p₂ ∈ P ∧ p₃ ∈ P := by simp [← P.mem_sort (· ≤ ·), hPs]
    have h1z1 := hsift_le hs h1P
    have h123d : p₁ * p₂ * p₃ ∣ a := by
      simpa [mul_assoc] using hdvd [p₁, p₂, p₃] (by simp; omega) (by simp [h1P, h2P, h3P])
    have h123 : p₁ * p₂ * p₃ < N := (Nat.le_of_dvd ha0 h123d).trans_lt haN
    have h122 : p₁ * p₂ ^ 2 < N := by nlinarith only [h123, h23, Nat.zero_le (p₁ * p₂)]
    have hlow3 {q} (hq : q ∈ P) : q = p₁ ∨ q = p₂ ∨ p₃ ≤ q := by
      have := (P.mem_sort (· ≤ ·)).2 hq; simp [hPs] at this; grind
    have hslow : Sifted (N * p₁) (p₂ : ℝ) a := fun q hq hqy hqD hqa => by
      rcases hlow3 (hmem hq hqa) with rfl | h
      · exact hqD (dvd_mul_left _ _)
      · have := Nat.cast_lt.1 hqy; omega
    have hP2_1 (C) (T : ℕ → ℕ → Prop) (hC : C p₁ p₂) (hT : T p₁ p₂) :
        1 ≤ #{q ∈ P2 N C | π₂ q ∣ a ∧ T q.1 q.2} := card_pos.2 ⟨(p₁, p₂), by
      simp [P2, Nat.Coprime, hP h1P, hP h2P, hC, dvd_of_mul_right_dvd h123d, hT]⟩
    have hP2_low (C) (hC : C p₁ p₂) :=
      hP2_1 C (fun q₁ q₂ => Sifted (N * q₁) (q₂ : ℝ) a) hC hslow
    have c1 {z} (h : (p₁ : ℝ) < z) : 1 ≤ #(f z) := card_pos.2 ⟨p₁, by simp [f, h1P, h]⟩
    have c2 {z} (h : (p₂ : ℝ) < z) : 2 ≤ #(f z) := by
      rw [← card_pair h12.ne]
      exact card_le_card (by simp [insert_subset_iff, f, h1P, h2P, h, (Nat.cast_lt.2 h12).trans h])
    have hY38 : 2 ≤ #(f z3) + #{q ∈ P2 N (C8 N k1) | π₂ q ∣ a ∧ Sifted (N * q.1) (q.2 : ℝ) a} := by
      rcases lt_or_ge (p₂ : ℝ) z3 with h23' | h23'
      · have := c2 h23'; omega
      · rcases lt_or_ge (p₁ : ℝ) z3 with h13 | h13
        · have := c1 h13; have := hP2_low (C8 N k1) ⟨h1z1, h13, h23', h122⟩; omega
        · exfalso; linarith [show (p₁ : ℝ) * p₂ * p₃ < N by exact_mod_cast h123,
            show z3 * z3 * z3 ≤ (p₁ : ℝ) * p₂ * p₃ by gcongr; exact h23'.trans (Nat.cast_le.2 h23.le)]
    rcases lt_or_ge (p₁ : ℝ) z2 with h1z | h1z
    · simp only [show ¬ Sifted N z2 a from fun h => not_lt.2 (hsift_le h h1P) h1z, ite_false]
      rcases lt_or_ge (p₂ : ℝ) z2 with h2z | h2z
      · set A₂ := (A'.erase p₁).erase p₂
        have hA_card : #A' = #A₂ + 2 := by
          rw [← card_erase_add_one (mem_filter.2 ⟨h1P, h1z⟩),
            ← card_erase_add_one (mem_erase.2 ⟨h12.ne', mem_filter.2 ⟨h2P, h2z⟩⟩)]
        have hA₂ {q} (hq : q ∈ A₂) : q ∈ P ∧ p₂ < q ∧ (q : ℝ) < z2 := by
          simp [A₂, A', f] at hq
          exact ⟨hq.2.2.1, by have := hlow3 hq.2.2.1; omega, hq.2.2.2⟩
        have hp2 := pairs_eq A₂
        have hP4 (C) (s) (hs : ∀ {q₃ q₄}, (q₃, q₄) ∈ s → q₃ ∈ A₂ ∧ q₄ ∈ P ∧ q₃ < q₄ ∧ C p₁ p₂ q₃ q₄) :
            #s ≤ #{q ∈ P4 N C | π₄ q ∣ a ∧ Sifted (N * q.1) (q.2.1 : ℝ) a} :=
          card_le_card_of_injOn (fun q => (p₁, p₂, q)) (fun ⟨q₃, q₄⟩ h => by
            obtain ⟨h3, h4, h34', hC⟩ := hs h
            obtain ⟨h3P', h23', -⟩ := hA₂ h3
            simp [P4, Nat.Coprime, hP h1P, hP h2P, hP h3P', hP h4, hC, hslow, mul_assoc]
            simpa using hdvd [p₁, p₂, q₃, q₄] (by simp; omega) (by simp [h1P, h2P, h3P', h4]))
            (fun _ _ _ _ h => by simpa using h)
        have hY10 := hP4 (C10 N k1 k2) {q ∈ A₂ ×ˢ A₂ | q.1 < q.2} fun h => by
          simp at h; obtain ⟨h4P, -, h4z⟩ := hA₂ h.1.2
          exact ⟨h.1.1, h4P, h.2, h1z1, h12, (hA₂ h.1.1).2.1, h.2, h4z⟩
        have hY11 := card_product .. ▸ hP4 (C11 N k1 k2) (A₂ ×ˢ B') fun h => by
          simp [B', A', f, not_and] at h
          obtain ⟨-, h23', h3z⟩ := hA₂ h.1
          exact ⟨h.1, h.2.1.1, Nat.cast_lt.1 (h3z.trans_le (h.2.2 h.2.1.1)), h1z1, h12, h23', h3z, h.2.2 h.2.1.1, h.2.1.2⟩
        rw [hA_card] at hpA hY6 hAB
        ring_nf at hpA hY6; omega
      · have hA1 : #A' = 1 := le_antisymm (by
          simpa using card_le_card (t := {p₁}) fun x hx => by
            rcases hlow3 (mem_filter.1 hx).1 with rfl | h
            · simp
            · exact absurd (mem_filter.1 hx).2 (not_lt.2 (h2z.trans (Nat.cast_le.2 (by omega))))) (c1 h1z)
        rw [hA1] at hpA hY6 hAB; omega
    · have hA0 : #A' = 0 := card_eq_zero.2 <| filter_eq_empty_iff.2 fun x hx => not_lt.2 <| h1z.trans <|
        Nat.cast_le.2 (by have := hlow3 hx; omega)
      simp only [hA0, zero_mul] at hpA hY6
      have : (if Sifted N z2 a then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> omega
      rcases lt_or_ge (p₁ : ℝ) zm with h1m | h1m
      · have := c1 h1m
        rcases lt_or_ge (p₂ : ℝ) zm with h2m | h2m
        · have := c2 h2m; omega
        · rcases lt_or_ge (p₃ : ℝ) z3 with h33 | h33
          · have : #{p₁, p₂, p₃} ≤ #(f z3) := card_le_card (by
              simp [insert_subset_iff, f, h1P, h2P, h3P, h1m.trans_le hzm3, (Nat.cast_lt.2 h23).trans h33, h33])
            rw [card_insert_of_notMem (by simp; omega), card_pair h23.ne] at this; omega
          · have := hP2_1 (C9 N k1 k2) (fun q₁ q₂ => Sifted (N * q₁ * q₂) (Real.sqrt ((N : ℝ) / (q₁ * q₂))) a)
              ⟨h1z, h1m, h2m, h122⟩ fun q hq hqy hqD hqa => by
                rcases hlow3 (hmem hq hqa) with rfl | rfl | hle
                · exact hqD ⟨N * p₂, by ring⟩
                · exact hqD (dvd_mul_left _ _)
                · have := (hP h1P).1.pos; have := (hP h2P).1.pos
                  rw [Real.lt_sqrt (Nat.cast_nonneg _), lt_div_iff₀ (by positivity)] at hqy
                  linarith [show z2 * zm * z3 ^ 2 ≤ (p₁ : ℝ) * p₂ * q ^ 2 by gcongr; exact h33.trans (Nat.cast_le.2 hle)]
            omega
      · have := hP2_low (C7 N k1) ⟨h1m, h12, h122⟩; omega

theorem Wu2008.WuSum.lemma22_wuA (hA : Admissible k1 k2) (hN : 1 < N) (hNk : 1 < ρ k1) :
    wuL (wuA N) k1 k2 ℝ ≤ 4 * D12 (wuA N) + 4 * (N / (ρ k1 - 1)) := by
  have hAN : ∀ a ∈ wuA N, 0 < a ∧ a < N ∧ a.Coprime N := by
    simp [wuA]
    rintro _ p hpN hpr hnd rfl
    exact ⟨Nat.sub_pos_of_lt hpN, Nat.sub_lt (by omega) hpr.pos,
      (Nat.coprime_self_sub_left hpN.le).2 (hpr.coprime_iff_not_dvd.2 hnd)⟩
  have hsum := Int.cast_le (R := ℝ).2 (lemma22_sum _ _ _ _ hA hN hAN)
  push_cast at hsum
  suffices (Esq (wuA N) N k1 : ℝ) ≤ N / (ρ k1 - 1) by linarith
  set M := ⌈ρ k1⌉₊
  have hM0 : 0 < (M : ℝ) - 1 := by linarith [Nat.le_ceil (ρ k1)]
  let f (k : ℕ) : ℝ := N / ((M : ℝ) - 1 + k)
  calc (Esq (wuA N) N k1 : ℝ)
      ≤ ∑ q ∈ Ico M N, (↑(N / (q * q)) : ℝ) := by
        norm_cast
        refine (card_le_card (t := (Ico M N).biUnion fun q => {a ∈ Ioc 0 N | q * q ∣ a}) fun a ha => ?_).trans
          (card_biUnion_le.trans_eq (sum_congr rfl fun _ _ => Nat.Ioc_filter_dvd_card_eq_div ..))
        simp [Nat.squarefree_iff_prime_squarefree] at ha
        obtain ⟨haA, hs, q, hq, hqq⟩ := ha
        obtain ⟨h0, hlt, hcop⟩ := hAN a haA
        have hqa := dvd_of_mul_right_dvd hqq
        simp
        exact ⟨q, ⟨Nat.ceil_le.2 <| by_contra fun h =>
          hs q hq (not_le.1 h) (hq.coprime_iff_not_dvd.1 (hcop.coprime_dvd_left hqa)) hqa,
          (Nat.le_of_dvd h0 hqa).trans_lt hlt⟩, ⟨h0, hlt.le⟩, hqq⟩
    _ ≤ f 0 - f (N - M) := by
        rw [sum_Ico_eq_sum_range, ← sum_range_sub' f]
        refine sum_le_sum fun k _ => Nat.cast_div_le.trans ?_
        dsimp [f]; push_cast
        rw [div_sub_div _ _ (by positivity) (by linarith), show (N : ℝ) * _ - _ = N by ring]
        gcongr 1; nlinarith
    _ ≤ N / (ρ k1 - 1) := (sub_le_self _ (by dsimp [f]; positivity)).trans (by simp [f]; gcongr; exact Nat.le_ceil _)

namespace Li2024.Lemma31

def lk1 : ℝ := 100 / 1149
def lk2 : ℝ := 100 / 618
theorem li_admissible : Admissible lk1 lk2 := by norm_num [Admissible, lk1, lk2]
theorem lemma31_repaired (hN : 1 < N) (hNk : 1 < ρ lk1) :
    wuL (wuA N) lk1 lk2 ℝ ≤ 4 * D12 (wuA N) + 4 * (N / (ρ lk1 - 1)) :=
  lemma22_wuA N lk1 lk2 li_admissible hN hNk

end Li2024.Lemma31
end GoldbachLean
end
