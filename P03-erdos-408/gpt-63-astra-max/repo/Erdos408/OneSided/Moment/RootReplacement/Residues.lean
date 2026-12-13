module

public import Mathlib.Algebra.Field.ZMod
public import Erdos408.OneSided.Moment.Reindex

/-!
# The kernel lines of `SL₂(ℤ/S)` are independent and uniform

RR5 of `blueprint/one_sided_type_ii.md` §15 (PD Lemma 3.3′). For `g ∈ SL₂(ℤ/S)` and a prime
`p ∣ S`, the kernel line of the first row `(u, c)` of `g` modulo `p` is `[(c, -u)]_p`
(`matLine`). For `S = ∏_{p ∈ P} p` a product of distinct band primes, the average over
`SL₂(ℤ/S)` of a function of these lines is the average over independent uniform lines.

Every unimodular row `(u, c)` over `ℤ/S` is the first row of exactly `S` matrices of
`SL₂(ℤ/S)`. By the Chinese remainder theorem a row is unimodular when it is nonzero modulo
every `p ∣ S`, and each projective line mod `p` contains `p - 1` nonzero rows. So every
assignment of lines at the primes of `P` comes from exactly `S ∏_{p ∈ P} (p - 1)` matrices.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Finset
variable {K : ℕ}

open scoped Classical in
/-- The line assignments at the primes of `Q`: a line `ℓ p ∈ {0, …, p}` for each `p ∈ Q`, and
`0` elsewhere. -/
def lineSet (Q : Finset ℕ) : Finset (ℕ → ℕ) :=
  (Q.pi fun p => range <| p + 1).image fun f p => if h : p ∈ Q then f p h else 0

/-- The line assignments are the line assignments at the band primes. -/
theorem lineAssignments_eq_lineSet (x : ℝ) (d : Data K) :
    lineAssignments x d = lineSet (bandPrimes x d) := rfl

/-- `ℓ` is a line assignment at the primes of `Q` iff `ℓ p ≤ p` on `Q` and `ℓ p = 0` off `Q`. -/
theorem mem_lineSet {Q : Finset ℕ} {ℓ : ℕ → ℕ} :
    ℓ ∈ lineSet Q ↔ (∀ p ∈ Q, ℓ p ≤ p) ∧ ∀ p ∉ Q, ℓ p = 0 := by
  classical
  rw [lineSet, mem_image]
  constructor
  · grind
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun p _ => ℓ p, mem_pi.2 fun p hp => mem_range.2 <| Nat.lt_succ_of_le <| h₁ p hp, ?_⟩
    grind

/-- If every point of `t` has `N ≠ 0` preimages in `s` under `f`, then the average of `F ∘ f`
over `s` is the average of `F` over `t`. -/
theorem average_comp_eq {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β} {f : α → β}
    (hf : ∀ x ∈ s, f x ∈ t) {N : ℕ} (hN : ∀ y ∈ t, #{x ∈ s | f x = y} = N) (hN0 : N ≠ 0)
    (F : β → ℂ) :
    ((#s : ℂ))⁻¹ * ∑ x ∈ s, F (f x) = ((#t : ℂ))⁻¹ * ∑ y ∈ t, F y := by
  have hs : #s = #t * N := by
    rw [card_eq_sum_card_fiberwise hf, sum_congr rfl hN, sum_const, smul_eq_mul]
  have hsum : ∑ x ∈ s, F (f x) = N * ∑ y ∈ t, F y := by
    rw [← sum_fiberwise_of_maps_to hf, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_congr rfl fun x hx => by rw [mem_filter.1 hx |>.2], sum_const, hN y hy, nsmul_eq_mul]
  rw [hs, hsum, Nat.cast_mul, mul_inv, mul_assoc, ← mul_assoc (N : ℂ)⁻¹, inv_mul_cancel₀ <| Nat.cast_ne_zero.2 hN0,
    one_mul]

section
variable {R : Type*} [CommRing R]

/-- The first row of an element of `SL₂(R)` is unimodular. -/
theorem isCoprime_row (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    IsCoprime (g 0 0) <| g 0 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact ⟨g 1 1, -g 1 0, by linear_combination h⟩

/-- A row `(u, c)` with `a u + b c = 1` is the first row of exactly `|R|` elements of `SL₂(R)`:
the second rows are `(-b + t u, a + t c)` for `t ∈ R`. -/
theorem card_filter_row_eq [Fintype R] [DecidableEq R] {u c : R}
    (h : IsCoprime u c) :
    #{g : Matrix.SpecialLinearGroup (Fin 2) R | g 0 0 = u ∧ g 0 1 = c} = Fintype.card R := by
  obtain ⟨a, b, hab⟩ := h
  -- step: the matrix with second row `(-b + t u, a + t c)`
  let i : R → Matrix.SpecialLinearGroup (Fin 2) R := fun t =>
    ⟨!![u, c; -b + t * u, a + t * c], by rw [Matrix.det_fin_two_of]; linear_combination hab⟩
  rw [← card_univ]
  refine card_nbij' i (fun g => a * g 1 0 + b * g 1 1) (fun t _ => ?_) (fun g _ => mem_univ _)
    (fun t _ => ?_) (fun g hg => ?_) |>.symm
  · exact mem_coe.2 <| mem_filter.2 ⟨mem_univ _, rfl, rfl⟩
  · simp only [i]
    simp
    linear_combination t * hab
  · obtain ⟨hu, hc⟩ := mem_filter.1 hg |>.2
    have hdet := g.2
    rw [Matrix.det_fin_two, hu, hc] at hdet
    refine Subtype.ext ?_
    ext k l
    fin_cases k <;> fin_cases l
    · simp [i, hu]
    · simp [i, hc]
    · simp [i]
      linear_combination b * hdet + g 1 0 * hab
    · simp [i]
      linear_combination -a * hdet + g 1 1 * hab

end

/-- The kernel line `[(c, -u)]_p` of the first row `(u, c)` of `g` modulo `p`. -/
def matLine {S : ℕ} (p : ℕ) (g : Matrix (Fin 2) (Fin 2) <| ZMod S) : ℕ :=
  lineOf p ((g 0 1 |>.val : ℤ), -(g 0 0 |>.val : ℤ))

/-- The kernel line `[(c, -u)]_p` of a row `z = (u, c)` over `ℤ/p`. -/
def localLine (p : ℕ) (z : ZMod p × ZMod p) : ℕ :=
  if z.2 = 0 then p else (-z.1 * z.2⁻¹).val

/-- `matLine` is the local line of the first row reduced modulo `p`. -/
theorem matLine_eq {S : ℕ} (p : ℕ) (g : Matrix (Fin 2) (Fin 2) <| ZMod S) :
    matLine p g = localLine p ((g 0 0 |>.val : ZMod p), (g 0 1 |>.val : ZMod p)) := by
  simp only [matLine, lineOf, localLine, Int.cast_natCast, Int.cast_neg, neg_mul]

section
variable {p : ℕ} [NeZero p]

/-- A local line is at most `p`. -/
theorem localLine_le (z : ZMod p × ZMod p) : localLine p z ≤ p := by
  unfold localLine
  split_ifs
  · exact le_rfl
  · exact ZMod.val_lt _ |>.le

/-- Over `ℤ/p`, each line `l ≤ p` contains exactly `p - 1` nonzero rows. -/
theorem card_localLine_eq (hp : p.Prime) {l : ℕ} (hl : l ≤ p) :
    #{z : ZMod p × ZMod p | z ≠ 0 ∧ localLine p z = l} = p - 1 := by
  have := Fact.mk hp
  rw [← show #(univ.erase (0 : ZMod p)) = p - 1 by
    rw [card_erase_of_mem <| mem_univ _, card_univ, ZMod.card]]
  rcases hl.lt_or_eq with hl | hl
  · -- step: for `l < p`, the line consists of the rows `(-l y, y)`, `y ≠ 0`
    have hiff : ∀ z : ZMod p × ZMod p,
        z ≠ 0 ∧ localLine p z = l ↔ z.2 ≠ 0 ∧ z.1 = -(l : ZMod p) * z.2 := by
      intro z
      by_cases hz : z.2 = 0
      · simp only [localLine, hz, ↓reduceIte, hl.ne', and_false, ne_eq, not_true_eq_false,
          false_and]
      · have hz' : z ≠ 0 := fun h => hz <| by rw [h]; rfl
        simp only [localLine, hz, ↓reduceIte, ne_eq, hz', not_false_eq_true, true_and]
        have hval : ∀ w : ZMod p, w.val = l ↔ w = l := fun w =>
          ⟨fun h => by rw [← h, ZMod.natCast_zmod_val], fun h => by rw [h, ZMod.val_cast_of_lt hl]⟩
        rw [hval]
        grind
    refine card_nbij' Prod.snd (fun y => (-(l : ZMod p) * y, y)) (fun z hz => ?_)
      (fun y hy => ?_) (fun z hz => ?_) fun y _ => rfl
    · grind
    · grind
    grind
  · -- step: the line `p` consists of the rows `(x, 0)`, `x ≠ 0`
    rw [hl]
    have hiff : ∀ z : ZMod p × ZMod p, z ≠ 0 ∧ localLine p z = p ↔ z.1 ≠ 0 ∧ z.2 = 0 := by
      intro z
      by_cases hz : z.2 = 0
      · simp only [localLine, hz, ↓reduceIte, and_true, ne_eq]
        exact not_congr ⟨fun h => by rw [h]; rfl, fun h => Prod.ext h hz⟩
      · simp only [localLine, hz, ↓reduceIte, ZMod.val_lt _ |>.ne, and_false]
    refine card_nbij' Prod.fst (fun x => (x, 0)) (fun z hz => ?_) (fun x hx => ?_)
      (fun z hz => ?_) fun x _ => rfl
    · grind
    · grind
    grind

end

section
variable {P : Finset ℕ}

/-- Reduction `ℤ/S → ∏_{p ∈ P} ℤ/p` modulo the primes of `P`, for `S = ∏_{p ∈ P} p`. -/
def reduce {S : ℕ} (hS : ∏ p ∈ P, p = S) : ZMod S →+* ∀ p : P, ZMod p :=
  RingHom.pi fun p => ZMod.castHom (by rw [← hS]; exact dvd_prod_of_mem (fun p => p) p.2) _

variable (hP : ∀ p ∈ P, p.Prime) {S : ℕ} [NeZero S] (hS : ∏ p ∈ P, p = S)

/-- The reduction of `x` modulo `p` is the cast of its representative. -/
theorem reduce_apply (x : ZMod S)
    (p : P) : reduce hS x p = (x.val : ZMod p) :=
  ZMod.cast_eq_val x

include hP in
/-- **Chinese remainder theorem**: for `S = ∏_{p ∈ P} p` with `P` a set of primes, the
reduction `ℤ/S → ∏_{p ∈ P} ℤ/p` is bijective. -/
theorem bijective_reduce : Function.Bijective <| reduce hS := by
  have : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨hP p p.2 |>.ne_zero⟩
  have hinj : Function.Injective <| reduce hS := by
    refine injective_iff_map_eq_zero _ |>.2 fun x hx => ?_
    have hdvd : ∏ p ∈ P, p ∣ x.val := by
      refine prod_primes_dvd _ (fun p hp => hP p hp |>.prime) fun p hp => ?_
      have := congrFun hx ⟨p, hp⟩
      rwa [reduce_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at this
    rw [hS] at hdvd
    exact ZMod.val_eq_zero x |>.1 <| Nat.eq_zero_of_dvd_of_lt hdvd <| ZMod.val_lt x
  refine Fintype.bijective_iff_injective_and_card _ |>.2 ⟨hinj, ?_⟩
  rw [Fintype.card_pi, ZMod.card, ← hS, ← prod_coe_sort]
  simp

end

open scoped Classical in
/-- For every assignment `m` of lines at the primes of `P`, exactly `∏_{p ∈ P} (p - 1)`
unimodular rows over `ℤ/S` have kernel line `m p` modulo every `p ∈ P`: by the Chinese
remainder theorem a row is unimodular iff it is nonzero modulo every `p ∈ P`. -/
theorem card_rows_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {S : ℕ} [NeZero S]
    (hS : ∏ p ∈ P, p = S) {m : ℕ → ℕ} (hm : ∀ p ∈ P, m p ≤ p) :
    #{r : ZMod S × ZMod S | IsCoprime r.1 r.2 ∧
        ∀ p ∈ P, localLine p ((r.1.val : ZMod p), (r.2.val : ZMod p)) = m p} =
      ∏ p ∈ P, (p - 1) := by
  have : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨(hP p p.2).ne_zero⟩
  have hψ := bijective_reduce hP hS
  set ψ := reduce hS
  set B : ∀ p : P, Finset (ZMod p × ZMod p) := fun p => {z | z ≠ 0 ∧ localLine p z = m p}
  -- step: a row is unimodular iff it is nonzero modulo every `p ∈ P`
  have hco : ∀ u c : ZMod S, IsCoprime u c ↔ ∀ p : P, (ψ u p, ψ c p) ≠ 0 := by
    intro u c
    constructor
    · rintro ⟨a, b, hab⟩ p h
      have := Fact.mk <| hP p p.2
      have h' := congrFun (congrArg ψ hab) p
      simp only [map_add, map_mul, map_one, Pi.add_apply, Pi.mul_apply, Pi.one_apply,
        Prod.mk_eq_zero.1 h, mul_zero, add_zero] at h'
      exact zero_ne_one h'
    · intro h
      have hp : ∀ p : P, IsCoprime (ψ u p) <| ψ c p := by
        intro p
        have := Fact.mk <| hP p p.2
        by_cases hu : ψ u p = 0
        · have hc : ψ c p ≠ 0 := fun hc => h p <| by rw [hu, hc]; rfl
          exact ⟨0, (ψ c p)⁻¹, by simp [hc]⟩
        · exact ⟨(ψ u p)⁻¹, 0, by simp [hu]⟩
      choose a b hab using hp
      obtain ⟨a', ha'⟩ := hψ.2 a
      obtain ⟨b', hb'⟩ := hψ.2 b
      refine ⟨a', b', hψ.1 ?_⟩
      rw [map_add, map_mul, map_mul, map_one, ha', hb']
      exact funext hab
  -- step: the rows with lines `m` correspond to the tuples of rows in `B p`
  have hmem : ∀ r : ZMod S × ZMod S, (IsCoprime r.1 r.2 ∧
      ∀ p ∈ P, localLine p ((r.1.val : ZMod p), (r.2.val : ZMod p)) = m p) ↔
        (fun p => (ψ r.1 p, ψ r.2 p)) ∈ Fintype.piFinset B := by
    intro r
    simp only [hco, Fintype.mem_piFinset, B, mem_filter, mem_univ, true_and, ψ, reduce_apply,
      Subtype.forall, forall_and]
  rw [← prod_coe_sort, ← prod_congr rfl fun (p : P) _ => card_localLine_eq (hP p p.2) <| hm p p.2,
    ← Fintype.card_piFinset]
  refine card_nbij (fun r p => (ψ r.1 p, ψ r.2 p)) (fun r hr => ?_) (fun r _ r' _ h => ?_)
    fun x hx => ?_
  · grind
  · exact Prod.ext (hψ.1 <| funext fun p => congrArg Prod.fst <| congrFun h p)
      <| hψ.1 <| funext fun p => congrArg Prod.snd <| congrFun h p
  · obtain ⟨u, hu⟩ := hψ.2 fun p => (x p).1
    obtain ⟨c, hc⟩ := hψ.2 fun p => (x p).2
    have hx' : (fun p => (ψ (u, c).1 p, ψ (u, c).2 p)) = x := by
      funext p
      simp only [hu, hc]
    refine ⟨(u, c), mem_filter.2 ⟨mem_univ _, (hmem _).2 ?_⟩, hx'⟩
    rw [hx']
    exact hx

/-- Every assignment `m` of lines at the primes of `P` is the assignment of kernel lines of
exactly `S ∏_{p ∈ P} (p - 1)` elements of `SL₂(ℤ/S)`. -/
theorem card_matLine_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {S : ℕ} [NeZero S]
    (hS : ∏ p ∈ P, p = S) {m : ℕ → ℕ} (hm : ∀ p ∈ P, m p ≤ p) :
    #{g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S) | ∀ p ∈ P, matLine p g.1 = m p} =
      S * ∏ p ∈ P, (p - 1) := by
  classical
  rw [← card_rows_eq hP hS hm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine (card_eq_sum_card_fiberwise (f := fun g => (g 0 0, g 0 1)) fun g hg => ?_).trans
    <| sum_congr rfl fun r hr => ?_
  · exact mem_filter.2 ⟨mem_univ _, isCoprime_row g, fun p hp => by
      rw [← matLine_eq]; exact (mem_filter.1 hg).2 p hp⟩
  rw [filter_filter]
  refine ((congrArg card (filter_congr fun g _ => ?_)).trans
    (card_filter_row_eq (mem_filter.1 hr).2.1)).trans <| ZMod.card S
  constructor
  · grind
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun p hp => ?_, Prod.ext h₁ h₂⟩
    rw [matLine_eq, h₁, h₂]
    exact (mem_filter.1 hr).2.2 p hp

/-- **RR5 (lines)**: for `S = ∏_{p ∈ P} p` with `P` a set of band primes, and `G` depending
only on the lines at the primes of `P`, the average of `G` at the kernel lines over
`SL₂(ℤ/S)` is the average over independent uniform lines. -/
theorem average_matLine_eq_lineAverage (x : ℝ) (d : Data K) {P : Finset ℕ}
    (hP : P ⊆ bandPrimes x d) (S : ℕ) [NeZero S] (hS : ∏ p ∈ P, p = S) (G : (ℕ → ℕ) → ℂ)
    (hG : ∀ ℓ ℓ' : ℕ → ℕ, (∀ p ∈ P, ℓ p = ℓ' p) → G ℓ = G ℓ') :
    ((Fintype.card <| Matrix.SpecialLinearGroup (Fin 2) <| ZMod S : ℂ))⁻¹ *
        ∑ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S), G (matLine · g.1) =
      lineAverage x d G := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 <| hP hp
    exact prime_of_mem_band hi
  -- step: restriction of a line assignment to the primes of `P`
  set ρ : (ℕ → ℕ) → ℕ → ℕ := fun ℓ p => if p ∈ P then ℓ p else 0
  have hρ : ∀ ℓ, G (ρ ℓ) = G ℓ := fun ℓ => hG _ _ fun p hp => by simp [ρ, hp]
  have hρmem : ∀ ℓ : ℕ → ℕ, (∀ p ∈ P, ℓ p ≤ p) → ρ ℓ ∈ lineSet P := fun ℓ h =>
    mem_lineSet.2 ⟨fun p hp => by simpa [ρ, hp] using h p hp, fun p hp => by simp [ρ, hp]⟩
  have hρeq : ∀ ℓ m : ℕ → ℕ, m ∈ lineSet P → (ρ ℓ = m ↔ ∀ p ∈ P, ℓ p = m p) := by
    intro ℓ m hm
    constructor
    · grind
    · intro h
      funext p
      by_cases hp : p ∈ P
      · simp [ρ, hp, h p hp]
      · simp [ρ, hp, mem_lineSet.1 hm |>.2 p hp]
  -- step: the average over `SL₂(ℤ/S)` is the average over `lineSet P`
  have h₁ : ((Fintype.card <| Matrix.SpecialLinearGroup (Fin 2) <| ZMod S : ℂ))⁻¹ *
      ∑ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S), G (matLine · g.1) =
        ((#(lineSet P) : ℂ))⁻¹ * ∑ m ∈ lineSet P, G m := by
    rw [← card_univ, ← sum_congr rfl fun g _ => hρ (matLine · g.1)]
    refine average_comp_eq (fun g _ => hρmem _ fun p hp => ?_) (N := S * ∏ p ∈ P, (p - 1))
      (fun m hm => ?_) ?_ G
    · have : NeZero p := ⟨hPp p hp |>.ne_zero⟩
      rw [matLine_eq]
      exact localLine_le _
    · rw [← card_matLine_eq hPp hS (mem_lineSet.1 hm).1]
      exact congrArg card <| filter_congr fun g _ => hρeq _ m hm
    · refine mul_ne_zero (NeZero.ne S) <| prod_ne_zero_iff.2 fun p hp => ?_
      have := hPp p hp |>.two_le
      omega
  -- step: the line average is the average over `lineSet P`
  have h₂ : lineAverage x d G = ((#(lineSet P) : ℂ))⁻¹ * ∑ m ∈ lineSet P, G m := by
    rw [lineAverage, lineAssignments_eq_lineSet, ← sum_congr rfl fun ℓ _ => hρ ℓ]
    refine average_comp_eq (fun ℓ hℓ => hρmem ℓ fun p hp => mem_lineSet.1 hℓ |>.1 p <| hP hp)
      (N := #(lineSet (bandPrimes x d \ P))) (fun m hm => ?_)
      (card_ne_zero_of_mem (s := lineSet (bandPrimes x d \ P)) (a := 0)
        <| mem_lineSet.2 ⟨fun p _ => Nat.zero_le p, fun _ _ => rfl⟩) G
    have hm' := mem_lineSet.1 hm
    -- step: the fibre over `m` is a copy of the line assignments off `P`
    refine card_nbij' (fun ℓ p => if p ∈ P then 0 else ℓ p) (fun k p => if p ∈ P then m p else k p)
      (fun ℓ hℓ => ?_) (fun k hk => ?_) (fun ℓ hℓ => ?_) fun k hk => ?_
    · obtain ⟨hℓ, -⟩ := mem_filter.1 hℓ
      refine mem_coe.2 <| mem_lineSet.2 ⟨fun p hp => ?_, fun p hp => ?_⟩
      · simp [mem_sdiff.1 hp |>.2, mem_lineSet.1 hℓ |>.1 p (mem_sdiff.1 hp).1]
      · by_cases hpP : p ∈ P
        · simp [hpP]
        · simp only [hpP, ↓reduceIte]
          exact mem_lineSet.1 hℓ |>.2 p fun h => hp <| mem_sdiff.2 ⟨h, hpP⟩
    · have hk' := mem_lineSet.1 <| mem_coe.1 hk
      refine mem_coe.2 <| mem_filter.2 ⟨mem_lineSet.2 ⟨fun p hp => ?_, fun p hp => ?_⟩, ?_⟩
      · grind
      · grind
      grind
    · grind
    · have hk' := mem_lineSet.1 <| mem_coe.1 hk
      funext p
      by_cases hpP : p ∈ P
      · grind
      · simp [hpP]
  rw [h₁, h₂]

end

/-!
# Root equidistribution for functions of the lines

RR4 of `blueprint/one_sided_type_ii.md` §15, combined with RR5. The integer roots of a box
are the primitive `(u, v)` with `u/U ∈ [a₁, b₁)`, `v/V ∈ [a₂, b₂)` and `c/u ∈ [a₃, b₃)`,
`c = rootC u v` (`boxRoots`). For a function `G` of the lines at a set `P` of band primes,
`S = ∏_{p ∈ P} p`,

`|∑_{P₀ ∈ box} G(ℓ(P₀)) - c₂ U V |box| 𝔼_ℓ G| ≤ ‖G‖_∞ S⁶ · C₀ U V min(U, V)^{-1/5}`.

The lines `ℓ(P₀)_p = [(c, -u)]_p` are the kernel lines of the root matrix `g = (u c; v d)`
modulo `S`. Sort the roots by `g mod S ∈ SL₂(ℤ/S)` and apply `abs_rootCount_sub_le` to each
class: the main terms add up to `c₂ U V |box|` times the average over `SL₂(ℤ/S)`, which is the
independent line average by RR5; the errors add up to at most `|SL₂(ℤ/S)| ≤ S⁴` times one
root-count error.
-/

open Finset
variable {K : ℕ}

/-- The integer roots of a box: the primitive `(u, v)` with `u/U ∈ [a₁, b₁)`,
`v/V ∈ [a₂, b₂)` and `c/u ∈ [a₃, b₃)`, the set counted by `rootCount`. -/
def boxRoots (U V a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Finset (ℕ × ℕ) :=
  (Icc ⌈a₁ * U⌉₊ ⌊b₁ * U⌋₊ ×ˢ Icc ⌈a₂ * V⌉₊ ⌊b₂ * V⌋₊).filter fun P =>
    Nat.Coprime P.1 P.2 ∧ (P.1 : ℝ) < b₁ * U ∧ (P.2 : ℝ) < b₂ * V ∧
      a₃ ≤ (rootC P.1 P.2 : ℝ) / P.1 ∧ (rootC P.1 P.2 : ℝ) / P.1 < b₃

/-- Root equidistribution with the constant `C₀`: for every box of `[1, 16] × [1, 2] × [0, 1]`
at scales `U, V ≥ 2`, and every function `G` of the lines at a set `P` of band primes,
bounded by `M`, the sum of `G(ℓ(P₀))` over the roots of the box is
`c₂ U V |box| 𝔼_ℓ G` up to `M S⁶ C₀ U V min(U, V)^{-1/5}`, `S = ∏_{p ∈ P} p`. -/
def RootEquidist (K : ℕ) (C₀ : ℝ) : Prop :=
  ∀ (x : ℝ) (d : Data K) (U V : ℝ), 2 ≤ U → 2 ≤ V →
    ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ, 1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 → 1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 2 →
      0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
    ∀ P : Finset ℕ, P ⊆ bandPrimes x d → ∀ (G : (ℕ → ℕ) → ℂ) (M : ℝ),
      (∀ ℓ ℓ' : ℕ → ℕ, (∀ p ∈ P, ℓ p = ℓ' p) → G ℓ = G ℓ') → (∀ ℓ, ‖G ℓ‖ ≤ M) →
      ‖∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) -
          ((primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) : ℝ) : ℂ) *
            lineAverage x d G‖ ≤
        M * (∏ p ∈ P, (p : ℝ)) ^ 6 * (C₀ * U * V * min U V ^ (-(1 / 5 : ℝ)))

/-- The line `[z]_p` depends on `z` only modulo `p`: for `p ∣ S`, the lines of the residues
`(c, -u) mod S` and of `(c, -u)` agree. -/
theorem lineOf_val_eq {S p : ℕ} [NeZero S] (hp : p ∣ S) (u c : ℕ) :
    lineOf p ((((c : ZMod S).val : ℕ) : ℤ), -(((u : ZMod S).val : ℕ) : ℤ)) =
      lineOf p ((c : ℤ), -(u : ℤ)) := by
  simp only [lineOf, Int.cast_natCast, Int.cast_neg]
  simp only [ZMod.natCast_val, ZMod.cast_natCast hp]

/-- `|SL₂(ℤ/S)| ≤ S⁴`. -/
theorem card_SL_le (S : ℕ) [NeZero S] :
    (Fintype.card <| Matrix.SpecialLinearGroup (Fin 2) <| ZMod S : ℝ) ≤ (S : ℝ) ^ 4 := by
  have h := Fintype.card_le_of_injective _
    <| Subtype.val_injective (p := fun A : Matrix (Fin 2) (Fin 2) <| ZMod S => A.det = 1)
  have hcard : Fintype.card (Matrix (Fin 2) (Fin 2) <| ZMod S) = S ^ 4 := by
    rw [Fintype.card_eq_nat_card]
    simp [Matrix, ← pow_mul]
  exact_mod_cast h.trans hcard.le

/-- **RR4 with RR5**: root equidistribution holds with some constant `C₀ ≥ 0`. -/
theorem exists_rootEquidist (K : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ RootEquidist K C₀ := by
  obtain ⟨C, hC⟩ := abs_rootCount_sub_le
  refine ⟨max C 0, le_max_right _ _, fun x d U V hU hV a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂
    hb₂ ha₃ hab₃ hb₃ P hP G M hG hM => ?_⟩
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 <| hP hp
    exact prime_of_mem_band hi
  set S := ∏ p ∈ P, p with hS
  have : NeZero S := ⟨prod_ne_zero_iff.2 fun p hp => (hPp p hp).ne_zero⟩
  have hSsq := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.1
      <| (Nat.coprime_primes (hPp p hp) (hPp q hq)).2 hpq)
    fun p hp => (hPp p hp).prime.squarefree
  have hM0 := (norm_nonneg _).trans <| hM 0
  -- step: the root matrix modulo `S`, an element of `SL₂(ℤ/S)` at the roots of the box
  set mat : ℕ × ℕ → Matrix (Fin 2) (Fin 2) (ZMod S) := fun P₀ =>
    !![(P₀.1 : ZMod S), (rootC P₀.1 P₀.2 : ZMod S); (P₀.2 : ZMod S),
      (rootD P₀.1 P₀.2 : ZMod S)]
  set cls : ℕ × ℕ → Matrix.SpecialLinearGroup (Fin 2) (ZMod S) := fun P₀ =>
    if h : (mat P₀).det = 1 then ⟨mat P₀, h⟩ else 1
  have hdet : ∀ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, (mat P₀).det = 1 := by
    intro P₀ hP₀
    obtain ⟨hbox, hco, -⟩ := mem_filter.1 hP₀
    have h₁ : ⌈a₁ * U⌉₊ ≤ P₀.1 := (mem_Icc.1 (mem_product.1 hbox).1).1
    exact RootResidue.det_root_matrix ((Nat.ceil_pos.2 (by nlinarith)).trans_le h₁) hco
  have hcls : ∀ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, (cls P₀).1 = mat P₀ := fun P₀ hP₀ => by
    simp only [cls, hdet P₀ hP₀, ↓reduceDIte]
  -- step: the lines of a root are the kernel lines of its matrix modulo `S`
  have hlines : ∀ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃,
      G (rootLines P₀) = G (matLine · (cls P₀).1) := fun P₀ hP₀ =>
    hG _ _ fun p hp => by
      rw [hcls P₀ hP₀, rootLines, matLine, ← lineOf_val_eq <| dvd_prod_of_mem (fun p => p) hp]
      rfl
  -- step: sort the roots by their matrix modulo `S`
  have hsum : ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) =
      ∑ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
        (rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℂ) * G (matLine · g₀.1) := by
    rw [sum_congr rfl hlines, ← sum_fiberwise_of_maps_to (t := univ) (g := cls)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun g₀ _ => ?_
    rw [sum_congr rfl fun P₀ hP₀ => by rw [(mem_filter.1 hP₀).2], sum_const, nsmul_eq_mul]
    refine congrArg (fun n : ℕ => (n : ℂ) * G (matLine · g₀.1)) ?_
    rw [rootCount, boxRoots, filter_filter]
    refine congrArg card <| filter_congr fun P₀ hP₀ => ?_
    constructor
    · rintro ⟨hQ, hg⟩
      exact ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2, by rw [← hg, hcls P₀ <| mem_filter.2 ⟨hP₀, hQ⟩]⟩
    · rintro ⟨h₁, h₂, h₃, h₄, h₅, hg⟩
      exact ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, Subtype.ext <| (hcls P₀ (mem_filter.2 ⟨hP₀, h₁, h₂, h₃, h₄, h₅⟩)).trans hg⟩
  -- step: the main term is the average over `SL₂(ℤ/S)`, the independent line average (RR5)
  have hdiff : ∑ P₀ ∈ boxRoots U V a₁ b₁ a₂ b₂ a₃ b₃, G (rootLines P₀) -
      ((primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) : ℝ) : ℂ) *
        lineAverage x d G =
      ∑ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
        (((rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) -
          primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
            Fintype.card (Matrix.SpecialLinearGroup (Fin 2) <| ZMod S) : ℝ) : ℂ) *
          G (matLine · g₀.1) := by
    rw [hsum, ← average_matLine_eq_lineAverage x d hP S rfl G hG, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun g₀ _ => ?_
    push_cast
    ring
  -- step: one root-count error for each of the `|SL₂(ℤ/S)| ≤ S⁴` classes
  set E := max C 0 * U * V * min U V ^ (-(1 / 5 : ℝ))
  have hE : 0 ≤ E := by
    have : 0 ≤ min U V ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ max C 0 := le_max_right _ _
    positivity
  have hterm : ∀ g₀ : Matrix.SpecialLinearGroup (Fin 2) <| ZMod S,
      ‖(((rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) -
          primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
            Fintype.card (Matrix.SpecialLinearGroup (Fin 2) <| ZMod S) : ℝ) : ℂ) *
          G (matLine · g₀.1)‖ ≤ (S : ℝ) ^ 2 * E * M := by
    intro g₀
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((hC U V hU hV S hSsq g₀ a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃
      hab₃ hb₃).trans ?_) (hM _) (norm_nonneg _) <| by positivity
    calc _
        = C * (U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ))) := by ring
      _ ≤ (S : ℝ) ^ 2 * E := le_of_le_of_eq (mul_le_mul_of_nonneg_right (le_max_left _ _) <| by
            have : 0 ≤ min U V ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg (by positivity) _
            positivity) <| by ring
  have hS4 := card_SL_le S
  rw [hdiff, show (∏ p ∈ P, (p : ℝ)) = (S : ℝ) by rw [hS, Nat.cast_prod]]
  refine (norm_sum_le _ _).trans <| (sum_le_sum fun g₀ _ => hterm g₀).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  calc _ ≤ (S : ℝ) ^ 4 * (S : ℝ) ^ 2 * (E * M) :=
      le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS4 <| by positivity) <| mul_nonneg hE hM0
    _ = _ := by ring

end Erdos408.OneSided
