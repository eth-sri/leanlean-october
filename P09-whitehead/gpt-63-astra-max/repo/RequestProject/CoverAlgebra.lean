module

public import RequestProject.Presentations

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Comb

variable {α : Type u} [DecidableEq α] {J : Type u}

/-! ### Hurewicz in degree one for a presentation complex -/
/-! ### The exponent-sum homomorphism -/

/-- The exponent-sum vector of a word in the free group. -/
def expVec : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun a => Multiplicative.ofAdd (Finsupp.single a 1)

section

omit [DecidableEq α]

@[simp] theorem expVec_of (a : α) :
    expVec (FreeGroup.of a) = Multiplicative.ofAdd (Finsupp.single a 1) := by
  simp [expVec]

theorem pathChain_append (l l' : List (α × Bool)) :
    pathChain (l ++ l') = pathChain l + pathChain l' := by
  simp [pathChain]

theorem expVec_single_germ (x : α × Bool) :
    expVec (FreeGroup.mk [x]) = Multiplicative.ofAdd (pathChain [x]) := by
  obtain ⟨a, b⟩ := x
  cases b <;> rfl

/-- The exponent-sum vector of a word is the one-chain carried by the edge path spelling
it. -/
theorem expVec_pathChain (L : List (α × Bool)) :
    expVec (FreeGroup.mk L) = Multiplicative.ofAdd (pathChain L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
      rw [show (x :: L) = [x] ++ L from rfl, ← FreeGroup.mul_mk, map_mul, ih,
        pathChain_append, expVec_single_germ]
      rfl

end

variable (ρ : J → FreeGroup α)

/-! ### The presentation complex -/

@[simp] theorem bdry1_presComplex c : bdry1 (presComplex ρ) c = 0 := by
  induction c using Finsupp.induction_linear <;> simp_all [bdry1]

theorem bdry2_pres_single j :
    bdry2 (presComplex ρ) (Finsupp.single j 1)
      = Multiplicative.toAdd (expVec (ρ j)) := by
  rw [bdry2_single, one_smul]
  have h : (presComplex ρ).att j = (ρ j).toWord := rfl
  rw [h]
  conv_rhs => rw [← FreeGroup.mk_toWord (x := ρ j)]
  rw [expVec_pathChain]
  rfl

end FiniteChains.Comb

namespace FiniteChains

section

open FreeGroup
variable {α : Type*} (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]

/-! ### Schreier transversals for a normal subgroup of a free group -/

/-- The lengths of the words representing the coset `q`. -/
def cosetLengths q :=
  {n | ∃ L : List (α × Bool), L.length = n ∧
    (QuotientGroup.mk (FreeGroup.mk L) : FreeGroup α ⧸ Nsub) = q}

/-- The length of a shortest word representing the coset `q`. -/
def clen q := sInf (cosetLengths Nsub q)

section

omit [Nsub.Normal]

theorem cosetLengths_nonempty q : (cosetLengths Nsub q).Nonempty := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨L, rfl⟩ := Quot.exists_rep w
  exact ⟨L.length, L, rfl, rfl⟩

theorem clen_mem q : clen Nsub q ∈ cosetLengths Nsub q :=
  Nat.sInf_mem (cosetLengths_nonempty Nsub q)

theorem clen_le {q : FreeGroup α ⧸ Nsub} {L : List (α × Bool)}
    (h : (QuotientGroup.mk (FreeGroup.mk L)) = q) :
    clen Nsub q ≤ L.length :=
  Nat.sInf_le ⟨L, rfl, h⟩

end

theorem clen_eq_zero_iff {q : FreeGroup α ⧸ Nsub} : clen Nsub q = 0 ↔ q = 1 := by
  constructor
  · intro h
    obtain ⟨L, hL, hLq⟩ := clen_mem Nsub q
    grind [FreeGroup.one_eq_mk, QuotientGroup.mk_one]
  · rintro rfl
    have : clen Nsub (1 : FreeGroup α ⧸ Nsub) ≤ ([] : List (α × Bool)).length :=
      clen_le Nsub rfl
    simpa using this

/-- Every nontrivial coset is obtained from a coset of smaller minimal length by
appending one letter. -/
theorem exists_parent {q : FreeGroup α ⧸ Nsub} (h : clen Nsub q ≠ 0) :
    ∃ py : (FreeGroup α ⧸ Nsub) × (α × Bool),
      clen Nsub py.1 + 1 = clen Nsub q ∧
        py.1 * (QuotientGroup.mk (FreeGroup.mk [py.2])) = q := by
  obtain ⟨L, hL, hLq⟩ := clen_mem Nsub q
  rcases List.eq_nil_or_concat L with rfl | ⟨L', y, rfl⟩
  · exact absurd (by simp [← hL]) h
  · rw [List.concat_eq_append] at hL hLq
    refine ⟨⟨QuotientGroup.mk (FreeGroup.mk L'), y⟩, ?_, ?_⟩
    · have hmul : (QuotientGroup.mk (FreeGroup.mk L')) *
          (QuotientGroup.mk (FreeGroup.mk [y])) = q := by
        rw [← QuotientGroup.mk_mul]
        rw [show FreeGroup.mk L' * FreeGroup.mk [y] = FreeGroup.mk (L' ++ [y]) from rfl]
        exact hLq
      have hup : clen Nsub (QuotientGroup.mk (FreeGroup.mk L')) ≤ L'.length :=
        clen_le Nsub rfl
      have hdown : clen Nsub q ≤ clen Nsub (QuotientGroup.mk (FreeGroup.mk L')) + 1 := by
        obtain ⟨M, hM, hMq⟩ := clen_mem Nsub (QuotientGroup.mk (FreeGroup.mk L'))
        have : (QuotientGroup.mk (FreeGroup.mk (M ++ [y]))) = q := by
          rw [show FreeGroup.mk (M ++ [y]) = FreeGroup.mk M * FreeGroup.mk [y] from rfl,
            QuotientGroup.mk_mul, hMq, hmul]
        have := clen_le Nsub this
        simpa [hM] using this
      have hlen : (L' ++ [y]).length = L'.length + 1 := by simp
      have hp : clen Nsub (QuotientGroup.mk (FreeGroup.mk L')) + 1 = clen Nsub q := by omega
      exact hp
    · rw [← QuotientGroup.mk_mul]
      rw [show FreeGroup.mk L' * FreeGroup.mk [y] = FreeGroup.mk (L' ++ [y]) from rfl]
      exact hLq

/-- The parent coset and the last letter chosen for a nontrivial coset. -/
def parentData {q : FreeGroup α ⧸ Nsub} (h : clen Nsub q ≠ 0) :=
  (exists_parent Nsub h).choose

theorem parentData_clen {q : FreeGroup α ⧸ Nsub} (h : clen Nsub q ≠ 0) :
    clen Nsub (parentData Nsub h).1 + 1 = clen Nsub q :=
  (exists_parent Nsub h).choose_spec.1

theorem parentData_mul {q : FreeGroup α ⧸ Nsub} (h : clen Nsub q ≠ 0) :
    (parentData Nsub h).1 *
      (QuotientGroup.mk (FreeGroup.mk [(parentData Nsub h).2])) = q :=
  (exists_parent Nsub h).choose_spec.2

theorem parentData_clen_lt {q : FreeGroup α ⧸ Nsub} (h : clen Nsub q ≠ 0) :
    clen Nsub (parentData Nsub h).1 < clen Nsub q := by
  have := parentData_clen Nsub h
  omega

/-- The chosen representative of a coset: the Schreier transversal. -/
def rep q :=
  if h : clen Nsub q = 0 then 1
  else rep (parentData Nsub h).1 * FreeGroup.mk [(parentData Nsub h).2]
termination_by clen Nsub q
decreasing_by exact parentData_clen_lt Nsub h

theorem rep_of_clen_eq_zero {q : FreeGroup α ⧸ Nsub} (h : clen Nsub q = 0) : rep Nsub q = 1 := by
  simp [rep, h]

@[simp] theorem rep_one : rep Nsub 1 = 1 :=
  rep_of_clen_eq_zero Nsub ((clen_eq_zero_iff Nsub).2 rfl)

/-- The recursive shape of the representatives: a nontrivial representative is a shorter
representative followed by one letter. -/
theorem rep_mul_letter {q : FreeGroup α ⧸ Nsub} (h : clen Nsub q ≠ 0) :
    rep Nsub q = rep Nsub (parentData Nsub h).1 * FreeGroup.mk [(parentData Nsub h).2] := by
  rw [rep]
  simp [h]

/-- The chosen representative does represent the coset. -/
@[simp] theorem mk_rep q :
    (QuotientGroup.mk (rep Nsub q)) = q := by
  have key : ∀ n : ℕ, ∀ q : FreeGroup α ⧸ Nsub, clen Nsub q ≤ n →
      (QuotientGroup.mk (rep Nsub q)) = q := by
    intro n
    induction n with
    | zero =>
        intro q hq
        have h := Nat.le_zero.1 hq
        simp [rep_of_clen_eq_zero, (clen_eq_zero_iff Nsub).1 h]
    | succ n ih =>
        intro q hq
        by_cases h : clen Nsub q = 0
        · simp_all
        · have hlt := parentData_clen Nsub h
          grind [rep_mul_letter, QuotientGroup.mk_mul, parentData_mul]
  exact key (clen Nsub q) q le_rfl

/-- The Schreier transversal. -/
def repSet := Set.range (rep Nsub)

theorem rep_mem_repSet q : rep Nsub q ∈ repSet Nsub := ⟨q, rfl⟩

theorem rep_mk_of_mem {t : FreeGroup α} (ht : t ∈ repSet Nsub) :
    rep Nsub (QuotientGroup.mk t) = t := by
  obtain ⟨q, rfl⟩ := ht
  rw [mk_rep]

/-- Distinct elements of the transversal lie in distinct cosets. -/
theorem eq_of_mk_eq {t t' : FreeGroup α} (ht : t ∈ repSet Nsub) (ht' : t' ∈ repSet Nsub)
    (h : (QuotientGroup.mk t : FreeGroup α ⧸ Nsub) = QuotientGroup.mk t') : t = t' := by
  rw [← rep_mk_of_mem Nsub ht, ← rep_mk_of_mem Nsub ht', h]

/-! ### The Schreier generators -/

/-- The Schreier generator attached to a transversal element `t` and a generator `x`. -/
def schreierGen t x :=
  t * FreeGroup.of x * (rep Nsub (QuotientGroup.mk (t * FreeGroup.of x)))⁻¹

theorem schreierGen_mem t x : schreierGen Nsub t x ∈ Nsub := by
  rw [← QuotientGroup.eq_one_iff]
  simp [schreierGen, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_rep]

/-- The set of Schreier generators. -/
def schreierSet :=
  Set.range fun p : (FreeGroup α ⧸ Nsub) × α => schreierGen Nsub (rep Nsub p.1) p.2

theorem schreierSet_le : Subgroup.closure (schreierSet Nsub) ≤ Nsub := by
  rw [Subgroup.closure_le]
  rintro _ ⟨p, rfl⟩
  exact schreierGen_mem Nsub ..

/-- The rewriting process: for every word `w`, the element `w · rep(w)⁻¹` is a product of
Schreier generators. -/
theorem mul_inv_rep_mem_closure w :
    w * (rep Nsub (QuotientGroup.mk w))⁻¹ ∈ Subgroup.closure (schreierSet Nsub) := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep w
  induction L using List.reverseRecOn with
  | nil =>
      show FreeGroup.mk [] *
        (rep Nsub (QuotientGroup.mk (FreeGroup.mk [])))⁻¹ ∈ _
      have h1 : (FreeGroup.mk ([] : List (α × Bool))) = 1 := rfl
      rw [h1]
      simp
  | append_singleton L' y ih =>
      have hsplit : FreeGroup.mk (L' ++ [y]) = FreeGroup.mk L' * FreeGroup.mk [y] := rfl
      set w' : FreeGroup α := FreeGroup.mk L' with hw'
      set t : FreeGroup α := rep Nsub (QuotientGroup.mk w') with ht
      have htmem : t ∈ repSet Nsub := rep_mem_repSet Nsub _
      have hmkt : (QuotientGroup.mk t : FreeGroup α ⧸ Nsub) = QuotientGroup.mk w' := by
        simp_all
      have hmk : (QuotientGroup.mk (w' * FreeGroup.mk [y]) : FreeGroup α ⧸ Nsub)
          = QuotientGroup.mk (t * FreeGroup.mk [y]) := by
        simp [QuotientGroup.mk_mul, hmkt]
      -- the one-letter step
      have hstep : t * FreeGroup.mk [y] *
          (rep Nsub (QuotientGroup.mk (t * FreeGroup.mk [y])))⁻¹
            ∈ Subgroup.closure (schreierSet Nsub) := by
        obtain ⟨x, b⟩ := y
        cases b with
        | true =>
            have hof : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl
            rw [hof]
            obtain ⟨q, hq⟩ := htmem
            refine Subgroup.subset_closure ⟨⟨q, x⟩, ?_⟩
            show schreierGen Nsub (rep Nsub q) x = _
            simp_all [schreierGen]
        | false =>
            have hof : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ :=
              inv_eq_iff_eq_inv.mp rfl
            rw [hof]
            set t' : FreeGroup α := rep Nsub (QuotientGroup.mk (t * (FreeGroup.of x)⁻¹)) with ht'
            have hmkt' : (QuotientGroup.mk (t' * FreeGroup.of x) : FreeGroup α ⧸ Nsub)
                = QuotientGroup.mk t := by
              simp_all
            have hrep : rep Nsub (QuotientGroup.mk (t' * FreeGroup.of x)) = t := by
              simp_all
            have hgen : schreierGen Nsub t' x = t' * FreeGroup.of x * t⁻¹ := by
              rw [schreierGen, hrep]
            have hmem : schreierGen Nsub t' x ∈ Subgroup.closure (schreierSet Nsub) := by
              refine Subgroup.subset_closure ⟨⟨QuotientGroup.mk (t * (FreeGroup.of x)⁻¹), x⟩, ?_⟩
              rfl
            have : t * (FreeGroup.of x)⁻¹ * t'⁻¹ = (schreierGen Nsub t' x)⁻¹ := by
              rw [hgen]; group
            rw [this]
            exact Subgroup.inv_mem _ hmem
      have hprod : FreeGroup.mk (L' ++ [y]) *
          (rep Nsub (QuotientGroup.mk (FreeGroup.mk (L' ++ [y]))))⁻¹
          = (w' * (rep Nsub (QuotientGroup.mk w'))⁻¹) *
            (t * FreeGroup.mk [y] *
              (rep Nsub (QuotientGroup.mk (t * FreeGroup.mk [y])))⁻¹) := by
        rw [hsplit, hmk, ← ht]
        group
      erw [hprod]
      exact Subgroup.mul_mem _ ih hstep

/-- **The Schreier generators generate `Ñ`.** -/
theorem closure_schreierGen : Subgroup.closure (schreierSet Nsub) = Nsub := by
  refine le_antisymm (schreierSet_le Nsub) ?_
  intro w hw
  have hmk := (QuotientGroup.eq_one_iff w).2 hw
  have := mul_inv_rep_mem_closure Nsub w
  rwa [hmk, rep_one, inv_one, mul_one] at this

end

section

open MonoidAlgebra FreeGroup
variable {α : Type*} [DecidableEq α] (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]

/-! ### The Magnus/Blanchfield theorem: the kernel of the Fox vector map is `[Ñ, Ñ]` -/
/-! ### Elementary computations with Fox vectors -/

omit [DecidableEq α] in
theorem qgrp_mul u v :
    qgrp Nsub (u * v) = qgrp Nsub u * qgrp Nsub v := by
  simp [qgrp, QuotientGroup.mk_mul]

/-- The coefficient of the coset of `s` in an element of `ℤ[Q]`. -/
def coefAt (s : FreeGroup α) (z : CoverRing Nsub) :=
  z.coeff (QuotientGroup.mk s)

section

omit [DecidableEq α]

@[simp] theorem coefAt_zero s : coefAt Nsub s 0 = 0 := rfl

theorem coefAt_add s z w :
    coefAt Nsub s (z + w) = coefAt Nsub s z + coefAt Nsub s w := rfl

omit [Nsub.Normal] in
theorem coefAt_neg s z :
    coefAt Nsub s (-z) = -coefAt Nsub s z := rfl

theorem coefAt_sub s z w :
    coefAt Nsub s (z - w) = coefAt Nsub s z - coefAt Nsub s w := rfl

omit [Nsub.Normal]

theorem coefAt_qgrp_self u : coefAt Nsub u (qgrp Nsub u) = 1 :=
  Finsupp.single_eq_same

theorem coefAt_qgrp_of_ne {s u : FreeGroup α}
    (h : (QuotientGroup.mk u : FreeGroup α ⧸ Nsub) ≠ QuotientGroup.mk s) :
    coefAt Nsub s (qgrp Nsub u) = 0 :=
  Finsupp.single_eq_of_ne (Ne.symm h)

end

/-- The product rule for Fox vectors, valid for arbitrary words. -/
theorem foxVec_mul' u v x :
    foxVec Nsub (u * v) x = foxVec Nsub u x + qgrp Nsub u * foxVec Nsub v x := by
  show proj Nsub (fox x (u * v)) = proj Nsub (fox x u) + qgrp Nsub u * proj Nsub (fox x v)
  rw [fox_mul, map_add, _root_.map_mul, proj_grp]

/-- The rule for inverses, valid for arbitrary words. -/
theorem foxVec_inv' u x :
    foxVec Nsub u⁻¹ x = -(qgrp Nsub u⁻¹ * foxVec Nsub u x) := by
  show proj Nsub (fox x u⁻¹) = -(qgrp Nsub u⁻¹ * proj Nsub (fox x u))
  rw [fox_inv, map_neg, _root_.map_mul, proj_grp]

@[simp] theorem foxVec_of x y :
    foxVec Nsub (FreeGroup.of y) x = if x = y then 1 else 0 := by
  show proj Nsub (fox x (FreeGroup.of y)) = _
  simp

/-! ### Triangularity of the Fox vectors of the Schreier generators -/

/-- **Claim A.**  The Fox derivative of a transversal element only involves basis elements
`π(s)·e_x` coming from pairs with `s ∈ T` *and* `s·x ∈ T`. -/
theorem coefAt_foxVec_rep q {s : FreeGroup α} (hs : s ∈ repSet Nsub)
    x (hsx : s * FreeGroup.of x ∉ repSet Nsub) :
    coefAt Nsub s (foxVec Nsub (rep Nsub q) x) = 0 := by
  have key : ∀ n : ℕ, ∀ q : FreeGroup α ⧸ Nsub, clen Nsub q ≤ n →
      coefAt Nsub s (foxVec Nsub (rep Nsub q) x) = 0 := by
    intro n
    induction n with
    | zero =>
        intro q hq
        rw [rep_of_clen_eq_zero Nsub (Nat.le_zero.1 hq), foxVec_one]
        rfl
    | succ n ih =>
        intro q hq
        by_cases h : clen Nsub q = 0
        · rw [rep_of_clen_eq_zero Nsub h, foxVec_one]
          rfl
        · have hlt := parentData_clen Nsub h
          have hIH : coefAt Nsub s (foxVec Nsub (rep Nsub (parentData Nsub h).1) x) = 0 :=
            ih _ (by omega)
          set t' := rep Nsub (parentData Nsub h).1 with ht'
          have ht'mem : t' ∈ repSet Nsub := rep_mem_repSet Nsub _
          have hstep := rep_mul_letter Nsub h
          rw [← ht'] at hstep
          rcases hy : (parentData Nsub h).2 with ⟨y, b⟩
          rw [hy] at hstep
          cases b with
          | true =>
              have hqrep : rep Nsub q = t' * FreeGroup.of y := hstep
              rw [hqrep, foxVec_mul', coefAt_add, hIH, zero_add]
              by_cases hxy : x = y
              · subst hxy
                rw [foxVec_of, if_pos rfl, mul_one]
                by_cases hst : (QuotientGroup.mk t' : FreeGroup α ⧸ Nsub) = QuotientGroup.mk s
                · exfalso
                  have hts := eq_of_mk_eq Nsub hs ht'mem hst.symm
                  rw [hts] at hsx
                  exact hsx (by rw [← hqrep]; exact rep_mem_repSet Nsub q)
                · exact coefAt_qgrp_of_ne Nsub hst
              · rw [foxVec_of, if_neg hxy, mul_zero]
                exact coefAt_zero Nsub s
          | false =>
              have hqrep : rep Nsub q = t' * (FreeGroup.of y)⁻¹ := hstep
              rw [hqrep, foxVec_mul', coefAt_add, hIH, zero_add]
              by_cases hxy : x = y
              · subst hxy
                rw [foxVec_inv', foxVec_of, if_pos rfl, mul_one, mul_neg, ← qgrp_mul,
                  coefAt_neg]
                by_cases hst : (QuotientGroup.mk (t' * (FreeGroup.of x)⁻¹) :
                    FreeGroup α ⧸ Nsub) = QuotientGroup.mk s
                · exfalso
                  have hmem : t' * (FreeGroup.of x)⁻¹ ∈ repSet Nsub := by
                    rw [← hqrep]; exact rep_mem_repSet Nsub q
                  have hts := eq_of_mk_eq Nsub hs hmem hst.symm
                  rw [hts] at hsx
                  refine hsx ?_
                  rw [inv_mul_cancel_right]
                  exact ht'mem
                · rw [coefAt_qgrp_of_ne Nsub hst, neg_zero]
              · rw [foxVec_inv', foxVec_of, if_neg hxy, mul_zero, neg_zero, mul_zero]
                exact coefAt_zero Nsub s
  exact key (clen Nsub q) q le_rfl

/-- **Claim B.**  Triangularity of the Fox vectors of the Schreier generators: at the
"leading" coefficient of its own Schreier pair a generator has coefficient `1`, and at the
leading coefficient of any other Schreier pair it has coefficient `0`. -/
theorem coefAt_foxVec_schreierGen {t : FreeGroup α} (ht : t ∈ repSet Nsub) y
    {s : FreeGroup α} (hs : s ∈ repSet Nsub) x (hsx : s * FreeGroup.of x ∉ repSet Nsub) :
    coefAt Nsub s (foxVec Nsub (schreierGen Nsub t y) x)
      = if s = t ∧ x = y then 1 else 0 := by
  obtain ⟨qt, rfl⟩ := ht
  set t := rep Nsub qt with ht
  set u := rep Nsub (QuotientGroup.mk (t * FreeGroup.of y)) with hu
  have hprod : schreierGen Nsub t y = t * FreeGroup.of y * u⁻¹ := rfl
  have hone : qgrp Nsub (t * FreeGroup.of y * u⁻¹) = 1 :=
    qgrp_eq_one_of_mem Nsub (schreierGen_mem Nsub t y)
  have hexp : foxVec Nsub (schreierGen Nsub t y) x
      = foxVec Nsub t x + qgrp Nsub t * foxVec Nsub (FreeGroup.of y) x
        - foxVec Nsub u x := by
    rw [hprod, foxVec_mul', foxVec_mul', foxVec_inv']
    rw [mul_neg, ← mul_assoc, ← qgrp_mul, hone, one_mul, ← sub_eq_add_neg]
  rw [hexp, coefAt_sub, coefAt_add]
  rw [coefAt_foxVec_rep Nsub qt hs x hsx, coefAt_foxVec_rep Nsub _ hs x hsx, zero_add, sub_zero]
  by_cases hxy : x = y
  · subst hxy
    rw [foxVec_of, if_pos rfl, mul_one]
    by_cases hst : s = t
    · subst hst
      rw [coefAt_qgrp_self, if_pos ⟨rfl, rfl⟩]
    · have hne : (QuotientGroup.mk t : FreeGroup α ⧸ Nsub) ≠ QuotientGroup.mk s := fun hq =>
        hst (eq_of_mk_eq Nsub hs ⟨qt, rfl⟩ hq.symm)
      rw [coefAt_qgrp_of_ne Nsub hne, if_neg (by tauto)]
  · rw [foxVec_of, if_neg hxy, mul_zero, if_neg (by tauto)]
    exact coefAt_zero Nsub s

/-! ### The Schreier generators of the proper pairs -/

omit [DecidableEq α] in
/-- A Schreier generator attached to a pair with `t·x ∈ T` is trivial. -/
theorem schreierGen_eq_one {t : FreeGroup α} x
    (h : t * FreeGroup.of x ∈ repSet Nsub) : schreierGen Nsub t x = 1 := by
  rw [schreierGen, rep_mk_of_mem Nsub h, mul_inv_cancel]

/-- The Schreier generators attached to the pairs `(t, x)` with `t ∈ T` and `t·x ∉ T`; the
remaining Schreier generators are trivial. -/
def properSchreierSet :=
  {g | ∃ (q : FreeGroup α ⧸ Nsub) (x : α),
    rep Nsub q * FreeGroup.of x ∉ repSet Nsub ∧ g = schreierGen Nsub (rep Nsub q) x}

section

omit [DecidableEq α]

theorem properSchreierSet_subset : properSchreierSet Nsub ⊆ Nsub := by
  rintro g ⟨q, x, -, rfl⟩
  exact schreierGen_mem Nsub ..

theorem closure_properSchreierSet : Subgroup.closure (properSchreierSet Nsub) = Nsub := by
  refine le_antisymm ?_ ?_
  · simpa using properSchreierSet_subset Nsub
  · have hle : Subgroup.closure (schreierSet Nsub) ≤ Subgroup.closure (properSchreierSet Nsub) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨⟨q, x⟩, rfl⟩
      by_cases h : rep Nsub q * FreeGroup.of x ∈ repSet Nsub
      · simp_all [schreierGen_eq_one]
      · exact Subgroup.subset_closure ⟨q, x, h, rfl⟩
    simp_all [closure_schreierGen]

end

/-! ### A triangularity criterion in an abelian group -/

/-- If an abelian group is generated by a family `g` and carries functionals `c` with
`c i (g j) = δ_{ij}`, then an element killed by all the functionals is zero. -/
theorem eq_zero_of_forall_coefHom {M : Type*} [AddCommGroup M] {Idx : Type*} g
    (hgen : ∀ a : M, a ∈ AddSubgroup.closure (Set.range g))
    (c : Idx → (M →+ ℤ)) (hdiag : ∀ i, c i (g i) = 1)
    (hoff : ∀ i j, j ≠ i → c i (g j) = 0)
    {a : M} (ha : ∀ i, c i a = 0) : a = 0 := by
  have key : ∀ b ∈ AddSubgroup.closure (Set.range g),
      ∃ d : Idx →₀ ℤ, b = d.sum fun i n => n • g i := by
    intro b hb
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨Finsupp.single i 1, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
        obtain ⟨d₁, h₁⟩ := ihx
        obtain ⟨d₂, h₂⟩ := ihy
        refine ⟨d₁ + d₂, ?_⟩
        rw [h₁, h₂, Finsupp.sum_add_index' (by simp) fun i n m => by rw [add_smul]]
    | neg x _ ih =>
        obtain ⟨d, hd⟩ := ih
        refine ⟨-d, ?_⟩
        rw [hd, Finsupp.sum_neg_index (by simp)]
        simp [neg_smul, Finsupp.sum_neg]
  obtain ⟨d, rfl⟩ := key a (hgen a)
  have hd : ∀ i, d i = 0 := by
    intro i
    have h0 := ha i
    rw [map_finsuppSum] at h0
    have hterm : ∀ j : Idx, ∀ n : ℤ, c i (n • g j) = if j = i then n else 0 := by
      intro j n
      rw [map_zsmul]
      by_cases hji : j = i
      · subst hji
        rw [hdiag, if_pos rfl, smul_eq_mul, mul_one]
      · rw [hoff i j hji, if_neg hji, smul_zero]
    rw [Finsupp.sum_congr (g2 := fun j n => if j = i then n else 0)
      fun j _ => hterm j (d j)] at h0
    rw [Finsupp.sum_ite_eq'] at h0
    by_cases hi : i ∈ d.support
    · rwa [if_pos] at h0
    · exact Finsupp.notMem_support_iff.1 hi
  have hzero : d = 0 := Finsupp.ext hd
  rw [hzero]
  simp

/-! ### The Fox vector map on `Ñ` and its kernel -/

/-- The Fox vector map, as a homomorphism on `Ñ`. -/
def foxHomNsub : Nsub →* Multiplicative (α → CoverRing Nsub) where
  toFun w := Multiplicative.ofAdd (foxVec Nsub w)
  map_one' := rfl

  map_mul' := fun a b => by
    simp [foxVec_mul]

/-- The Fox vector map on the abelianization of `Ñ`. -/
def foxAb :=
  Abelianization.lift (foxHomNsub Nsub)

/-- The Fox vector map on the abelianization of `Ñ`, written additively. -/
def foxAbAdd : Additive (Abelianization Nsub) →+ (α → CoverRing Nsub) where
  toFun a := Multiplicative.toAdd (foxAb Nsub (Additive.toMul a))
  map_zero' := rfl
  map_add' := fun a b => by
    simp

theorem foxAbAdd_of w :
    foxAbAdd Nsub (Additive.ofMul (Abelianization.of w)) = foxVec Nsub w := rfl

/-- The index set of the Schreier generators: pairs `(q, x)` with `rep q · x ∉ T`. -/
def SchreierIdx :=
  {p : (FreeGroup α ⧸ Nsub) × α // rep Nsub p.1 * FreeGroup.of p.2 ∉ repSet Nsub}

/-- The image in the abelianization of `Ñ` of the Schreier generator of a proper pair. -/
def schreierClass (i : SchreierIdx Nsub) : Additive (Abelianization Nsub) :=
  Additive.ofMul (Abelianization.of
    ⟨schreierGen Nsub (rep Nsub i.1.1) i.1.2, schreierGen_mem Nsub ..⟩)

/-- The functional reading off the leading coefficient of a Schreier pair. -/
def schreierCoef (i : SchreierIdx Nsub) :=
  (Finsupp.applyAddHom (QuotientGroup.mk (rep Nsub i.1.1))).comp
    (MonoidAlgebra.coeffAddEquiv.toAddMonoidHom.comp
      ((Pi.evalAddMonoidHom (fun _ : α => CoverRing Nsub) i.1.2).comp (foxAbAdd Nsub)))

theorem schreierCoef_apply i a :
    schreierCoef Nsub i a = coefAt Nsub (rep Nsub i.1.1) (foxAbAdd Nsub a i.1.2) := rfl

/-- **The triangularity relation** between the Schreier generators and the leading
coefficients. -/
theorem schreierCoef_schreierClass_self i :
    schreierCoef Nsub i (schreierClass Nsub i) = 1 := by
  rw [schreierCoef_apply, schreierClass, foxAbAdd_of]
  rw [coefAt_foxVec_schreierGen Nsub (rep_mem_repSet Nsub i.1.1) i.1.2
    (rep_mem_repSet Nsub i.1.1) i.1.2 i.2, if_pos ⟨rfl, rfl⟩]

theorem schreierCoef_schreierClass_of_ne i j (hij : j ≠ i) :
    schreierCoef Nsub i (schreierClass Nsub j) = 0 := by
  rw [schreierCoef_apply, schreierClass, foxAbAdd_of]
  rw [coefAt_foxVec_schreierGen Nsub (rep_mem_repSet Nsub j.1.1) j.1.2
    (rep_mem_repSet Nsub i.1.1) i.1.2 i.2]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  refine hij ?_
  have hq : i.1.1 = j.1.1 := by
    grind [mk_rep]
  exact Subtype.ext (Prod.ext hq.symm h2.symm)

omit [DecidableEq α] in
/-- The Schreier classes generate the abelianization of `Ñ`. -/
theorem closure_schreierClass a :
    a ∈ AddSubgroup.closure (Set.range (schreierClass Nsub)) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep (Additive.toMul a)
  have ha : a = Additive.ofMul (Abelianization.of u) := by
    apply Additive.toMul.injective
    exact hu.symm
  subst ha
  have hmem : u ∈ Subgroup.closure (Nsub.subtype ⁻¹' properSchreierSet Nsub) := by
    have hmap : Subgroup.map Nsub.subtype
        (Subgroup.closure (Nsub.subtype ⁻¹' properSchreierSet Nsub)) = Nsub := by
      have hsub : properSchreierSet Nsub ⊆ Set.range ⇑Nsub.subtype := fun g hg =>
        ⟨⟨g, properSchreierSet_subset Nsub hg⟩, rfl⟩
      rw [MonoidHom.map_closure, Set.image_preimage_eq_inter_range,
        Set.inter_eq_self_of_subset_left hsub]
      exact closure_properSchreierSet Nsub
    have htop : Subgroup.map Nsub.subtype ⊤ = Nsub := by
      ext x <;> simp_all
    have := Subgroup.map_injective Subtype.val_injective (hmap.trans htop.symm)
    rw [this]
    trivial
  clear hu
  induction hmem using Subgroup.closure_induction with
  | mem v hv =>
      obtain ⟨q, x, hnot, hval⟩ := hv
      refine AddSubgroup.subset_closure (Set.mem_range.2 ⟨⟨(q, x), hnot⟩, ?_⟩)
      unfold schreierClass
      congr 2
      exact Subtype.ext hval.symm
  | one =>
      simp
  | mul v w _ _ ihv ihw =>
      aesop
  | inv v _ ihv =>
      simpa

/-- **The Magnus/Blanchfield theorem.**  For `w ∈ Ñ`, the Fox vector of `w` vanishes exactly
when `w` lies in the commutator subgroup `[Ñ, Ñ]`. -/
theorem foxVec_eq_zero_iff {w : FreeGroup α} (hw : w ∈ Nsub) :
    foxVec Nsub w = 0 ↔ w ∈ ⁅Nsub, Nsub⁆ := by
  constructor
  · intro h0
    have hzero : Additive.ofMul (Abelianization.of (⟨w, hw⟩ : Nsub)) = 0 := by
      refine eq_zero_of_forall_coefHom (schreierClass Nsub) (closure_schreierClass Nsub)
        (schreierCoef Nsub) (schreierCoef_schreierClass_self Nsub)
        (schreierCoef_schreierClass_of_ne Nsub) ?_
      intro i
      rw [schreierCoef_apply, foxAbAdd_of]
      erw [h0]
      rfl
    have hcomm : ⟨w, hw⟩ ∈ commutator Nsub := by
      have h1 : Abelianization.of (⟨w, hw⟩ : Nsub) = 1 := by
        apply Additive.ofMul.injective
        exact hzero
      rw [Abelianization.of] at h1
      exact (QuotientGroup.eq_one_iff _).1 h1
    rw [← Subgroup.map_subtype_commutator]
    exact ⟨⟨w, hw⟩, hcomm, rfl⟩
  · intro hcomm
    have hker : ⁅Nsub, Nsub⁆ ≤ (foxHomNsub Nsub).ker.map Nsub.subtype := by
      rw [← Subgroup.map_subtype_commutator]
      exact Subgroup.map_mono (Abelianization.commutator_subset_ker (foxHomNsub Nsub))
    obtain ⟨u, hu, huw⟩ := hker hcomm
    have hu' := hu
    have hzero := hu'
    rw [← huw]
    exact hzero

end

/-! ### The boundaries of the cover are the Fox vectors of the relator subgroup -/

open MonoidAlgebra in
variable {α : Type*} [DecidableEq α] {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal] in
/-- Scalar multiples of a Fox vector of an element of `P` again come from `P`. -/
theorem exists_mem_smul_foxVec {P : Subgroup (FreeGroup α)} [P.Normal] (hP : P ≤ Nsub)
    {r : FreeGroup α} (hr : r ∈ P) (x : CoverRing Nsub) :
    ∃ w ∈ P, x • foxVec Nsub r = foxVec Nsub w := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
      obtain ⟨w₁, hw₁, e₁⟩ := h₁
      obtain ⟨w₂, hw₂, e₂⟩ := h₂
      exact ⟨w₁ * w₂, Subgroup.mul_mem _ hw₁ hw₂, by
        rw [foxVec_mul (hP hw₁), ← e₁, ← e₂, add_smul]⟩
  | single q n =>
      obtain ⟨f, rfl⟩ := Quotient.exists_rep q
      have hconj := Subgroup.Normal.conj_mem ‹P.Normal› r hr f
      refine ⟨(f * r * f⁻¹) ^ n, Subgroup.zpow_mem _ hconj n, ?_⟩
      have hsingle : (single (QuotientGroup.mk f : FreeGroup α ⧸ Nsub) n)
          = n • proj Nsub (grp f) := by
        rw [proj_grp, qgrp, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [foxVec_zpow (Nsub := Nsub) (hP hconj) n, foxVec_conj (Nsub := Nsub) (hP hr),
        hsingle, smul_assoc]

section
variable {α : Type*} [DecidableEq α] (N : Subgroup (FreeGroup α)) [N.Normal]

/-! The Crowell sequence with finite chains and arbitrary cell-index types. -/

@[simp] theorem coe_coverFoxGradient w :
    (coverFoxGradient N w) = foxVec N w := rfl

theorem coverFoxGradient_mul {v : FreeGroup α} (hv : v ∈ N) w :
    coverFoxGradient N (v * w) = coverFoxGradient N v + coverFoxGradient N w := by
  apply Finsupp.ext
  intro i
  exact congrFun (foxVec_mul hv w) i

theorem coverFoxGradient_inv {v : FreeGroup α} (hv : v ∈ N) :
    coverFoxGradient N v⁻¹ = -coverFoxGradient N v := by
  apply Finsupp.ext
  intro i
  exact congrFun (foxVec_inv hv) i

theorem coverFoxGradient_zpow {v : FreeGroup α} (hv : v ∈ N) (n : ℤ) :
    coverFoxGradient N (v ^ n) = n • coverFoxGradient N v := by
  apply Finsupp.ext
  intro i
  exact congrFun (foxVec_zpow hv n) i

theorem coverFoxGradient_conj {r : FreeGroup α} (hr : r ∈ N) f :
    coverFoxGradient N (f * r * f⁻¹) = qgrp N f • coverFoxGradient N r := by
  apply Finsupp.ext
  intro i
  simpa [proj_grp] using congrFun (foxVec_conj hr f) i

@[simp] theorem coverFoxGradient_one : coverFoxGradient N 1 = 0 := by
  simp [coverFoxGradient]

theorem coverFoxGradient_eq_zero_iff {w : FreeGroup α} (hw : w ∈ N) :
    coverFoxGradient N w = 0 ↔ w ∈ ⁅N, N⁆ := by
  rw [← foxVec_eq_zero_iff N hw]
  exact ⟨fun h => congrArg (fun c : α →₀ CoverRing N => (c : α → CoverRing N)) h,
    fun h => Finsupp.ext (congrFun h)⟩

/-- Every finite one-cycle of a cover is the Fox vector of a word in its defining subgroup.
There is no assumption that the set of generators is finite. -/
theorem exists_mem_of_coverFirstBoundary_eq_zero c
    (hc : coverFirstBoundary N c = 0) :
    ∃ r ∈ N, c = coverFoxGradient N r := by
  let a := fun i => liftQ N (c i)
  let b := ∑ i ∈ c.support, a i * (grp (FreeGroup.of i) - 1)
  have hproja := fun i => proj_liftQ N (c i)
  have hprojb : proj N b = 0 := by
    erw [map_sum]
    change (∑ i ∈ c.support, proj N (a i * (grp (FreeGroup.of i) - 1))) = 0
    have he : ∑ i ∈ c.support, proj N (a i * (grp (FreeGroup.of i) - 1)) =
        coverFirstBoundary N c := by
      change _ = ∑ i ∈ c.support, c i * (qgrp N (FreeGroup.of i) - 1)
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul, map_sub, proj_grp, map_one, hproja]
    rw [he, hc]
  have hfoxb : foxProj N b = c := by
    funext j
    have hterm : ∀ i, foxLin j (a i * (grp (FreeGroup.of i) - 1)) =
        a i * (if j = i then 1 else 0) := by
      intro i
      rw [foxLin_mul, map_sub, aug_grp, map_one, sub_self,
        zero_smul, zero_add, map_sub]
      have h1 : foxLin j 1 = 0 := by
        rw [← grp_one, foxLin_grp, fox_one]
      rw [h1, foxLin_grp, fox_of, sub_zero]
    change proj N (foxLin j b) = c j
    dsimp only [b]
    rw [map_sum]
    change proj N (∑ i ∈ c.support, foxLin j (a i * (grp (FreeGroup.of i) - 1))) = c j
    simp_rw [hterm]
    by_cases hj : j ∈ c.support
    · simpa [mul_ite, Finset.sum_ite_eq', hj] using hproja j
    · have hz : c j = 0 := by simpa using hj
      simp [mul_ite, hj, hz]
  obtain ⟨r, hr, he⟩ := foxProj_mem_foxMod N b hprojb
  refine ⟨r, hr, ?_⟩
  apply Finsupp.ext
  intro i
  exact congrFun (hfoxb.symm.trans he) i

variable {J : Type*} (ρ : J → FreeGroup α)

@[simp] theorem coverSecondBoundary_single j x :
    coverSecondBoundary N ρ (Finsupp.single j x) = x • coverFoxGradient N (ρ j) :=
  Finsupp.linearCombination_single _ x j

/-- The Fox vector of every consequence of the relators is a finite two-boundary. -/
theorem exists_coverSecondBoundary_of_mem_normalClosure (hρ : ∀ j, ρ j ∈ N)
    {w : FreeGroup α} (hw : w ∈ Subgroup.normalClosure (Set.range ρ)) :
    ∃ c : J →₀ CoverRing N, coverSecondBoundary N ρ c = coverFoxGradient N w := by
  let T : Subgroup (FreeGroup α) :=
    { carrier := {v | v ∈ N ∧ ∃ c : J →₀ CoverRing N,
        coverSecondBoundary N ρ c = coverFoxGradient N v}
      one_mem' := ⟨N.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro v w ⟨hv, c, hc⟩ ⟨hw, d, hd⟩
        exact ⟨N.mul_mem hv hw, c + d, by
          rw [map_add, hc, hd, coverFoxGradient_mul N hv]⟩
      inv_mem' := by
        rintro w ⟨hw, c, hc⟩
        exact ⟨N.inv_mem hw, -c, by rw [map_neg, hc, coverFoxGradient_inv N hw]⟩ }
  haveI : T.Normal := by
    constructor
    rintro w ⟨hw, c, hc⟩ f
    refine ⟨Subgroup.Normal.conj_mem ‹N.Normal› w hw f, qgrp N f • c, ?_⟩
    rw [map_smul, hc, coverFoxGradient_conj N hw]
  have hrange : Set.range ρ ⊆ T := by
    rintro _ ⟨j, rfl⟩
    exact ⟨hρ j, Finsupp.single j 1, by rw [coverSecondBoundary_single, one_smul]⟩
  exact ((Subgroup.normalClosure_le_normal hrange) hw).2

/-- Every finite two-boundary is the Fox vector of a consequence of the relators. -/
theorem exists_mem_normalClosure_of_coverSecondBoundary (hρ : ∀ j, ρ j ∈ N)
    c :
    ∃ w ∈ Subgroup.normalClosure (Set.range ρ),
      coverSecondBoundary N ρ c = coverFoxGradient N w := by
  have hRle : Subgroup.normalClosure (Set.range ρ) ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact hρ j
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | add c d hc hd =>
      obtain ⟨v, hv, he⟩ := hc
      obtain ⟨w, hw, hf⟩ := hd
      exact ⟨v * w, Subgroup.mul_mem _ hv hw, by
        rw [map_add, he, hf, coverFoxGradient_mul N (hRle hv)]⟩
  | single j x =>
      obtain ⟨w, hw, he⟩ := exists_mem_smul_foxVec hRle
        (Subgroup.subset_normalClosure (Set.mem_range_self j)) x
      refine ⟨w, hw, ?_⟩
      rw [coverSecondBoundary_single]
      apply Finsupp.ext
      intro i
      exact congrFun he i

/-- The integral Hurewicz membership calculation for arbitrary presentations. -/
theorem coverFoxGradient_mem_range_iff (hρ : ∀ j, ρ j ∈ N)
    {w : FreeGroup α} (hw : w ∈ N) :
    (∃ c : J →₀ CoverRing N, coverSecondBoundary N ρ c = coverFoxGradient N w) ↔
      w ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆ := by
  have hRle : Subgroup.normalClosure (Set.range ρ) ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact hρ j
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨r, hr, he⟩ := exists_mem_normalClosure_of_coverSecondBoundary N ρ hρ c
    have hh : coverFoxGradient N (w * r⁻¹) = 0 := by
      rw [coverFoxGradient_mul N hw, coverFoxGradient_inv N (hRle hr), ← hc, ← he]
      exact add_neg_cancel _
    have hm := (coverFoxGradient_eq_zero_iff N (N.mul_mem hw (N.inv_mem (hRle hr)))).mp hh
    have hw' : w = (w * r⁻¹) * r := by group
    rw [hw']
    exact Subgroup.mul_mem _
      ((le_sup_right : ⁅N, N⁆ ≤ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆) hm)
      ((le_sup_left : Subgroup.normalClosure (Set.range ρ) ≤
        Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆) hr)
  · intro hw'
    obtain ⟨r, hr, t, ht, he⟩ := Subgroup.mem_sup_of_normal_right.mp hw'
    obtain ⟨c, hc⟩ := exists_coverSecondBoundary_of_mem_normalClosure N ρ hρ hr
    refine ⟨c, ?_⟩
    rw [← he, coverFoxGradient_mul N (hRle hr),
      (coverFoxGradient_eq_zero_iff N (Subgroup.commutator_le_left N N ht)).mpr ht, add_zero]
    exact hc

/-- Perfectness of the quotient covering subgroup gives exactness in degree one,
without any finite-presentation restriction. -/
theorem exists_coverSecondBoundary_preimage (hρ : ∀ j, ρ j ∈ N)
    (hperfect : N ≤ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆)
    c (hc : coverFirstBoundary N c = 0) :
    ∃ d : J →₀ CoverRing N, coverSecondBoundary N ρ d = c := by
  obtain ⟨w, hw, rfl⟩ := exists_mem_of_coverFirstBoundary_eq_zero N c hc
  exact (coverFoxGradient_mem_range_iff N ρ hρ hw).mpr (hperfect hw)

end

variable {α J : Type*} [DecidableEq α]

/-! Integral first homology and its torsion test for arbitrarily many cells. -/

variable (N : Subgroup (FreeGroup α)) [N.Normal] (ρ : J → FreeGroup α) in
/-- The prime-by-prime lifting condition excludes torsion in the covering subgroup's
abelianization, with arbitrary cell-index sets. -/
theorem fs_mem_relComm_of_pow_mem (hρ : ∀ j, ρ j ∈ N)
    (hmod : ∀ p : ℕ, p.Prime →
      LiftsMod (coverSecondBoundary N ρ).toAddMonoidHom p)
    {w : FreeGroup α} (hw : w ∈ N) {n : ℕ} (hn : n ≠ 0)
    (hpow : w ^ n ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆) :
    w ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅N, N⁆ := by
  have he := coverFoxGradient_zpow N hw n
  obtain ⟨c, hc⟩ := (coverFoxGradient_mem_range_iff N ρ hρ (N.pow_mem hw n)).mpr hpow
  have hr : n • coverFoxGradient N w ∈ (coverSecondBoundary N ρ).toAddMonoidHom.range :=
    ⟨c, hc.trans he⟩
  have hmem := mem_range_of_nsmul_mem_range (coverSecondBoundary N ρ).toAddMonoidHom
    hmod n hn (coverFoxGradient N w) hr
  exact (coverFoxGradient_mem_range_iff N ρ hρ hw).mp hmem

variable (ρ : J → FreeGroup α) (Nt : Subgroup (FreeGroup α)) [Nt.Normal] (hR : relSub ρ ≤ Nt)

section

include hR

/-! The necessity dictionary for arbitrary presentations, with finitely supported chains. -/

theorem fs_bdry2_ringEquivPres
    c i :
    coverSecondBoundary Nt ρ (c.mapRange (ringEquivPres ρ Nt hR) (map_zero _)) i =
      ringEquivPres ρ Nt hR
        (boundaryMap (foxMatrixPres ρ) (foxMatrixPres_col_finite ρ) (presSub ρ Nt) c i) := by
  rw [coverSecondBoundary, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index fun j =>
      zero_smul (CoverRing Nt) (coverFoxGradient Nt (ρ j))]
  rw [boundaryMap_apply_coord, map_sum]
  rw [Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  change (∑ j ∈ c.support,
      ringEquivPres ρ Nt hR (c j) * proj Nt (fox i (ρ j))) = _
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]
  congr 1
  exact (ringEquivPres_quot ρ Nt hR (fox i (ρ j))).symm

theorem fs_liftsMod_of_foxSatMod p
    (h : ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSatMod p (foxMatrixPres ρ) v (presSub ρ Nt)) :
    LiftsMod (coverSecondBoundary Nt ρ).toAddMonoidHom p := by
  let E := ringEquivPres ρ Nt hR
  refine liftsMod_of_addEquiv
    (boundaryMap (foxMatrixPres ρ) (foxMatrixPres_col_finite ρ) (presSub ρ Nt)).toAddMonoidHom
    (coverSecondBoundary Nt ρ).toAddMonoidHom
    (Finsupp.mapRange.addEquiv E.toAddEquiv) (Finsupp.mapRange.addEquiv E.toAddEquiv)
    ?_ p (liftsMod_of_foxSatMod (foxMatrixPres ρ) (foxMatrixPres_col_finite ρ)
      (presSub ρ Nt) p h)
  intro c
  apply Finsupp.ext
  intro i
  exact fs_bdry2_ringEquivPres ρ Nt hR c i

theorem fs_injective_boundary_of_foxSat
    (h : ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSat (foxMatrixPres ρ) v (presSub ρ Nt)) :
    Function.Injective (coverSecondBoundary Nt ρ) := by
  let E := ringEquivPres ρ Nt hR
  let EC := Finsupp.mapRange.addEquiv (ι := J) E.toAddEquiv
  let ED := Finsupp.mapRange.addEquiv (ι := α) E.toAddEquiv
  have hcomm : ∀ c, coverSecondBoundary Nt ρ (EC c) =
      ED (boundaryMap (foxMatrixPres ρ) (foxMatrixPres_col_finite ρ) (presSub ρ Nt) c) := by
    intro c
    apply Finsupp.ext
    intro i
    exact fs_bdry2_ringEquivPres ρ Nt hR c i
  have hinj := (forall_foxSat_iff_injective (foxMatrixPres ρ)
    (foxMatrixPres_col_finite ρ) (presSub ρ Nt)).mp h
  intro c d he
  obtain ⟨x, rfl⟩ := EC.surjective c
  obtain ⟨y, rfl⟩ := EC.surjective d
  apply congrArg EC
  apply hinj <;> simp_all

theorem fs_hkey_presSub
    (hmod : ∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSatMod p (foxMatrixPres ρ) v (presSub ρ Nt)) (hρ : ∀ j, ρ j ∈ Nt) :
    ∀ g ∈ presSub ρ Nt, ∀ n : ℕ, n ≠ 0 →
      g ^ n ∈ ⁅presSub ρ Nt, presSub ρ Nt⁆ → g ∈ ⁅presSub ρ Nt, presSub ρ Nt⁆ := by
  have hlift :=
    fun p hp => fs_liftsMod_of_foxSatMod ρ Nt hR p (hmod p hp)
  rintro _ ⟨w, hw, rfl⟩ n hn hpow
  have hcommmap : ⁅presSub ρ Nt, presSub ρ Nt⁆ =
      ⁅Nt, Nt⁆.map (QuotientGroup.mk' (relSub ρ)) := by
    rw [presSub, ← Subgroup.map_commutator]
  have hcomap : w ^ n ∈ Subgroup.normalClosure (Set.range ρ) ⊔ ⁅Nt, Nt⁆ := by
    have hmem : (QuotientGroup.mk' (relSub ρ)) (w ^ n) ∈
        ⁅Nt, Nt⁆.map (QuotientGroup.mk' (relSub ρ)) := by
      rw [← hcommmap, map_pow]
      exact hpow
    have hh : w ^ n ∈ ⁅Nt, Nt⁆ ⊔ (QuotientGroup.mk' (relSub ρ)).ker := by
      rw [← Subgroup.comap_map_eq]
      exact hmem
    rw [QuotientGroup.ker_mk', relSub, sup_comm] at hh
    exact hh
  have hw' := fs_mem_relComm_of_pow_mem Nt ρ hρ hlift hw hn hcomap
  have hh : w ∈ ⁅Nt, Nt⁆ ⊔ (QuotientGroup.mk' (relSub ρ)).ker := by
    rw [QuotientGroup.ker_mk', relSub, sup_comm]
    exact hw'
  rw [← Subgroup.comap_map_eq] at hh
  rw [hcommmap]
  exact hh

end

/-- The required torsion-freeness follows from all prime cycle tests for an arbitrary
presentation. Neither the generator set nor the relator set is assumed finite. -/
theorem fs_isMulTorsionFree_of_foxSatMod_pres (N : Subgroup (PresGroup ρ)) [N.Normal]
    (hmod : ∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSatMod p (foxMatrixPres ρ) v N) :
    IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆)) := by
  let Nt := N.comap (QuotientGroup.mk' (relSub ρ))
  have hR : relSub ρ ≤ Nt := by
    intro r hr
    change (QuotientGroup.mk' (relSub ρ)) r ∈ N
    simp [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff r).mpr hr]
  have hNeq : presSub ρ Nt = N :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) N
  have hρ := fun j =>
    hR (Subgroup.subset_normalClosure (Set.mem_range_self j))
  have hm : ∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSatMod p (foxMatrixPres ρ) v (presSub ρ Nt) := by
    simp_all
  have hk := fs_hkey_presSub ρ Nt hR hm hρ
  apply isMulTorsionFree_map_commutator_of_pow N
  rwa [hNeq] at hk

/-- The algebraic necessity conclusion for an arbitrary presentation, with the homological
torsion-freeness input discharged by the finitely supported Hurewicz calculation. -/
theorem fs_exists_perfect_normal_of_cellChains
    {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α)
    (hchains : HasCellChainsLift (foxMatrixPres ρ)) :
    ∃ N : Subgroup (PresGroup ρ), N.Normal ∧
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
        FoxSatMod p (foxMatrixPres ρ) v N) ∧
      (∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ), FoxSat (foxMatrixPres ρ) v N) ∧
      ⁅N, N⁆ = N :=
  exists_perfect_normal_foxSatMod_of_finite_columns (foxMatrixPres ρ) hchains
    (foxMatrixPres_col_finite ρ) fun N _ h => fs_isMulTorsionFree_of_foxSatMod_pres ρ N h

end FiniteChains

namespace FiniteChains.Comb

open MonoidAlgebra
variable {α J : Type u} [DecidableEq α] (N : Subgroup (FreeGroup α)) [N.Normal]

/-! Actual presentation covers with arbitrarily many edges and faces. -/

def fsCoords (β : Type u) :
    (((FreeGroup α ⧸ N) × β) →₀ ℤ) ≃ₗ[ℤ] (β →₀ CoverRing N) :=
  (Finsupp.domLCongr (Equiv.prodComm (FreeGroup α ⧸ N) β)).trans
    ((Finsupp.curryLinearEquiv (R := ℤ)).trans
      (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm))

section

omit [DecidableEq α]

theorem fsCoords_apply β c
    i q : (fsCoords N β c i).coeff q = c (q, i) := rfl

theorem fsCoords_single β q i n :
    fsCoords N β (Finsupp.single (q, i) n) =
      Finsupp.single i (MonoidAlgebra.single q n) := by
  apply Finsupp.ext
  intro j
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro r
  rw [fsCoords_apply]
  by_cases hj : j = i <;> by_cases hr : r = q <;>
    simp [hj, hr]

end

theorem fsCoords_pathChain_liftPath_apply L
    q i :
    fsCoords N α (pathChain (liftPath L q)) i =
      (MonoidAlgebra.single q (1 : ℤ)) * proj N (fox i (FreeGroup.mk L)) := by
  induction L generalizing q with
  | nil =>
      rw [show FreeGroup.mk [] = 1 from rfl]
      simp [liftPath]
  | cons a L ih =>
      obtain ⟨k, b⟩ := a
      cases b
      · have hq : (MonoidAlgebra.single (q * (qof N k)⁻¹) (1 : ℤ)) =
            (MonoidAlgebra.single q (1 : ℤ)) * proj N (grp (FreeGroup.of k)⁻¹) := by
          rw [proj_grp, qgrp, QuotientGroup.mk_inv, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [liftPath_cons_false, pathChain_cons]
        simp only [Bool.false_eq_true, if_false, map_add, map_neg,
          Finsupp.add_apply, Finsupp.neg_apply]
        rw [ih, fsCoords_single, mk_cons_false, fox_mul, fox_inv,
          map_add, map_neg, map_mul, map_mul, mul_add, mul_neg,
          ← mul_assoc, ← mul_assoc, ← hq]
        congr 1
        by_cases h : i = k <;> simp [fox_of, h]
      · have hq : (MonoidAlgebra.single (q * qof N k) (1 : ℤ)) =
            (MonoidAlgebra.single q (1 : ℤ)) * proj N (grp (FreeGroup.of k)) := by
          rw [proj_grp, qgrp, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [liftPath_cons_true, pathChain_cons]
        simp only [if_true, map_add, Finsupp.add_apply]
        rw [ih, fsCoords_single, mk_cons_true, fox_mul, map_add, map_mul, mul_add,
          ← mul_assoc, ← hq]
        congr 1
        by_cases h : i = k <;> simp [fox_of, h]

variable (ρ : J → FreeGroup α) (hρ : ∀ j, ρ j ∈ N) in
include hρ in
theorem fs_coverComplex_bdry2 c :
    coverSecondBoundary N ρ (fsCoords N J c) =
      fsCoords N α (bdry2 (coverComplex N ρ hρ) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]
  | single f n =>
      obtain ⟨q, j⟩ := f
      rw [fsCoords_single, bdry2_single, map_smul, coverSecondBoundary_single]
      apply Finsupp.ext
      intro i
      simp only [Finsupp.smul_apply, smul_eq_mul]
      rw [fsCoords_pathChain_liftPath_apply, FreeGroup.mk_toWord]
      change (MonoidAlgebra.single q n) * proj N (fox i (ρ j)) =
        n • ((MonoidAlgebra.single q 1) * proj N (fox i (ρ j)))
      rw [show (MonoidAlgebra.single q n) =
          n • (MonoidAlgebra.single q 1) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc]

end FiniteChains.Comb

namespace FiniteChains

/-! ### From the requirements (2.2) to an acyclic cover -/

open MonoidAlgebra in
variable {α : Type*} {J : Type*} [Fintype J] (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal] in
theorem proj_eq_quotRingHom : proj Nsub = quotRingHom ℤ Nsub := rfl

end FiniteChains
