module

public import RequestProject.GroupRing

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u v
open scoped Classical

namespace FiniteChains

section

open scoped commutatorElement

section
variable {α : Type*} [DecidableEq α]

/-! ### Words with vanishing exponent sums are products of commutators -/

/-- The total exponent-sum homomorphism of a free group. -/
def expSumTotal : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun k => Multiplicative.ofAdd (Finsupp.single k 1)

theorem expSumTotal_apply w (i : α) :
    Multiplicative.toAdd (expSumTotal w) i = Multiplicative.toAdd (expSum i w) := by
  induction w using FreeGroup.induction_on <;> simp_all [expSumTotal, expSum, FreeGroup.lift_apply_of, Finsupp.single_apply, eq_comm, Finsupp.neg_apply, Finsupp.add_apply]

/-- A word with vanishing exponent sums lies in the commutator subgroup. -/
theorem mem_commutator_of_expSum_eq_zero w
    (h : ∀ i : α, Multiplicative.toAdd (expSum i w) = 0) :
    w ∈ commutator (FreeGroup α) := by
  have hw : expSumTotal w = 1 := by
    have h0 : Multiplicative.toAdd (expSumTotal w) = 0 := by
      ext i
      rw [expSumTotal_apply]
      exact h i
    exact h0
  -- the retraction of the abelianization onto the free abelian group on the generators
  set psi : Multiplicative (α →₀ ℤ) →* Abelianization (FreeGroup α) :=
    MonoidHom.mk' (fun x => Additive.toMul
        (Finsupp.liftAddHom
          (fun k => (zmultiplesHom (Additive (Abelianization (FreeGroup α))))
            (Additive.ofMul (Abelianization.of (FreeGroup.of k))))
          (Multiplicative.toAdd x)))
      fun x y => by simp [map_add] with hpsi
  set phi : Abelianization (FreeGroup α) →* Multiplicative (α →₀ ℤ) :=
    Abelianization.lift expSumTotal with hphi
  have hcomp : psi.comp phi = MonoidHom.id (Abelianization (FreeGroup α)) := by
    refine Abelianization.hom_ext _ _ (FreeGroup.ext_hom _ _ fun k => ?_)
    simp [hpsi, hphi, expSumTotal, FreeGroup.lift_apply_of]
  have hof : Abelianization.of w = 1 := by
    have h1 : phi (Abelianization.of w) = 1 := by simp [hphi, hw]
    calc Abelianization.of w
        = psi (phi (Abelianization.of w)) := by
          rw [← MonoidHom.comp_apply, hcomp, MonoidHom.id_apply]
      _ = 1 := by rw [h1, map_one]
  rwa [show Abelianization.of w = QuotientGroup.mk' (commutator (FreeGroup α)) w from rfl,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hof

/-- **Rule 3 of Section 3.4.**  A word with vanishing exponent sums in every generator is a
product of `q ≥ 2` commutators, as required before substituting a block `B_q`. -/
theorem exists_commutator_factorization w
    (h : ∀ i : α, Multiplicative.toAdd (expSum i w) = 0) :
    ∃ (q : ℕ) (u v : Fin q → FreeGroup α), 2 ≤ q ∧
      w = (List.ofFn fun j : Fin q => ⁅u j, v j⁆).prod := by
  have hw := mem_commutator_of_expSum_eq_zero w h
  have hsub : w ∈ Submonoid.closure (commutatorSet (FreeGroup α)) := by
    have h1 : w ∈ Submonoid.closure
        (commutatorSet (FreeGroup α) ∪ (commutatorSet (FreeGroup α))⁻¹) := by
      rw [← Subgroup.closure_toSubmonoid]
      rwa [commutator_eq_closure] at hw
    have h2 : (commutatorSet (FreeGroup α) ∪ (commutatorSet (FreeGroup α))⁻¹)
        = commutatorSet (FreeGroup α) := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hx
        · obtain ⟨a, b, hab⟩ := hx
          exact ⟨b, a, by rw [← commutatorElement_inv, hab, inv_inv]⟩
      · exact fun hx => Or.inl hx
    rwa [h2] at h1
  obtain ⟨l, hl, hlp⟩ := Submonoid.exists_list_of_mem_closure hsub
  -- pad with two trivial commutators so that `q ≥ 2`
  set l' : List (FreeGroup α) := l ++ [1, 1] with hl'
  have hmem : ∀ x ∈ l', ∃ ab : FreeGroup α × FreeGroup α, x = ⁅ab.1, ab.2⁆ := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a, b, hab⟩ := hl x hx
      exact ⟨(a, b), hab.symm⟩
    · have : x = 1 := by
        rcases List.mem_cons.mp hx with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact h2
          · exact absurd h2 List.not_mem_nil
      exact ⟨(1, 1), by simp [this]⟩
  choose ab hab using hmem
  refine ⟨l'.length, fun j => (ab l'[j] (List.getElem_mem j.2)).1,
    fun j => (ab l'[j] (List.getElem_mem j.2)).2, ?_, ?_⟩
  · simp [hl']
  · have hofn : (List.ofFn fun j : Fin l'.length =>
        ⁅(ab l'[j] (List.getElem_mem j.2)).1,
          (ab l'[j] (List.getElem_mem j.2)).2⁆) = l' := by
      rw [show (fun j : Fin l'.length =>
          ⁅(ab l'[j] (List.getElem_mem j.2)).1,
            (ab l'[j] (List.getElem_mem j.2)).2⁆)
          = fun j : Fin l'.length => l'[j] from
        funext fun j => (hab _ (List.getElem_mem j.2)).symm]
      exact List.ofFn_getElem
    rw [hofn, hl', List.prod_append, hlp]
    simp

end

open Finsupp
variable {α J : Type*} [DecidableEq α]

/-! ### Rule 2 of Section 3.4: cancelling the exponent sums by core relators -/

/-- The exponent vector of a word: its exponent sum in every generator. -/
def expVec (w : FreeGroup α) :=
  Multiplicative.toAdd (expSumTotal w)

@[simp] theorem expVec_apply w (i : α) :
    expVec w i = Multiplicative.toAdd (expSum i w) := by
  rw [expVec, expSumTotal_apply]

section

omit [DecidableEq α]

theorem expVec_mul (w w' : FreeGroup α) : expVec (w * w') = expVec w + expVec w' := by
  simp [expVec]

theorem expVec_zpow (w : FreeGroup α) (n : ℤ) : expVec (w ^ n) = n • expVec w := by
  simp [expVec]

end

/-- **The exponent-sum map `M` of the core presentation** (formula (3.1) of the paper):
a coefficient vector `c` is sent to `∑_j c_j · (exponent vector of r_j)`. -/
def expMatrix (r : J → FreeGroup α) :=
  Finsupp.linearCombination ℤ fun j => expVec (r j)

omit [DecidableEq α] in
theorem expMatrix_apply (r : J → FreeGroup α) c :
    expMatrix r c = c.sum fun j n => n • expVec (r j) :=
  Finsupp.linearCombination_apply ..

/-- The correcting word `∏_j r_j^{c_j}`, taken in a fixed order. -/
def correctionWord (r : J → FreeGroup α) (c : J →₀ ℤ) :=
  (c.support.toList.map fun j => r j ^ c j).prod

omit [DecidableEq α]

theorem expVec_list_prod (L : List (FreeGroup α)) :
    expVec L.prod = (L.map expVec).sum := by
  induction L <;> simp_all [expVec, expVec_mul]

theorem expVec_correctionWord (r : J → FreeGroup α) c :
    expVec (correctionWord r c) = expMatrix r c := by
  simp [correctionWord, expVec_list_prod, expMatrix_apply, Finsupp.sum, expVec_zpow]

/-- **Rule 2.**  If the exponent-sum map of the core relators is surjective — which is the
case for an acyclic core, where it is even bijective — then every word can be corrected by
a product of core relators so that all its exponent sums vanish. -/
theorem exists_correction r (w : FreeGroup α)
    (hM : Function.Surjective (expMatrix r)) :
    ∃ c : J →₀ ℤ, expVec (w * correctionWord r c) = 0 := by
  obtain ⟨c, hc⟩ := hM (-expVec w)
  exact ⟨c, by simp_all [expVec_mul, expVec_correctionWord]⟩

end

section
variable {I : Type u} {H : Type v} [Group H]

/-! ### Words in commuting elements, and the elimination step of Lemma 3.1 -/

/-- The vector of exponent sums of a word, as a homomorphism to the free abelian group on
the generators.  Its underlying function is `FiniteChains.expVec`. -/
def expVecHom : FreeGroup I →* Multiplicative (I →₀ ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Finsupp.single i 1)

@[simp] theorem expVecHom_of (i : I) :
    Multiplicative.toAdd (expVecHom (FreeGroup.of i)) = Finsupp.single i 1 := by
  simp [expVecHom, FreeGroup.lift_apply_of]

/-- The column of the exponent-sum matrix belonging to the relator `r j`. -/
def expCol {J : Type*} (r : J → FreeGroup I) j :=
  Multiplicative.toAdd (expVecHom (r j))

/-- The two descriptions of the exponent vector of a word agree. -/
theorem expCol_eq_expVec [DecidableEq I] {J : Type*} (r : J → FreeGroup I) j :
    expCol r j = expVec (r j) := rfl

variable (u : I → H) (hu : ∀ i k, Commute (u i) (u k)) in
include hu in
theorem commClosure_comm : ∀ x ∈ Set.range u, ∀ y ∈ Set.range u, x * y = y * x := by
  aesop

/-- **The elimination step.**  Let the elements `u i` of a group commute pairwise, let each
word `r j` map to `1`, and let the exponent vectors of the `r j` span `ℤ^{(I)}`.  Then every
`u i` is trivial. -/
theorem eq_one_of_expCol_surjective {J : Type*} (u : I → H) (hu : ∀ i k, Commute (u i) (u k))
    (r : J → FreeGroup I) (hrel : ∀ j, FreeGroup.lift u (r j) = 1)
    (hsurj : Function.Surjective (Finsupp.linearCombination ℤ (expCol r))) :
    ∀ i, u i = 1 := by
  set S : Set H := Set.range u with hS
  letI :=
    Subgroup.closureCommGroupOfComm fun a ha b hb _ => commClosure_comm u hu a ha b hb
  set U : I → Subgroup.closure S := fun i => ⟨u i, Subgroup.subset_closure ⟨i, rfl⟩⟩ with hU
  -- the additive homomorphism `ℤ^{(I)} → A` sending `e_i` to `U i`
  set g : (I →₀ ℤ) →+ Additive (Subgroup.closure S) :=
    Finsupp.liftAddHom fun i =>
      zmultiplesHom (Additive (Subgroup.closure S)) (Additive.ofMul (U i)) with hg
  have hg_single : ∀ i n,
      Additive.toMul (g (Finsupp.single i n)) = U i ^ n := by
    intro i n
    rw [hg, Finsupp.liftAddHom_apply_single]
    rfl
  -- the same map, read multiplicatively
  set Gm : Multiplicative (I →₀ ℤ) →* Subgroup.closure S :=
    { toFun := fun m => Additive.toMul (g (Multiplicative.toAdd m))
      map_one' := by simp
      map_mul' := fun m₁ m₂ => by
        erw [map_add]
        rfl } with hGm
  -- a word in pairwise commuting elements only depends on its exponent vector
  have key : Gm.comp expVecHom = FreeGroup.lift U := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show Additive.toMul (g (Multiplicative.toAdd (expVecHom (FreeGroup.of i)))) = _
    rw [expVecHom_of, FreeGroup.lift_apply_of, hg_single, zpow_one]
  have hsub : ∀ w : FreeGroup I, (FreeGroup.lift U w : Subgroup.closure S)
      = FreeGroup.lift u w := by
    intro w
    have : (Subgroup.closure S).subtype.comp (FreeGroup.lift U) = FreeGroup.lift u := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      simp [FreeGroup.lift_apply_of, hU]
    exact congrArg (fun f : FreeGroup I →* H => f w) this
  -- hence `g` kills every exponent vector of a relator
  have hcol : ∀ j, g (expCol r j) = 0 := by
    intro j
    have h1 : FreeGroup.lift U (r j) = 1 := by
      apply Subtype.ext
      rw [hsub, hrel]
      rfl
    have h2 : Gm (expVecHom (r j)) = 1 := by
      rw [← MonoidHom.comp_apply, key, h1]
    have : Additive.toMul (g (expCol r j)) = 1 := h2
    exact this
  -- and therefore the whole image of the exponent matrix
  have hzero : ∀ c : J →₀ ℤ, g (Finsupp.linearCombination ℤ (expCol r) c) = 0 := by
    intro c
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [AddMonoidHom.map_zsmul, hcol, smul_zero]
  intro i
  obtain ⟨c, hc⟩ := hsurj (Finsupp.single i 1)
  have h0 : g (Finsupp.single i 1) = 0 := by rw [← hc]; exact hzero c
  have h1 : U i = 1 := by
    have hval := hg_single i 1
    rw [h0] at hval
    simpa using hval.symm
  exact congrArg Subtype.val h1

end

section
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

/-! ### Injectivity detected by a quotient (Lemma 2.1) -/

/-- Coefficientwise reduction of a finitely supported vector along a ring map. -/
def reduceVec (ε : R →+* S) {κ : Type*} (v : κ →₀ R) :=
  Finsupp.mapRange ε ε.map_zero v

section

omit [IsDomain R] [IsDomain S]

theorem reduceVec_smul (ε : R →+* S) {κ : Type*} a (v : κ →₀ R) :
    reduceVec ε (a • v) = ε a • reduceVec ε v := by
  ext k; simp [reduceVec]

theorem reduceVec_sub (ε : R →+* S) {κ : Type*} (v w : κ →₀ R) :
    reduceVec ε (v - w) = reduceVec ε v - reduceVec ε w := by
  ext k; simp [reduceVec]

end

/-- **Independence is detected after reduction.**  If a finite family of vectors in a free
module over a commutative domain `R` becomes linearly independent after coefficientwise
reduction along `ε : R →+* S` to a commutative domain `S`, then the family was already
linearly independent over `R`. -/
theorem eq_zero_of_reduction_indep {κ ι : Type*} (ε : R →+* S)
    T (v : ι → (κ →₀ R))
    (hred : ∀ d : ι → S, (∑ j ∈ T, d j • reduceVec ε (v j)) = 0 → ∀ j ∈ T, d j = 0)
    (c : ι → R) (hc : (∑ j ∈ T, c j • v j) = 0) : ∀ j ∈ T, c j = 0 := by
  have key : ∀ T : Finset ι, ∀ v : ι → (κ →₀ R),
      (∀ d : ι → S, (∑ j ∈ T, d j • reduceVec ε (v j)) = 0 → ∀ j ∈ T, d j = 0) →
      ∀ c : ι → R, (∑ j ∈ T, c j • v j) = 0 → ∀ j ∈ T, c j = 0 := by
    intro T
    induction T using Finset.strongInduction with
    | _ T ih =>
      intro v hred c hc j₀ hj₀
      set T' : Finset ι := T.erase j₀ with hT'
      -- the reduced vector `v̄ j₀` is nonzero, so some coordinate survives `ε`
      have hv₀ : ∃ k : κ, ε (v j₀ k) ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hzero : reduceVec ε (v j₀) = 0 := by
          ext k; exact hall k
        have hsum : (∑ j ∈ T, (if j = j₀ then (1 : S) else 0) • reduceVec ε (v j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j = j₀
          · subst hj; simp [hzero]
          · simp [hj]
        have := hred (fun j => if j = j₀ then (1 : S) else 0) hsum j₀ hj₀
        simp at this
      obtain ⟨k, hk⟩ := hv₀
      set a : R := v j₀ k with ha
      have ha0 : a ≠ 0 := fun h => hk (by rw [h, map_zero])
      -- the modified family
      set w : ι → (κ →₀ R) := fun j => a • v j - (v j k) • v j₀ with hw
      have hwj₀ : w j₀ = 0 := by simp [hw, ha]
      -- reduced independence of the modified family
      have hred' : ∀ d : ι → S, (∑ j ∈ T', d j • reduceVec ε (w j)) = 0 → ∀ j ∈ T', d j = 0 := by
        intro d hd j hj
        set e : ι → S := fun j =>
          if j = j₀ then -(∑ j ∈ T', d j * ε (v j k)) else d j * ε a with he
        have hsplit : (∑ j ∈ T, e j • reduceVec ε (v j)) = 0 := by
          have hcalc : (∑ j ∈ T', d j • reduceVec ε (w j))
              = (∑ j ∈ T', (d j * ε a) • reduceVec ε (v j))
                - (∑ j ∈ T', d j * ε (v j k)) • reduceVec ε (v j₀) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hw]
            simp only [reduceVec_sub, reduceVec_smul, smul_sub, smul_smul]
          have h1 : e j₀ = -(∑ j ∈ T', d j * ε (v j k)) := by simp [he]
          have h3 : (∑ j ∈ T.erase j₀, e j • reduceVec ε (v j))
              = ∑ j ∈ T', (d j * ε a) • reduceVec ε (v j) :=
            Finset.sum_congr rfl fun j hj' => by
              rw [show e j = d j * ε a by simp [he, Finset.ne_of_mem_erase hj']]
          rw [← Finset.add_sum_erase T (fun j => e j • reduceVec ε (v j)) hj₀, h1, h3, neg_smul, ← sub_eq_neg_add, ← hcalc, hd]
        have hj0 : j ∈ T := Finset.mem_of_mem_erase hj
        have := hred e hsplit j hj0
        rw [he] at this
        simp only [Finset.ne_of_mem_erase hj, if_false] at this
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h hk
      -- the coefficients satisfy the corresponding relation for the modified family
      have hcw : (∑ j ∈ T', c j • w j) = 0 := by
        have hsplit : c j₀ • v j₀ + ∑ j ∈ T', c j • v j = 0 := by
          rw [hT', Finset.add_sum_erase T (fun j => c j • v j) hj₀]; exact hc
        have hsum1 : (∑ j ∈ T', c j • v j) = (-c j₀) • v j₀ := by
          rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hsplit
        have hcoord : (∑ j ∈ T', c j * (v j k)) = -(c j₀ * a) := by
          have := congrArg (fun x : κ →₀ R => x k) hsum1
          simpa [Finset.sum_apply', ha] using this
        have hcalc : (∑ j ∈ T', c j • w j)
            = a • (∑ j ∈ T', c j • v j) - (∑ j ∈ T', c j * (v j k)) • v j₀ := by
          rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hw]
          simp only [smul_sub, smul_smul]
          rw [mul_comm (c j) a]
        rw [hcalc, hsum1, hcoord, smul_smul, neg_smul, sub_neg_eq_add, ← add_smul]
        have : a * -c j₀ + c j₀ * a = 0 := by ring
        rw [this, zero_smul]
      -- induction on the smaller family
      have hsub : T' ⊂ T := Finset.erase_ssubset hj₀
      have hzero' : ∀ j ∈ T', c j = 0 := ih T' hsub w hred' c hcw
      -- only the `j₀` term survives, and evaluating at `k` finishes the proof
      have honly : c j₀ • v j₀ = 0 := by
        have hsplit : c j₀ • v j₀ + ∑ j ∈ T', c j • v j = 0 := by
          rw [hT', Finset.add_sum_erase T (fun j => c j • v j) hj₀]; exact hc
        have : (∑ j ∈ T', c j • v j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [hzero' j hj, zero_smul]
        rwa [this, add_zero] at hsplit
      have := congrArg (fun x : κ →₀ R => x k) honly
      simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h ha0
  exact key T v hred c hc

/-- The reduction along `ε : R →+* S` of an `R`-linear map between free modules. -/
def reduceMap ε {ι κ : Type*}
    (f : (ι →₀ R) →ₗ[R] (κ →₀ R)) :=
  Finsupp.lsum S fun i =>
    LinearMap.toSpanSingleton S (κ →₀ S) (reduceVec ε (f (Finsupp.single i 1)))

omit [IsDomain R] [IsDomain S] in
@[simp] theorem reduceMap_single ε {ι κ : Type*}
    (f : (ι →₀ R) →ₗ[R] (κ →₀ R)) i (s : S) :
    reduceMap ε f (Finsupp.single i s) = s • reduceVec ε (f (Finsupp.single i 1)) := by
  simp [reduceMap]

/-- **Lemma 2.1, module-theoretic core.**  Reduction along a ring homomorphism between
commutative domains detects injectivity of maps between free modules of arbitrary rank. -/
theorem injective_of_reduceMap_injective (ε : R →+* S) {ι κ : Type*}
    (f : (ι →₀ R) →ₗ[R] (κ →₀ R)) (h : Function.Injective (reduceMap ε f)) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  -- the reduced images of the relevant basis vectors are independent
  set v : ι → (κ →₀ R) := fun i => f (Finsupp.single i 1) with hv
  have hred : ∀ d : ι → S, (∑ j ∈ u.support, d j • reduceVec ε (v j)) = 0 →
      ∀ j ∈ u.support, d j = 0 := by
    intro d hd j hj
    have hmap : reduceMap ε f (∑ j ∈ u.support, Finsupp.single j (d j)) = 0 := by
      rw [map_sum]
      simpa [hv] using hd
    have hzero : (∑ j ∈ u.support, Finsupp.single j (d j)) = 0 := by
      have := h (by exact hmap : reduceMap ε f (∑ j ∈ u.support, Finsupp.single j (d j))
        = reduceMap ε f 0)
      exact this
    have := congrArg (fun x : ι →₀ S => x j) hzero
    simpa [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq', hj] using this
  -- the coefficients of `u` satisfy the corresponding relation
  have hc : (∑ j ∈ u.support, u j • v j) = 0 := by
    have hu' : u = ∑ j ∈ u.support, Finsupp.single j (u j) := (Finsupp.sum_single u).symm
    calc (∑ j ∈ u.support, u j • v j)
        = f (∑ j ∈ u.support, Finsupp.single j (u j)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hv]
          simp [← LinearMap.map_smul, Finsupp.smul_single]
      _ = f u := by rw [← hu']
      _ = 0 := hu
  have hzero := eq_zero_of_reduction_indep ε u.support v hred u hc
  ext j
  by_cases hj : j ∈ u.support
  · exact hzero j hj
  · exact Finsupp.notMem_support_iff.mp hj

end

section

open scoped IsMulCommutative
open MonoidAlgebra
variable (k : Type*) [CommRing k] {Q : Type*} [Group Q] (H : Subgroup Q)

/-! ### Lemma 2.1: injectivity detected by the quotient `Q → Q/H` -/

/-- Coefficientwise reduction of a vector over `k[Q]` to a vector over `k[Q/H]`. -/
def reduceVecQ [H.Normal] {ι : Type*} (u : ι →₀ MonoidAlgebra k Q) :=
  Finsupp.mapRange (quotRingHom k H) (map_zero _) u

/-- The reduction along `k[Q] → k[Q/H]` of a map of free left `k[Q]`-modules: the map given
by the reduced matrix. -/
def reduceLinQ [H.Normal] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q)) :
    (ι →₀ MonoidAlgebra k (Q ⧸ H)) →ₗ[MonoidAlgebra k (Q ⧸ H)]
      (κ →₀ MonoidAlgebra k (Q ⧸ H)) :=
  Finsupp.linearCombination _ fun i => reduceVecQ k H (f (Finsupp.single i 1))

variable {k H}

@[simp] theorem reduceVecQ_apply [H.Normal] {ι : Type*} u (i : ι) :
    reduceVecQ k H u i = quotRingHom k H (u i) := rfl

theorem reduceVecQ_smul [H.Normal] {ι : Type*} x
    (u : ι →₀ MonoidAlgebra k Q) :
    reduceVecQ k H (x • u) = quotRingHom k H x • reduceVecQ k H u := by
  ext i <;> simp_all

theorem reduceLinQ_single [H.Normal] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q))
    i b :
    reduceLinQ k H f (Finsupp.single i b) = b • reduceVecQ k H (f (Finsupp.single i 1)) := by
  simp [reduceLinQ]

/-- The `k[H]`-scalar action on vectors over `k[Q]` is the action of the image in `k[Q]`. -/
theorem smul_vec_eq {ι : Type*} [IsMulCommutative H] r
    (u : ι →₀ MonoidAlgebra k Q) : r • u = groupRingIncl k H r • u := rfl

section
variable (H)

/-- A map of free left `k[Q]`-modules, viewed as a map of `k[H]`-modules. -/
def restrictToH [IsMulCommutative H] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q)) :
    (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k H] (κ →₀ MonoidAlgebra k Q) where
  toFun := f
  map_add' := f.map_add
  map_smul' r u := by
    simp [smul_vec_eq, f.map_smul]

@[simp] theorem restrictToH_apply [IsMulCommutative H] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q))
    u : restrictToH H f u = f u := rfl

end

theorem cosetQuotEquiv_cosetRep [H.Normal] c :
    (cosetRep H c : Q) = cosetQuotEquiv H c := by
  conv_rhs => rw [← Quotient.out_eq c]
  rfl

/-- The coordinates of a chosen coset representative: it is the corresponding basis vector. -/
theorem cosetBasis_repr_cosetRep [IsMulCommutative H] c :
    cosetBasis.repr (single (cosetRep H c) (1 : k)) =
      Finsupp.single c 1 := by
  rw [cosetBasis_repr_single]
  have hc : Quotient.mk (QuotientGroup.rightRel H) (cosetRep H c) = c := Quotient.out_eq c
  simp only [hc]
  congr 1
  have hone : (⟨cosetRep H c * (cosetRep H c)⁻¹, by simp⟩ : H) = 1 := Subtype.ext (by simp)
  rw [hone]
  rfl

theorem vecCoords_symm_single [IsMulCommutative H] {ι : Type*} i c :
    (vecCoords k H ι).symm (Finsupp.single (i, c) 1) =
      Finsupp.single i (single (cosetRep H c) 1) := by
  rw [LinearEquiv.symm_apply_eq]
  refine Finsupp.ext ?_
  rintro ⟨i', c'⟩
  rw [vecCoords_apply]
  by_cases hi : i' = i
  · simp_all [Finsupp.single_eq_same, cosetBasis_repr_cosetRep, Finsupp.single_apply, Prod.ext_iff]
  · simp_all

theorem redCoords_symm_single [H.Normal] {ι : Type*} i c a :
    (redCoords k H ι).symm (Finsupp.single (i, c) a) =
      Finsupp.single i (single (cosetQuotEquiv H c) a) := by
  rw [LinearEquiv.symm_apply_eq]
  refine Finsupp.ext ?_
  rintro ⟨i', c'⟩
  rw [redCoords_apply]
  by_cases hi : i' = i
  · subst hi
    rw [Finsupp.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    simp
  · simp_all

variable [IsDomain k] [H.Normal] [IsMulCommutative H] [IsMulTorsionFree H] in
/-- **Lemma 2.1.**  For a torsion-free abelian normal subgroup `H ◁ Q` and an integral
domain `k`, a map of free left `k[Q]`-modules of arbitrary rank is injective as soon as its
reduction along `k[Q] → k[Q/H]` is. -/
theorem injective_of_reduceLinQ_injective {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q))
    (hred : Function.Injective (reduceLinQ k H f)) : Function.Injective f := by
  haveI := monoidAlgebra_isDomain k H
  -- `f` written in the `k[H]`-basis of coset representatives
  set F : ((ι × RightCosets H) →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H]
      ((κ × RightCosets H) →₀ MonoidAlgebra k H) :=
    (vecCoords k H κ).toLinearMap ∘ₗ (restrictToH H f) ∘ₗ (vecCoords k H ι).symm.toLinearMap with hF
  -- the reduced map, in coordinates, is the reduction of `f` along `k[Q] → k[Q/H]`
  have hsquare : ∀ w, reduceMap (augH k H) F w =
      redCoords k H κ (reduceLinQ k H f ((redCoords k H ι).symm w)) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
    | single p a =>
        obtain ⟨i, c⟩ := p
        rw [reduceMap_single, hF]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, vecCoords_symm_single,
          restrictToH_apply]
        have hsingle : (Finsupp.single i (single (cosetRep H c) (1 : k))) =
            (single (cosetRep H c) (1 : k)) • Finsupp.single i 1 := by
          ext j
          by_cases hj : j = i <;> simp [hj, Finsupp.single_apply]
        rw [hsingle, f.map_smul]
        -- pass to the reduced side
        rw [show (reduceVec (augH k H)
              (vecCoords k H κ ((single (cosetRep H c) (1 : k)) •
                f (Finsupp.single i 1)))) =
            redCoords k H κ (reduceVecQ k H
              ((single (cosetRep H c) (1 : k)) • f (Finsupp.single i 1)))
          from mapRange_augH_vecCoords _]
        rw [reduceVecQ_smul, quotRingHom_single, cosetQuotEquiv_cosetRep,
          redCoords_symm_single, reduceLinQ_single, ← map_smul]
        congr 1
        rw [← smul_assoc]
        congr 1
        simp
  have hFinj : Function.Injective (reduceMap (augH k H) F) := by
    have hfun := funext hsquare
    rw [hfun]
    exact (redCoords k H κ).injective.comp (hred.comp (redCoords k H ι).symm.injective)
  have hFinj' := injective_of_reduceMap_injective (augH k H) F hFinj
  intro u v huv
  have h1 : F (vecCoords k H ι u) = F (vecCoords k H ι v) := by
    simp only [hF, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      restrictToH_apply, huv]
  exact (vecCoords k H ι).injective (hFinj' h1)

end

section

open MonoidAlgebra
variable (k : Type*) [CommRing k] {G : Type*} [Group G] {I J : Type*}

/-! ### The reduced Fox boundary over an arbitrary coefficient ring -/

/-- Coefficientwise reduction of a vector over `k[G]` to a vector over `k[G/M]`. -/
def redVecK (M : Subgroup G) [M.Normal] (v : J →₀ MonoidAlgebra k G) :=
  Finsupp.mapRange (quotRingHom k M) (map_zero _) v

variable {k}

@[simp] theorem redVecK_apply (M : Subgroup G) [M.Normal] v (j : J) :
    redVecK k M v j = quotRingHom k M (v j) := rfl

variable (k) in
/-- The `j`-th column of the reduced boundary matrix, over `k`. -/
def boundaryColK (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] j :=
  Finsupp.onFinset (hcol j).toFinset (fun i => quotRingHom k M (b i j)) (by
    intro i hi
    simp only [ne_eq] at hi
    have hb : b i j ≠ 0 := fun h => hi (by rw [h, map_zero])
    simpa using hb)

@[simp] theorem boundaryColK_apply b
    hcol (M : Subgroup G) [M.Normal] (j : J) (i : I) :
    boundaryColK k b hcol M j i = quotRingHom k M (b i j) := rfl

variable (k) in
/-- The Fox boundary `∂_{2,M}` as a map of free left `k[G/M]`-modules. -/
def boundaryMapK (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] :
    (J →₀ MonoidAlgebra k (G ⧸ M)) →ₗ[MonoidAlgebra k (G ⧸ M)]
      (I →₀ MonoidAlgebra k (G ⧸ M)) :=
  Finsupp.linearCombination _ (boundaryColK k b hcol M)

theorem boundaryMapK_apply_coord (b : I → J → MonoidAlgebra k G)
    hcol (M : Subgroup G) [M.Normal]
    u i :
    boundaryMapK k b hcol M u i = ∑ j ∈ u.support, u j * quotRingHom k M (b i j) := by
  simp [boundaryMapK, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply]

theorem boundaryMapK_single (b : I → J → MonoidAlgebra k G)
    hcol (M : Subgroup G) [M.Normal] j :
    boundaryMapK k b hcol M (Finsupp.single j 1)
      = boundaryColK k b hcol M j := by
  simp [boundaryMapK]

variable (k) in
/-- The `i`-th coordinate of the Fox boundary of the coefficient vector `v`, over `k`. -/
def foxBoundaryK (b : I → J → MonoidAlgebra k G)
    (v : J →₀ MonoidAlgebra k G) i :=
  ∑ j ∈ v.support, v j * b i j

theorem boundaryMapK_redVecK b
    hcol (M : Subgroup G) [M.Normal]
    (v : J →₀ MonoidAlgebra k G) (i : I) :
    boundaryMapK k b hcol M (redVecK k M v) i = quotRingHom k M (foxBoundaryK k b v i) := by
  have hsupp : (redVecK k M v).support ⊆ v.support := by
    intro j hj
    simp only [Finsupp.mem_support_iff, redVecK_apply] at hj ⊢
    intro h
    exact hj (by rw [h, map_zero])
  rw [boundaryMapK_apply_coord, foxBoundaryK, map_sum,
    Finset.sum_congr rfl fun j (_ : j ∈ v.support) => map_mul (quotRingHom k M) (v j) (b i j)]
  refine Finset.sum_subset hsupp ?_
  intro j _ hj
  simp only [Finsupp.mem_support_iff, not_not, redVecK_apply] at hj
  rw [redVecK_apply, hj, zero_mul]

/-- Reduction of coefficient vectors is surjective. -/
theorem quotRingHomK_surjective (M : Subgroup G) [M.Normal] :
    Function.Surjective (quotRingHom k M) := by
  intro y
  obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective (QuotientGroup.mk'_surjective M) y.coeff
  exact ⟨MonoidAlgebra.ofCoeff x, MonoidAlgebra.coeff_injective hx⟩

/-- Every vector over `k[G/M]` lifts to a vector over `k[G]`. -/
theorem exists_liftK (M : Subgroup G) [M.Normal] u :
    ∃ v : J →₀ MonoidAlgebra k G, redVecK k M v = u := by
  choose lift hlift using quotRingHomK_surjective (k := k) M
  refine ⟨Finsupp.mapRange (fun y => if y = 0 then 0 else lift y) (by simp) u, ?_⟩
  refine Finsupp.ext fun j => ?_
  simp only [redVecK_apply, Finsupp.mapRange_apply]
  by_cases h : u j = 0 <;> simp_all

/-- **Lemma 2.1 for a pair of normal subgroups, over an arbitrary domain of
coefficients.**  If `C ≤ N` are normal subgroups of `G` with `N/C` torsion-free abelian,
then injectivity of the boundary reduced modulo `N` implies injectivity of the boundary
reduced modulo `C`. -/
theorem injective_boundaryMapK_of_injective [IsDomain k] (b : I → J → MonoidAlgebra k G)
    hcol (C N : Subgroup G) [C.Normal] [N.Normal]
    (hCN : C ≤ N)
    [IsMulCommutative (N.map (QuotientGroup.mk' C))]
    [IsMulTorsionFree (N.map (QuotientGroup.mk' C))]
    (h : Function.Injective (boundaryMapK k b hcol N)) :
    Function.Injective (boundaryMapK k b hcol C) := by
  set H : Subgroup (G ⧸ C) := N.map (QuotientGroup.mk' C) with hH
  set e : ((G ⧸ C) ⧸ H) ≃* (G ⧸ N) := QuotientGroup.quotientQuotientEquivQuotient C N hCN with he
  set E : MonoidAlgebra k ((G ⧸ C) ⧸ H) →+* MonoidAlgebra k (G ⧸ N) :=
    MonoidAlgebra.mapDomainRingHom k e.toMonoidHom with hE
  -- the two reductions of `k[G]` agree
  have L1 : ∀ x : MonoidAlgebra k G,
      E (quotRingHom k H (quotRingHom k C x)) = quotRingHom k N x := by
    intro x
    have key : (E.comp ((quotRingHom k H).comp (quotRingHom k C)))
        = quotRingHom k N := by
      apply MonoidAlgebra.ringHom_ext
      · intro r
        simp [hE, quotRingHom, MonoidAlgebra.mapDomainRingHom, Finsupp.mapDomain_single]
      · intro g
        simp [hE, quotRingHom, MonoidAlgebra.mapDomainRingHom, Finsupp.mapDomain_single, he]
        rfl
    exact congrArg (fun f : MonoidAlgebra k G →+* MonoidAlgebra k (G ⧸ N) => f x) key
  have hEinj : Function.Injective E :=
    fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective (M := k) e.injective (congrArg MonoidAlgebra.coeff h))
  have hEv : Function.Injective (Finsupp.mapRange (α := J) E (map_zero _)) :=
    Finsupp.mapRange_injective E (map_zero _) hEinj
  -- the columns correspond
  have hcolumn : ∀ j : J,
      Finsupp.mapRange E (map_zero _)
          (reduceVecQ k H (boundaryMapK k b hcol C (Finsupp.single j 1))) =
        boundaryColK k b hcol N j := by
    intro j
    refine Finsupp.ext fun i => ?_
    rw [Finsupp.mapRange_apply, reduceVecQ_apply, boundaryColK_apply,
      boundaryMapK_single, boundaryColK_apply]
    exact L1 (b i j)
  -- the square: reduction over `k[Q]` corresponds to reduction modulo `N`
  have hsq : ∀ w : J →₀ MonoidAlgebra k ((G ⧸ C) ⧸ H),
      Finsupp.mapRange E (map_zero _) (reduceLinQ k H (boundaryMapK k b hcol C) w) =
        boundaryMapK k b hcol N (Finsupp.mapRange E (map_zero _) w) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ =>
        rw [map_add, Finsupp.mapRange_add (by simp) (f := E), h₁, h₂,
          Finsupp.mapRange_add (by simp) (f := E), map_add]
    | single j y =>
        have hsmul : Finsupp.mapRange E (map_zero _)
            (y • reduceVecQ k H (boundaryMapK k b hcol C (Finsupp.single j 1))) =
            E y • Finsupp.mapRange E (map_zero _)
              (reduceVecQ k H (boundaryMapK k b hcol C (Finsupp.single j 1))) := by
          refine Finsupp.ext fun i => ?_
          simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
        rw [reduceLinQ_single, Finsupp.mapRange_single, hsmul, hcolumn]
        conv_rhs => rw [boundaryMapK, Finsupp.linearCombination_single]
  -- the reduced map is injective, so Lemma 2.1 applies
  have hred : Function.Injective (reduceLinQ k H (boundaryMapK k b hcol C)) := by
    intro w z hwz
    refine hEv ?_
    have h1 : boundaryMapK k b hcol N (Finsupp.mapRange E (map_zero _) w) =
        boundaryMapK k b hcol N (Finsupp.mapRange E (map_zero _) z) := by
      rw [← hsq, ← hsq, hwz]
    exact h h1
  exact injective_of_reduceLinQ_injective (boundaryMapK k b hcol C) hred

end

section

open scoped commutatorElement
open MonoidAlgebra
variable {G : Type*} [Group G] {I J : Type*}

/-! ### The requirements pass to the commutator subgroup (Lemma 2.1 in the paper's application) -/

/-- Coefficientwise reduction of a vector over `ℤ[G]` to a vector over `ℤ[G/M]`. -/
def redVec (M : Subgroup G) [M.Normal] (v : J →₀ MonoidAlgebra ℤ G) :=
  redVecK ℤ M v

@[simp] theorem redVec_apply (M : Subgroup G) [M.Normal] v (j : J) :
    redVec M v j = quotRingHom ℤ M (v j) := rfl

/-- The Fox boundary `∂_{2,M}` as a map of free left `ℤ[G/M]`-modules. -/
def boundaryMap (b : I → J → MonoidAlgebra ℤ G)
    hcol (M : Subgroup G) [M.Normal] :=
  boundaryMapK ℤ b hcol M

theorem boundaryMap_apply_coord (b : I → J → MonoidAlgebra ℤ G)
    hcol (M : Subgroup G) [M.Normal]
    u i :
    boundaryMap b hcol M u i = ∑ j ∈ u.support, u j * quotRingHom ℤ M (b i j) :=
  boundaryMapK_apply_coord b hcol M u i

theorem boundaryMap_redVec b
    hcol (M : Subgroup G) [M.Normal]
    (v : J →₀ MonoidAlgebra ℤ G) (i : I) :
    boundaryMap b hcol M (redVec M v) i = quotRingHom ℤ M (foxBoundary b v i) :=
  boundaryMapK_redVecK b hcol M v i

/-- Reduction of `x ∈ ℤ[G]` vanishes exactly when, inside every coset of `M`, the
coefficients of `x` add up to zero. -/
theorem vanishesMod_iff_quotRingHom_eq_zero (M : Subgroup G) [M.Normal] x :
    VanishesMod M x.coeff ↔ quotRingHom ℤ M x = 0 := by
  have hval : ∀ g : G, (quotRingHom ℤ M x).coeff g =
      ∑ h ∈ x.coeff.support.filter fun h => h * g⁻¹ ∈ M, x.coeff h := by
    intro g
    show (Finsupp.mapDomain (QuotientGroup.mk' M) x.coeff) g = _
    rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finsupp.single_apply]
    congr 1
    simp only [eq_iff_iff, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq]
    constructor
    · intro hh
      have h1 : g⁻¹ * h ∈ M := by simpa using M.inv_mem hh
      have h2 := Subgroup.Normal.conj_mem inferInstance _ h1 h
      have hgr : h * (g⁻¹ * h) * h⁻¹ = h * g⁻¹ := by group
      rwa [hgr] at h2
    · intro hh
      have h1 : g * h⁻¹ ∈ M := by simpa using M.inv_mem hh
      have h2 := Subgroup.Normal.conj_mem inferInstance _ h1 h⁻¹
      have hgr : h⁻¹ * (g * h⁻¹) * h⁻¹⁻¹ = h⁻¹ * g := by group
      rwa [hgr] at h2
  constructor
  · intro h
    ext q
    induction q using QuotientGroup.induction_on with
    | H g => rw [hval]; exact h g
  · intro h g
    rw [← hval, h]
    simp

/-- Every vector over `ℤ[G/M]` lifts to a vector over `ℤ[G]`. -/
theorem exists_lift (M : Subgroup G) [M.Normal] u :
    ∃ v : J →₀ MonoidAlgebra ℤ G, redVec M v = u := exists_liftK M u

/-- The requirements attached to all coefficient vectors hold at `M` exactly when the
reduced boundary map is injective. -/
theorem forall_foxSat_iff_injective (b : I → J → MonoidAlgebra ℤ G)
    hcol (M : Subgroup G) [M.Normal] :
    (∀ v : J →₀ MonoidAlgebra ℤ G, FoxSat b v M) ↔
      Function.Injective (boundaryMap b hcol M) := by
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨v, rfl⟩ := exists_lift M u
    have hbd : ∀ i, VanishesMod M (foxBoundary b v i).coeff := by
      intro i
      rw [vanishesMod_iff_quotRingHom_eq_zero, ← boundaryMap_redVec b hcol M v i, hu]
      rfl
    have hv := h v hbd
    refine Finsupp.ext fun j => ?_
    rw [redVec_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact (vanishesMod_iff_quotRingHom_eq_zero M (v j)).1 (hv j)
  · intro h v hbd j
    rw [vanishesMod_iff_quotRingHom_eq_zero]
    have hu : boundaryMap b hcol M (redVec M v) = 0 := by
      refine Finsupp.ext fun i => ?_
      rw [boundaryMap_redVec, Finsupp.coe_zero, Pi.zero_apply]
      exact (vanishesMod_iff_quotRingHom_eq_zero M _).1 (hbd i)
    have hz : redVec M v = 0 := h (by rw [hu, map_zero])
    have := congrArg (fun w : J →₀ MonoidAlgebra ℤ (G ⧸ M) => w j) hz
    exact this

/-- **Lemma 2.1 for a pair of normal subgroups.**  If `C ≤ N` are normal subgroups of `G`
with `N/C` torsion-free abelian, then injectivity of the boundary reduced modulo `N`
implies injectivity of the boundary reduced modulo `C`.  This is the case `k = ℤ` of
`FiniteChains.injective_boundaryMapK_of_injective`. -/
theorem injective_boundaryMap_of_injective (b : I → J → MonoidAlgebra ℤ G)
    hcol (C N : Subgroup G) [C.Normal] [N.Normal]
    (hCN : C ≤ N)
    [IsMulCommutative (N.map (QuotientGroup.mk' C))]
    [IsMulTorsionFree (N.map (QuotientGroup.mk' C))]
    (h : Function.Injective (boundaryMap b hcol N)) :
    Function.Injective (boundaryMap b hcol C) :=
  injective_boundaryMapK_of_injective b hcol C N hCN h

/-- The image of `N` in `G/[N,N]`, that is `N/[N,N]`, is abelian. -/
instance isMulCommutative_map_commutator (N : Subgroup G) [N.Normal] :
    IsMulCommutative (N.map (QuotientGroup.mk' ⁅N, N⁆)) := by
  constructor
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨n, hn, rfl⟩ := hx
  obtain ⟨m, hm, rfl⟩ := hy
  apply Subtype.ext
  show (QuotientGroup.mk' ⁅N, N⁆ n) * (QuotientGroup.mk' ⁅N, N⁆ m)
      = (QuotientGroup.mk' ⁅N, N⁆ m) * (QuotientGroup.mk' ⁅N, N⁆ n)
  rw [← map_mul, ← map_mul]
  simp only [QuotientGroup.mk'_apply, QuotientGroup.eq]
  have hgr : (n * m)⁻¹ * (m * n) = ⁅m⁻¹, n⁻¹⁆ := by group
  rw [hgr]
  exact Subgroup.commutator_mem_commutator (N.inv_mem hm) (N.inv_mem hn)

/-- **The requirements pass to the commutator subgroup.**  If every requirement (2.2) holds
for the normal subgroup `N` and `N/[N,N]` is torsion free, then every requirement holds for
`[N,N]`. -/
theorem foxSat_commutator (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (N : Subgroup G) [N.Normal]
    [IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))]
    (h : ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSat b v N) :
    ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSat b v ⁅N, N⁆ := by
  have hle := Subgroup.commutator_le_left N N
  rw [forall_foxSat_iff_injective]
  exact injective_boundaryMap_of_injective b hcol ⁅N, N⁆ N hle
    ((forall_foxSat_iff_injective b hcol N).1 h)

end

section

open Finset
variable {G : Type*} [Group G]

/-! ### The requirements (2.2) modulo an integer -/
/-! ### Vanishing modulo `m` of a coefficient vector -/

/-- The reduction of `x ∈ ℤ[G]` to `ℤ[G/N]` is divisible by `m`: inside every coset of `N`
the coefficients of `x` add up to a multiple of `m`.  For `m = 0` this is `VanishesMod`. -/
def VanishesModN (m : ℕ) (N : Subgroup G) (x : G →₀ ℤ) :=
  ∀ g : G, (m : ℤ) ∣ ∑ h ∈ x.support.filter fun h => h * g⁻¹ ∈ N, x h

theorem vanishesModN_zero_iff (N : Subgroup G) x :
    VanishesModN 0 N x ↔ VanishesMod N x := by
  simp [VanishesModN, VanishesMod]

/-- Whether the reduction of `x` vanishes modulo `m` only depends on the membership in `N`
of the finitely many quotients `h h'⁻¹` of elements of the support of `x`. -/
theorem vanishesModN_congr {m : ℕ} {x : G →₀ ℤ} {N N' : Subgroup G}
    (h : ∀ g ∈ x.support, ∀ g' ∈ x.support, (g * g'⁻¹ ∈ N ↔ g * g'⁻¹ ∈ N')) :
    VanishesModN m N x ↔ VanishesModN m N' x := by
  have main : ∀ M M' : Subgroup G,
      (∀ g ∈ x.support, ∀ g' ∈ x.support, (g * g'⁻¹ ∈ M ↔ g * g'⁻¹ ∈ M')) →
      VanishesModN m M x → VanishesModN m M' x := by
    intro M M' hMM' hM g
    by_cases hempty : (x.support.filter fun h => h * g⁻¹ ∈ M').Nonempty
    · obtain ⟨h₀, hh₀⟩ := hempty
      rw [mem_filter] at hh₀
      obtain ⟨hh₀supp, hh₀mem⟩ := hh₀
      have hfilter : x.support.filter (fun h => h * g⁻¹ ∈ M')
          = x.support.filter fun h => h * h₀⁻¹ ∈ M := by
        refine filter_congr fun h hh => ?_
        constructor
        · intro hmem
          have : h * h₀⁻¹ ∈ M' := by
            have : h * h₀⁻¹ = (h * g⁻¹) * (h₀ * g⁻¹)⁻¹ := by group
            rw [this]
            exact M'.mul_mem hmem (M'.inv_mem hh₀mem)
          exact (hMM' h hh h₀ hh₀supp).mpr this
        · intro hmem
          have hM' := (hMM' h hh h₀ hh₀supp).mp hmem
          have : h * g⁻¹ = (h * h₀⁻¹) * (h₀ * g⁻¹) := by group
          rw [this]
          exact M'.mul_mem hM' hh₀mem
      rw [hfilter]
      exact hM h₀
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty]
      exact dvd_zero _
  exact ⟨main N N' h, main N' N fun g hg g' hg' => (h g hg g' hg').symm⟩

variable {I J : Type*}

/-- The requirement (2.2) modulo `m`, attached to the coefficient vector `v`: if the
reduced boundary of `v` is divisible by `m`, then so is the reduced `v`. -/
def FoxSatMod m (b : I → J → MonoidAlgebra ℤ G) (v : J →₀ MonoidAlgebra ℤ G)
    N :=
  (∀ i : I, VanishesModN m N (foxBoundary b v i).coeff) → ∀ j : J, VanishesModN m N (v j).coeff

/-- For `m = 0` the requirement modulo `m` is the integral requirement. -/
theorem foxSatMod_zero_iff (b : I → J → MonoidAlgebra ℤ G) v
    N : FoxSatMod 0 b v N ↔ FoxSat b v N := by
  simp [FoxSatMod, FoxSat, vanishesModN_zero_iff]

/-- **Each requirement modulo `m` depends on finitely many membership decisions.** -/
theorem foxSatMod_finitelyDetermined m b
    (v : J →₀ MonoidAlgebra ℤ G) (hfin : {i : I | foxBoundary b v i ≠ 0}.Finite) :
    ∃ F : Finset G, ∀ N N' : Subgroup G,
      (∀ g ∈ F, (g ∈ N ↔ g ∈ N')) → (FoxSatMod m b v N ↔ FoxSatMod m b v N') := by
  set S : Finset G :=
    (v.support.biUnion fun j => (v j).coeff.support) ∪
      (hfin.toFinset.biUnion fun i => (foxBoundary b v i).coeff.support) with hS
  refine ⟨(S ×ˢ S).image fun p => p.1 * p.2⁻¹, ?_⟩
  intro N N' hagree
  have hpair : ∀ g ∈ S, ∀ g' ∈ S, (g * g'⁻¹ ∈ N ↔ g * g'⁻¹ ∈ N') := fun g hg g' hg' => hagree _ (Finset.mem_image.mpr ⟨(g, g'), Finset.mem_product.mpr ⟨hg, hg'⟩, rfl⟩)
  have hvsupp : ∀ j : J, (v j).coeff.support ⊆ S := by
    intro j g hg
    by_cases hj : j ∈ v.support
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, hg⟩)
    · rw [Finsupp.notMem_support_iff.mp hj] at hg
      simp at hg
  have hbsupp : ∀ i : I, (foxBoundary b v i).coeff.support ⊆ S := by
    intro i g hg
    by_cases hi : foxBoundary b v i = 0
    · rw [hi] at hg; simp at hg
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, ?_, hg⟩)
      simpa [Set.Finite.mem_toFinset] using hi
  have hv : ∀ j : J, (VanishesModN m N (v j).coeff ↔ VanishesModN m N' (v j).coeff) := fun j =>
    vanishesModN_congr fun g hg g' hg' => hpair g (hvsupp j hg) g' (hvsupp j hg')
  have hb : ∀ i : I,
      (VanishesModN m N (foxBoundary b v i).coeff ↔ VanishesModN m N' (foxBoundary b v i).coeff) :=
    fun i => vanishesModN_congr fun g hg g' hg' => hpair g (hbsupp i hg) g' (hbsupp i hg')
  constructor
  · intro hSat hbdry j
    exact (hv j).mp (hSat (fun i => (hb i).mpr (hbdry i)) j)
  · intro hSat hbdry j
    exact (hv j).mpr (hSat (fun i => (hb i).mp (hbdry i)) j)

/-! ### The requirement modulo `m` as a divisibility statement in `ℤ[G/N]` -/

/-- The coefficient of the reduction of `x` at the coset of `g` is the sum of the
coefficients of `x` over that coset. -/
theorem quotRingHom_apply_mk (M : Subgroup G) [M.Normal] x (g : G) :
    (quotRingHom ℤ M x).coeff g = ∑ h ∈ x.coeff.support.filter fun h => h * g⁻¹ ∈ M, x.coeff h := by
  show (Finsupp.mapDomain (QuotientGroup.mk' M) x.coeff) g = _
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finsupp.single_apply]
  congr 1
  simp only [eq_iff_iff, QuotientGroup.mk'_apply]
  rw [QuotientGroup.eq]
  constructor
  · intro hh
    have h1 : g⁻¹ * h ∈ M := by simpa using M.inv_mem hh
    have h2 := Subgroup.Normal.conj_mem (inferInstance) _ h1 h
    have hgr : h * (g⁻¹ * h) * h⁻¹ = h * g⁻¹ := by group
    simp_all
  · intro hh
    have h1 : g * h⁻¹ ∈ M := by simpa using M.inv_mem hh
    have h2 := Subgroup.Normal.conj_mem (by infer_instance) _ h1 h⁻¹
    have hgr : h⁻¹ * (g * h⁻¹) * h⁻¹⁻¹ = h⁻¹ * g := by group
    simp_all

/-- Vanishing modulo `m` means that every coefficient of the reduction is divisible by
`m`. -/
theorem vanishesModN_iff_dvd_coeff m (M : Subgroup G) [M.Normal]
    x :
    VanishesModN m M x.coeff ↔ ∀ q : G ⧸ M, (m : ℤ) ∣ (quotRingHom ℤ M x).coeff q := by
  constructor
  · intro h q
    induction q using QuotientGroup.induction_on with
    | H g => rw [quotRingHom_apply_mk]; exact h g
  · intro h g
    rw [← quotRingHom_apply_mk]
    exact h _

/-- Coefficientwise division by `m`. -/
def divCoeff (m : ℕ) {H : Type*} (z : MonoidAlgebra ℤ H) :=
  MonoidAlgebra.ofCoeff (Finsupp.mapRange (fun a : ℤ => a / m) (by simp) z.coeff)

/-- An element all of whose coefficients are divisible by `m` is `m` times an element. -/
theorem nsmul_divCoeff (m : ℕ) {H : Type*} z
    (hz : ∀ q : H, (m : ℤ) ∣ z.coeff q) : m • divCoeff m z = z := by
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun q => ?_
  erw [divCoeff, MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (hz q)

/-- Divisibility of all coefficients by `m` means being `m` times an element. -/
theorem dvd_coeff_iff_nsmul (m : ℕ) {H : Type*} z :
    (∀ q : H, (m : ℤ) ∣ z.coeff q) ↔ ∃ y : MonoidAlgebra ℤ H, z = m • y := by
  constructor
  · intro h
    exact ⟨divCoeff m z, (nsmul_divCoeff m z h).symm⟩
  · simp_all

/-- Vanishing modulo `m` in the form used in the chain argument: the reduction is `m` times
an element. -/
theorem vanishesModN_iff_nsmul m (M : Subgroup G) [M.Normal] x :
    VanishesModN m M x.coeff ↔ ∃ y, quotRingHom ℤ M x = m • y := by
  rw [vanishesModN_iff_dvd_coeff, dvd_coeff_iff_nsmul]

/-! ### The requirements modulo `m` are the lifting property of the Fox boundary -/

variable (b : I → J → MonoidAlgebra ℤ G) in
/-- **The requirement modulo `m`, in the form used by the universal-coefficient
argument.**  If all requirements modulo `m` hold at `N`, then the reduced Fox boundary is
injective modulo `m`: whenever its value on a vector is divisible by `m`, the vector itself
is. -/
theorem liftsMod_of_foxSatMod hcol (N : Subgroup G)
    [N.Normal] m (h : ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod m b v N) :
    LiftsMod (boundaryMap b hcol N).toAddMonoidHom m := by
  rintro u ⟨w, hw⟩
  obtain ⟨v, rfl⟩ := exists_lift N u
  have hbd : ∀ i : I, VanishesModN m N (foxBoundary b v i).coeff := by
    intro i
    rw [vanishesModN_iff_dvd_coeff]
    intro q
    have hcoord : quotRingHom ℤ N (foxBoundary b v i) = m • w i := by
      rw [← boundaryMap_redVec]
      have := congrArg (fun z : I →₀ MonoidAlgebra ℤ (G ⧸ N) => z i) hw
      exact this
    rw [hcoord]
    exact ⟨(w i).coeff q, by
      erw [MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]⟩
  have hv := h v hbd
  refine ⟨Finsupp.mapRange (divCoeff m) (by simp [divCoeff]) (redVec N v), ?_⟩
  refine Finsupp.ext fun j => ?_
  show redVec N v j = m • (Finsupp.mapRange (divCoeff m) _ (redVec N v)) j
  rw [Finsupp.mapRange_apply]
  refine (nsmul_divCoeff m (redVec N v j) ?_).symm
  intro q
  have := (vanishesModN_iff_dvd_coeff m N (v j)).1 (hv j) q
  exact this

end

section

open MonoidAlgebra
variable {G : Type*} [Group G] {I J : Type*}

/-! ### The requirements modulo `m` pass to the commutator subgroup -/
/-! ### Reduction of coefficients `ℤ[G] → k[G]` -/

/-- Coefficientwise reduction of the group ring along the unique ring map `ℤ → k`. -/
def coeffHom k [CommRing k] H [Group H] :=
  MonoidAlgebra.mapRangeRingHom H (Int.castRingHom k)

variable {k : Type*} [CommRing k]

@[simp] theorem coeffHom_apply x g :
    (coeffHom k G x).coeff g = (x.coeff g : ℤ) := rfl

theorem quotRingHom_coeffHom (M : Subgroup G) [M.Normal] x :
    quotRingHom k M (coeffHom k G x) = coeffHom k (G ⧸ M) (quotRingHom ℤ M x) := by
  apply MonoidAlgebra.coeff_injective
  change Finsupp.mapDomain (QuotientGroup.mk' M)
      (Finsupp.mapRange (fun a : ℤ => (a : k)) (by simp) x.coeff)
    = Finsupp.mapRange (fun a : ℤ => (a : k)) (by simp)
      (Finsupp.mapDomain (QuotientGroup.mk' M) x.coeff)
  exact Finsupp.mapDomain_mapRange _ _ _ _ fun a b => by push_cast; ring

theorem coeffHom_surjective_zmod m :
    Function.Surjective (coeffHom (ZMod m) G) := by
  have h : Function.Surjective fun a : ℤ => (a : ZMod m) := ZMod.intCast_surjective
  intro y
  obtain ⟨x, hx⟩ := Finsupp.mapRange_surjective (fun a : ℤ => (a : ZMod m)) (by simp) h y.coeff
  exact ⟨MonoidAlgebra.ofCoeff x, MonoidAlgebra.coeff_injective hx⟩

/-- Coefficientwise reduction of a vector over `ℤ[G]` to a vector over `k[G]`. -/
def coeffVec (k : Type*) [CommRing k] (H : Type*) [Group H] {J : Type*}
    (v : J →₀ MonoidAlgebra ℤ H) :=
  Finsupp.mapRange (coeffHom k H) (map_zero _) v

@[simp] theorem coeffVec_apply v (j : J) :
    coeffVec k G v j = coeffHom k G (v j) := rfl

/-- Every vector over `ZMod m [G]` comes from a vector over `ℤ[G]`. -/
theorem exists_coeffVec m w :
    ∃ v : J →₀ MonoidAlgebra ℤ G, coeffVec (ZMod m) G v = w := by
  choose lift hlift using coeffHom_surjective_zmod (G := G) m
  refine ⟨Finsupp.mapRange (fun y => if y = 0 then 0 else lift y) (by simp) w, ?_⟩
  refine Finsupp.ext fun j => ?_
  simp only [coeffVec_apply, Finsupp.mapRange_apply]
  by_cases h : w j = 0 <;> simp [h, hlift]

/-! ### The reduced presentation matrix -/

/-- The Fox boundary matrix of the presentation, read over `k`. -/
def bMod (k : Type*) [CommRing k] (H : Type*) [Group H] {I J : Type*}
    (b : I → J → MonoidAlgebra ℤ H) i j :=
  coeffHom k H (b i j)

theorem bMod_col_finite (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) j : {i | bMod k G b i j ≠ 0}.Finite := by
  refine (hcol j).subset ?_
  intro i hi
  simp only [Set.mem_setOf_eq] at hi ⊢
  intro h
  exact hi (by simp [bMod, h])

theorem foxBoundaryK_bMod b (v : J →₀ MonoidAlgebra ℤ G)
    (i : I) :
    foxBoundaryK k (bMod k G b) (coeffVec k G v) i = coeffHom k G (foxBoundary b v i) := by
  have hsupp : (coeffVec k G v).support ⊆ v.support := by
    intro j hj
    simp only [Finsupp.mem_support_iff, coeffVec_apply] at hj ⊢
    intro h
    exact hj (by rw [h, map_zero])
  rw [foxBoundaryK, foxBoundary, map_sum,
    Finset.sum_congr rfl fun j (_ : j ∈ v.support) =>
      map_mul (coeffHom k G) (v j) (b i j)]
  refine Finset.sum_subset hsupp ?_
  intro j _ hj
  simp only [Finsupp.mem_support_iff, not_not, coeffVec_apply] at hj
  rw [coeffVec_apply, hj, zero_mul]

/-! ### The requirement modulo `m` is injectivity of the boundary over `ZMod m` -/

/-- Vanishing modulo `m` of a coefficient vector is vanishing of its reduction over
`ZMod m`. -/
theorem vanishesModN_iff_zmod m (M : Subgroup G) [M.Normal] x :
    VanishesModN m M x.coeff ↔ quotRingHom (ZMod m) M (coeffHom (ZMod m) G x) = 0 := by
  rw [vanishesModN_iff_dvd_coeff, quotRingHom_coeffHom]
  constructor
  · intro h
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    show (((quotRingHom ℤ M x).coeff q : ℤ) : ZMod m) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (h q)
  · intro h q
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 ?_
    have := congrArg (fun z : MonoidAlgebra (ZMod m) (G ⧸ M) => z.coeff q) h
    exact this

/-- **The requirements modulo `m` are exactly the injectivity of the Fox boundary over
`ZMod m`.**  This is the analogue over `ZMod m` of
`FiniteChains.forall_foxSat_iff_injective`; for `m = 0` the two statements agree. -/
theorem forall_foxSatMod_iff_injective m (b : I → J → MonoidAlgebra ℤ G)
    hcol (M : Subgroup G) [M.Normal] :
    (∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod m b v M) ↔
      Function.Injective
        (boundaryMapK (ZMod m) (bMod (ZMod m) G b) (bMod_col_finite b hcol) M) := by
  set bm := bMod (ZMod m) G b with hbm
  set hc := bMod_col_finite (k := ZMod m) b hcol with hhc
  have key : ∀ v : J →₀ MonoidAlgebra ℤ G, ∀ i : I,
      boundaryMapK (ZMod m) bm hc M (redVecK (ZMod m) M (coeffVec (ZMod m) G v)) i
        = quotRingHom (ZMod m) M (coeffHom (ZMod m) G (foxBoundary b v i)) := by
    intro v i
    rw [boundaryMapK_redVecK, foxBoundaryK_bMod]
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨w, rfl⟩ := exists_liftK M u
    obtain ⟨v, rfl⟩ := exists_coeffVec m w
    have hbd : ∀ i : I, VanishesModN m M (foxBoundary b v i).coeff := by
      intro i
      rw [vanishesModN_iff_zmod, ← key, hu]
      rfl
    have hv := h v hbd
    refine Finsupp.ext fun j => ?_
    rw [redVecK_apply, coeffVec_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact (vanishesModN_iff_zmod m M (v j)).1 (hv j)
  · intro h v hbd j
    rw [vanishesModN_iff_zmod]
    have hzero : boundaryMapK (ZMod m) bm hc M (redVecK (ZMod m) M (coeffVec (ZMod m) G v)) = 0 := by
      refine Finsupp.ext fun i => ?_
      rw [key, Finsupp.coe_zero, Pi.zero_apply]
      exact (vanishesModN_iff_zmod m M _).1 (hbd i)
    have hz : redVecK (ZMod m) M (coeffVec (ZMod m) G v) = 0 := h (by rw [hzero, map_zero])
    have := congrArg (fun z : J →₀ MonoidAlgebra (ZMod m) (G ⧸ M) => z j) hz
    exact this

/-! ### Lemma 2.1 over `𝔽ₚ` -/

/-- **The requirements modulo a prime pass to the commutator subgroup.**  This is the
half modulo `p` of the application of Lemma 2.1 at the end of Section 2. -/
theorem foxSatMod_commutator p [Fact p.Prime] (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (N : Subgroup G) [N.Normal]
    [IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))]
    (h : ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) :
    ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v ⁅N, N⁆ := by
  have hle := Subgroup.commutator_le_left N N
  rw [forall_foxSatMod_iff_injective p b hcol]
  exact injective_boundaryMapK_of_injective _ _ ⁅N, N⁆ N hle
    ((forall_foxSatMod_iff_injective p b hcol N).1 h)

end

section

open Set
variable {G : Type*} [Group G]

/-! ### The two Zorn-type steps of Section 2 -/

/-- A requirement is *finitely determined* when its truth value at a subgroup depends only
on the membership of the elements of some fixed finite set. -/
def FinitelyDetermined {ι : Type*} (Sat : Subgroup G → ι → Prop) :=
  ∀ v : ι, ∃ F : Finset G, ∀ N N' : Subgroup G,
    (∀ g ∈ F, (g ∈ N ↔ g ∈ N')) → (Sat N v ↔ Sat N' v)

/-- The indicator functions of normal subgroups, inside the compact space `G → Bool`. -/
def NSSet G [Group G] : Set (G → Bool) :=
  {f | f 1 = true ∧ (∀ a b, f a = true → f b = true → f (a * b) = true) ∧
    (∀ a, f a = true → f a⁻¹ = true) ∧ (∀ g a, f a = true → f (g * a * g⁻¹) = true)}

/-- The normal subgroup with a given indicator function. -/
def toSubgroup f (hf : f ∈ NSSet G) : Subgroup G where
  carrier := {g | f g = true}
  one_mem' := hf.1
  mul_mem' ha hb := hf.2.1 _ _ ha hb
  inv_mem' ha := hf.2.2.1 _ ha

theorem mem_toSubgroup {f : G → Bool} hf g :
    g ∈ toSubgroup f hf ↔ f g = true := Iff.rfl

theorem toSubgroup_normal {f : G → Bool} hf :
    (toSubgroup f hf).Normal :=
  ⟨fun n hn g => hf.2.2.2 g n hn⟩

omit [Group G] in
/-- A condition on `G → Bool` that only depends on finitely many coordinates is closed. -/
theorem isClosed_of_finite_determination (P : (G → Bool) → Prop) (F : Finset G)
    (hF : ∀ f f' : G → Bool, (∀ g ∈ F, f g = f' g) → P f → P f') :
    IsClosed {f | P f} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro f hf
  refine ⟨{f' | ∀ g ∈ F, f' g = f g}, ?_, ?_, fun g _ => rfl⟩
  · grind
  · have hset : {f' : G → Bool | ∀ g ∈ F, f' g = f g}
        = ⋂ g ∈ F, (fun h : G → Bool => h g) ⁻¹' {f g} := by
      ext f'; simp
    rw [hset]
    exact isOpen_biInter_finset fun g _ => (isOpen_discrete _).preimage (continuous_apply g)

theorem isClosed_NSSet : IsClosed (NSSet G) := by
  have h1 : IsClosed {f : G → Bool | f 1 = true} :=
    isClosed_of_finite_determination _ {1} (by
      intro f f' hff' hf
      simpa [← hff'] using hf)
  have h2 : ∀ a b : G, IsClosed {f : G → Bool | f a = true → f b = true → f (a * b) = true} := by
    intro a b
    refine isClosed_of_finite_determination _ {a, b, a * b} ?_
    intro f f' hff' hf ha hb
    rw [← hff' _ (by simp)]
    exact hf (by rw [hff' _ (by simp)]; exact ha) (by rw [hff' _ (by simp)]; exact hb)
  have h3 : ∀ a : G, IsClosed {f : G → Bool | f a = true → f a⁻¹ = true} := by
    intro a
    refine isClosed_of_finite_determination _ {a, a⁻¹} ?_
    intro f f' hff' hf ha
    rw [← hff' _ (by simp)]
    exact hf (by rw [hff' _ (by simp)]; exact ha)
  have h4 : ∀ g a : G, IsClosed {f : G → Bool | f a = true → f (g * a * g⁻¹) = true} := by
    intro g a
    refine isClosed_of_finite_determination _ {a, g * a * g⁻¹} ?_
    intro f f' hff' hf ha
    rw [← hff' _ (by simp)]
    exact hf (by rw [hff' _ (by simp)]; exact ha)
  have hset : NSSet G = {f : G → Bool | f 1 = true}
      ∩ ((⋂ p : G × G, {f : G → Bool | f p.1 = true → f p.2 = true → f (p.1 * p.2) = true})
      ∩ ((⋂ a : G, {f : G → Bool | f a = true → f a⁻¹ = true})
      ∩ (⋂ p : G × G, {f : G → Bool | f p.2 = true → f (p.1 * p.2 * p.1⁻¹) = true}))) := by
    ext f
    simp only [NSSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Prod.forall]
  rw [hset]
  exact h1.inter ((isClosed_iInter fun p : G × G => h2 p.1 p.2).inter
    ((isClosed_iInter fun a => h3 a).inter (isClosed_iInter fun p : G × G => h4 p.1 p.2)))

/-- **The compactness step of Section 2.**  If every finite family of finitely determined
requirements is satisfied by some normal subgroup, then all requirements are satisfied
simultaneously by a single normal subgroup. -/
theorem exists_normal_subgroup_forall {ι : Type*} Sat
    (hdet : FinitelyDetermined Sat)
    (hfin : ∀ S : Finset ι, ∃ N : Subgroup G, N.Normal ∧ ∀ v ∈ S, Sat N v) :
    ∃ N : Subgroup G, N.Normal ∧ ∀ v, Sat N v := by
  choose F hF using hdet
  -- the closed set of indicator functions satisfying the requirement `v`
  set B : ι → Set (G → Bool) := fun v =>
    NSSet G ∩ {f | ∀ N : Subgroup G, (∀ g, g ∈ N ↔ f g = true) → Sat N v} with hB
  have hBclosed : ∀ v, IsClosed (B v) := by
    intro v
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro f hf
    by_cases hfZ : f ∈ NSSet G
    · have hnot : ¬ ∀ N : Subgroup G, (∀ g, g ∈ N ↔ f g = true) → Sat N v := fun h => hf ⟨hfZ, h⟩
      push Not at hnot
      obtain ⟨N, hNmem, hNsat⟩ := hnot
      refine ⟨{f' | ∀ g ∈ F v, f' g = f g}, ?_, ?_, fun g _ => rfl⟩
      · intro f' hf' hf'B
        obtain ⟨hf'Z, hf'sat⟩ := hf'B
        have hNN' : Sat N v ↔ Sat (toSubgroup f' hf'Z) v := by
          refine hF v N (toSubgroup f' hf'Z) ?_
          intro g hg
          rw [hNmem, mem_toSubgroup, hf' g hg]
        exact hNsat (hNN'.mpr (hf'sat _ (mem_toSubgroup hf'Z)))
      · have hset : {f' : G → Bool | ∀ g ∈ F v, f' g = f g}
            = ⋂ g ∈ F v, (fun h : G → Bool => h g) ⁻¹' {f g} := by
          ext f'; simp
        rw [hset]
        exact isOpen_biInter_finset fun g _ => (isOpen_discrete _).preimage (continuous_apply g)
    · exact ⟨(NSSet G)ᶜ, fun f' hf' hf'B => hf' hf'B.1, isClosed_NSSet.isOpen_compl, hfZ⟩
  -- the indicator function of a normal subgroup lies in the corresponding closed sets
  have hmemZ : ∀ N : Subgroup G, N.Normal → (fun g => decide (g ∈ N)) ∈ NSSet G := by
    intro N hN
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro a b ha hb
      simp only [decide_eq_true_eq] at ha hb ⊢
      exact N.mul_mem ha hb
    · intro a ha
      simp only [decide_eq_true_eq] at ha ⊢
      exact N.inv_mem ha
    · intro g a ha
      simp only [decide_eq_true_eq] at ha ⊢
      exact hN.conj_mem a ha g
  have hmemB : ∀ N, N.Normal → ∀ v, Sat N v →
      (fun g => decide (g ∈ N)) ∈ B v := by
    intro N hN v hNv
    refine ⟨hmemZ N hN, ?_⟩
    intro N' hN'
    have : N' = N := by
      ext g
      simpa using hN' g
    rwa [this]
  -- compactness
  have hne : (NSSet G ∩ ⋂ v, B v).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
    obtain ⟨u, hu⟩ := isClosed_NSSet.isCompact.elim_finite_subfamily_closed B hBclosed hempty
    obtain ⟨N, hN, hNu⟩ := hfin u
    have hmem : (fun g => decide (g ∈ N)) ∈ NSSet G ∩ ⋂ v ∈ u, B v :=
      ⟨hmemZ N hN, Set.mem_iInter₂.mpr fun v hv => hmemB N hN v (hNu v hv)⟩
    exact absurd hmem.2 (Set.disjoint_left.mp hu hmem.1)
  obtain ⟨f, hfZ, hfB⟩ := hne
  refine ⟨toSubgroup f hfZ, toSubgroup_normal hfZ, fun v => ?_⟩
  exact (Set.mem_iInter.mp hfB v).2 _ (mem_toSubgroup hfZ)

/-- **The minimality step of Section 2.**  If the requirements pass to intersections of
decreasing chains, then a normal subgroup satisfying them all contains a minimal such
normal subgroup. -/
theorem exists_minimal_normal_sat (Sat : Subgroup G → Prop)
    (hchain : ∀ C : Set (Subgroup G), IsChain (· ≤ ·) C → C.Nonempty →
      (∀ N ∈ C, N.Normal ∧ Sat N) → Sat (sInf C))
    M (hM : M.Normal) (hMs : Sat M) :
    ∃ N : Subgroup G, N ≤ M ∧ N.Normal ∧ Sat N ∧
      ∀ N' : Subgroup G, N' ≤ N → N'.Normal → Sat N' → N' = N := by
  set s : Set (Subgroup G) := {N | N ≤ M ∧ N.Normal ∧ Sat N} with hs
  have hMem : M ∈ s := ⟨le_rfl, hM, hMs⟩
  have hub : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, ub ≤ z := by
    intro c hcs hchain' y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sInf c, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (sInf_le hy).trans (hcs hy).1
    · constructor
      intro n hn g
      rw [Subgroup.mem_sInf] at hn ⊢
      intro N hN
      exact (hcs hN).2.1.conj_mem n (hn N hN) g
    · exact hchain c hchain' hne fun N hN => ⟨(hcs hN).2.1, (hcs hN).2.2⟩
    · intro z hz
      exact sInf_le hz
  obtain ⟨m, -, hmax⟩ := zorn_le_nonempty₀ (α := (Subgroup G)ᵒᵈ) s
    (fun c hcs hc y hy => hub c hcs hc.symm y hy) M hMem
  obtain ⟨hmM, hmN, hmS⟩ := hmax.1
  refine ⟨m, hmM, hmN, hmS, ?_⟩
  intro N' hN' hN'norm hN'sat
  have hN's : N' ∈ s := ⟨hN'.trans hmM, hN'norm, hN'sat⟩
  exact le_antisymm hN' (hmax.2 hN's hN')

end

section

open MonoidAlgebra
variable {G : Type u} [Group G] {I J : Type u}

/-! ### Formula (2.3): a chain of two-complexes produces normal subgroups of `G = π₁(K)` -/
/-! ### Reduction of coefficients along a group homomorphism -/

/-- Reduction of coefficients is functorial. -/
theorem mapDomainRingHom_comp_apply {A B C : Type*} [Group A] [Group B] [Group C]
    f (g : B →* C) (x : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomainRingHom ℤ g (MonoidAlgebra.mapDomainRingHom ℤ f x)
      = MonoidAlgebra.mapDomainRingHom ℤ (g.comp f) x := by
  simp

section
variable (b : I → J → MonoidAlgebra ℤ G)

/-! ### The cell-level data of a chain of two-complexes -/

/-- The cell-level data of a chain `K = X₀ ⊂ ⋯ ⊂ Xₙ` of two-complexes, all of whose
inclusions induce the zero map on `π₂`.  Here `I` indexes the one-cells and `J` the
two-cells of `K`, and `b i j = ∂r_j/∂x_i` is its Fox boundary matrix over `ℤ[G]`,
`G = π₁(K)`. -/
structure ChainInput (n : ℕ) (Fund : ℕ → Type u) [∀ r, Group (Fund r)]
    (Gen Cell : ℕ → Type u) where
  /-- The map `π₁(K) → π₁(X_r)` induced by the inclusion. -/
  phi : ∀ r, G →* Fund r
  /-- The map `π₁(X_r) → π₁(X_{r+1})` induced by the inclusion. -/
  psi : ∀ r, Fund r →* Fund (r + 1)
  /-- The inclusions are compatible. -/
  phi_succ : ∀ r, (psi r).comp (phi r) = phi (r + 1)
  /-- The one-cells of `K` are one-cells of `X_r`. -/
  genIncl : ∀ r, I → Gen r
  /-- The two-cells of `K` are two-cells of `X_r`. -/
  cellIncl : ∀ r, J → Cell r
  cellIncl_injective : ∀ r, Function.Injective (cellIncl r)
  /-- The two-cells of `X_r` are two-cells of `X_{r+1}`. -/
  cellStep : ∀ r, Cell r → Cell (r + 1)
  cellStep_injective : ∀ r, Function.Injective (cellStep r)
  /-- The Fox boundary matrix of `X_r`, over `ℤ[π₁(X_r)]`. -/
  bdry : ∀ r, Gen r → Cell r → MonoidAlgebra ℤ (Fund r)
  /-- On the cells of `K` the boundary matrix of `X_r` is the one of `K`, read in
  `ℤ[π₁(X_r)]`. -/
  bdry_old : ∀ r i j, bdry r (genIncl r i) (cellIncl r j)
      = MonoidAlgebra.mapDomainRingHom ℤ (phi r) (b i j)
  /-- A two-cell of `K` is attached along a word in the one-cells of `K`, so its boundary
  has no component along a new one-cell. -/
  bdry_new : ∀ r (a : Gen r), (∀ i, a ≠ genIncl r i) → ∀ j, bdry r a (cellIncl r j) = 0
  /-- **The inclusion `X_r ⊂ X_{r+1}` is zero on `π₂`**, at the level of chains: a cycle of
  the chain complex of the universal cover of `X_r` has zero image in the chain module of
  `X_{r+1}`. -/
  zero_pi2 : ∀ r, r < n → ∀ u : Cell r →₀ MonoidAlgebra ℤ (Fund r),
      (∀ a : Gen r, ∑ c ∈ u.support, u c * bdry r a c = 0) →
      Finsupp.mapDomain (cellStep r)
        (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (psi r)) (map_zero _) u) = 0

variable {b} {n : ℕ} {Fund : ℕ → Type u} [∀ r, Group (Fund r)] {Gen Cell : ℕ → Type u}

namespace ChainInput

variable (h : ChainInput b n Fund Gen Cell)

/-- A coefficient vector of `K`, pushed to `ℤ[π₁(X_r)]` and extended by zero over the
two-cells of `X_r` that do not come from `K`. -/
def oldVec r v :=
  Finsupp.mapDomain (h.cellIncl r)
    (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (h.phi r)) (map_zero _) v)

theorem oldVec_apply_cellIncl r v j :
    h.oldVec r v (h.cellIncl r j) = MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) (v j) :=
  Finsupp.mapDomain_apply_of_injective (h.cellIncl_injective r) _ j

theorem oldVec_support_subset r [DecidableEq (Cell r)] v :
    (h.oldVec r v).support ⊆ v.support.image (h.cellIncl r) := by
  refine Finsupp.mapDomain_support.trans ?_
  exact Finset.image_subset_image Finsupp.support_mapRange

end ChainInput

end

/-! ### Formula (2.3) modulo an integer -/
/-! ### Divisibility of coefficients and reduction along a homomorphism -/

theorem exists_nsmul_mapDomain_iff {A B : Type*} psi (hpsi : Function.Injective psi)
    (m : ℕ) z :
    (∃ y : MonoidAlgebra ℤ B, MonoidAlgebra.mapDomain psi z = m • y) ↔
      ∃ y : MonoidAlgebra ℤ A, z = m • y := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← dvd_coeff_iff_nsmul]
    intro q
    have hq : (MonoidAlgebra.mapDomain psi z).coeff (psi q) = z.coeff q := Finsupp.mapDomain_apply_of_injective hpsi z.coeff q
    refine ⟨y.coeff (psi q), ?_⟩
    rw [← hq, hy]
    erw [MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
  · rintro ⟨y, rfl⟩
    refine ⟨MonoidAlgebra.mapDomain psi y, ?_⟩
    exact map_nsmul (MonoidAlgebra.mapDomainLinearMap ℤ ℤ psi).toAddMonoidHom m y

/-- The reduction of `x ∈ ℤ[G]` along a homomorphism `φ` is divisible by `m` exactly when
the reduction of `x` modulo `ker φ` is: the fibres of `φ` are the cosets of `ker φ`. -/
theorem vanishesModN_ker_iff {H : Type*} [Group H] (φ : G →* H) m
    x :
    VanishesModN m φ.ker x.coeff ↔ ∃ y, MonoidAlgebra.mapDomainRingHom ℤ φ x = m • y := by
  have hfact : MonoidAlgebra.mapDomainRingHom ℤ φ x
      = MonoidAlgebra.mapDomain (QuotientGroup.kerLift φ) (quotRingHom ℤ φ.ker x) := by
    apply MonoidAlgebra.coeff_injective
    change Finsupp.mapDomain _ x.coeff = Finsupp.mapDomain _ (Finsupp.mapDomain _ x.coeff)
    rw [← Finsupp.mapDomain_comp]
    rfl
  rw [vanishesModN_iff_nsmul, hfact,
    exists_nsmul_mapDomain_iff _ (QuotientGroup.kerLift_injective φ)]

variable {b : I → J → MonoidAlgebra ℤ G} {n : ℕ} {Fund : ℕ → Type u} [∀ r, Group (Fund r)]
  {Gen Cell : ℕ → Type u}

/-! ### The lifting of cycles modulo `m` -/

/-- **The input quoted from Hatcher.**  In the chain complex of the universal cover of
`X_r`, every chain whose boundary is divisible by `m` is congruent modulo `m` to a genuine
cycle. -/
def CycleLiftsMod (h : ChainInput b n Fund Gen Cell) (m : ℕ) :=
  ∀ r : ℕ, r < n → ∀ u : Cell r →₀ MonoidAlgebra ℤ (Fund r),
    (∀ a : Gen r, ∃ w, ∑ c ∈ u.support, u c * h.bdry r a c = m • w) →
      ∃ u' : Cell r →₀ MonoidAlgebra ℤ (Fund r),
        (∀ a : Gen r, ∑ c ∈ u'.support, u' c * h.bdry r a c = 0) ∧
          ∃ z : Cell r →₀ MonoidAlgebra ℤ (Fund r), u = u' + m • z

namespace ChainInput

variable (h : ChainInput b n Fund Gen Cell)

/-- The additive map induced on chains by the inclusion `X_r ⊂ X_{r+1}`. -/
def stepHom r :=
  (Finsupp.mapDomain.addMonoidHom (h.cellStep r)).comp
    (Finsupp.mapRange.addMonoidHom (MonoidAlgebra.mapDomainRingHom ℤ (h.psi r)).toAddMonoidHom)

theorem stepHom_apply r u :
    h.stepHom r u =
      Finsupp.mapDomain (h.cellStep r)
        (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (h.psi r)) (map_zero _) u) := rfl

/-- **The extension by zero of a vector whose reduced boundary vanishes modulo `m` is a
cycle modulo `m`.** -/
theorem oldVec_isCycleMod {r : ℕ} m v
    (hv : ∀ i : I, VanishesModN m (h.phi r).ker (foxBoundary b v i).coeff) a :
    ∃ w, ∑ c ∈ (h.oldVec r v).support, h.oldVec r v c * h.bdry r a c = m • w := by
  set u := h.oldVec r v with hu
  have hsub := h.oldVec_support_subset r v
  have hext : ∑ c ∈ u.support, u c * h.bdry r a c
      = ∑ c ∈ v.support.image (h.cellIncl r), u c * h.bdry r a c := by
    refine Finset.sum_subset hsub fun c _ hc => ?_
    rw [Finsupp.notMem_support_iff.mp hc, zero_mul]
  have himg : ∑ c ∈ v.support.image (h.cellIncl r), u c * h.bdry r a c
      = ∑ j ∈ v.support, u (h.cellIncl r j) * h.bdry r a (h.cellIncl r j) :=
    Finset.sum_image fun x _ y _ hxy => h.cellIncl_injective r hxy
  rw [hext, himg]
  by_cases hex : ∃ i, a = h.genIncl r i
  · obtain ⟨i, rfl⟩ := hex
    have hterm : ∀ j ∈ v.support,
        u (h.cellIncl r j) * h.bdry r (h.genIncl r i) (h.cellIncl r j)
          = MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) (v j * b i j) := by
      intro j _
      rw [hu, h.oldVec_apply_cellIncl, h.bdry_old, ← map_mul]
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    have hfox : ∑ j ∈ v.support, v j * b i j = foxBoundary b v i := rfl
    rw [hfox]
    exact (vanishesModN_ker_iff (h.phi r) m _).1 (hv i)
  · push_neg at hex
    refine ⟨0, ?_⟩
    rw [smul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h.bdry_new r a hex j, mul_zero]

/-- **Formula (2.3) modulo `m`.**  If the reduced Fox boundary of `v` vanishes modulo `m`
at stage `r`, then `v` itself vanishes modulo `m` at stage `r + 1`. -/
theorem vanishesModN_succ {r : ℕ} m (hlift : CycleLiftsMod h m) (hr : r < n)
    v
    (hv : ∀ i : I, VanishesModN m (h.phi r).ker (foxBoundary b v i).coeff) j :
    ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi (r + 1)) (v j) = m • y := by
  obtain ⟨u', hu'cycle, z, hz⟩ := hlift r hr (h.oldVec r v) (h.oldVec_isCycleMod m v hv)
  have hzero : h.stepHom r u' = 0 := h.zero_pi2 r hr u' hu'cycle
  have hstep : h.stepHom r (h.oldVec r v) = m • h.stepHom r z := by
    rw [hz, map_add, hzero, zero_add, map_nsmul]
  have hcoord := DFunLike.congr_fun hstep (h.cellStep r (h.cellIncl r j))
  rw [stepHom_apply, Finsupp.mapDomain_apply_of_injective (h.cellStep_injective r)] at hcoord
  simp only [Finsupp.mapRange_apply] at hcoord
  rw [h.oldVec_apply_cellIncl, mapDomainRingHom_comp_apply, h.phi_succ] at hcoord
  exact ⟨(h.stepHom r z) (h.cellStep r (h.cellIncl r j)), by
    simp [hcoord]⟩

/-- Once a vector has died modulo `m` at some stage, it stays dead at all later stages. -/
theorem vanishesModN_mono {r : ℕ} (m : ℕ) x
    (hx : ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) x = m • y) :
    ∀ s, r ≤ s → ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi s) x = m • y := by
  have key : ∀ d : ℕ, ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi (r + d)) x = m • y := by
    intro d
    induction d with
    | zero => exact hx
    | succ d ih =>
        obtain ⟨y, hy⟩ := ih
        have hstep : MonoidAlgebra.mapDomainRingHom ℤ
            ((h.psi (r + d)).comp (h.phi (r + d))) x
            = m • MonoidAlgebra.mapDomain (h.psi (r + d)) y := by
          rw [← mapDomainRingHom_comp_apply, hy]
          exact map_nsmul (MonoidAlgebra.mapDomainRingHom ℤ (h.psi (r + d))).toAddMonoidHom m y
        rw [h.phi_succ] at hstep
        exact ⟨_, hstep⟩
  intro s hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  exact key d

/-- **Formula (2.3) modulo `m`, in the shape of the hypothesis `chain_subgroups`.**  A
requirement modulo `m` violated at stage `r` holds at every later stage. -/
theorem foxSatMod_of_not_foxSatMod m (hlift : CycleLiftsMod h m)
    v r (hviol : ¬ FoxSatMod m b v (h.phi r).ker) :
    ∀ s, r < s → s ≤ n → FoxSatMod m b v (h.phi s).ker := by
  intro s hrs hsn
  have hbdry : ∀ i : I, VanishesModN m (h.phi r).ker (foxBoundary b v i).coeff := by
    by_contra hcon
    exact hviol fun hb => absurd hb hcon
  have hr := lt_of_lt_of_le hrs hsn
  intro _ j
  have h1 := h.vanishesModN_succ m hlift hr v hbdry j
  exact (vanishesModN_ker_iff (h.phi s) m (v j)).2
    (h.vanishesModN_mono m (v j) h1 s (by omega))

end ChainInput

end

/-! ### The one-violation principle of Section 2 -/

/-- **The one-violation principle.**

`P r v` reads "stage `r` satisfies requirement `v`".  The hypothesis `hlater`
is formula (2.3) of the paper: if requirement `v` fails at stage `r`, then it
holds at every later stage of the chain.  If at most `m` requirements are
imposed, then one of the `m + 1` stages `0, …, m` satisfies all of them. -/
theorem exists_stage_satisfying_all {ι : Type*} [DecidableEq ι] {m : ℕ}
    (S : Finset ι) (hcard : S.card ≤ m) (P : ℕ → ι → Prop)
    (hlater : ∀ r, ∀ v, ¬ P r v → ∀ s, r < s → s ≤ m → P s v) :
    ∃ r ≤ m, ∀ v ∈ S, P r v := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, Nat.zero_le _, by simp⟩
  -- The stages at which some requirement from `S` fails.
  set bad : Finset ℕ :=
    (Finset.range (m + 1)).filter fun r => ∃ v ∈ S, ¬ P r v with hbad
  -- Each requirement fails at most once, so `bad` injects into `S`.
  have hbadcard : bad.card ≤ S.card := by
    have hmem : ∀ r ∈ bad, ∃ v ∈ S, ¬ P r v := fun r hr => (Finset.mem_filter.mp hr).2
    choose w hwS hwP using hmem
    refine Finset.card_le_card_of_injOn (fun r => if h : r ∈ bad then w r h else v₀)
      ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe] at hr
      simp only [Finset.mem_coe, dif_pos hr]
      exact hwS r hr
    · intro r hr s hs hrs
      simp only [Finset.mem_coe] at hr hs
      simp only [dif_pos hr, dif_pos hs] at hrs
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hsle : s ≤ m := by
          have := (Finset.mem_filter.mp hs).1
          simpa [Nat.lt_succ_iff] using Finset.mem_range.mp this
        exact hwP s hs (hrs ▸ hlater r (w r hr) (hwP r hr) s h hsle)
      · have hrle : r ≤ m := by
          have := (Finset.mem_filter.mp hr).1
          simpa [Nat.lt_succ_iff] using Finset.mem_range.mp this
        exact hwP r hr (hrs ▸ hlater s (w s hs) (hwP s hs) r h hrle)
  -- There are `m + 1` stages but at most `m` bad ones.
  have hsub : bad ⊆ Finset.range (m + 1) := Finset.filter_subset ..
  have : bad ≠ Finset.range (m + 1) := by
    intro h
    have : m + 1 ≤ m := by
      have := hbadcard.trans hcard
      rwa [h, Finset.card_range] at this
    omega
  obtain ⟨r, hr, hrbad⟩ := Finset.exists_of_ssubset (hsub.ssubset_of_ne this)
  refine ⟨r, by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hr, ?_⟩
  intro v hv
  by_contra hP
  exact hrbad (Finset.mem_filter.mpr ⟨hr, ⟨v, hv, hP⟩⟩)

section
variable {G : Type*} [Group G]

/-! ### Finitely determined requirements pass to intersections of chains -/

/-- A finite subset of a nonempty chain has a lower bound inside the chain. -/
theorem exists_lower_bound_of_chain {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (T : Finset (Subgroup G)) (hT : ↑T ⊆ C) :
    ∃ N ∈ C, ∀ x ∈ T, N ≤ x := by
  induction T using Finset.induction with
  | empty => simpa
  | insert a T _ ih =>
      have hTsub : ↑T ⊆ C := fun x hx => hT (by simp [hx])
      have haC : a ∈ C := hT (by simp)
      obtain ⟨N, hNC, hN⟩ := ih hTsub
      rcases eq_or_ne N a with rfl | hne'
      · grind
      · rcases hC hNC haC hne' with hle | hle
        · grind
        · grind

/-- **The requirements pass to intersections of decreasing chains.**  If every requirement
depends on finitely many membership decisions, and if every member of a nonempty chain of
subgroups satisfies all requirements, then so does the intersection of the chain. -/
theorem sat_sInf_of_finitelyDetermined {ι : Type*} Sat
    (det : FinitelyDetermined Sat) {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (hsat : ∀ N ∈ C, ∀ v, Sat N v) (v : ι) : Sat (sInf C) v := by
  obtain ⟨F, hF⟩ := det v
  -- for each element of `F` missing from the intersection, a member of the chain missing it
  have hchoice : ∀ g : G, ∃ N : Subgroup G, N ∈ C ∧ (g ∉ sInf C → g ∉ N) := by
    intro g
    by_cases hg : g ∈ sInf C
    · obtain ⟨N, hN⟩ := hne
      exact ⟨N, hN, fun h => absurd hg h⟩
    · simp_all
  choose wit hwitC hwit using hchoice
  obtain ⟨N, hNC, hNle⟩ :=
    exists_lower_bound_of_chain hC hne (F.image wit)
      (by
        intro x hx
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨g, -, rfl⟩ := hx
        exact hwitC g)
  have hagree : ∀ g ∈ F, (g ∈ sInf C ↔ g ∈ N) := by
    intro g hg
    refine ⟨fun hmem => (sInf_le hNC) hmem, fun hmem => ?_⟩
    by_contra hcon
    exact hwit g hcon (hNle _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩) hmem)
  exact (hF (sInf C) N hagree).2 (hsat N hNC v)

end

section

open MonoidAlgebra
variable {G : Type u} [Group G] {I J : Type u}

/-! ### Section 2 with the full family of requirements, without any topological interface -/

/-- **Condition (1) at cell level, with the lifting of cycles modulo every `m`.**  For
every `n` the chain `K = X₀ ⊂ ⋯ ⊂ Xₙ` supplies the data of `ChainInput` together with the
property that a cycle which becomes divisible by `m` lifts to a chain divisible by `m`. -/
def HasCellChainsLift (b : I → J → MonoidAlgebra ℤ G) :=
  ∀ n : ℕ, ∃ (Fund : ℕ → Type u) (_ : ∀ r, Group (Fund r)) (Gen Cell : ℕ → Type u)
    (h : ChainInput b n Fund Gen Cell), ∀ m : ℕ, CycleLiftsMod h m

variable {b : I → J → MonoidAlgebra ℤ G}

/-- The index set of the requirements (2.2): a coefficient vector together with either `0`
(the integral requirement) or a prime `p` (the requirement modulo `p`). -/
abbrev ReqIndex G [Group G] (J : Type u) : Type u :=
  (J →₀ MonoidAlgebra ℤ G) × {m : ℕ // m = 0 ∨ m.Prime}

/-- The requirement attached to an index. -/
def SatIndex (b : I → J → MonoidAlgebra ℤ G) N (vm : ReqIndex G J) :=
  FoxSatMod vm.2.1 b vm.1 N

/-- **Steps 1–2 of Section 2, with the full family of requirements.**  Any finite family of
requirements is satisfied by a single normal subgroup of `G`. -/
theorem exists_normal_forall_finset_mod (hchains : HasCellChainsLift b)
    (S : Finset (ReqIndex G J)) :
    ∃ N : Subgroup G, N.Normal ∧ ∀ vm ∈ S, SatIndex b N vm := by
  obtain ⟨Fund, inst, Gen, Cell, h, hlift⟩ := hchains S.card
  letI := inst
  obtain ⟨r, -, hr⟩ :=
    exists_stage_satisfying_all S le_rfl (fun r vm => SatIndex b (h.phi r).ker vm)
      fun r vm hv s hrs hsn =>
        h.foxSatMod_of_not_foxSatMod vm.2.1 (hlift vm.2.1) vm.1 r hv s hrs hsn
  exact ⟨(h.phi r).ker, inferInstance, hr⟩

/-- **The conclusion of Section 2, with the full family of requirements.**  From the cell
data of chains of every length one obtains a perfect normal subgroup of `G` satisfying all
the requirements (2.2), integrally and modulo every prime.  The only hypothesis besides the
chains is the torsion freeness of `N/[N, N]` for subgroups satisfying the requirements
modulo every prime — the universal-coefficient/Hurewicz input of Section 2. -/
theorem exists_perfect_normal_foxSatMod (hchains : HasCellChainsLift b)
    (hfin : ∀ v : J →₀ MonoidAlgebra ℤ G, {i : I | foxBoundary b v i ≠ 0}.Finite)
    (hcol : ∀ j, {i : I | b i j ≠ 0}.Finite)
    (htf : ∀ (N : Subgroup G) [N.Normal],
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) →
        IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))) :
    ∃ N : Subgroup G, N.Normal ∧
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) ∧
      (∀ v : J →₀ MonoidAlgebra ℤ G, FoxSat b v N) ∧ ⁅N, N⁆ = N := by
  have hdet : FinitelyDetermined (SatIndex b) := fun vm =>
    foxSatMod_finitelyDetermined vm.2.1 b vm.1 (hfin vm.1)
  -- compactness
  obtain ⟨M, hMnormal, hM⟩ :=
    exists_normal_subgroup_forall (SatIndex b) hdet (exists_normal_forall_finset_mod hchains)
  -- a minimal normal subgroup satisfying all the requirements
  obtain ⟨N, -, hNnormal, hN, hNmin⟩ :=
    exists_minimal_normal_sat (fun N => ∀ vm, SatIndex b N vm)
      (fun C hchain hne hC =>
        sat_sInf_of_finitelyDetermined (SatIndex b) hdet hchain hne
          fun N hNmem => (hC N hNmem).2)
      M hMnormal hM
  haveI := hNnormal
  have hmod :=
    fun p hp v => hN (v, ⟨p, Or.inr hp⟩)
  have hint :=
    fun v => (foxSatMod_zero_iff b v N).1 (hN (v, ⟨0, Or.inl rfl⟩))
  haveI := htf N hmod
  -- Lemma 2.1: the requirements pass to the commutator subgroup
  have hsatcomm : ∀ vm : ReqIndex G J, SatIndex b ⁅N, N⁆ vm := by
    rintro ⟨v, m, hm⟩
    rcases hm with rfl | hp
    · exact (foxSatMod_zero_iff b v ⁅N, N⁆).2 (foxSat_commutator b hcol N hint v)
    · haveI := Fact.mk hp
      exact foxSatMod_commutator m b hcol N (fun w => hmod m hp w) v
  have hcomm : (⁅N, N⁆ : Subgroup G).Normal := inferInstance
  exact ⟨N, hNnormal, hmod, hint,
    hNmin ⁅N, N⁆ (Subgroup.commutator_le_left N N) hcomm hsatcomm⟩

end

/-! The compactness argument needs finite attaching words, not finite cell sets. -/

/-- A Fox derivative has finite support in the generator index even when the generator
type is infinite: a free-group element contains only finitely many letters. -/
theorem fox_generator_support_finite {α : Type*} [DecidableEq α] w :
    {i : α | fox i w ≠ 0}.Finite := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k =>
      apply (Set.finite_singleton k).subset
      intro i hi
      by_contra hn
      simp only [Set.mem_singleton_iff] at hn
      simp [fox_of, hn] at hi
  | inv_of k hk =>
      apply hk.subset
      intro i hi
      by_contra hz
      simp only [Set.mem_setOf_eq, not_not] at hz
      rw [Set.mem_setOf_eq, fox_inv, hz, mul_zero, neg_zero] at hi
      exact hi rfl
  | mul a b ha hb =>
      apply (ha.union hb).subset
      intro i hi
      by_contra hz
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hz
      simp [fox_mul, hz.1, hz.2] at hi

variable {G I J : Type*} [Group G] (b : I → J → MonoidAlgebra ℤ G)

/-- A finite chain has finite boundary whenever each individual cell has finite boundary. -/
theorem foxBoundary_support_finite
    (hcol : ∀ j, {i : I | b i j ≠ 0}.Finite) v :
    {i : I | foxBoundary b v i ≠ 0}.Finite := by
  apply (v.support.finite_toSet.biUnion fun j _ => hcol j).subset
  intro i hi
  simp only [Set.mem_setOf_eq] at hi
  simp only [Set.mem_iUnion, Finset.mem_coe]
  by_contra h
  apply hi
  unfold foxBoundary
  apply Finset.sum_eq_zero
  intro j hj
  have hz : b i j = 0 := by
    by_contra hn
    exact h ⟨j, hj, hn⟩
  rw [hz, mul_zero]

/-- Section 2's algebraic compactness conclusion for arbitrarily many cells. Only the
boundary of an individual cell must be finite; no finiteness assumption is imposed on
either cell-index type. -/
theorem exists_perfect_normal_foxSatMod_of_finite_columns
    {G I J : Type u} [Group G] b
    (hchains : HasCellChainsLift b)
    (hcol : ∀ j, {i : I | b i j ≠ 0}.Finite)
    (htf : ∀ (N : Subgroup G) [N.Normal],
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) →
        IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))) :
    ∃ N : Subgroup G, N.Normal ∧
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) ∧
      (∀ v : J →₀ MonoidAlgebra ℤ G, FoxSat b v N) ∧ ⁅N, N⁆ = N :=
  exists_perfect_normal_foxSatMod hchains (foxBoundary_support_finite b hcol) hcol htf

end FiniteChains
