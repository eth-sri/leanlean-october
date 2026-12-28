module

public import QPBT.Algebra.FieldBasis

/-!
# Pauli basis test soundness

A direct proof, on the compact definitions, that every near-optimal strategy for the Pauli basis
game is locally isometric to the honest one with error `O(√ε)` for all parameters.

* A projective measurement is a unital star homomorphism from functions on answers.
* The verifier's checks give the twisted commutation relation at sampled register elements.
* The multilinear code has constant distance, so a spectral gap extends it to all elements.
* Measuring in the `Z` basis and undoing the outcome with `X` extracts the EPR register.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix Kronecker
open Finset

namespace MIPStarRE.QPBT.Palomar

noncomputable section

theorem sgn_add (a b ) :
    pauliPhaseSign (a + b) = pauliPhaseSign a * pauliPhaseSign b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [pauliPhaseSign, show (1 : ZMod 2) + 1 = 0 from rfl]

theorem tri_pat {H } [PseudoMetricSpace H] (x y z : H) : dist x z ≤ dist x y + dist y z :=
  dist_triangle x y z
grind_pattern tri_pat => dist x y, dist y z

section PVM
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (π : (A → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : (B → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem pvm_norm {ι } [Fintype ι] (f : ι → A → ℂ) (h : ∀ a, ∑ i, ‖f i a‖ ^ 2 = 1) (y ) :
    ∑ i, ‖π (f i) y‖ ^ 2 = ‖y‖ ^ 2 := by
  have h1 : ∑ i, star (f i) * f i = 1 := by
    ext a
    have := congrArg (Complex.ofReal) (h a)
    simpa [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] using this
  have h2 (i) : ‖π (f i) y‖ ^ 2 = RCLike.re (inner ℂ y (π (star (f i) * f i) y)) := by
    grind [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  simp_rw [h2, ← map_sum, ← inner_sum, ← _root_.sum_apply, ← map_sum, h1, map_one,
    one_apply_eq_self, inner_self_eq_norm_sq]

theorem pvm_isom (f ) (h : ∀ a, ‖f a‖ = 1) (y ) : ‖π f y‖ = ‖y‖ := by
  simpa using pvm_norm π (fun _ : Unit => f) (by simp_all) y

theorem pvm_single (a f y ) : π (Pi.single a 1) (π f y) = f a • π (Pi.single a 1) y := by
  rw [← mul_apply_eq_comp, ← map_mul, ← ContinuousLinearMap.smul_apply, ← map_smul]
  congr 2; ext i; by_cases h : i = a <;> simp [h]

theorem joint_norm (T y ) (c : A → B → ℂ) (h : ∀ a b, π (Pi.single a 1) (ρ (Pi.single b 1) T) =
    c a b • π (Pi.single a 1) (ρ (Pi.single b 1) y)) :
    ‖T‖ ^ 2 = ∑ a, ∑ b, ‖c a b‖ ^ 2 * ‖π (Pi.single a 1) (ρ (Pi.single b 1) y)‖ ^ 2 := by
  rw [← pvm_norm ρ (fun a => Pi.single a 1) (by simp [Pi.single_apply, apply_ite]), sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← pvm_norm π (fun a => Pi.single a 1) (by simp [Pi.single_apply, apply_ite])]
  grind [norm_smul]

theorem pair_norm (hc : ∀ f g, Commute (π f) (ρ g)) (f g y ) :
    ‖π f y - ρ g y‖ ^ 2 =
      ∑ a, ∑ b, ‖f a - g b‖ ^ 2 * ‖π (Pi.single a 1) (ρ (Pi.single b 1) y)‖ ^ 2 :=
  joint_norm π ρ _ y _ fun a b => by
    have := congr($(hc f (Pi.single b 1)) y)
    grind [pvm_single, map_smul, sub_smul]

theorem prod_norm (hc : ∀ f g, Commute (π f) (ρ g)) (f g y ) :
    ‖π f (ρ g y)‖ ^ 2 =
      ∑ a, ∑ b, ‖f a * g b‖ ^ 2 * ‖π (Pi.single a 1) (ρ (Pi.single b 1) y)‖ ^ 2 :=
  joint_norm π ρ _ y _ fun a b => by
    have := congr($(hc f (Pi.single b 1)) (ρ g y))
    grind [pvm_single, map_smul, mul_smul]

theorem norm_sgn (a ) : ‖pauliPhaseSign a‖ = 1 := by unfold pauliPhaseSign; aesop

/-- The reflection read off a projective measurement by a binary function of the answer. -/
def obs (s : A → ZMod 2)  := π fun a => pauliPhaseSign (s a)

theorem obs_isom (s y ) : ‖obs π s y‖ = ‖y‖ := pvm_isom π _ (fun _ => norm_sgn _) y

theorem obs_mul (s t y ) : obs π s (obs π t y) = obs π (s + t) y := by
  rw [obs, obs, ← mul_apply_eq_comp, ← map_mul]; congr 2; ext a; simp [sgn_add]

theorem obs_self (s y ) : obs π s (obs π s y) = y := by
  rw [obs, ← mul_apply_eq_comp, ← map_mul, show (fun a => pauliPhaseSign _) * (fun a => pauliPhaseSign _) = 1 from
    funext (by simp_all [pauliPhaseSign]), map_one, one_apply_eq_self]

theorem near_mul {a a' b b' : H →L[ℂ] H} {ψ c c' } (ha : ∀ x, ‖a x‖ = ‖x‖)
    (hb : ∀ x, ‖b' x‖ = ‖x‖) (hc : Commute a b') (h : dist (a ψ) (b ψ) ≤ c)
    (h' : dist (a' ψ) (b' ψ) ≤ c') : dist (a (a' ψ)) (b' (b ψ)) ≤ c + c' := by
  have := congr($(hc.eq) ψ)
  rw [dist_eq_norm] at *
  calc _ = ‖a (a' ψ - b' ψ) + b' (a ψ - b ψ)‖ := by simp_all
    _ ≤ _ := (norm_add_le ..).trans (by rw [ha, hb]; linarith)
end PVM

end

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} (enc : K ≃ Fin P.q) (tr : K →+ ZMod 2)

/-- Group element of the Pauli group sampled in basis `W`. -/
def smp (W : PauliKind) (z : PauliSpace P K) : PauliRegister P K :=
  (match W with | .X => z.2.2.2.2.1 | .Z => z.2.2.2.2.2) • pauliIndicator (pauliPointBlock W z)

/-- The binary readings of an answer. -/
def dc : PauliAnswer P K → PauliRegister P K | .pauliOutcome h => h | _ => 0
def rd (k : PauliRegister P K) (a )  := tr (dc a ⬝ᵥ k)

def rBit : PauliAnswer P K → ZMod 2 | .bit b => b | _ => 0
def rVal (W : PauliKind) (z : PauliSpace P K) : PauliAnswer P K → ZMod 2
  | .value u => tr (u * match W with | .X => z.2.2.2.2.1 | .Z => z.2.2.2.2.2) | _ => 0
def rPair (W : PauliKind) : PauliAnswer P K → ZMod 2
  | .pairBits b => (match W with | .X => b.1 | .Z => b.2) | _ => 0
def rTri (k : Fin 3) : PauliAnswer P K → ZMod 2 | .msTriple b => b k | _ => 0

/-- Compatible binary readings of the answers to adjacent questions nearly agree on `ψ`. -/
def Near (π ρ : PauliQuestion P K → (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (ψ D z )  :=
  ∀ t t' , s(t, t') ∈ pauliEdges → ∀ s s' ,
    (∀ a b, pauliWin P enc tr (t, pauliMap P enc t z) (t', pauliMap P enc t' z) a b ∨
      pauliWin P enc tr (t', pauliMap P enc t' z) (t, pauliMap P enc t z) b a → s a = s' b) →
    dist (obs (π (t, pauliMap P enc t z)) s ψ) (obs (ρ (t', pauliMap P enc t' z)) s' ψ) ≤ D

theorem dec_eq {p h } : (@decide p h = true) = p := decide_eq_true_eq

theorem gamma_map (z : PauliSpace P K) :
  pauliGamma tr (z.1, z.2.1, 0, 0, z.2.2.2.2) = pauliGamma tr z := rfl

variable {enc tr} {π ρ : PauliQuestion P K → (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {ψ : H} {D : ℝ}
    {z : PauliSpace P K}

macro "compat" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rintro (_|_|_|_|_|_|_) (_|_|_|_|_|_|_) <;>
    simp +contextual [pauliWin, validPauliAnswer, rd, dc, rVal, rBit, rPair, rTri, smp, pauliEncoded, pauliMap, pauliEmbedLowDegree,
      pauliPointBlock, lowDegreeMap, pauliLowDegreeSpace, dec_eq, gamma_map, mul_comm, $ls,*] <;> grind))

set_option maxHeartbeats 1000000 in
theorem Near.pauli_point (h : Near enc tr π ρ ψ D z) (W ) :
    dist (obs (π (.pauli W, 0)) (rd tr (smp W z)) ψ)
      (obs (ρ (.point W, pauliMap P enc (.point W) z)) (rVal tr W z) ψ) ≤ D :=
  h _ _ (by simp [pauliEdges]) _ _ (by cases W <;> compat [])

theorem Near.pair_point (h : Near enc tr π ρ ψ D z) (hg : pauliGamma tr z = 0) (W ) :
    dist (obs (π (.pairW W, pauliMap P enc (.pairW W) z)) rBit ψ)
      (obs (ρ (.point W, pauliMap P enc (.point W) z)) (rVal tr W z) ψ) ≤ D :=
  h _ _ (by simp [pauliEdges]) _ _ (by cases W <;> compat [])

theorem Near.pair_pair (h : Near enc tr π ρ ψ D z) (hg : pauliGamma tr z = 0) (W ) :
    dist (obs (π (.pairW W, pauliMap P enc (.pairW W) z)) rBit ψ)
      (obs (ρ (.pair, pauliMap P enc .pair z)) (rPair W) ψ) ≤ D :=
  h _ .pair (by simp [pauliEdges]) _ _ (by cases W <;> compat [])

theorem Near.var_point (h : Near enc tr π ρ ψ D z) (hg : pauliGamma tr z ≠ 0) (W : PauliKind) :
    dist (obs (π (.variable (match W with | .X => 0 | .Z => 4), pauliMap P enc (.variable (match W with | .X => 0 | .Z => 4)) z)) rBit ψ)
      (obs (ρ (.point W, pauliMap P enc (.point W) z)) (rVal tr W z) ψ) ≤ D :=
  h _ _ (by grind [pauliEdges]) _ _ (by cases W <;> compat [])

theorem mv_inj : ∀ i k k', magicVariable i k = magicVariable i k' ↔ k = k' := by decide

theorem Near.var_tri (h : Near enc tr π ρ ψ D z) (hg : pauliGamma tr z ≠ 0) (i k ) :
    dist (obs (π (.variable (magicVariable i k), pauliMap P enc (.variable (magicVariable i k)) z)) rBit ψ)
      (obs (ρ (.constraint i, pauliMap P enc (.constraint i) z)) (rTri k) ψ) ≤ D :=
  h _ _ (by simp [pauliEdges]) _ _ (by compat [mv_inj])

end

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {enc : K ≃ Fin P.q} {tr : K →+ ZMod 2}
  {π ρ : PauliQuestion P K → (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {ψ : H} {D : ℝ}
    {z : PauliSpace P K}

def rThird (i : Fin 6) : PauliAnswer P K → ZMod 2
  | .msTriple b => magicParity i + (b 0 + b 1) | _ => magicParity i

theorem Near.var_third (h : Near enc tr π ρ ψ D z) (hg : pauliGamma tr z ≠ 0) (i ) :
    dist (obs (π (.variable (magicVariable i 2), pauliMap P enc (.variable (magicVariable i 2)) z)) rBit ψ)
      (obs (ρ (.constraint i, pauliMap P enc (.constraint i) z)) (rThird i) ψ) ≤ D :=
  h _ _ (by simp [pauliEdges]) _ _ (by
    compat [mv_inj, rThird, Fin.sum_univ_three])

theorem obs_tri (ρ : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (i x y )
    (hx : (x, y) = (0, 1) ∨ (x, y) = (1, 0)) : obs ρ (rTri y) (obs ρ (rTri x) ψ) =
      pauliPhaseSign (magicParity i) • obs ρ (rThird i) ψ := by
  rw [obs_mul, obs, obs, ← ContinuousLinearMap.smul_apply, ← map_smul]
  congr 2; ext c
  rcases hx with hx | hx <;> cases hx <;> cases c <;>
    simp [rTri, rThird, ← sgn_add, CharTwo.add_self_eq_zero] <;>
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  ring

theorem Near.magic (h : Near enc tr π ρ ψ D z) (hg : pauliGamma tr z ≠ 0)
    (hc : ∀ x y f g, Commute (π x f) (ρ y g)) :
    let a (j ) := obs (π (.variable j, pauliMap P enc (.variable j) z)) rBit
    dist (a 4 (a 0 ψ)) (-a 0 (a 4 ψ)) ≤ 20 * D := by
  intro a
  let b (i : Fin 6) := obs (ρ (.constraint i, pauliMap P enc (.constraint i) z))
  have ha (j x) : ‖a j x‖ = ‖x‖ := obs_isom _ _ _
  have hd (j x y) : dist (a j x) (a j y) = dist x y := by simp only [dist_eq_norm, ← map_sub, ha]
  have hb (i s x) : ‖b i s x‖ = ‖x‖ := obs_isom _ _ _
  have hab (j i s) : Commute (a j) (b i s) := by tauto
  have hv : ∀ i k, dist (a (magicVariable i k) ψ) (b i (rTri k) ψ) ≤ D := h.var_tri hg
  have hw : ∀ i, dist (a (magicVariable i 2) ψ) (b i (rThird i) ψ) ≤ D := h.var_third hg
  have hT (i x y hx) : b i (rTri y) (b i (rTri x) ψ) = _ • b i (rThird i) ψ := obs_tri _ i x y hx
  have hR (i i' x y k' j j') (hx : ((x, y) = (0, 1) ∨ (x, y) = (1, 0)) ∧ magicParity i = 0 ∧
      magicVariable i' k' = magicVariable i 2 ∧ magicVariable i x = j ∧ magicVariable i y = j') :
      dist ((a j * a j') ψ) (b i' (rTri k') ψ) ≤ 4 * D := by
    obtain ⟨hx, hp, hm, rfl, rfl⟩ := hx
    have h1 := near_mul (ha _) (hb i (rTri y)) (hab _ _ _) (hv i x) (hv i y)
    rw [hT i x y hx, hp, pauliPhaseSign, if_pos rfl, one_smul] at h1
    grind [dist_comm, mul_apply_eq_comp]
  have e1 := near_mul (ψ := ψ) (by simp [ha]) (hb 2 (rTri 0)) ((hab _ _ _).mul_left (hab _ _ _))
      (hR 4 2 0 1 1 1 4 (by decide)) (hR 3 2 0 1 0 0 3 (by decide))
  have e2 := near_mul (ψ := ψ) (by simp [ha]) (hb 5 (rTri 1)) ((hab _ _ _).mul_left (hab _ _ _))
      (hR 0 5 1 0 0 1 0 (by decide)) (hR 1 5 1 0 1 4 3 (by decide))
  rw [hT 2 1 0 (by decide)] at e1
  rw [hT 5 0 1 (by decide)] at e2
  simp [magicParity, pauliPhaseSign] at e1 e2
  have w1 : dist (a 8 ψ) (b 2 (rThird 2) ψ) ≤ D := hw 2
  have w2 : dist (a 8 ψ) (b 5 (rThird 5) ψ) ≤ D := hw 5
  have w3 : dist (a 3 ψ) (b 1 (rTri 0) ψ) ≤ D := hv 1 0
  rw [← dist_neg_neg, neg_neg, ← map_neg] at e2
  have hcm (j x) : b 1 (rTri 0) (a j x) = a j (b 1 (rTri 0) x) := congr($((hab j 1 (rTri 0)).eq.symm) x)
  have hd' (x y) : dist (b 1 (rTri 0) x) (b 1 (rTri 0) y) = dist x y := by
    simp only [dist_eq_norm, ← map_sub, hb]
  rw [← hd', map_neg]
  simp only [hcm]
  have f1 := (hd 4 _ _).trans (hd 0 (a 3 ψ) (b 1 (rTri 0) ψ))
  have f2 := (dist_neg_neg _ _).trans ((hd 0 _ _).trans (hd 4 (a 3 ψ) (b 1 (rTri 0) ψ)))
  have f3 := hd 1 (a 4 (a 0 (a 3 ψ))) (-a 0 (a 4 (a 3 ψ)))
  grind [dist_comm]

theorem Near.twisted (h : Near enc tr π ρ ψ D z) (hc : ∀ x y f g, Commute (π x f) (ρ y g)) :
    dist (obs (π (.pauli .Z, 0)) (rd tr (smp .Z z)) (obs (π (.pauli .X, 0)) (rd tr (smp .X z)) ψ))
      (pauliPhaseSign (pauliGamma tr z) • obs (π (.pauli .X, 0)) (rd tr (smp .X z))
        (obs (π (.pauli .Z, 0)) (rd tr (smp .Z z)) ψ)) ≤ 28 * D := by
  have hp := h.pauli_point
  have T {q q' q'' q''' : PauliQuestion P K} {s t s' t' c c'} := near_mul (a := obs (π q) s) (b' := obs (ρ q') t')
    (a' := obs (π q'') s') (b := obs (ρ q''') t) (ψ := ψ) (c := c) (c' := c') (obs_isom _ _) (obs_isom _ _) (hc _ _ _ _)
  by_cases hg : pauliGamma tr z = 0
  · have hb W : dist (obs (π (.pauli W, 0)) (rd tr (smp W z)) ψ) (obs (ρ (.pair, pauliMap P enc .pair z)) (rPair W) ψ) ≤ 3 * D := by
      grind [dist_comm, h.pair_point hg W, h.pair_pair hg W]
    have h1 := T (hb .Z) (hb .X)
    have h2 := T (hb .X) (hb .Z)
    rw [obs_mul] at h1 h2
    rw [add_comm] at h2
    simp only [hg, pauliPhaseSign, if_true, one_smul]
    grind [dist_comm]
  · have h1 := T (hp .Z) (hp .X)
    have h2 := T (hp .X) (hp .Z)
    have h3 := T (h.var_point hg .Z) (h.var_point hg .X)
    have h4 := T (h.var_point hg .X) (h.var_point hg .Z)
    have h5 := h.magic hg hc
    simp only [pauliPhaseSign, if_neg hg, neg_smul, one_smul]
    rw [← dist_neg_neg] at h2 h4
    grind [dist_comm]

end

noncomputable section

/-- A nonzero multilinear polynomial is nonzero on at least `(q - 1) ^ m` points. -/
theorem code_dist {K : Type} [Field K] [Fintype K] [DecidableEq K] : ∀ {m } (c : (Fin m → Bool) → K), c ≠ 0 →
    (Fintype.card K - 1) ^ m ≤
      ∑ u : Fin m → K, if ∑ y, c y * ∏ i, (if y i then u i else 1 - u i) = 0 then 0 else 1
  | 0, c, hc => by
    have h0 (y) : c y ≠ 0 := fun h => hc (funext fun x => by rwa [Subsingleton.elim x y])
    simp [h0]
  | m + 1, c, hc => by
    let d (t : K) (y : Fin m → Bool) := t * c (Fin.cons true y) + (1 - t) * c (Fin.cons false y)
    have h1 (t : K) (u : Fin m → K) : ∑ y, c y * ∏ i, (if y i then (Fin.cons t u : Fin (m + 1) → K) i else
        1 - (Fin.cons t u : Fin (m + 1) → K) i) = ∑ y, d t y * ∏ i, (if y i then u i else 1 - u i) := by
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
      simp [Fin.prod_univ_succ, d, Fin.consEquiv, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have h2 : #{t | d t = 0} ≤ 1 := card_le_one.2 fun s hs t ht => by
      by_contra hst
      refine hc (funext fun y => ?_)
      have e1 := congrFun (mem_filter.1 hs).2 (Fin.tail y)
      have e2 := congrFun (mem_filter.1 ht).2 (Fin.tail y)
      simp only [d, Pi.zero_apply] at e1 e2 ⊢
      rw [← Fin.cons_self_tail y]
      cases y 0 <;> grind
    rw [← (Fin.consEquiv fun _ => K).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, h1]
    calc _ = (Fintype.card K - 1) * (Fintype.card K - 1) ^ m := pow_succ' _ _
      _ ≤ #{t | ¬ d t = 0} * (Fintype.card K - 1) ^ m := by
        gcongr
        have := card_filter_add_card_filter_not (s := univ) (fun t => d t = 0)
        rw [card_univ] at this; omega
      _ ≤ _ := by
        rw [card_filter, sum_mul]
        refine sum_le_sum fun t _ => ?_
        split_ifs with h
        · simp
        · simpa using code_dist (d t) h

/-- Squared distance of two signs, as a function of the sum of the bits. -/
def gp (x : ZMod 2) : ℝ := if x = 0 then 0 else 4

theorem norm_sgn_sub (a b ) : ‖pauliPhaseSign a - pauliPhaseSign b‖ ^ 2 = gp (a + b) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    norm_num [pauliPhaseSign, gp]
  rfl

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} (enc : K ≃ Fin P.q) {tr : K →+ ZMod 2}

omit [DecidableEq K] in
include enc in
theorem card_bound : (1 / 4 : ℝ) ≤ (1 - 1 / Fintype.card K) ^ P.m := by
  obtain ⟨r, hr, hq⟩ := P.hq
  obtain ⟨t, rfl⟩ := hr
  have h0 : (Fintype.card K) = 2 * 2 ^ (2 * t) := by
    rw [Fintype.card_congr enc, Fintype.card_fin]; grind
  have h1 : 1 / (Fintype.card K : ℝ) ≤ 1 := by
    rw [h0]; bound
  have h2 := one_add_mul_le_pow (a := -(1 / (Fintype.card K : ℝ))) (by linarith) (2 ^ (2 * t))
  have h3 : 1 + (2 ^ (2 * t) : ℕ) * -(1 / (Fintype.card K : ℝ)) = 1 / 2 := by
    rw [h0]; norm_num
  calc (1 / 4 : ℝ) ≤ ((1 - 1 / Fintype.card K) ^ 2 ^ (2 * t)) ^ 2 := by
        rw [← sub_eq_add_neg] at h2; nlinarith
    _ = (1 - 1 / Fintype.card K) ^ P.q := by simp_all [pow_mul, pow_succ]
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by simp) (Nat.le_of_dvd (by grind) P.hdvd)

include enc in
theorem gap_scalar (htr : ∃ r, tr r ≠ 0) (c : PauliRegister P K) : 𝔼 k, gp (tr (c ⬝ᵥ k)) ≤
    8 * 𝔼 u : Fin P.m → K, 𝔼 r : K, gp (tr (c ⬝ᵥ r • pauliIndicator u)) := by
  by_cases hc : c = 0
  · simp [hc, gp]
  have h1 : 𝔼 k, gp (tr (c ⬝ᵥ k)) ≤ 4 := expect_le univ_nonempty (by grind [gp])
  have h2 (u : Fin P.m → K) : 𝔼 r : K, gp (tr (c ⬝ᵥ (r • pauliIndicator u))) =
      2 * if ∑ y, c y * pauliIndicator u y = 0 then 0 else 1 := by
    simp only [dotProduct_smul, smul_eq_mul]
    change _ = 2 * if c ⬝ᵥ pauliIndicator u = 0 then 0 else 1
    split_ifs with h
    · simp [h, gp]
    obtain ⟨r, hr⟩ := htr
    have := Fintype.expect_equiv (Equiv.addRight (r / (c ⬝ᵥ pauliIndicator u))) (fun r => 4 - gp (tr (r * c ⬝ᵥ pauliIndicator u)))
      (fun r => gp (tr (r * c ⬝ᵥ pauliIndicator u))) fun x => by
        simp only [Equiv.coe_addRight, add_mul, div_mul_cancel₀ _ h, map_add]
        generalize tr (x * _) = a at *; generalize tr r = b at *
        have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp_all [gp, show (1 : ZMod 2) + 1 = 0 from rfl]
    rw [expect_sub_distrib, Fintype.expect_const] at this
    linarith
  have h3 := code_dist c hc
  have h4 := card_bound enc
  simp_rw [h2, ← mul_expect, Fintype.expect_eq_sum_div_card]
  have h5 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h6 : ((Fintype.card K - 1 : ℕ) : ℝ) ^ P.m / Fintype.card K ^ P.m = (1 - 1 / Fintype.card K) ^ P.m := by
    rw [← div_pow, Nat.cast_pred Fintype.card_pos, sub_div, div_self h5.ne']
  have h7 : ((Fintype.card K - 1 : ℕ) : ℝ) ^ P.m ≤ ∑ u : Fin P.m → K, if ∑ y, c y * pauliIndicator u y = 0 then 0 else 1 := by
    exact_mod_cast h3
  rw [← Fintype.expect_eq_sum_div_card (fun k => gp (tr (c ⬝ᵥ k)))]
  have h8 := div_le_div_of_nonneg_right h7 (c := (Fintype.card K : ℝ) ^ P.m) (by positivity)
  simp only [Fintype.card_pi, card_univ, prod_const, Fintype.card_fin, Nat.cast_pow]
  linarith

end

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} (enc : K ≃ Fin P.q) {tr : K →+ ZMod 2}
  {π ρ : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {ψ : H} {D : ℝ}

include enc in
theorem gap_step (htr : ∃ r, tr r ≠ 0) (hc : ∀ f g, Commute (π f) (ρ g)) (C ) (hC : ∀ x, ‖C x‖ = ‖x‖)
    (hC' : ∀ g, Commute C (ρ g)) (l : PauliRegister P K)
    (hD : ∀ k, dist (obs π (rd tr k) ψ) (obs ρ (rd tr k) ψ) ≤ D) :
    let F (k ) := dist (C (obs π (rd tr k) ψ))
      (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs π (rd tr k) (C ψ)) ^ 2
    𝔼 k, F k ≤ 32 * 𝔼 u, 𝔼 r : K, F (r • pauliIndicator u) + 34 * D ^ 2 := by
  intro F
  let G (k : PauliRegister P K) := dist (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs π (rd tr k) (C ψ)) (obs ρ (rd tr k) (C ψ)) ^ 2
  have hG k : G k = ∑ a, ∑ b, gp (tr ((l + dc a + dc b) ⬝ᵥ k)) * ‖π (Pi.single a 1) (ρ (Pi.single b 1) (C ψ))‖ ^ 2 := by
    have := pair_norm π ρ hc (fun a => pauliPhaseSign (tr (l ⬝ᵥ k)) * pauliPhaseSign (rd tr k a)) (fun b => pauliPhaseSign (rd tr k b)) (C ψ)
    simp only [← sgn_add, norm_sgn_sub, rd, ← map_add, ← add_dotProduct] at this
    rw [← this]
    simp only [G, dist_eq_norm, obs, add_dotProduct, map_add, sgn_add]
    rw [← ContinuousLinearMap.smul_apply, ← map_smul]; rfl
  have hgap : 𝔼 k, G k ≤ 8 * 𝔼 u, 𝔼 r : K, G (r • pauliIndicator u) := by
    simp only [hG, expect_sum_comm, ← expect_mul, mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [← mul_assoc]
    gcongr
    exact gap_scalar enc htr _
  have hFG k : F k ≤ 2 * G k + 2 * D ^ 2 ∧ G k ≤ 2 * F k + 2 * D ^ 2 := by
    have h1 : dist (C (obs π (rd tr k) ψ)) (obs ρ (rd tr k) (C ψ)) ≤ D := by
      have := congr($((hC' fun a => pauliPhaseSign (rd tr k a)).eq) ψ)
      simp only [mul_apply_eq_comp] at this
      rw [obs, obs, ← this, dist_eq_norm, ← map_sub, hC, ← dist_eq_norm]; exact hD k
    simp only [F, G]
    have h2 := dist_triangle_right (C (obs π (rd tr k) ψ)) (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs π (rd tr k) (C ψ)) (obs ρ (rd tr k) (C ψ))
    have h3 := dist_triangle_left (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs π (rd tr k) (C ψ)) (obs ρ (rd tr k) (C ψ)) (C (obs π (rd tr k) ψ))
    have p1 := @dist_nonneg _ _ (C (obs π (rd tr k) ψ)) (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs π (rd tr k) (C ψ))
    have p2 := @dist_nonneg _ _ (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs π (rd tr k) (C ψ)) (obs ρ (rd tr k) (C ψ))
    constructor <;> nlinarith [sq_nonneg (dist (C (obs π (rd tr k) ψ)) (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs π (rd tr k) (C ψ)) - D), sq_nonneg (dist (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs π (rd tr k) (C ψ)) (obs ρ (rd tr k) (C ψ)) - D)]
  calc 𝔼 k, F k ≤ 𝔼 k, (2 * G k + 2 * D ^ 2) := expect_le_expect fun k _ => (hFG k).1
    _ = 2 * 𝔼 k, G k + 2 * D ^ 2 := by rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
    _ ≤ 2 * (8 * 𝔼 u, 𝔼 r : K, (2 * F (r • pauliIndicator u) + 2 * D ^ 2)) + 2 * D ^ 2 := by
      gcongr
      exact hgap.trans (by gcongr; exact (hFG _).2)
    _ = _ := by simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const]; ring

end

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {enc : K ≃ Fin P.q} {tr : K →+ ZMod 2}
  {π ρ : PauliQuestion P K → (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {ψ : H} {D : PauliSpace P K → ℝ}

theorem expect_prod {α β } [Fintype α] [Fintype β] (f : α × β → ℝ) :
    𝔼 x, f x = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← univ_product_univ, expect_product]

theorem sgn_smul_dist (a ) (x y : H) :
    dist x (pauliPhaseSign a • y) = dist y (pauliPhaseSign a • x) := by
  unfold pauliPhaseSign; split_ifs
  · simp [dist_comm]
  · rw [neg_one_smul, neg_one_smul, ← dist_neg_neg, neg_neg, dist_comm]

theorem Near.pauli_pauli {δ z } (h : Near enc tr π ρ ψ δ z) (W k ) :
    dist (obs (π (.pauli W, 0)) (rd tr k) ψ) (obs (ρ (.pauli W, 0)) (rd tr k) ψ) ≤ δ :=
  h _ _ (by simp [pauliEdges]) _ _ (by grind [pauliWin])

theorem loop_close (h : ∀ z, Near enc tr π ρ ψ (D z) z) (W k ) :
    dist (obs (π (.pauli W, 0)) (rd tr k) ψ) (obs (ρ (.pauli W, 0)) (rd tr k) ψ) ≤ √(𝔼 z, D z ^ 2) :=
  Real.le_sqrt_of_sq_le (le_expect univ_nonempty fun z _ => by gcongr; exact (h z).pauli_pauli W k)

theorem twisted_avg (htr : ∃ r, tr r ≠ 0) (h : ∀ z, Near enc tr π ρ ψ (D z) z)
    (hc : ∀ x y f g, Commute (π x f) (ρ y g)) :
    𝔼 l, 𝔼 k, dist (obs (π (.pauli .Z, 0)) (rd tr l) (obs (π (.pauli .X, 0)) (rd tr k) ψ))
      (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs (π (.pauli .X, 0)) (rd tr k)
        (obs (π (.pauli .Z, 0)) (rd tr l) ψ)) ^ 2 ≤ 10 ^ 6 * 𝔼 z, D z ^ 2 := by
  let F (l k : PauliRegister P K) := dist (obs (π (.pauli .Z, 0)) (rd tr l) (obs (π (.pauli .X, 0)) (rd tr k) ψ))
      (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs (π (.pauli .X, 0)) (rd tr k)
        (obs (π (.pauli .Z, 0)) (rd tr l) ψ)) ^ 2
  have hδ := loop_close h
  have hs : √(𝔼 z, D z ^ 2) ^ 2 = 𝔼 z, D z ^ 2 := Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have h1 l : 𝔼 k, F l k ≤ 32 * 𝔼 u, 𝔼 r : K, F l (r • pauliIndicator u) + 34 * 𝔼 z, D z ^ 2 :=
    hs ▸ gap_step enc htr (hc _ _) _ (obs_isom _ _) (hc _ _ _) l (hδ .X)
  have h2 k : 𝔼 l, F l k ≤ 32 * 𝔼 u, 𝔼 r : K, F (r • pauliIndicator u) k + 34 * 𝔼 z, D z ^ 2 := by
    have := hs ▸ gap_step enc htr (hc (.pauli .Z, 0) (.pauli .Z, 0)) (obs (π (.pauli .X, 0)) (rd tr k)) (obs_isom _ _) (hc _ _ _) k (hδ .Z)
    have hF l k : F l k = _ := congrArg (· ^ 2) ((sgn_smul_dist _ _ _).trans (by rw [dotProduct_comm]))
    simp only [hF]; exact this
  have h3 : 𝔼 u, 𝔼 r : K, 𝔼 u', 𝔼 r' : K, F (r' • pauliIndicator u') (r • pauliIndicator u) ≤ 784 * 𝔼 z, D z ^ 2 := by
    calc _ = 𝔼 z : PauliSpace P K, F (smp .Z z) (smp .X z) := by
          simp only [expect_prod, smp, pauliPointBlock, Fintype.expect_const]
          refine expect_congr rfl fun u _ => ?_
          rw [expect_comm]
      _ ≤ 𝔼 z, 784 * D z ^ 2 := expect_le_expect fun z _ => by
          have := (h z).twisted hc
          rw [show pauliGamma tr z = tr (smp .Z z ⬝ᵥ smp .X z) from congrArg tr (dotProduct_comm _ _)] at this
          calc _ ≤ (28 * D z) ^ 2 := by simp only [F]; gcongr
            _ = _ := by ring
      _ = _ := (mul_expect _ _ _).symm
  calc _ ≤ 𝔼 l, (32 * 𝔼 u, 𝔼 r : K, F l (r • pauliIndicator u) + 34 * 𝔼 z, D z ^ 2) := expect_le_expect fun l _ => h1 l
    _ = 32 * 𝔼 u, 𝔼 r : K, 𝔼 l, F l (r • pauliIndicator u) + 34 * 𝔼 z, D z ^ 2 := by
      rw [expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_comm]
      simp only [expect_comm (s := (univ : Finset (PauliRegister P K)))]
    _ ≤ 32 * 𝔼 u, 𝔼 r : K, (32 * 𝔼 u', 𝔼 r' : K, F (r' • pauliIndicator u') (r • pauliIndicator u) + 34 * 𝔼 z, D z ^ 2) + 34 * 𝔼 z, D z ^ 2 := by
      gcongr; exact h2 _
    _ ≤ _ := by
      simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const]
      linarith [expect_nonneg (s := univ) fun z _ => sq_nonneg (D z)]

end

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2}

/-- The commutation character of the register group. -/
def ch (tr : K →+ ZMod 2) (z l : PauliRegister P K)  := pauliPhaseSign (tr (z ⬝ᵥ l))

theorem ch_comm (z l : PauliRegister P K) : ch tr z l = ch tr l z := by simp [ch, dotProduct_comm]
theorem ch_add (z w l : PauliRegister P K) : ch tr (z + w) l = ch tr z l * ch tr w l := by
  simp [ch, sgn_add]
theorem ch_mul_self (z l : PauliRegister P K) : ch tr z l * ch tr z l = 1 := by
  simp_all [ch, pauliPhaseSign]
theorem ch_conj (z l : PauliRegister P K) : starRingEnd ℂ (ch tr z l) = ch tr z l := by
  grind [ch, pauliPhaseSign]

theorem ch_sum (htr : ∃ r, tr r ≠ 0) (c : PauliRegister P K) :
    ∑ l, ch tr c l = if c = 0 then (Fintype.card (PauliRegister P K) : ℂ) else 0 := by
  split_ifs with h
  · simp [ch, h, pauliPhaseSign]
  obtain ⟨r, hr⟩ := htr
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 : ch tr c (Pi.single i (r / c i)) = -1 := by
    rw [ch, dotProduct_single, mul_div_cancel₀ _ hi, pauliPhaseSign, if_neg hr]
  have h2 := Equiv.sum_comp (Equiv.addRight (Pi.single i (r / c i))) (ch tr c)
  simp  [ch_comm c, ch_add] at h2
  rw [← sum_mul] at h2
  grind [ch_comm]

variable [CharP K 2]

theorem reg_add_eq_zero {z l : PauliRegister P K} : z + l = 0 ↔ z = l := by
  grind

theorem parseval (htr : ∃ r, tr r ≠ 0) (W : PauliRegister P K → H) :
    ∑ z, ‖∑ l, ch tr z l • W l‖ ^ 2 = Fintype.card (PauliRegister P K) * ∑ l, ‖W l‖ ^ 2 := by
  have h (z) : (‖∑ l, ch tr z l • W l‖ ^ 2 : ℝ) = ∑ l, ∑ l', ch tr (l + l') z * inner ℂ (W l) (W l') := by
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ l, ch tr z l • W l)).symm.trans ?_
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, ch_conj, ch_add, ch_comm z, mul_assoc]
    exact by simp []
  apply Complex.ofReal_injective
  push_cast [← Complex.ofReal_pow]
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul, ch_sum htr, reg_add_eq_zero]
  simp

variable (P) in
/-- Order of the register group. -/
abbrev rN (K ) [Fintype K] : ℂ := Fintype.card (PauliRegister P K)

/-- Coarse-grained spectral projection of a complete register measurement. -/
def pj (π : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (z )  :=
  π fun a => if dc a = z then 1 else 0

theorem pj_eq (htr : ∃ r, tr r ≠ 0) (π ) (z : PauliRegister P K) (y : H) :
    pj π z y = (rN P K)⁻¹ • ∑ l, ch tr z l • obs π (rd tr l) y := by
  have hN : rN P K ≠ 0 := by positivity
  have : (fun a => if dc a = z then 1 else 0) =
      (rN P K)⁻¹ • ∑ l, ch tr z l • fun a => pauliPhaseSign (rd tr l a) := by
    ext a
    have := ch_sum htr (z + dc a)
    simp only [ch_add] at this
    simp  []
    rw [show ∑ l, ch tr z l * pauliPhaseSign (rd tr l a) = _ from this]
    simp only [reg_add_eq_zero]
    split_ifs <;> exact by grind
  simp_all [pj, obs]

theorem pj_norm (π : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (y ) : ∑ z, ‖pj π z y‖ ^ 2 = ‖y‖ ^ 2 :=
  pvm_norm π _ (by simp [apply_ite]) y

/-- The measured frame change is approximately covariant. -/
theorem pj_covariant (htr : ∃ r, tr r ≠ 0) (πX πZ ) (ψ : H)
    (k : PauliRegister P K) :
    ∑ z, ‖pj πZ z (obs πX (rd tr k) ψ) - obs πX (rd tr k) (pj πZ (z + k) ψ)‖ ^ 2 =
      𝔼 l, dist (obs πZ (rd tr l) (obs πX (rd tr k) ψ))
        (pauliPhaseSign (tr (l ⬝ᵥ k)) • obs πX (rd tr k) (obs πZ (rd tr l) ψ)) ^ 2 := by
  have h z : pj πZ z (obs πX (rd tr k) ψ) - obs πX (rd tr k) (pj πZ (z + k) ψ) =
      (rN P K)⁻¹ • ∑ l, ch tr z l • (obs πZ (rd tr l) (obs πX (rd tr k) ψ) - ch tr l k • obs πX (rd tr k) (obs πZ (rd tr l) ψ)) := by
    simp  [pj_eq htr, ← smul_sub, ← sum_sub_distrib, ch_add, mul_smul, ch_comm k]
  simp_rw [h, norm_smul, mul_pow, ← mul_sum, parseval htr, Fintype.expect_eq_sum_div_card, dist_eq_norm]
  simp  [ch]
  field_simp

end

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2} [CharP K 2]

/-- Failure of the exact commutation relations, averaged over the register group. -/
def tw (tr ) (πX πZ : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (ψ )  :=
  𝔼 k, ∑ z, ‖pj πZ z (obs πX (rd tr k) ψ) - obs πX (rd tr k) (pj πZ (z + k) ψ)‖ ^ 2

theorem pj_le (π ) (z : PauliRegister P K) (y : H) : ‖pj π z y‖ ≤ ‖y‖ :=
  pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
    ((single_le_sum  (by simp []) (mem_univ z)).trans_eq (pj_norm π y))

variable {πX πZ ρX ρZ : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {ψ : H} {δ : ℝ}

theorem shift_close (h1 : ∀ f g, Commute (πX f) (ρX g)) (h2 : ∀ f g, Commute (πX f) (ρZ g))
    (h3 : ∀ f g, Commute (πZ f) (ρX g)) (h4 : ∀ f g, Commute (πZ f) (ρZ g)) (k )
    (hD : dist (obs πX (rd tr k) ψ) (obs ρX (rd tr k) ψ) ≤ δ) :
    ∑ z, ‖pj πZ z (pj ρZ z ψ) - obs πX (rd tr k) (obs ρX (rd tr k) (pj πZ (z + k) (pj ρZ (z + k) ψ)))‖ ^ 2 ≤
      3 * (δ ^ 2 + ∑ z, ‖pj πZ z (obs πX (rd tr k) ψ) - obs πX (rd tr k) (pj πZ (z + k) ψ)‖ ^ 2 +
        ∑ z, ‖pj ρZ z (obs ρX (rd tr k) ψ) - obs ρX (rd tr k) (pj ρZ (z + k) ψ)‖ ^ 2) := by
  have c1 y : obs πX (rd tr k) (obs ρX (rd tr k) y) = obs ρX (rd tr k) (obs πX (rd tr k) y) := congr($(h1 _ _) y)
  have c2 z y : obs πX (rd tr k) (pj ρZ z y) = pj ρZ z (obs πX (rd tr k) y) := congr($(h2 _ _) y)
  have c3 z y : pj πZ z (obs ρX (rd tr k) y) = obs ρX (rd tr k) (pj πZ z y) := congr($(h3 _ _) y)
  have c4 z w y : pj πZ z (pj ρZ w y) = pj ρZ w (pj πZ z y) := congr($(h4 _ _) y)
  have e z : pj πZ z (pj ρZ z ψ) - obs πX (rd tr k) (obs ρX (rd tr k) (pj πZ (z + k) (pj ρZ (z + k) ψ))) =
      pj πZ z (pj ρZ z (ψ - obs πX (rd tr k) (obs ρX (rd tr k) ψ))) +
      obs ρX (rd tr k) (pj ρZ (z + k) (pj πZ z (obs πX (rd tr k) ψ) - obs πX (rd tr k) (pj πZ (z + k) ψ))) +
      pj πZ z (obs πX (rd tr k) (pj ρZ z (obs ρX (rd tr k) ψ) - obs ρX (rd tr k) (pj ρZ (z + k) ψ))) := by
    simp only [map_sub, c1, c2, c3, c4]; abel
  have h5 : ‖ψ - obs πX (rd tr k) (obs ρX (rd tr k) ψ)‖ ≤ δ := by
    rwa [← obs_isom πX (rd tr k), map_sub, obs_self, ← dist_eq_norm]
  have h6 (a b c : H) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    nlinarith [norm_add₃_le (a := a) (b := b) (c := c), norm_nonneg (a + b + c), sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
  calc _ ≤ ∑ z, 3 * (‖pj ρZ z (ψ - obs πX (rd tr k) (obs ρX (rd tr k) ψ))‖ ^ 2 +
        ‖pj πZ z (obs πX (rd tr k) ψ) - obs πX (rd tr k) (pj πZ (z + k) ψ)‖ ^ 2 +
        ‖pj ρZ z (obs ρX (rd tr k) ψ) - obs ρX (rd tr k) (pj ρZ (z + k) ψ)‖ ^ 2) := by
        gcongr with z
        rw [e]
        refine (h6 _ _ _).trans ?_
        rw [obs_isom]
        gcongr
        · exact pj_le ..
        · exact pj_le ..
        · exact (pj_le ..).trans_eq (obs_isom ..)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, pj_norm]
      gcongr

end

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2} [CharP K 2]
  {πX πZ ρX ρZ : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {ψ : H} {δ : ℝ}

omit [CompleteSpace H] in
theorem norm_sum_sq {ι } [Fintype ι] (v : ι → H) :
    2 * ‖∑ z, v z‖ ^ 2 = 2 * Fintype.card ι * ∑ z, ‖v z‖ ^ 2 - ∑ z, ∑ w, ‖v z - v w‖ ^ 2 := by
  simp only [norm_sub_sq (𝕜 := ℂ), sum_add_distrib, sum_sub_distrib, ← mul_sum, ← map_sum, ← inner_sum, ← sum_inner,
    inner_self_eq_norm_sq, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem rd_add (z k : PauliRegister P K) : rd tr (z + k) = rd tr z + rd tr k := by
  ext a <;> simp [rd]

theorem exists_dir (A ψ : H) (hψ : ‖ψ‖ = 1) : ∃ u , ‖u‖ = 1 ∧ RCLike.re (inner ℂ A u) = ‖A‖ := by
  by_cases h : A = 0
  · aesop
  refine ⟨(‖A‖ : ℂ)⁻¹ • A, by simp_all [norm_smul], ?_⟩
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_inv]
  change RCLike.re (↑‖A‖⁻¹ * (‖A‖ : ℂ) ^ 2) = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  grind [RCLike.re_to_complex, Complex.ofReal_re]

theorem state_close (h1 : ∀ f g, Commute (πX f) (ρX g)) (h2 : ∀ f g, Commute (πX f) (ρZ g))
    (h3 : ∀ f g, Commute (πZ f) (ρX g)) (h4 : ∀ f g, Commute (πZ f) (ρZ g)) (hψ : ‖ψ‖ = 1)
    (hD : ∀ k, dist (obs πX (rd tr k) ψ) (obs ρX (rd tr k) ψ) ≤ δ) :
    ∃ u , ‖u‖ = 1 ∧ ∑ z, ∑ w, ‖obs πX (rd tr z) (pj πZ z (obs ρX (rd tr w) (pj ρZ w ψ))) -
        if z = w then (√(Fintype.card (PauliRegister P K)) : ℂ)⁻¹ • u else 0‖ ^ 2 ≤
      2 * (1 - ∑ z, ‖pj πZ z (pj ρZ z ψ)‖ ^ 2) + 3 * (δ ^ 2 + tw tr πX πZ ψ + tw tr ρX ρZ ψ) := by
  let V (z : PauliRegister P K) := obs πX (rd tr z) (pj πZ z (obs ρX (rd tr z) (pj ρZ z ψ)))
  let N : ℝ := Fintype.card (PauliRegister P K)
  have hN : 0 < N := by simp only [N]; exact_mod_cast Fintype.card_pos
  have c1 z w y : obs πX (rd tr z) (obs ρX (rd tr w) y) = obs ρX (rd tr w) (obs πX (rd tr z) y) := congr($(h1 _ _) y)
  have c3 z w y : pj πZ z (obs ρX (rd tr w) y) = obs ρX (rd tr w) (pj πZ z y) := congr($(h3 _ _) y)
  have hV z : ‖V z‖ = ‖pj πZ z (pj ρZ z ψ)‖ := by simp only [V, c3, obs_isom]
  have hVk : ∑ z, ∑ w, ‖V z - V w‖ ^ 2 ≤ N * (3 * (δ ^ 2 + tw tr πX πZ ψ + tw tr ρX ρZ ψ)) := by
    calc _ = ∑ k, ∑ z, ‖V z - V (z + k)‖ ^ 2 := by
          exact (sum_congr rfl fun z _ => (Equiv.sum_comp (Equiv.addLeft z) fun w => ‖V z - V w‖ ^ 2).symm).trans sum_comm
      _ ≤ ∑ k, 3 * (δ ^ 2 + ∑ z, ‖pj πZ z (obs πX (rd tr k) ψ) - obs πX (rd tr k) (pj πZ (z + k) ψ)‖ ^ 2 +
        ∑ z, ‖pj ρZ z (obs ρX (rd tr k) ψ) - obs ρX (rd tr k) (pj ρZ (z + k) ψ)‖ ^ 2) := by
          refine sum_le_sum fun k _ => le_trans (le_of_eq ?_) (shift_close h1 h2 h3 h4 k (hD k))
          refine sum_congr rfl fun z _ => ?_
          have e : V z - V (z + k) = obs ρX (rd tr z) (obs πX (rd tr z) (pj πZ z (pj ρZ z ψ) -
              obs πX (rd tr k) (obs ρX (rd tr k) (pj πZ (z + k) (pj ρZ (z + k) ψ))))) := by
            simp only [V, rd_add, ← obs_mul, c1, c3, map_sub]
          rw [e, obs_isom, obs_isom]
      _ = _ := by
          simp only [tw, Fintype.expect_eq_sum_div_card, ← mul_sum, sum_add_distrib, N]
          simp only [sum_const, card_univ, nsmul_eq_mul]
          field_simp
  obtain ⟨u, hu, hA⟩ := exists_dir (∑ z, V z) ψ hψ
  refine ⟨u, hu, ?_⟩
  have hφ : ∑ z, ∑ w, ‖obs πX (rd tr z) (pj πZ z (obs ρX (rd tr w) (pj ρZ w ψ)))‖ ^ 2 = 1 := by
    rw [sum_comm]; simp only [obs_isom, pj_norm, hψ, one_pow]
  have hc : ((√N)⁻¹) ^ 2 * N = 1 := by rw [inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  have key : ∑ z, ∑ w, ‖obs πX (rd tr z) (pj πZ z (obs ρX (rd tr w) (pj ρZ w ψ))) -
      if z = w then ((√N : ℝ) : ℂ)⁻¹ • u else 0‖ ^ 2 = 2 - 2 * ((√N)⁻¹ * ‖∑ z, V z‖) := by
    have e (z w) : ‖obs πX (rd tr z) (pj πZ z (obs ρX (rd tr w) (pj ρZ w ψ))) -
        if z = w then ((√N : ℝ) : ℂ)⁻¹ • u else 0‖ ^ 2 =
        ‖obs πX (rd tr z) (pj πZ z (obs ρX (rd tr w) (pj ρZ w ψ)))‖ ^ 2 +
          if z = w then ((√N)⁻¹) ^ 2 - 2 * ((√N)⁻¹ * RCLike.re (inner ℂ (V z) u)) else 0 := by
      split_ifs with h
      · subst h
        rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hu, inner_smul_right, ← Complex.ofReal_inv]
        simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs, V]
        ring
      · simp
    simp only [e, sum_add_distrib, hφ, sum_ite_eq, mem_univ, if_true, sum_sub_distrib, sum_const, card_univ, ← mul_sum,
      ← map_sum, ← sum_inner, hA, nsmul_eq_mul]
    linarith
  rw [key]
  have h5 := norm_sum_sq V
  simp only [hV] at h5
  have h6 : ∑ z, ‖pj πZ z (pj ρZ z ψ)‖ ^ 2 ≤ 1 := by
    calc _ ≤ ∑ z, ‖pj ρZ z ψ‖ ^ 2 := by gcongr; exact pj_le ..
      _ = 1 := by rw [pj_norm, hψ, one_pow]
  have h7 : 0 ≤ ∑ z, ∑ w, ‖V z - V w‖ ^ 2 := by positivity
  set t := (√N)⁻¹ * ‖∑ z, V z‖
  have h8 : t ^ 2 * N = ‖∑ z, V z‖ ^ 2 := by rw [mul_pow, mul_right_comm, hc, one_mul]
  have ht0 : 0 ≤ t := by positivity
  have h9 : t ^ 2 ≤ 1 := le_of_mul_le_mul_right (by nlinarith) hN
  have h10 : 1 - 3 / 2 * (δ ^ 2 + tw tr πX πZ ψ + tw tr ρX ρZ ψ) - (1 - ∑ z, ‖pj πZ z (pj ρZ z ψ)‖ ^ 2) ≤ t ^ 2 :=
    le_of_mul_le_mul_right (by nlinarith) hN
  nlinarith

end

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2}
  {π ρ : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {ψ : H} {δ : ℝ}

theorem pvm_sub (π : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (y ) :
    ∑ u, ‖π (Pi.single (.pauliOutcome u) 1) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [← pvm_norm π (fun a => Pi.single a 1) (by simp [Pi.single_apply, apply_ite])]
  exact (sum_map univ ⟨PauliAnswer.pauliOutcome, fun _ _ h => by simp_all⟩ fun a => ‖π (Pi.single a 1) y‖ ^ 2).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)

/-- Weight of the answer pairs that are not equal register outcomes. -/
def lp (π ρ : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (ψ )  :=
  ∑ a, ∑ b, if ∃ h, a = .pauliOutcome h ∧ b = .pauliOutcome h then 0 else ‖π (Pi.single a 1) (ρ (Pi.single b 1) ψ)‖ ^ 2

theorem lp_bound (f g : PauliRegister P K → PauliAnswer P K → ℂ) (hc : ∀ f g, Commute (π f) (ρ g))
    (h0 : ∀ h u, f u (.pauliOutcome h) = g u (.pauliOutcome h)) (h2 : ∀ a b, ∑ u, ‖f u a - g u b‖ ^ 2 ≤ 2) :
    ∑ u, ‖π (f u) ψ - ρ (g u) ψ‖ ^ 2 ≤ 2 * lp π ρ ψ := by
  simp  [pair_norm π ρ hc, lp, mul_sum]
  rw [sum_comm]; refine sum_le_sum fun a _ => ?_
  rw [sum_comm]; refine sum_le_sum fun b _ => ?_
  rw [← sum_mul]
  split_ifs with h
  · aesop
  bound

theorem ind_bound {ι } [Fintype ι] (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (hp : ∀ u v, p u → p v → u = v) (hq : ∀ u v, q u → q v → u = v) :
    ∑ u, ‖(if p u then 1 else 0 : ℂ) - if q u then 1 else 0‖ ^ 2 ≤ 2 := by
  have h (p : ι → Prop) [DecidablePred p] (hp : ∀ u v, p u → p v → u = v) : ∑ u, (if p u then 1 else 0 : ℝ) ≤ 1 := by
    rw [sum_boole]; exact_mod_cast by grind [card_le_one]
  calc _ ≤ ∑ u, ((if p u then 1 else 0 : ℝ) + if q u then 1 else 0) := by
        bound
    _ ≤ 2 := by rw [sum_add_distrib]; linarith [h p hp, h q hq]

theorem lp_diag (hc : ∀ f g, Commute (π f) (ρ g)) (hψ : ‖ψ‖ = 1) : 1 - ∑ z, ‖pj π z (pj ρ z ψ)‖ ^ 2 ≤ lp π ρ ψ := by
  have h1  := by
    simpa [hψ] using (prod_norm π ρ hc 1 1 ψ).symm
  rw [sub_le_iff_le_add, ← h1, (sum_congr rfl fun z _ => prod_norm π ρ hc _ _ ψ : ∑ z, ‖pj π z (pj ρ z ψ)‖ ^ 2 = _), sum_comm (s := (univ : Finset (PauliRegister P K))), lp, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_mul]
  split_ifs with h
  · obtain ⟨h, rfl, rfl⟩ := h
    rw [sum_eq_single h fun _ _ hb => by simp [dc, hb.symm] (by simp)]; simp [dc]
  · have : 0 ≤ ∑ i, ‖(if dc a = i then 1 else 0 : ℂ) * if dc b = i then 1 else 0‖ ^ 2 := by positivity
    nlinarith []

/-- A completed effect is close to the coarse-grained spectral projection of the same player. -/
theorem effect_close (hc : ∀ f g, Commute (π f) (ρ g)) (E ) (hE : ∀ y, ‖E y‖ ≤ ‖y‖) (hEψ : E ψ = ψ)
    (hEρ : ∀ g, Commute E (ρ g)) :
    ∑ u : PauliRegister P K, ‖E (π (Pi.single (.pauliOutcome u) 1) ψ) - pj π u ψ‖ ^ 2 ≤ 8 * lp π ρ ψ := by
  have h1 := lp_bound (π := π) (ρ := ρ) (ψ := ψ) (fun u => Pi.single (.pauliOutcome u) 1) (fun u => Pi.single (.pauliOutcome u) 1) hc
    (by simp) (by simp_all [Pi.single_apply, ind_bound])
  have h2 : ∑ u, ‖pj π u ψ - ρ (Pi.single (.pauliOutcome u) 1) ψ‖ ^ 2 ≤ 2 * lp π ρ ψ := lp_bound _ _ hc
    (by grind [dc]) fun a b => by
      simp_all [Pi.single_apply, ind_bound]
  calc _ ≤ ∑ u, (2 * ‖π (Pi.single (.pauliOutcome u) 1) ψ - ρ (Pi.single (.pauliOutcome u) 1) ψ‖ ^ 2 +
        2 * ‖pj π u ψ - ρ (Pi.single (.pauliOutcome u) 1) ψ‖ ^ 2) := by
        gcongr with u
        have h3  := by
          simpa [hEψ] using congr($(hEρ (Pi.single (.pauliOutcome u) 1)) ψ)
        have h4 := norm_sub_le (E (π (Pi.single (.pauliOutcome u) 1) ψ - ρ (Pi.single (.pauliOutcome u) 1) ψ)) (pj π u ψ - ρ (Pi.single (.pauliOutcome u) 1) ψ)
        rw [map_sub, h3, sub_sub_sub_cancel_right, ← h3, ← map_sub, h3] at h4
        have h5 := h4.trans (add_le_add_left (hE _) _)
        nlinarith [norm_nonneg (E (π (Pi.single (.pauliOutcome u) 1) ψ) - pj π u ψ), sq_nonneg (‖π (Pi.single (.pauliOutcome u) 1) ψ - ρ (Pi.single (.pauliOutcome u) 1) ψ‖ - ‖pj π u ψ - ρ (Pi.single (.pauliOutcome u) 1) ψ‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith []

variable [CharP K 2] {πX πZ : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- Action of a register projector in basis `W`, as a kernel on the register group. -/
def kr (tr : K →+ ZMod 2) (W : PauliKind) (u z z' : PauliRegister P K) : ℂ :=
  match W with | .X => (rN P K)⁻¹ * ch tr u (z + z') | .Z => if z = u ∧ z' = u then 1 else 0

theorem pj_pj (z u y ) : pj π z (pj π u y) = if z = u then pj π z y else 0 := by
  rw [pj, pj, ← mul_apply_eq_comp, ← map_mul]
  split_ifs with h
  · congr 2; aesop
  · rw [show _ * _ = (0 : PauliAnswer P K → ℂ) from by aesop, map_zero]; rfl

theorem pj_shift (htr : ∃ r, tr r ≠ 0) (u z ) :
    obs πX (rd tr z) (pj πZ z (pj πX u ψ)) - ∑ z', kr tr .X u z z' • obs πX (rd tr z') (pj πZ z' ψ) =
      ∑ k, ch tr u k • (rN P K)⁻¹ • obs πX (rd tr z) (pj πZ z (obs πX (rd tr k) ψ) - obs πX (rd tr k) (pj πZ (z + k) ψ)) := by
  rw [← Equiv.sum_comp (Equiv.addLeft z), pj_eq htr πX]
  simp only [map_smul, map_sum, smul_sum, ← sum_sub_distrib, map_sub, smul_sub]
  refine sum_congr rfl fun k _ => ?_
  rw [Equiv.coe_addLeft, kr, (by grind : z + (z + k) = k), obs_mul, ← rd_add, smul_comm, mul_smul, smul_comm (rN P K)⁻¹]

/-- The extracted effects act on the frame-changed state like the register projectors. -/
theorem op_close (htr : ∃ r, tr r ≠ 0) (π : PauliKind → (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (W )
    (v : PauliRegister P K → H) :
    ∑ u, ∑ z, ‖obs (π .X) (rd tr z) (pj (π .Z) z (v u)) - ∑ z', kr tr W u z z' • obs (π .X) (rd tr z') (pj (π .Z) z' ψ)‖ ^ 2 ≤
      2 * ∑ u, ‖v u - pj (π W) u ψ‖ ^ 2 + 2 * tw tr (π .X) (π .Z) ψ := by
  have hsp (a b c : H) : ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
    nlinarith [norm_sub_le_norm_sub_add_norm_sub a b c, norm_nonneg (a - c), sq_nonneg (‖a - b‖ - ‖b - c‖)]
  have h1 : ∑ u, ∑ z, ‖obs (π .X) (rd tr z) (pj (π .Z) z (pj (π W) u ψ)) -
      ∑ z', kr tr W u z z' • obs (π .X) (rd tr z') (pj (π .Z) z' ψ)‖ ^ 2 ≤ tw tr (π .X) (π .Z) ψ := by
    cases W
    · simp only [pj_shift htr]
      rw [sum_comm]
      simp only [parseval htr, norm_smul, obs_isom, mul_pow, ← mul_sum, tw, Fintype.expect_eq_sum_div_card, rN, norm_inv, Complex.norm_natCast]
      rw [sum_comm]
      apply le_of_eq; field_simp
    · have e u z : obs (π .X) (rd tr z) (pj (π .Z) z (pj (π .Z) u ψ)) = ∑ z', kr tr .Z u z z' • obs (π .X) (rd tr z') (pj (π .Z) z' ψ) := by
        simp only [kr, ite_and, ite_smul, zero_smul, one_smul, pj_pj]
        split_ifs with h
        · simp [h]
        · simp
      simp only [e, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
      exact expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ ∑ u, ∑ z, (2 * ‖obs (π .X) (rd tr z) (pj (π .Z) z (v u)) - obs (π .X) (rd tr z) (pj (π .Z) z (pj (π W) u ψ))‖ ^ 2 +
        2 * ‖obs (π .X) (rd tr z) (pj (π .Z) z (pj (π W) u ψ)) - ∑ z', kr tr W u z z' • obs (π .X) (rd tr z') (pj (π .Z) z' ψ)‖ ^ 2) := by
        gcongr; exact hsp ..
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum, ← map_sub, obs_isom, pj_norm]
      gcongr

end

noncomputable section
open Matrix
variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]

/-- Alice's operators on the joint space. -/
def lft : Matrix I I ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (I × J) →L[ℂ] EuclideanSpace ℂ (I × J)) where
  toFun M := toEuclideanCLM (n := I × J) (𝕜 := ℂ) (M ⊗ₖ 1)
  map_one' := by simp
  map_mul' M N := by rw [← map_mul, ← mul_kronecker_mul, one_mul]
  map_zero' := by simp
  map_add' _ _ := by simp [add_kronecker]
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, smul_kronecker]
  map_star' M := by simp [← map_star, star_eq_conjTranspose, conjTranspose_kronecker]

/-- Bob's operators on the joint space. -/
def rgt : Matrix J J ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (I × J) →L[ℂ] EuclideanSpace ℂ (I × J)) where
  toFun M := toEuclideanCLM (n := I × J) (𝕜 := ℂ) (1 ⊗ₖ M)
  map_one' := by simp
  map_mul' M N := by rw [← map_mul, ← mul_kronecker_mul, one_mul]
  map_zero' := by simp
  map_add' _ _ := by simp [kronecker_add]
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, kronecker_smul]
  map_star' M := by simp [← map_star, star_eq_conjTranspose, conjTranspose_kronecker]

theorem lft_comm (M : Matrix I I ℂ) (N ) : Commute (lft (J := J) M) (rgt N) := by
  change toEuclideanCLM  (𝕜 := ℂ) _ * toEuclideanCLM  (𝕜 := ℂ) _ =
    toEuclideanCLM  (𝕜 := ℂ) _ * toEuclideanCLM  (𝕜 := ℂ) _
  simp  [← map_mul, ← mul_kronecker_mul]

/-- Naimark dilation by a block unitary. -/
theorem exists_dilation [Nonempty A] (M : POVM A I) :
    ∃ D : (A → ℂ) →⋆ₐ[ℂ] Matrix (I ⊕ I × A) (I ⊕ I × A) ℂ, ∀ f, (D f).toBlocks₁₁ = ∑ a, f a • M.effect a := by
  have hC' a : ∃ C : Matrix I I ℂ, M.effect a = Cᴴ * C := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (M.pos a).nonneg
  choose C hC using hC'
  let W : Matrix (I × A) I ℂ := of fun p j => C p.2 p.1 j
  have hW (f : A → ℂ) : (conjTranspose W) * (diagonal fun p => f p.2 : Matrix (I × A) (I × A) ℂ) * W = ∑ a, f a • M.effect a := by
    ext i j
    simp only [Matrix.mul_apply, W, Fintype.sum_prod_type_right, hC, Matrix.sum_apply, diagonal_apply, conjTranspose_apply,
      of_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    grind
  have h1 : (conjTranspose W) * W = 1 := by simpa [M.sum_eq_one] using hW 1
  let U : Matrix (I ⊕ I × A) (I ⊕ I × A) ℂ := fromBlocks 0 (conjTranspose W) W (1 - W * (conjTranspose W))
  have hU : Uᴴ = U := by simp [U, fromBlocks_conjTranspose]
  have hUU : U * U = 1 := by
    simp only [U, fromBlocks_multiply, h1, ← fromBlocks_one]
    have h2 : W * (conjTranspose W) * W = W := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    have h3 : (conjTranspose W) * (W * (conjTranspose W)) = (conjTranspose W) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    congr 1 <;> simp [Matrix.mul_sub, Matrix.sub_mul, h2, h3, Matrix.mul_assoc, h1]
  let g : I ⊕ I × A → A := Sum.elim (fun _ => Classical.arbitrary A) Prod.snd
  refine ⟨{ toFun := fun f => U * diagonal (f ∘ g) * U
            map_one' := by simpa using hUU
            map_mul' := fun f f' => ?_
            map_zero' := by simp
            map_add' := fun f f' => ?_
            commutes' := fun r => ?_
            map_star' := fun f => ?_ }, fun f => ?_⟩
  · rw [show (f * f') ∘ g = fun i => (f ∘ g) i * (f' ∘ g) i from rfl, ← diagonal_mul_diagonal]
    calc _ = U * diagonal (f ∘ g) * 1 * diagonal (f' ∘ g) * U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [← hUU]; simp only [Matrix.mul_assoc]
  · rw [show (f + f') ∘ g = fun i => (f ∘ g) i + (f' ∘ g) i from rfl, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]
  · rw [show (algebraMap ℂ (A → ℂ) r) ∘ g = fun _ => r from rfl, ← smul_one_eq_diagonal]
    simp [hUU, Algebra.algebraMap_eq_smul_one]
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, hU, diagonal_conjTranspose, Matrix.mul_assoc]; rfl
  · rw [← hW]
    change (U * diagonal (f ∘ g) * U).toBlocks₁₁ = _
    rw [show diagonal (f ∘ g) = fromBlocks (diagonal fun _ => f (Classical.arbitrary A)) 0 0 (diagonal fun p => f p.2) by
      rw [fromBlocks_diagonal]; ext i; cases i <;> rfl]
    simp only [U, fromBlocks_multiply, toBlocks_fromBlocks₁₁]
    simp

end

noncomputable section
open Matrix
section
variable {I J m n k l A B : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Apply a tensor product of rectangular matrices to a bipartite vector. -/
def kv (M : Matrix m I ℂ) (N : Matrix n J ℂ) (x : EuclideanSpace ℂ (I × J)) : EuclideanSpace ℂ (m × n) :=
  toEuclideanLin (M ⊗ₖ N) x

/-- Apply a rectangular matrix on Alice's side only. -/
abbrev kL (M : Matrix m I ℂ) (x )  := kv M (1 : Matrix J J ℂ) x
/-- Apply a rectangular matrix on Bob's side only. -/
abbrev kR (N : Matrix n J ℂ) (x )  := kv (1 : Matrix I I ℂ) N x

theorem kv_kv (M : Matrix k m ℂ) (N : Matrix l n ℂ) (M' N' ) (x : EuclideanSpace ℂ (I × J)) :
    kv M N (kv M' N' x) = kv (M * M') (N * N') x := by
  simp [kv, mul_kronecker_mul]

theorem kv_inner (M N ) (M' : Matrix k m ℂ) (N' : Matrix l n ℂ) (x : EuclideanSpace ℂ (I × J))
    (y ) : inner ℂ (kv M N x) (kv M' N' y) = inner ℂ x (kv (Mᴴ * M') (Nᴴ * N') y) := by
  simp  [kv, EuclideanSpace.inner_eq_star_dotProduct, mul_kronecker_mul, ← conjTranspose_kronecker]
  rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, dotProduct_comm]

theorem kv_norm (M : Matrix m I ℂ) (N : Matrix n J ℂ) (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (x ) :
    ‖kv M N x‖ = ‖x‖ := by
  have := kv_inner M N M N x x
  rw [hM, hN, show kv 1 1 x = x by simp [kv]] at this
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), this, inner_self_eq_norm_sq]

theorem lft_kv (M ) (x : EuclideanSpace ℂ (I × J)) : lft M x = kv M 1 x := rfl
theorem rgt_kv (M ) (x : EuclideanSpace ℂ (I × J)) : rgt M x = kv 1 M x := rfl

/-- The coordinate inclusion of a space into its dilation. -/
def inc (I A : Type) [DecidableEq I] : Matrix (I ⊕ I × A) I ℂ := fromRows 1 0

theorem inc_mul (M : Matrix (I ⊕ I × A) (I ⊕ I × A) ℂ) : (inc I A)ᴴ * M * inc I A = M.toBlocks₁₁ := by
  rw [← fromBlocks_toBlocks M]
  ext i j <;> simp [inc, Matrix.mul_apply, Matrix.one_apply]

theorem inc_inc : (inc I A)ᴴ * inc I A = 1 := by
  ext i j <;> simp [inc, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem expect_map {α β : Type} [Fintype α] [Nonempty α] [Fintype β] (f ) (g : β → ℝ) :
    ∑ y, ((PMF.uniformOfFintype α).map f y).toReal * g y = 𝔼 x, g (f x) := by
  classical
  have h y : ((PMF.uniformOfFintype α).map f y).toReal = ∑ a, if y = f a then (Fintype.card α : ℝ)⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (by aesop)]
    exact sum_congr rfl fun a _ => by aesop
  simp_all [sum_mul, sum_comm, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
end

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} (enc : K ≃ Fin P.q) (tr : K →+ ZMod 2)

instance : Nonempty (PauliAnswer P K) := ⟨.bit 0⟩

/-- Rejected weight of a pair of questions for commuting measurements on `H`. -/
def rej {H } [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π ρ : PauliQuestion P K → (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] H →L[ℂ] H) (ψ x y )  :=
  ∑ a, ∑ b, if pauliWin P enc tr x y a b then 0 else ‖π x (Pi.single a 1) (ρ y (Pi.single b 1) ψ)‖ ^ 2

theorem expect_rej {H } [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π ρ ) (ψ : H) (hψ : ‖ψ‖ = 1)
    (hc : ∀ x y f g, Commute (π x f) (ρ y g)) (S : PauliStrategy P K)
    (hw : ∀ x y a b, S.outcomeWeight x y a b = ‖π x (Pi.single a 1) (ρ y (Pi.single b 1) ψ)‖ ^ 2) {ε }
    (hS : 1 - ε ≤ S.value (pauliGame P enc tr)) :
    𝔼 z, ∑ e : PauliEdge, rej enc tr π ρ ψ (e.1.1, pauliMap P enc e.1.1 z) (e.1.2, pauliMap P enc e.1.2 z) ≤ 676 * ε := by
  have h1 x y : rej enc tr π ρ ψ x y = 1 - ∑ a, ∑ b, if pauliWin P enc tr x y a b then S.outcomeWeight x y a b else 0 := by
    have := prod_norm (π x) (ρ y) (by grind) 1 1 ψ
    simp  [hψ] at this
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_sub_distrib]
    grind
  have h2 : 𝔼 s : PauliEdge × PauliSpace P K, rej enc tr π ρ ψ (s.1.1.1, pauliMap P enc s.1.1.1 s.2) (s.1.1.2, pauliMap P enc s.1.1.2 s.2) ≤ ε := by
    simp  [h1, expect_sub_distrib]
    have : S.value (pauliGame P enc tr) = _ := expect_map _ fun xy : PauliQuestion P K × PauliQuestion P K =>
      ∑ a, ∑ b, if pauliWin P enc tr xy.1 xy.2 a b then S.outcomeWeight xy.1 xy.2 a b else 0
    linarith
  have h3 x y : 0 ≤ rej enc tr π ρ ψ x y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  have h4 : (Fintype.card PauliEdge : ℝ) ≤ 676 := by
    exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_prod]; rfl)
  rw [expect_prod, Fintype.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at h2
  rw [expect_sum_comm]
  have h5  := by
    have : 0 ≤ ∑ e : PauliEdge, 𝔼 z, rej enc tr π ρ ψ (e.1.1, pauliMap P enc e.1.1 z) (e.1.2, pauliMap P enc e.1.2 z) :=
      sum_nonneg fun _ _ => expect_nonneg fun _ _ => h3 _ _
    exact nonneg_of_mul_nonneg_left (this.trans h2) (by exact_mod_cast Fintype.card_pos)
  nlinarith

end

noncomputable section
open Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {enc : K ≃ Fin P.q} {tr : K →+ ZMod 2}
  {π ρ : PauliQuestion P K → (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {ψ : H} {η : ℝ}

/-- Total rejected weight over all edges at a seed. -/
def rj (enc tr π ρ ) (ψ : H)
    (z : PauliSpace P K)  :=
  ∑ e : PauliEdge, rej enc tr π ρ ψ (e.1.1, pauliMap P enc e.1.1 z) (e.1.2, pauliMap P enc e.1.2 z)

theorem rej_nonneg (x y) : 0 ≤ rej enc tr π ρ ψ x y :=
  sum_nonneg fun _ _ => by positivity

theorem rj_nonneg (z) : 0 ≤ rj enc tr π ρ ψ z := sum_nonneg fun _ _ => rej_nonneg ..

seal pauliEdges in
theorem rej_le_rj {t t' } (h : s(t, t') ∈ pauliEdges) (z) :
    rej enc tr π ρ ψ (t, pauliMap P enc t z) (t', pauliMap P enc t' z) ≤ rj enc tr π ρ ψ z := by
  have key (f : PauliEdge → ℝ) (hf : ∀ e, 0 ≤ f e) (e) : f e ≤ ∑ e, f e :=
    by simp_all [single_le_sum]
  exact key (fun e => rej enc tr π ρ ψ (e.1.1, pauliMap P enc e.1.1 z) (e.1.2, pauliMap P enc e.1.2 z))
    (by simp [rej_nonneg]) ⟨(t, t'), h⟩

theorem edge_close (hc : ∀ x y f g, Commute (π x f) (ρ y g)) {t t' } (h : s(t, t') ∈ pauliEdges) (z s s' )
    (hs : ∀ a b, pauliWin P enc tr (t, pauliMap P enc t z) (t', pauliMap P enc t' z) a b → s a = s' b) :
    dist (obs (π (t, pauliMap P enc t z)) s ψ) (obs (ρ (t', pauliMap P enc t' z)) s' ψ) ≤ 2 * √(rj enc tr π ρ ψ z) := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (rj_nonneg _), dist_eq_norm, obs, obs, pair_norm _ _ (by grind)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rej_le_rj h z) (by norm_num))
  simp  [rej, mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [norm_sgn_sub]
  split_ifs with hw
  · simp [hs a b hw, gp, CharTwo.add_self_eq_zero]
  · unfold gp; split_ifs <;> norm_num

theorem near_left (hc : ∀ x y f g, Commute (π x f) (ρ y g)) (z) : Near enc tr π ρ ψ (2 * √(rj enc tr π ρ ψ z)) z :=
  fun _ _ h s s' hs => by grind [edge_close]

theorem near_right (hc : ∀ x y f g, Commute (π x f) (ρ y g)) (z) : Near enc tr ρ π ψ (2 * √(rj enc tr π ρ ψ z)) z :=
  fun _ _ h s s' hs => by
    rw [dist_comm]
    exact edge_close hc (by grind) z s' s (by grind)

theorem lp_comm (hc : ∀ x y f g, Commute (π x f) (ρ y g)) (x) : lp (ρ x) (π x) ψ = lp (π x) (ρ x) ψ := by
  rw [lp, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have := congr($(hc x x (Pi.single a 1) (Pi.single b 1)) ψ)
  simp_all [and_comm]

theorem lp_le (h : 𝔼 z, rj enc tr π ρ ψ z ≤ η) (W ) :
    lp (π (.pauli W, 0)) (ρ (.pauli W, 0)) ψ ≤ η := by
  refine (le_expect univ_nonempty fun z _ => ?_).trans h
  refine le_trans ?_ (rej_le_rj (show s(PauliType.pauli W, .pauli W) ∈ pauliEdges by cases W <;> simp [pauliEdges]) z)
  unfold lp rej
  gcongr with a _ b _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · positivity
  · exact absurd (by
      cases a <;> cases b <;> simp_all [pauliWin, validPauliAnswer, dec_eq]) h1
  · exact le_rfl

theorem tw_le (htr : ∃ r, tr r ≠ 0) [CharP K 2] {D : PauliSpace P K → ℝ} (h : ∀ z, Near enc tr π ρ ψ (D z) z)
    (hc : ∀ x y f g, Commute (π x f) (ρ y g)) :
    tw tr (π (.pauli .X, 0)) (π (.pauli .Z, 0)) ψ ≤ 10 ^ 6 * 𝔼 z, D z ^ 2 := by
  refine le_trans (le_of_eq ?_) (twisted_avg htr h hc)
  rw [tw, expect_comm]
  simp  [pj_covariant htr]

end

noncomputable section
open Matrix
section
variable {I J m n R A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

/-- Fix the two register coordinates of an extracted vector. -/
def slice (x y : R) (v : EuclideanSpace ℂ ((m × R) × n × R)) : EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 fun q => v ((q.1, x), (q.2, y))

/-- Fix the register coordinate of the output of a matrix. -/
def row (x ) (M : Matrix (m × R) I ℂ)  := of fun i j => M (i, x) j

theorem slice_norm (v : EuclideanSpace ℂ ((m × R) × n × R)) : ‖v‖ ^ 2 = ∑ x, ∑ y, ‖slice x y v‖ ^ 2 := by
  simp  [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (γ := R)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem slice_kv (x y ) (M : Matrix (m × R) I ℂ) (N : Matrix (n × R) J ℂ) (v ) :
    slice x y (kv M N v) = kv (row x M) (row y N) v := rfl

theorem slice_sub (x y ) (v w : EuclideanSpace ℂ ((m × R) × n × R)) : slice x y (v - w) = slice x y v - slice x y w := by
  rfl

theorem row_mul (x ) (M : Matrix (m × R) I ℂ) (N : Matrix I J ℂ) : row x (M * N) = row x M * N := rfl

/-- Assemble the register-indexed blocks of a local isometry. -/
def blk (F : R → Matrix m I ℂ) : Matrix (m × R) I ℂ := of fun p => F p.2 p.1

theorem row_blk (x ) (F : R → Matrix m I ℂ) : row x (blk F) = F x := rfl

theorem blk_isom (F : R → Matrix m I ℂ) (h : ∑ x, (F x)ᴴ * F x = 1) : (blk F)ᴴ * blk F = 1 := by
  rw [← h]; ext i j
  simp  [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]; rfl

/-- The linear isometry of a matrix with orthonormal columns. -/
def iso (M : Matrix m I ℂ) (h : Mᴴ * M = 1) : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ m where
  toLinearMap := toEuclideanLin M
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec, dotProduct_comm]

theorem tensor_iso (M : Matrix m I ℂ) (N : Matrix n J ℂ) (h h' v ) :
    localIsometryTensor (iso M h) (iso N h') v = kv M N v := by
  ext p
  simp [localIsometryTensor, iso, kv, Matrix.toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type]

theorem dil_sq (M : POVM A I) (D : (A → ℂ) →⋆ₐ[ℂ] Matrix (I ⊕ I × A) (I ⊕ I × A) ℂ)
    (hD : ∀ f, (D f).toBlocks₁₁ = ∑ a, f a • M.effect a) (f g ) :
    (D f * inc I A)ᴴ * (D g * inc I A) = ∑ a, (star (f a) * g a) • M.effect a := by
  rw [conjTranspose_mul, ← star_eq_conjTranspose, ← map_star, Matrix.mul_assoc, ← Matrix.mul_assoc _ (D g), ← map_mul,
    ← Matrix.mul_assoc, inc_mul, hD]
  rfl
end

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2}

/-- Sign function of a register character. -/
def sf (tr z ) (a : PauliAnswer P K)  := pauliPhaseSign (rd tr z a)
/-- Indicator of a register outcome. -/
def df (z : PauliRegister P K) (a : PauliAnswer P K) : ℂ := if dc a = z then 1 else 0

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  (DX DZ : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] Matrix (I ⊕ I × PauliAnswer P K) (I ⊕ I × PauliAnswer P K) ℂ)

/-- Measured frame change of one player, as a matrix. -/
def fr (tr ) (κ : PauliRegister P K ≃ R)  :=
  blk fun x => DX (sf tr (κ.symm x)) * (DZ (df (κ.symm x)) * inc I (PauliAnswer P K))

theorem fr_isom (κ : PauliRegister P K ≃ R) : (fr DX DZ tr κ)ᴴ * fr DX DZ tr κ = 1 := by
  refine blk_isom _ ?_
  have h1 z : (DX (sf tr z))ᴴ * DX (sf tr z) = 1 := by
    rw [← star_eq_conjTranspose, ← map_star, ← map_mul, ← map_one DX]
    congr 1; ext a <;> simp_all [sf, pauliPhaseSign]
  have h2 z : (DZ (df z))ᴴ * DZ (df z) = DZ (df z) := by
    rw [← star_eq_conjTranspose, ← map_star, ← map_mul]
    congr 1; grind [Pi.mul_apply, Pi.star_apply, df]
  have h3 z : (DX (sf tr z) * (DZ (df z) * inc I (PauliAnswer P K)))ᴴ * (DX (sf tr z) * (DZ (df z) * inc I (PauliAnswer P K))) =
      (inc I (PauliAnswer P K))ᴴ * DZ (df z) * inc I (PauliAnswer P K) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (DX _), h1, Matrix.one_mul, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (DZ _), h2, Matrix.mul_assoc]
  simp only [h3]
  rw [κ.symm.sum_comp fun z => (inc I (PauliAnswer P K))ᴴ * DZ (df z) * inc I (PauliAnswer P K), ← Matrix.sum_mul, ← Matrix.mul_sum,
    ← map_sum, show ∑ z, df z = 1 by ext a; simp [df], map_one, Matrix.mul_one, inc_inc]

end

noncomputable section
open Matrix
section
variable {I J m n R ι : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype R] [DecidableEq R] [Fintype ι]

/-- Exchange the two players' coordinates. -/
def sw (x : EuclideanSpace ℂ (I × J)) : EuclideanSpace ℂ (J × I) := WithLp.toLp 2 fun p => x p.swap

theorem sw_norm (x : EuclideanSpace ℂ (I × J)) : ‖sw x‖ = ‖x‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm I J)).norm_map x
theorem sw_sub (x y : EuclideanSpace ℂ (I × J)) : sw (x - y) = sw x - sw y := rfl
theorem kv_sw (M : Matrix m I ℂ) (N : Matrix n J ℂ) (x ) : kv N M (sw x) = sw (kv M N x) := by
  ext p
  simp  [kv, sw, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [sum_comm]
  grind

/-- Linearity of the tensor action in Alice's matrix. -/
def kvl (N : Matrix n J ℂ) (x : EuclideanSpace ℂ (I × J)) : Matrix m I ℂ →ₗ[ℂ] EuclideanSpace ℂ (m × n) where
  toFun M := kv M N x
  map_add' _ _ := by simp [kv, add_kronecker]
  map_smul' _ _ := by simp [kv, smul_kronecker]

theorem kL_add (M : Matrix m I ℂ) (x y : EuclideanSpace ℂ (I × J)) : kL M (x + y) = kL M x + kL M y := map_add ..

theorem proj_le {H } [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (h : star T * T = T) (y ) : ‖T y‖ ≤ ‖y‖ := by
  have h1 : ‖T y‖ ^ 2 ≤ ‖y‖ * ‖T y‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    grind [re_inner_le_norm]
  nlinarith [norm_nonneg y]

theorem fam_left (N : ι → Matrix m m ℂ) (h : ∑ u, (N u)ᴴ * N u = 1) (x : EuclideanSpace ℂ (m × n)) :
    ∑ u, ‖kL (N u) x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), kv_inner, ← map_sum, ← inner_sum]
  rw [show ∑ u, kv _ ((1 : Matrix n n ℂ)ᴴ * 1) x = kvl (1ᴴ * 1) x (∑ u, (N u)ᴴ * N u) from by simp [kvl], h]
  simp [kvl, kv]

theorem kL_le (M : Matrix m I ℂ) (h : (Mᴴ * M)ᴴ * (Mᴴ * M) = Mᴴ * M) (x : EuclideanSpace ℂ (I × J)) :
    ‖kL M x‖ ≤ ‖x‖ := by
  have h2 := proj_le (lft  _) (by rw [← map_star, ← map_mul]; exact congrArg _ h) x
  rw [lft_kv] at h2
  have h1 : ‖kL M x‖ ^ 2 ≤ ‖x‖ * ‖kv (Mᴴ * M) (1 : Matrix J J ℂ) x‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), kv_inner, conjTranspose_one, Matrix.one_mul]
    exact re_inner_le_norm _ _
  exact abs_le_of_sq_le_sq' (h1.trans (by nlinarith [norm_nonneg x])) (norm_nonneg _) |>.2

/-- Two isometries sharing a source give a partial isometry between their ranges. -/
theorem part_isom (M : Matrix m I ℂ) (N : Matrix n I ℂ) (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) :
    ((M * Nᴴ)ᴴ * (M * Nᴴ))ᴴ * ((M * Nᴴ)ᴴ * (M * Nᴴ)) = (M * Nᴴ)ᴴ * (M * Nᴴ) := by
  rw [(by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ M, hM, Matrix.one_mul] : (M * Nᴴ)ᴴ * (M * Nᴴ) = N * Nᴴ), conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ N, hN, Matrix.one_mul]

theorem conj_iso (Φ : Matrix m I ℂ) (h M ) : conjIsometry (iso Φ h) M = Φ * M * Φᴴ := by
  simp [conjIsometry, iso]

theorem alice_op (Φ : Matrix (m × R) I ℂ) (h) (M : Matrix I I ℂ) (τ : Matrix R R ℂ) (x : EuclideanSpace ℂ ((m × R) × (n × R))) :
    toEuclideanLin (liftedPauliAliceEffect (J' := n) (iso Φ h) M - idealProjectorAlice (J' := n) τ) x =
      kL (Φ * M * Φᴴ - 1 ⊗ₖ τ) x := by
  congr 2; ext p q
  simp [liftedPauliAliceEffect, idealProjectorAlice, conj_iso, Matrix.one_apply]
  grind

theorem bob_op (Φ : Matrix (n × R) J ℂ) (h) (M : Matrix J J ℂ) (τ : Matrix R R ℂ) (x : EuclideanSpace ℂ ((m × R) × (n × R))) :
    toEuclideanLin (liftedPauliBobEffect (I' := m) (iso Φ h) M - idealProjectorBob (I' := m) τ) x =
      sw (kL (Φ * M * Φᴴ - 1 ⊗ₖ τ) (sw x)) := by
  rw [kL, kv_sw]; change _ = kv _ _ x; congr 2; ext p q
  simp [liftedPauliBobEffect, idealProjectorBob, conj_iso, Matrix.one_apply]
  grind

theorem row_proj (x ) (τ : Matrix R R ℂ) (Φ : Matrix (m × R) I ℂ) :
    row x ((1 : Matrix m m ℂ) ⊗ₖ τ * Φ) = ∑ y, τ x y • row y Φ := by
  ext i j
  simp [row, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.sum_apply]
end

end

noncomputable section
open Matrix
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2}
  {R : Type} [Fintype R] [DecidableEq R] (κ : PauliRegister P K ≃ R)

/-- Register projectors in one basis form a complete orthogonal family. -/
theorem kr_family (htr : ∃ r, tr r ≠ 0) [CharP K 2] (τ : PauliRegister P K → Matrix R R ℂ) (W )
    (hτ : ∀ u z z', τ u (κ z) (κ z') = kr tr W u z z') : ∑ u, (τ u)ᴴ * τ u = 1 := by
  have hN : rN P K ≠ 0 := by positivity
  ext x y
  obtain ⟨z, rfl⟩ := κ.surjective x
  obtain ⟨w, rfl⟩ := κ.surjective y
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, ← κ.sum_comp, hτ]
  cases W
  · have e u v : star (kr tr .X u v z) * kr tr .X u v w = (rN P K)⁻¹ * (rN P K)⁻¹ * ch tr (z + w) u := by
      simp only [kr, star_mul', Complex.star_def, ch_conj, ch_comm u, ch_add]
      rw [show starRingEnd ℂ _ = (rN P K)⁻¹ by simp [rN]]
      grind [ch_mul_self]
    simp only [e, sum_const, ← mul_sum, ch_sum htr, Matrix.one_apply, κ.apply_eq_iff_eq, nsmul_eq_mul]
    grind
  simp [kr, ite_and, Matrix.one_apply]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A family of dilated measurements on one player's space. -/
abbrev Dil (P ) (K I : Type) [Fintype K] [Fintype I] [DecidableEq I] [DecidableEq K] := PauliQuestion P K → (PauliAnswer P K → ℂ) →⋆ₐ[ℂ]
  Matrix (I ⊕ I × PauliAnswer P K) (I ⊕ I × PauliAnswer P K) ℂ

variable (DA : Dil P K I) (DB : Dil P K J) (ψ : EuclideanSpace ℂ (I × J))

/-- Alice's dilated measurements on the joint space. -/
def pA (J ) [Fintype J] [DecidableEq J] (x : PauliQuestion P K) : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ]
    EuclideanSpace ℂ ((I ⊕ I × PauliAnswer P K) × (J ⊕ J × PauliAnswer P K)) →L[ℂ]
      EuclideanSpace ℂ ((I ⊕ I × PauliAnswer P K) × (J ⊕ J × PauliAnswer P K)) := lft.comp (DA x)
/-- Bob's dilated measurements on the joint space. -/
def pB (I ) [Fintype I] [DecidableEq I] (y : PauliQuestion P K) : (PauliAnswer P K → ℂ) →⋆ₐ[ℂ]
    EuclideanSpace ℂ ((I ⊕ I × PauliAnswer P K) × (J ⊕ J × PauliAnswer P K)) →L[ℂ]
      EuclideanSpace ℂ ((I ⊕ I × PauliAnswer P K) × (J ⊕ J × PauliAnswer P K)) := rgt.comp (DB y)

/-- The dilated state. -/
def dS (A ) [Fintype A] [DecidableEq A]  := kv (inc I A) (inc J A) ψ

/-- One player's frame matrix. -/
abbrev fm (tr ) (D : Dil P K I) := fr (D (.pauli .X, 0)) (D (.pauli .Z, 0)) tr κ

theorem frame (z w ) (M : Matrix I I ℂ) :
    obs (pB DB I (.pauli .X, 0)) (rd tr w) (pj (pB DB I (.pauli .Z, 0)) w
        (obs (pA DA J (.pauli .X, 0)) (rd tr z) (pj (pA DA J (.pauli .Z, 0)) z
          (kv (inc I (PauliAnswer P K) * M) (inc J (PauliAnswer P K)) ψ)))) =
      kv (row (κ z) (fm κ tr DA) * M) (row (κ w) (fm κ tr DB)) ψ := by
  change kv 1 (DB _ (sf tr w)) (kv 1 (DB _ (df w)) (kv (DA _ (sf tr z)) 1 (kv (DA _ (df z)) 1 _))) = _
  simp [fr, row_blk, kv_kv, Matrix.mul_assoc]

theorem frame₂ (z w ) :
    obs (pA DA J (.pauli .X, 0)) (rd tr z) (pj (pA DA J (.pauli .Z, 0)) z
        (obs (pB DB I (.pauli .X, 0)) (rd tr w) (pj (pB DB I (.pauli .Z, 0)) w (dS ψ _)))) =
      kv (row (κ z) (fm κ tr DA)) (row (κ w) (fm κ tr DB)) ψ := by
  change kv (DA _ (sf tr z)) 1 (kv (DA _ (df z)) 1 (kv 1 (DB _ (sf tr w)) (kv 1 (DB _ (df w)) (kv _ _ ψ)))) = _
  simp [fr, row_blk, kv_kv]

theorem pass {ι m : Type} [Fintype ι] [Fintype m] [DecidableEq m] (M : ι → Matrix m I ℂ)
    (h : ∀ x : EuclideanSpace ℂ (I × J), ∑ u, ‖kL (M u) x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2) (a b : EuclideanSpace ℂ (I × J)) :
    ∑ u, ‖kL (M u) b‖ ^ 2 ≤ 2 * ∑ u, ‖kL (M u) a‖ ^ 2 + 8 * ‖a - b‖ ^ 2 := by
  have h2 {F } [NormedAddCommGroup F] (a b : F) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [norm_add_le a b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
  calc _ ≤ ∑ u, (2 * ‖kL _ a‖ ^ 2 + 2 * ‖kL (M u) (b - a)‖ ^ 2) := by
        gcongr with u
        refine le_trans (le_of_eq ?_) (h2 ..)
        rw [← kL_add]; simp
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, norm_sub_rev]; linarith [h (b - a)]

/-- Compressed effect of a register outcome. -/
def ef (D : Dil P K I) (W ) (u : PauliRegister P K)  :=
  (inc I (PauliAnswer P K))ᴴ * D (.pauli W, 0) (Pi.single (.pauliOutcome u) 1) * inc I (PauliAnswer P K)

theorem unif_bound {n } [Fintype n] [DecidableEq n] (htr : ∃ r, tr r ≠ 0) [CharP K 2] (W ) (τ : PauliRegister P K → Matrix R R ℂ)
    (hτ : ∀ u z z', τ u (κ z) (κ z') = kr tr W u z z') (x : EuclideanSpace ℂ (((I ⊕ I × PauliAnswer P K) × R) × n)) :
    ∑ u, ‖kL (fm κ tr DA * ef DA W u * (fm κ tr DA)ᴴ - 1 ⊗ₖ τ u) x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  have hΦ := fr_isom (tr := tr) (DA (.pauli .X, 0)) (DA (.pauli .Z, 0)) κ
  have h2 {F : Type} [NormedAddCommGroup F] (a b : F) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [norm_sub_le a b, norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]
  have e u : ‖kL (fm κ tr DA * ef DA W u * (fm κ tr DA)ᴴ) x‖ ≤ ‖lft (J := n) (DA (.pauli W, 0) (Pi.single (.pauliOutcome u) 1))
      (kL (inc I (PauliAnswer P K) * (fm κ tr DA)ᴴ) x)‖ := by
    refine le_trans (le_of_eq ?_) (kL_le (fm κ tr DA * (inc I (PauliAnswer P K))ᴴ) (part_isom _ _ hΦ inc_inc) _)
    change _ = ‖kv _ 1 (kv _ 1 (kv _ 1 x))‖
    simp only [kL, kv_kv, ef, Matrix.one_mul, Matrix.mul_assoc]
  calc _ ≤ ∑ u, (2 * ‖lft.comp (DA (.pauli W, 0)) (Pi.single (.pauliOutcome u) 1) (kL (inc I (PauliAnswer P K) * (fm κ tr DA)ᴴ) x)‖ ^ 2 +
        2 * ‖kL ((1 : Matrix (I ⊕ I × PauliAnswer P K) _ ℂ) ⊗ₖ τ u) x‖ ^ 2) := by
        refine sum_le_sum fun u _ => ?_
        rw [show kL (_ - _) x = kL _ x - kL _ x from map_sub (kvl _ x) _ _]
        exact (h2 _ _).trans (by gcongr; exact e u)
    _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        gcongr
        · refine (pvm_sub _ _).trans ?_
          gcongr
          exact kL_le _ (part_isom _ _ inc_inc hΦ) x
        · refine (fam_left _ ?_ x).le
          simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]
          rw [← one_kronecker_one, ← kr_family κ htr τ W hτ]
          ext; simp [Matrix.sum_apply, mul_sum]
    _ = _ := by ring

theorem frame_bound (htr : ∃ r, tr r ≠ 0) [CharP K 2] (W ) (τ : PauliRegister P K → Matrix R R ℂ)
    (hτ : ∀ u z z', τ u (κ z) (κ z') = kr tr W u z z') :
    ∑ u, ‖kL (fm κ tr DA * ef DA W u * (fm κ tr DA)ᴴ - 1 ⊗ₖ τ u) (kv (fm κ tr DA) (fm κ tr DB) ψ)‖ ^ 2 ≤
      2 * (8 * lp (pA DA J (.pauli W, 0)) (pB DB I (.pauli W, 0)) (dS ψ _)) +
        2 * tw tr (pA DA J (.pauli .X, 0)) (pA DA J (.pauli .Z, 0)) (dS ψ _) := by
  have hc x y f g : Commute (pA DA J x f) (pB DB I y g) := lft_comm _ _
  have hΦ := fr_isom (tr := tr) (DA (.pauli .X, 0)) (DA (.pauli .Z, 0)) κ
  let E : EuclideanSpace ℂ ((I ⊕ I × PauliAnswer P K) × (J ⊕ J × PauliAnswer P K)) →L[ℂ] _ :=
    lft (inc I (PauliAnswer P K) * (inc I (PauliAnswer P K))ᴴ)
  let v u := E (pA DA J (.pauli W, 0) (Pi.single (.pauliOutcome u) 1) (dS ψ _))
  have hv u : v u = kv (inc I (PauliAnswer P K) * ef DA W u) (inc J (PauliAnswer P K)) ψ := by
    change kv _ 1 (kv _ 1 (kv _ _ ψ)) = _
    simp only [kv_kv, ef, Matrix.one_mul, Matrix.mul_assoc]
    rfl
  have hs u z w : slice (κ z) (κ w) (kL (fm κ tr DA * ef DA W u * (fm κ tr DA)ᴴ - (1 : Matrix _ _ ℂ) ⊗ₖ τ u) (kv (fm κ tr DA) (fm κ tr DB) ψ)) =
      obs (pB DB I (.pauli .X, 0)) (rd tr w) (pj (pB DB I (.pauli .Z, 0)) w
        (obs (pA DA J (.pauli .X, 0)) (rd tr z) (pj (pA DA J (.pauli .Z, 0)) z (v u)) -
          ∑ z', kr tr W u z z' • obs (pA DA J (.pauli .X, 0)) (rd tr z') (pj (pA DA J (.pauli .Z, 0)) z' (dS ψ _)))) := by
    have h1 z' := frame (tr := tr) κ DA DB ψ z' w 1
    simp only [Matrix.mul_one] at h1
    simp only [map_sub, map_sum, map_smul, hv, frame κ, dS, h1]
    rw [kL, kv_kv, Matrix.sub_mul, Matrix.mul_assoc _ _ (fm κ tr DA), hΦ, Matrix.mul_one, Matrix.one_mul, slice_kv,
      show row (κ z) (_ - _) = row (κ z) _ - row (κ z) _ from rfl, row_mul, row_proj, ← κ.sum_comp]
    simp only [hτ]
    refine (map_sub (kvl _ ψ) _ _).trans ?_
    rw [map_sum]; simp only [map_smul]; rfl
  calc _ = ∑ u, ∑ z, ‖obs (pA DA J (.pauli .X, 0)) (rd tr z) (pj (pA DA J (.pauli .Z, 0)) z (v u)) -
          ∑ z', kr tr W u z z' • obs (pA DA J (.pauli .X, 0)) (rd tr z') (pj (pA DA J (.pauli .Z, 0)) z' (dS ψ _))‖ ^ 2 := by
        refine sum_congr rfl fun u _ => ?_
        rw [slice_norm, ← κ.sum_comp]
        refine sum_congr rfl fun z _ => ?_
        rw [← κ.sum_comp]
        simp only [hs, obs_isom, pj_norm]
    _ ≤ _ := by
        refine (op_close htr (fun W => pA DA J (.pauli W, 0)) W v).trans ?_
        gcongr
        refine effect_close (hc _ _) E (proj_le E ?_) ?_ fun g => lft_comm _ _
        · rw [← map_star, ← map_mul, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
            ← Matrix.mul_assoc _ (inc I _), inc_inc, Matrix.one_mul]
        · change kv _ 1 (kv _ _ ψ) = _
          rw [kv_kv, Matrix.mul_assoc, inc_inc, Matrix.mul_one, Matrix.one_mul]; rfl

end

noncomputable section
open Matrix
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2} {enc : K ≃ Fin P.q}
  {R : Type} [Fintype R] [DecidableEq R] (κ : PauliRegister P K ≃ R)
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (DA : Dil P K I) (DB : Dil P K J) (ψ : EuclideanSpace ℂ (I × J))

theorem op_bound (htr : ∃ r, tr r ≠ 0) [CharP K 2] (W ) (τ : PauliRegister P K → Matrix R R ℂ)
    (hτ : ∀ u z z', τ u (κ z) (κ z') = kr tr W u z z')
    (v : EuclideanSpace ℂ (((I ⊕ I × PauliAnswer P K) × R) × ((J ⊕ J × PauliAnswer P K) × R))) :
    ∑ u, ‖kL (fm κ tr DA * ef DA W u * (fm κ tr DA)ᴴ - 1 ⊗ₖ τ u) v‖ ^ 2 ≤
      2 * (2 * (8 * lp (pA DA J (.pauli W, 0)) (pB DB I (.pauli W, 0)) (dS ψ _)) +
        2 * tw tr (pA DA J (.pauli .X, 0)) (pA DA J (.pauli .Z, 0)) (dS ψ _)) + 8 * ‖kv (fm κ tr DA) (fm κ tr DB) ψ - v‖ ^ 2 := by
  have h := pass _
    (unif_bound κ DA htr W τ hτ) (kv (fm κ tr DA) (fm κ tr DB) ψ) v
  have h' := frame_bound κ DA DB ψ htr W τ hτ
  linarith

theorem lft_sw (M ) (x : EuclideanSpace ℂ (I × J)) : lft M (sw x) = sw (rgt M x) := kv_sw ..
theorem rgt_sw (M ) (x : EuclideanSpace ℂ (I × J)) : rgt M (sw x) = sw (lft M x) := kv_sw ..

theorem dS_sw (A ) [Fintype A] [DecidableEq A] : dS (sw ψ) A = sw (dS ψ A) := kv_sw ..

theorem lp_sw (x) : lp (pA DB I x) (pB DA J x) (dS (sw ψ) _) = lp (pB DB I x) (pA DA J x) (dS ψ _) := by
  have h (f g) : pA DB I x f (pB DA J x g (dS (sw ψ) _)) = sw (pB DB I x f (pA DA J x g (dS ψ _))) := by
    rw [dS_sw]; exact (congrArg _ (rgt_sw ..)).trans (lft_sw ..)
  simp_all [lp, sw_norm]

theorem tw_sw : tw tr (pA DB I (.pauli .X, 0)) (pA DB I (.pauli .Z, 0)) (dS (sw ψ) _) =
    tw tr (pB DB I (.pauli .X, 0)) (pB DB I (.pauli .Z, 0)) (dS ψ _) := by
  have h (x f v) : pA DB I x f _ = sw (pB DB I x f v) := lft_sw ..
  simp  [tw, dS_sw, obs, pj, h, ← sw_sub, sw_norm]

end

noncomputable section
open Matrix
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2} {enc : K ≃ Fin P.q}
  {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] (κ : PauliRegister P K ≃ R) (S : PauliStrategy P K)

theorem weight {I J A } [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] (M : POVM A I) (N : POVM A J)
    (D : (A → ℂ) →⋆ₐ[ℂ] Matrix (I ⊕ I × A) (I ⊕ I × A) ℂ) (D' : (A → ℂ) →⋆ₐ[ℂ] Matrix (J ⊕ J × A) (J ⊕ J × A) ℂ)
    (hD : ∀ f, (D f).toBlocks₁₁ = ∑ a, f a • M.effect a) (hD' : ∀ f, (D' f).toBlocks₁₁ = ∑ a, f a • N.effect a)
    (ψ a b) :
    ‖lft (D (Pi.single a 1)) (rgt (D' (Pi.single b 1)) (kv (inc I A) (inc J A) ψ))‖ ^ 2 =
      (inner ℂ ψ (toEuclideanLin (kronecker (M.effect a) (N.effect b)) ψ)).re := by
  have h {X } (M : A → Matrix X X ℂ) (a) : ∑ c, (star ((Pi.single a 1 : A → ℂ) c) * (Pi.single a 1 : A → ℂ) c) • M c = M a := by
    simp [Pi.single_apply]
  rw [(by
      simp [lft_kv, rgt_kv, kv_kv] : lft _ _ =
      kv (D (Pi.single a 1) * inc I A) (D' (Pi.single b 1) * inc J A) ψ), ← inner_self_eq_norm_sq (𝕜 := ℂ), kv_inner, dil_sq _ _ hD, dil_sq _ _ hD', h, h]
  rfl

theorem core (htr : ∃ r, tr r ≠ 0) [CharP K 2] {ε } (hS : 1 - ε ≤ S.value (pauliGame P enc tr))
    (τ : PauliKind → PauliRegister P K → Matrix R R ℂ) (hτ : ∀ W u z z', τ W u (κ z) (κ z') = kr tr W u z z') :
    ∃ w , stateError w ^ 2 ≤ 2 * 10 ^ 10 * ε ∧
      (∀ W, aliceOperatorError w (fun u => liftedPauliAliceEffect  w.φA
        ((S.alice (pauliMeasurementQuestion P W)).effect (.pauliOutcome u)))
        (fun u => idealProjectorAlice  (τ W u)) ≤ 4 * 10 ^ 11 * ε) ∧
      ∀ W, bobOperatorError w (fun u => liftedPauliBobEffect  w.φB
        ((S.bob (pauliMeasurementQuestion P W)).effect (.pauliOutcome u)))
        (fun u => idealProjectorBob  (τ W u)) ≤ 4 * 10 ^ 11 * ε := by
  choose DA hA using fun x => exists_dilation (S.alice x)
  choose DB hB using fun x => exists_dilation (S.bob x)
  let ψ := dS S.ψ (PauliAnswer P K)
  have hψ : ‖ψ‖ = 1 := (kv_norm _ _ inc_inc inc_inc _).trans S.ψ_norm
  have hc x y f g : Commute (pA DA S.ιB x f) (pB DB S.ιA y g) := lft_comm _ _
  have hE := expect_rej enc tr _ _ ψ hψ hc S (fun x y a b => (weight _ _ _ _ (hA x) (hB y) S.ψ a b).symm) hS
  have hD : 𝔼 z, (2 * √(rj enc tr (pA DA S.ιB) (pB DB S.ιA) ψ z)) ^ 2 ≤ 2704 * ε := by
    simp only [mul_pow, Real.sq_sqrt (rj_nonneg _), ← mul_expect]
    simp only [rj]; linarith
  have hε : 0 ≤ ε := by
    linarith [expect_nonneg (s := univ) fun z _ => sq_nonneg (2 * √(rj enc tr (pA DA S.ιB) (pB DB S.ιA) ψ z))]
  have hπ := (tw_le htr (near_left hc) hc).trans (mul_le_mul_of_nonneg_left hD (by norm_num))
  have hρ := (tw_le htr (near_right hc) fun x y f g => (hc y x g f).symm).trans (mul_le_mul_of_nonneg_left hD (by norm_num))
  have hl := lp_le hE
  obtain ⟨u, hu, hst⟩ := state_close (tr := tr) (hc (.pauli .X, 0) (.pauli .X, 0)) (hc (.pauli .X, 0) (.pauli .Z, 0))
    (hc (.pauli .Z, 0) (.pauli .X, 0)) (hc (.pauli .Z, 0) (.pauli .Z, 0)) hψ (loop_close (near_left (enc := enc) hc) .X)
  rw [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)] at hst
  have hd := (lp_diag (hc (.pauli .Z, 0) (.pauli .Z, 0)) hψ).trans (hl .Z)
  let w : ExtractionWitness (R := R) S :=
    { ιA' := _, ιB' := _, φA := iso _ (fr_isom (DA (.pauli .X, 0)) (DA (.pauli .Z, 0)) (tr := tr) κ),
      φB := iso _ (fr_isom (DB (.pauli .X, 0)) (DB (.pauli .Z, 0)) (tr := tr) κ), aux := u, aux_norm := hu }
  have hw : localIsometryTensor w.φA w.φB S.ψ = kv (fm κ tr DA) (fm κ tr DB) S.ψ := tensor_iso _ _ (fr_isom _ _ κ) (fr_isom _ _ κ) _
  have hs : stateError w ^ 2 ≤ 2 * 10 ^ 10 * ε := by
    refine le_trans (le_of_eq ?_) (hst.trans (by linarith))
    rw [stateError, hw, slice_norm, ← κ.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    rw [← κ.sum_comp]
    refine sum_congr rfl fun z' _ => ?_
    rw [slice_sub, slice_kv, ← frame₂]
    congr 3; ext q
    simp only [slice, idealExtractionState, normalizedEPRState, ← Fintype.card_congr κ]
    split_ifs with h
    · simp [h, w, mul_comm]
    · simp [h]
  have hef : ∀ (W : PauliKind) u, (S.alice (.pauli W, 0)).effect (.pauliOutcome u) = ef DA W u := fun W u => by
    rw [ef, inc_mul, hA]; simp [Pi.single_apply]
  have hef' : ∀ (W : PauliKind) u, (S.bob (.pauli W, 0)).effect (.pauliOutcome u) = ef DB W u := fun W u => by
    rw [ef, inc_mul, hB]; simp [Pi.single_apply]
  refine ⟨w, hs, fun W => ?_, fun W => ?_⟩
  · have h := op_bound κ DA DB S.ψ htr W (τ W) (hτ W) (idealExtractionState w)
    rw [← hw] at h
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine sum_congr rfl fun u _ => ?_
      rw [← hef]; exact congrArg (‖·‖ ^ 2) (alice_op _ (fr_isom _ _ κ) _ _ _)
    · have := hl W
      change _ + 8 * stateError w ^ 2 ≤ _
      linarith
  · have h := op_bound κ DB DA (sw S.ψ) htr W (τ W) (hτ W) (sw (idealExtractionState w))
    rw [kv_sw, ← hw, lp_sw, tw_sw, lp_comm hc, ← sw_sub, sw_norm] at h
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · refine sum_congr rfl fun u _ => ?_
      rw [← hef']; exact congrArg (· ^ 2) ((congrArg norm (bob_op _ (fr_isom _ _ κ) _ _ _)).trans (sw_norm _))
    · have := hl W
      change _ + 8 * stateError w ^ 2 ≤ _
      linarith

end

noncomputable section
open Matrix

/-- Entries of the generalized Pauli projectors. -/
theorem proj_apply {L ι } [Field L] [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι] (t : L →+ ZMod 2) (W )
    (e x y : ι → L) : pauliProj t W e x y = match W with
      | .X => (Fintype.card (ι → L) : ℂ)⁻¹ * pauliPhaseSign (t (e ⬝ᵥ (x + y)))
      | .Z => if x = e ∧ y = e then 1 else 0 := by
  have hs (a) : star (pauliPhaseSign a) = pauliPhaseSign a := by unfold pauliPhaseSign; aesop
  have hp (f : ι → ZMod 2) : ∏ i, pauliPhaseSign (f i) = pauliPhaseSign (∑ i, f i) := by
    induction (univ : Finset ι) using Finset.cons_induction with
    | empty => rfl
    | cons a s h ih => simp_all [sgn_add]
  cases W
  · simp only [pauliProj, vecMulVec_apply, pauliVec, singlePauliVec, prod_mul_distrib, hp, star_mul', hs, dotProduct_add,
      map_add, sgn_add]
    simp only [dotProduct]
    have : (Fintype.card (ι → L)) = (√(Fintype.card L)) ^ card (univ : Finset ι) * ((√(Fintype.card L)) : ℂ) ^ card (univ : Finset ι) := by
      rw [← mul_pow, ← Complex.ofReal_mul]; simp
    rw [this]; simp; ring
  · have h x : (∏ i, if x i = e i then (1 : ℂ) else 0) = if x = e then 1 else 0 := by
      rw [prod_boole]; simp [funext_iff]
    simp  [pauliProj, vecMulVec_apply, pauliVec, singlePauliVec, h]
    split_ifs <;> simp_all

variable {P : PauliParams}

theorem value_nonneg {K } [Field K] [Fintype K] [DecidableEq K] (S : PauliStrategy P K) (G) : 0 ≤ S.value G := by
  refine sum_nonneg fun xy _ => mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun a _ => sum_nonneg fun b _ => ?_)
  split_ifs
  · obtain ⟨D, hD⟩ := exists_dilation (S.alice xy.1)
    obtain ⟨D', hD'⟩ := exists_dilation (S.bob xy.2)
    exact (sq_nonneg _).trans_eq (weight _ _ D D' hD hD' S.ψ a b)
  positivity

theorem delta_ge {m d q ε x } (hm : 1 ≤ m) (hd : 1 ≤ d) (hε : 0 ≤ ε) (h : x ≤ 10 ^ 12 * √ε) :
    x ≤ deltaQld (10 ^ 12) (1 / 2) ε m d q := by
  have h1 : 1 ≤ ((m * d : ℕ) : ℝ) ^ (10 ^ 12 : ℝ) := Real.one_le_rpow (by bound) (by norm_num)
  refine h.trans ?_
  unfold deltaQld
  simp only [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]
  gcongr
  · linarith
  · rw [add_assoc]; bound

theorem sound {K } [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {enc : K ≃ Fin P.q} {tr : K →+ ZMod 2} (htr : ∃ r, tr r ≠ 0)
    {R } [Fintype R] [DecidableEq R] [Nonempty R] (κ : PauliRegister P K ≃ R) (S : PauliStrategy P K) {ε } (hε : 0 ≤ ε)
    (hS : 1 - ε ≤ S.value (pauliGame P enc tr))
    (τ : PauliKind → PauliRegister P K → Matrix R R ℂ) (hτ : ∀ W u z z', τ W u (κ z) (κ z') = kr tr W u z z') :
    ∃ w , stateError w ≤ deltaQld (10 ^ 12) (1 / 2) ε P.m P.d P.q ∧
      (∀ W, aliceOperatorError w (fun u => liftedPauliAliceEffect  w.φA
        ((S.alice (pauliMeasurementQuestion P W)).effect (.pauliOutcome u)))
        (fun u => idealProjectorAlice  (τ W u)) ≤ deltaQld (10 ^ 12) (1 / 2) ε P.m P.d P.q) ∧
      ∀ W, bobOperatorError w (fun u => liftedPauliBobEffect  w.φB
        ((S.bob (pauliMeasurementQuestion P W)).effect (.pauliOutcome u)))
        (fun u => idealProjectorBob  (τ W u)) ≤ deltaQld (10 ^ 12) (1 / 2) ε P.m P.d P.q := by
  have h1 : 0 ≤ min ε 1 := le_min hε zero_le_one
  obtain ⟨w, hs, hA, hB⟩ := core κ S htr (ε := min ε 1) (by
    rcases min_choice ε 1 with h | h <;> rw [h]
    · exact hS
    · simpa using value_nonneg S _) τ hτ
  have h2 : min ε 1 ≤ √ε := Real.le_sqrt_of_sq_le (by nlinarith [min_le_left ε 1, min_le_right ε 1])
  refine ⟨w, delta_ge P.hm P.hd hε ?_, fun W => delta_ge P.hm P.hd hε ((hA W).trans (by linarith)),
    fun W => delta_ge P.hm P.hd hε ((hB W).trans (by linarith))⟩
  refine abs_le_of_sq_le_sq' (hs.trans ?_) (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt hε]
  linarith [min_le_left ε 1]

variable (P)

theorem field_facts (F : FixedFieldModel P.q) : CharP F.K 2 ∧ ∃ r, (binTrace F.K).toAddMonoidHom r ≠ 0 :=
  ⟨charP_of_injective_algebraMap (algebraMap (ZMod 2) F.K).injective 2,
    F.basis ⟨0, F.basisDimOdd.pos⟩ * F.basis ⟨0, F.basisDimOdd.pos⟩, by
      simp [F.selfDual]⟩


section
variable {P} (F : FixedFieldModel P.q) (S : PauliStrategy P F.K) {ε : ℝ} (hε : 0 ≤ ε)
  (hS : 1 - ε ≤ S.value (pauliGame P (binaryRepresentation F) (fixedBinTrace F)))
include hε hS

theorem qudit_sound : ∃ w ,
    stateError w ≤ deltaQld (10 ^ 12) (1 / 2) ε P.m P.d P.q ∧
    (∀ W, rawPauliAliceError P S w (fixedBinTrace F) W ≤ deltaQld (10 ^ 12) (1 / 2) ε P.m P.d P.q) ∧
    ∀ W, rawPauliBobError P S w (fixedBinTrace F) W ≤ deltaQld (10 ^ 12) (1 / 2) ε P.m P.d P.q := by
  obtain ⟨_, htr⟩ := field_facts P F
  exact sound htr (Equiv.refl _) S hε hS _ fun W u z z' =>
    (proj_apply (binTrace F.K).toAddMonoidHom W u z z').trans (by rfl)

theorem qubit_sound : ∃ w ,
    stateError w ≤ deltaQld (10 ^ 12) (1 / 2) ε P.m P.d P.q ∧
    (∀ W, rawQubitAliceError P S w F.binaryCoordinates W ≤ deltaQld (10 ^ 12) (1 / 2) ε P.m P.d P.q) ∧
    ∀ W, rawQubitBobError P S w F.binaryCoordinates W ≤ deltaQld (10 ^ 12) (1 / 2) ε P.m P.d P.q := by
  obtain ⟨_, htr⟩ := field_facts P F
  let κ : PauliRegister P F.K ≃ QubitRegister P F.basisDim :=
    (Equiv.piCongrRight fun _ => F.binaryCoordinates.toEquiv).trans (Equiv.curry _ _ _).symm
  have hκ (u v : PauliRegister P F.K) : κ u ⬝ᵥ κ v = binTrace F.K (u ⬝ᵥ v) := by
    simp only [dotProduct, map_sum, binTrace_mul_eq_dotProduct, Fintype.sum_prod_type]; rfl
  obtain ⟨w, h, hA, hB⟩ := sound htr κ S hε hS (fun W u => qubitPauliProj W (κ u)) fun W u z z' =>
    (proj_apply (Algebra.trace (ZMod 2) (ZMod 2)).toAddMonoidHom W (κ u) (κ z) (κ z')).trans (by
      have ha : κ z + κ z' = κ (z + z') := by ext p; exact congrFun (map_add F.binaryCoordinates (z p.1) (z' p.1)).symm p.2
      cases W
      · simp only [ha, hκ, ← Fintype.card_congr κ, kr, ch, rN]
        rw [show (Algebra.trace (ZMod 2) (ZMod 2)).toAddMonoidHom (binTrace F.K (u ⬝ᵥ (z + z'))) = _ from Algebra.trace_self_apply _]
        rfl
      · simp only [κ.apply_eq_iff_eq, kr])
  refine ⟨w, h, fun W => (le_of_eq ?_).trans (hA W), fun W => (le_of_eq ?_).trans (hB W)⟩
  · refine sum_congr rfl fun u _ => ?_
    congr 6
    ext p q; simp [liftedQubitAliceEffect, liftedPauliAliceEffect, Matrix.one_apply]
  · refine sum_congr rfl fun u _ => ?_
    congr 6
    ext p q; simp [liftedQubitBobEffect, liftedPauliBobEffect, Matrix.one_apply]
end

theorem pauli_soundness :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧
      ∀ (P : PauliParams) (epsilon : ℝ), 0 ≤ epsilon →
        ∀ S : PauliStrategy P (fixedFieldModel P.q P.is_admissible_size).K,
          1 - epsilon ≤ S.value (pauliGame P (binaryRepresentation (fixedFieldModel P.q P.is_admissible_size))
              (fixedBinTrace (fixedFieldModel P.q P.is_admissible_size))) →
          ∃ w : ExtractionWitness (R := PauliRegister P (fixedFieldModel P.q P.is_admissible_size).K) S,
            stateError w ≤ deltaQld a b epsilon P.m P.d P.q ∧
            (∀ W : PauliKind,
              rawPauliAliceError P S w (fixedBinTrace (fixedFieldModel P.q P.is_admissible_size)) W ≤ deltaQld a b epsilon P.m P.d P.q) ∧
            ∀ W : PauliKind,
              rawPauliBobError P S w (fixedBinTrace (fixedFieldModel P.q P.is_admissible_size)) W ≤ deltaQld a b epsilon P.m P.d P.q :=
  ⟨10 ^ 12, 1 / 2, by norm_num, by norm_num, by norm_num, fun _ _ hε S hS => qudit_sound _ S hε hS⟩

theorem pauli_soundness_qubit :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧
      ∀ (P : PauliParams) (epsilon : ℝ), 0 ≤ epsilon →
        ∀ S : PauliStrategy P (fixedFieldModel P.q P.is_admissible_size).K,
          1 - epsilon ≤ S.value (pauliGame P (binaryRepresentation (fixedFieldModel P.q P.is_admissible_size))
              (fixedBinTrace (fixedFieldModel P.q P.is_admissible_size))) →
          ∃ w : ExtractionWitness (R := QubitRegister P (fixedFieldModel P.q P.is_admissible_size).basisDim) S,
            stateError w ≤ deltaQld a b epsilon P.m P.d P.q ∧
            (∀ W : PauliKind,
              rawQubitAliceError P S w (fixedFieldModel P.q P.is_admissible_size).binaryCoordinates W ≤ deltaQld a b epsilon P.m P.d P.q) ∧
            ∀ W : PauliKind,
              rawQubitBobError P S w (fixedFieldModel P.q P.is_admissible_size).binaryCoordinates W ≤ deltaQld a b epsilon P.m P.d P.q :=
  ⟨10 ^ 12, 1 / 2, by norm_num, by norm_num, by norm_num, fun _ _ hε S hS => qubit_sound _ S hε hS⟩

end

end MIPStarRE.QPBT.Palomar
