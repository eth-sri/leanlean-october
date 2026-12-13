module

public import PottsDiscontinuity.BetheAnsatz.GapTransfer

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.BetheAnsatz

open Finset Complex Classical Matrix
open Filter Topology Bethe

/-!
# The Bethe ansatz with a spectral parameter

Keep *all* momenta fixed, including a possible zero. Instead of perturbing a
root in the word expansion, vary the common spectral parameter `t`. Weight
the left end of each gap by `exp(i t · length)`, leaving the right end alone.
This preserves the pairwise cancellation at every ML edge; it does not even
change the relative weights of the permutations of a given word. Taking
the limit at zero only requires removing a simple pole, first in each
individual gap and then in the sum of the two constant words.
-/

variable {c t x y : ℝ} {N n : ℕ}

def specL (c t x : ℝ) := z x * scattering (anisotropy c) x t / (z t - z x)

def specM (c t x : ℝ) := -(z t * scattering (anisotropy c) t x) / (z t - z x)

theorem spectral_ml (c : ℝ) (hx : z t ≠ z x) (hy : z t ≠ z y) :
    specM c t x * specL c t y - 1 =
      -(z t * scattering (anisotropy c) t t) * (z y * scattering (anisotropy c) y x) /
        ((z t - z x) * (z t - z y)) := by
  unfold specL specM
  simp_rw [z_mul_scattering]
  field_simp
  ring

theorem ml_ne (hc : 2 < c) (hx : z t ≠ z x) (hy : z t ≠ z y) :
    specM c t x * specL c t y - 1 ≠ 0 := by
  rw [spectral_ml c hx hy]
  have hs := scattering_ne_zero (anisotropy_lt_neg_one hc)
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (z_ne_zero t) (hs t t)))
    (mul_ne_zero (z_ne_zero y) (hs y x))) (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy))

theorem ml_ratio (hc : 2 < c) (hx : z t ≠ z x) (hy : z t ≠ z y) :
    Complex.exp (I * theta (anisotropy c) x y) =
      (specM c t x * specL c t y - 1) / (specM c t y * specL c t x - 1) := by
  rw [exp_I_theta_eq_scattering (anisotropy_lt_neg_one hc), eq_div_iff (ml_ne hc hy hx),
    spectral_ml c hx hy, spectral_ml c hy hx, mul_comm]
  field_simp [z_ne_zero, scattering_ne_zero (anisotropy_lt_neg_one hc)]

private theorem dz : HasDerivAt z I 0 := by
  simpa [z] using! ((hasDerivAt_id' 0).ofReal_comp.const_mul I).cexp

private theorem z_reg (x : ℝ) : ∀ᶠ t in 𝓝[≠] 0, z t ≠ z x := by
  by_cases h : z x = 1
  · rw [h]
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos), self_mem_nhdsWithin] with t ht ht'
    exact z_ne_one ht ht'
  exact (dz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (eventually_ne_nhds (by simpa using Ne.symm h))

private theorem spec_regular (c : ℝ) (hx : z x ≠ 1) :
    Tendsto (fun t => specL c t x) (𝓝[≠] 0) (𝓝 (L c (z x))) ∧
    Tendsto (fun t => specM c t x) (𝓝[≠] 0) (𝓝 (M c (z x))) := by
  have hl := dz.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [z_zero] at hl
  have hd := sub_ne_zero.mpr hx.symm
  unfold specL specM
  simp_rw [z_mul_scattering, anisotropy]
  constructor
  · convert ((tendsto_const_nhds.add (hl.const_mul (z x))).sub tendsto_const_nhds).div
      (hl.sub_const (z x)) hd using 2
    unfold L; push_cast; field_simp; ring
  · convert ((tendsto_const_nhds.add (hl.mul_const (z x))).sub (hl.const_mul _)).neg.div
      (hl.sub_const (z x)) hd using 2
    unfold M; push_cast; field_simp; ring

/-- The same removable singularity gives the geometric gap sum and the
zero-root eigenvalue. -/
private theorem pole (c : ℝ) {g : ℝ → ℂ} {d : ℂ}
    (h : g 0 = 1) (hd : HasDerivAt g (I*d) 0) :
    Tendsto (fun t => specL c t 0 * g t + specM c t 0) (𝓝[≠] 0)
      (𝓝 (2 + c^2 * (d-1))) := by
  have hratio := hd.tendsto_slope_zero.div dz.tendsto_slope_zero I_ne_zero
  have hr : Tendsto (fun t => (g t - 1) / (z t - 1)) (𝓝[≠] 0) (𝓝 d) := by
    rw [mul_div_cancel_left₀ _ I_ne_zero] at hratio
    apply hratio.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [zero_add, h, Pi.div_apply, z_zero, real_smul, ofReal_inv]
    exact mul_div_mul_left _ _ (inv_ne_zero (ofReal_ne_zero.mpr ht))
  have hl := dz.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [z_zero] at hl
  have H := (((hl.const_add 1).sub_const (2 * anisotropy c)).mul hr).add_const
    (2 * (anisotropy c:ℂ))
  have e : (1 + 1 - 2 * anisotropy c) * d + 2 * anisotropy c =
      2 + c^2 * (d-1) := by unfold anisotropy; push_cast; ring
  rw [e] at H
  apply H.congr'
  filter_upwards [z_reg 0] with t ht
  have := sub_ne_zero.mpr ht
  rw [z_zero] at this
  unfold specL specM
  rw [z_mul_scattering, z_mul_scattering, z_zero]
  field_simp
  ring

private theorem dz_mul (d : ℝ) : HasDerivAt (fun t => z (t*d)) (I*d) 0 := by
  simpa [z] using! (((hasDerivAt_id' 0).mul_const d).ofReal_comp.const_mul I).cexp

private theorem gap_limit (c p : ℝ) (hp : p ∈ Set.Ioo (-Real.pi) Real.pi)
    {a b : ℤ} (hab : a < b) :
    Tendsto (fun t => specL c t p * positionPhase p a * z (t * (b - a)) +
      specM c t p * positionPhase p b) (𝓝[≠] 0)
      (𝓝 (∑ u ∈ Icc a b, (if u = a ∨ u = b then (1 : ℂ) else c^2) * positionPhase p u)) := by
  by_cases h : p = 0
  · subst p
    rw [sum_gap_endpoint_weights c 0 hab]
    simp only [positionPhase, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Finset.sum_const, nsmul_eq_mul, Int.card_Ioo]
    convert pole c (by simp) (dz_mul (b - a)) using 2
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  · have hx := z_ne_one hp h
    obtain ⟨hL, hM⟩ := spec_regular c hx
    rw [sum_gap_geometric c p hab hx]
    simpa using ((hL.mul_const (positionPhase p a)).mul
      ((dz_mul (b - a)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).add (hM.mul_const (positionPhase p b))

/-- Endpoint coefficient in a gap with either, both, or neither endpoint forced. -/
def letter (c t p : ℝ) (A B : Prop) [Decidable A] [Decidable B] (b : Bool) : ℂ :=
  if b then (if A then 0 else if B then 1 else specL c t p)
  else (if B then 0 else if A then 1 else specM c t p)

private theorem gap_restricted (c p : ℝ) (hp : p ∈ Set.Ioo (-Real.pi) Real.pi)
    {a b : ℤ} (hab : a < b) (A B : Prop) [Decidable A] [Decidable B] :
    Tendsto (fun t => ∑ i : Bool, letter c t p A B i * positionPhase p (if i then a else b) *
      (if i then z (t * (b - a)) else 1)) (𝓝[≠] 0)
      (𝓝 (∑ u ∈ (Icc a b).filter (fun u => (A → u = b) ∧ (B → u = a)),
        (if u = a ∨ u = b then (1 : ℂ) else c^2) * positionPhase p u)) := by
  simp [Fintype.sum_bool, letter, Bool.false_eq_true, ↓reduceIte, mul_one]
  have hcon : Tendsto (fun t => z (t * (b - a))) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (dz_mul (b - a)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  by_cases hA : A <;> by_cases hB : B
  · have e : (Icc a b).filter (fun u => (A → u = b) ∧ (B → u = a)) = ∅ := by
      ext; simp [hA,hB]; omega
    rw [e]; simp [hA,hB]
  · have e : (Icc a b).filter (fun u => (A → u = b) ∧ (B → u = a)) = {b} := by
      ext; simp [hA,hB]; omega
    rw [e]; simp [hA,hB]
  · have e : (Icc a b).filter (fun u => (A → u = b) ∧ (B → u = a)) = {a} := by
      ext; simp [hA,hB]; omega
    rw [e]; simpa [hA,hB] using hcon.const_mul (positionPhase p a)
  · simpa [hA,hB] using gap_limit c p hp hab
/-- Endpoint phase of a word, in the integer predecessor convention. -/
def wordPhase {N n : ℕ} (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool) : ℂ :=
  ∏ k, positionPhase (p (σ k)) (if w k then cyclicPredecessorPositions N x k else x k)

def modulation (N : ℕ) (x : Fin (n + 1) → ℤ) (w : Fin (n + 1) → Bool) (t : ℝ) : ℂ :=
  ∏ k, if w k then z (t * (x k - cyclicPredecessorPositions N x k)) else 1

def restrictedWordCoefficient (c t : ℝ) (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (w : Fin (n + 1) → Bool) : ℂ :=
  ∏ k, letter c t (p (σ k)) (k ∈ S) ((finRotate (n + 1)).symm k ∈ S) (w k)

private theorem restricted_limit (c : ℝ) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hx : StrictMono x)
    (hspan : x (Fin.last n) - x 0 < N) (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi) :
    Tendsto (fun t => ∑ w : Fin (n + 1) → Bool,
      restrictedWordCoefficient c t p σ S w * wordPhase (N := N) x p σ w * modulation N x w t)
      (𝓝[≠] 0) (𝓝 (restrictedGapSum (N := N) c x p σ S)) := by
  unfold restrictedGapSum
  rw [restricted_gapTuples_eq_pi]
  unfold gapWeight planeWave restrictedWordCoefficient wordPhase modulation
  simp_rw [← Finset.prod_mul_distrib]
  conv =>
    arg 1; ext t
    rw [← Fintype.prod_sum (fun k b =>
      letter c t (p (σ k)) (k ∈ S) ((finRotate (n+1)).symm k ∈ S) b *
        positionPhase (p (σ k)) (if b then cyclicPredecessorPositions N x k else x k) *
        (if b then z (t * (x k - cyclicPredecessorPositions N x k)) else 1))]
  erw [← Finset.prod_univ_sum
    (fun k => (Icc (cyclicPredecessorPositions N x k) (x k)).filter
      (fun u => (k ∈ S → u = x k) ∧
        ((finRotate (n + 1)).symm k ∈ S → u = cyclicPredecessorPositions N x k)))
    (fun k u => (if u = cyclicPredecessorPositions N x k ∨ u = x k
      then (1 : ℂ) else c ^ 2) * positionPhase (p (σ k)) u)]
  apply tendsto_finsetProd
  exact fun k _ => gap_restricted c (p (σ k)) (hp _) (cyclicPredecessorPositions_lt hx hspan k) _ _

/-!
# Collecting the word coefficients

Pair each L coefficient with the preceding M coefficient. The inclusion-exclusion
sum then factors over cyclic edges, giving ML-1, L, M, or 1 on each edge.
-/

/-- Reindex a product of restricted letters into independent cyclic edge factors. -/
theorem cyclic_restricted_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) (w : ι → Bool) (l m : ι → ℂ) (S : Finset ι) :
    (∏ k, if w k then (if k ∈ S then 0 else if e.symm k ∈ S then 1 else l k)
      else (if e.symm k ∈ S then 0 else if k ∈ S then 1 else m k)) =
      ∏ k, if k ∈ S then (if w k then 0 else if w (e k) then 1 else 0)
        else (if w (e k) then l (e k) else 1) * (if w k then 1 else m k) := by
  let f := fun k => if w k then (if e.symm k ∈ S then 1 else l k)
    else (if e.symm k ∈ S then 0 else 1)
  have hlocal : ∀ k, (if w k then (if k ∈ S then 0 else if e.symm k ∈ S then 1 else l k)
      else (if e.symm k ∈ S then 0 else if k ∈ S then 1 else m k)) = f k *
        (fun k => if w k then (if k ∈ S then 0 else 1)
          else (if k ∈ S then 1 else m k)) k := by
    grind
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, ← Equiv.prod_comp e f, ← Finset.prod_mul_distrib]
  grind

/-- Inclusion-exclusion of coordinate products is a product of differences. -/
theorem sum_powerset_product_choice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℂ) :
    (∑ S ∈ univ.powerset, (-1) ^ S.card *
      ∏ k, if k ∈ S then g k else f k) = ∏ k, (f k - g k) := by
  rw [Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_ite]
  have h1 : univ.filter (fun k => k ∈ S) = S := by simp
  have h2 : univ.filter (fun k => k ∉ S) = univ \ S := by ext k; simp
  grind

/-- Source coefficient rσ(w), as a product over cyclic edges.
LL contributes the L at the right endpoint; MM contributes the M at the left. -/
def wordCoefficient {n : ℕ} (c t : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool) : ℂ :=
  ∏ k, if w k then
    (if w (finRotate (n + 1) k) then specL c t (p (σ (finRotate (n + 1) k))) else 1)
  else (if w (finRotate (n + 1) k) then
    specM c t (p (σ k)) * specL c t (p (σ (finRotate (n + 1) k))) - 1
    else specM c t (p (σ k)))

/-- The inclusion-exclusion coefficient equals the explicit cyclic ML/LL/MM product. -/
theorem inclusionWordCoefficient_eq_wordCoefficient {n : ℕ} (c t : ℝ)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool) :
    ∑ S ∈ univ.powerset,
      (-1)^S.card * restrictedWordCoefficient c t p σ S w = wordCoefficient c t p σ w := by
  unfold restrictedWordCoefficient letter
  simp_rw [cyclic_restricted_product]
  rw [sum_powerset_product_choice]
  grind [wordCoefficient]

/-!
# Swapping the two momenta at an ML edge

Only one edge coefficient changes: the two momenta occur nowhere else in rσ(w).
This algebraic identity does not require Bethe equations or division by coefficients.
-/

/-- The factor at one cyclic edge in the explicit word coefficient. -/
def wordEdgeFactor {n : ℕ} (c t : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool) (k : Fin (n + 1)) : ℂ :=
  if w k then
    (if w (finRotate (n + 1) k) then specL c t (p (σ (finRotate (n + 1) k))) else 1)
  else (if w (finRotate (n + 1) k) then
    specM c t (p (σ k)) * specL c t (p (σ (finRotate (n + 1) k))) - 1
    else specM c t (p (σ k)))

/-- Every edge other than the chosen ML edge ignores the two swapped momenta. -/
theorem wordEdgeFactor_swap_of_ne {n : ℕ} (c t : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool)
    {a k : Fin (n + 1)} (ha : w a = false) (hb : w (finRotate (n + 1) a) = true)
    (hk : k ≠ a) :
    wordEdgeFactor c t p (σ * Equiv.swap a (finRotate (n + 1) a)) w k =
      wordEdgeFactor c t p σ w k := by
  have hnext := fun he => hk ((finRotate _).injective he)
  grind [wordEdgeFactor, Equiv.Perm.mul_apply]

/-- Cross-multiplication form of the coefficient ratio at any cyclic ML edge. -/
theorem wordCoefficient_swap_cross {n : ℕ} (c t : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool)
    {a : Fin (n + 1)} (ha : w a = false) (hb : w (finRotate (n + 1) a) = true) :
    wordCoefficient c t p (σ * Equiv.swap a (finRotate (n + 1) a)) w *
        (specM c t (p (σ a)) * specL c t (p (σ (finRotate (n + 1) a))) - 1) =
      wordCoefficient c t p σ w *
        (specM c t (p (σ (finRotate (n + 1) a))) * specL c t (p (σ a)) - 1) := by
  change (∏ k, wordEdgeFactor c t p (σ * Equiv.swap a (finRotate (n + 1) a)) w k) * _ =
    (∏ k, wordEdgeFactor c t p σ w k) * _
  rw [← Finset.mul_prod_erase univ _ (mem_univ a),
    ← Finset.mul_prod_erase univ (wordEdgeFactor c t p σ w) (mem_univ a)]
  have hr : ∏ k ∈ univ.erase a,
      wordEdgeFactor c t p (σ * Equiv.swap a (finRotate (n + 1) a)) w k =
      ∏ k ∈ univ.erase a, wordEdgeFactor c t p σ w k := by
    apply Finset.prod_congr rfl
    intro k hk
    exact wordEdgeFactor_swap_of_ne c t p σ w ha hb (mem_erase.mp hk).1
  rw [hr]
  simp only [wordEdgeFactor, ha, hb, Bool.false_eq_true, ↓reduceIte,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Swapping momenta is equivalent to swapping their two coordinates. -/
theorem planeWave_swap {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℤ) (a b : Fin n) :
    planeWave p (σ * Equiv.swap a b) x = planeWave p σ (fun k => x (Equiv.swap a b k)) := by
  unfold planeWave
  simpa [Equiv.Perm.mul_apply] using Equiv.prod_comp (Equiv.swap a b) (fun k => Complex.exp (I * p (σ k) * x (Equiv.swap a b k)))

/-- At an ordinary ML edge both selected coordinates are the same integer. -/
theorem wordPhase_adjacent_swap {N n : ℕ} (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (w : Fin (n + 1) → Bool) (a : Fin n)
    (ha : w a.castSucc = false) (hb : w a.succ = true) :
    wordPhase (N := N) x p (σ * Equiv.swap a.castSucc a.succ) w =
      wordPhase (N := N) x p σ w := by
  change planeWave p (σ * Equiv.swap a.castSucc a.succ)
    (fun k => if w k then cyclicPredecessorPositions N x k else x k) =
    _
  rw [planeWave_swap]
  congr 1
  aesop

/-!
# Cancellation at ordinary ML edges

The product form of the coefficient identity avoids dividing by word coefficients.
Only the nonzero two-body scattering denominator is divided out.
-/

/-- One term in the amplitude-weighted word expansion. -/
def wordTerm {N n : ℕ} (c t : ℝ) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool) : ℂ :=
  amplitude (anisotropy c) p σ * wordCoefficient c t p σ w * wordPhase (N := N) x p σ w

/-- The two terms paired at an ordinary ML edge are negatives of each other. -/
theorem wordTerm_adjacent_swap {N n : ℕ} {c : ℝ} (hc : 2 < c)
    (x : Fin (n + 1) → ℤ) (p : Fin (n + 1) → ℝ) (hp : ∀ j, z t ≠ z (p j))
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool) (a : Fin n)
    (ha : w a.castSucc = false) (hb : w a.succ = true) :
    wordTerm (N := N) c t x p (σ * Equiv.swap a.castSucc a.succ) w =
      -wordTerm (N := N) c t x p σ w := by
  have hrot : finRotate (n + 1) a.castSucc = a.succ := finRotate_of_lt a.isLt
  have hcross := wordCoefficient_swap_cross c t p σ w ha (hrot.symm ▸ hb)
  rw [hrot] at hcross
  have hden := ml_ne hc (hp (σ a.succ)) (hp (σ a.castSucc))
  unfold wordTerm
  rw [wordPhase_adjacent_swap x p σ w a ha hb,
    amplitude_adjacent_swap (anisotropy_lt_neg_one hc) p σ (by simp),
    ml_ratio hc (hp (σ a.castSucc)) (hp (σ a.succ))]
  apply mul_right_cancel₀ hden
  field_simp
  linear_combination -amplitude (anisotropy c) p σ * wordPhase x p σ w * hcross

/-- Every word with an ordinary ML edge contributes zero after the permutation sum. -/
theorem sum_wordTerm_eq_zero_of_adjacentML {N n : ℕ} {c : ℝ} (hc : 2 < c)
    (x : Fin (n + 1) → ℤ) (p : Fin (n + 1) → ℝ) (hp : ∀ j, z t ≠ z (p j))
    (w : Fin (n + 1) → Bool) (a : Fin n)
    (ha : w a.castSucc = false) (hb : w a.succ = true) :
    ∑ σ, wordTerm (N := N) c t x p σ w = 0 := by
  have h : ∑ σ, wordTerm (N := N) c t x p σ w =
      ∑ σ, wordTerm c t x p (σ * Equiv.swap a.castSucc a.succ) w :=
    (Equiv.sum_comp (Equiv.mulRight (Equiv.swap a.castSucc a.succ)) _).symm
  simp_rw [wordTerm_adjacent_swap hc x p hp _ w a ha hb] at h
  rw [Finset.sum_neg_distrib] at h
  linear_combination (1 / 2) * h

/-!
# Moving a boundary ML edge to an ordinary edge

Rotate both the word and the lifted coordinates. The amplitude and plane-wave
boundary phases cancel by the exact toroidal identity already proved.
-/

/-- Coordinates selected by a word. -/
def wordPositions {n : ℕ} (N : ℕ) (x : Fin (n + 1) → ℤ) (w : Fin (n + 1) → Bool) :
    Fin (n + 1) → ℤ :=
  fun k => if w k then cyclicPredecessorPositions N x k else x k

/-- Rotating the word and coordinates rotates the selected endpoint tuple. -/
theorem wordPositions_rotate {n : ℕ} (N : ℕ) (x : Fin (n + 1) → ℤ)
    (w : Fin (n + 1) → Bool) :
    wordPositions N (cyclicSuccessorPositions N x) (fun k => w (finRotate (n + 1) k)) =
      cyclicSuccessorPositions N (wordPositions N x w) := by
  funext k
  simp only [wordPositions, cyclicPredecessor_successor, cyclicSuccessorPositions]
  by_cases hw : w (finRotate (n + 1) k) = true
  · simp only [hw, ↓reduceIte]
    exact (congrFun (cyclicSuccessor_predecessor N x) k).symm
  · simp_all

/-- The cyclic edge product is unchanged by a simultaneous cyclic reindexing. -/
theorem wordCoefficient_rotate {n : ℕ} (c t : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool) :
    wordCoefficient c t p (σ * finRotate (n + 1)) (fun k => w (finRotate (n + 1) k)) =
      wordCoefficient c t p σ w := Equiv.prod_comp (finRotate (n + 1)) (wordEdgeFactor c t p σ w)

/-- The full word term obeys the toroidal rotation, including its boundary phase. -/
theorem wordTerm_rotate {N n : ℕ} {c : ℝ} (hc : 2 < c)
    (x : Fin (n + 1) → ℤ) (p : Fin (n + 1) → ℝ)
    (hBE : BetheEquations N (anisotropy c) p)
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool) :
    wordTerm (N := N) c t (cyclicSuccessorPositions N x) p (σ * finRotate (n + 1))
      (fun k => w (finRotate (n + 1) k)) = wordTerm (N := N) c t x p σ w := by
  have h := amplitude_planeWave_rotate (anisotropy_lt_neg_one hc) p hBE σ
    (wordPositions N (cyclicSuccessorPositions N x) (fun k => w (finRotate (n + 1) k)))
  rw [wordPositions_rotate, cyclicPredecessor_successor] at h
  unfold wordTerm
  rw [wordCoefficient_rotate]
  change _ * _ * planeWave p (σ * finRotate (n + 1))
      (wordPositions N (cyclicSuccessorPositions N x) (fun k => w (finRotate (n + 1) k))) =
    _ * _ * planeWave p σ (wordPositions N x w)
  rw [wordPositions_rotate]
  linear_combination wordCoefficient c t p σ w * h

/-- The permutation sum of a word equals that of its cyclic rotation. -/
theorem sum_wordTerm_rotate {N n : ℕ} {c : ℝ} (hc : 2 < c)
    (x : Fin (n + 1) → ℤ) (p : Fin (n + 1) → ℝ)
    (hBE : BetheEquations N (anisotropy c) p) (w : Fin (n + 1) → Bool) :
    ∑ σ, wordTerm (N := N) c t (cyclicSuccessorPositions N x) p σ
      (fun k => w (finRotate (n + 1) k)) = ∑ σ, wordTerm (N := N) c t x p σ w := by
  calc
    _ = ∑ σ, wordTerm c t (cyclicSuccessorPositions N x) p
        (σ * finRotate (n + 1)) (fun k => w (finRotate (n + 1) k)) :=
      (Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1))) _).symm
    _ = _ := Finset.sum_congr rfl fun σ _ => wordTerm_rotate hc x p hBE σ w

/-- The boundary ML edge cancels by moving it to the last ordinary edge. -/
theorem sum_wordTerm_eq_zero_of_boundaryML {N n : ℕ} {c : ℝ} (hc : 2 < c)
    (x : Fin (n + 2) → ℤ) (p : Fin (n + 2) → ℝ) (hp : ∀ j, z t ≠ z (p j))
    (hBE : BetheEquations N (anisotropy c) p) (w : Fin (n + 2) → Bool)
    (ha : w (Fin.last (n + 1)) = false) (hb : w 0 = true) :
    ∑ σ, wordTerm (N := N) c t x p σ w = 0 := by
  rw [← sum_wordTerm_rotate hc x p hBE w]
  apply sum_wordTerm_eq_zero_of_adjacentML hc (cyclicSuccessorPositions N x) p hp
    (fun k => w (finRotate (n + 2) k)) (Fin.last n)
  · simpa
  · simpa

/-!
# Every nonconstant word cancels

The finite line either contains an ordinary ML transition, or its end letters
form the boundary ML transition. The latter is moved by toroidal rotation.
-/

/-- A nonconstant Boolean word has an ordinary ML edge or a boundary ML edge. -/
theorem nonconstant_word_has_ML {n : ℕ} (w : Fin (n + 1) → Bool)
    (hL : w ≠ fun _ => true) (hM : w ≠ fun _ => false) :
    (∃ a : Fin n, w a.castSucc = false ∧ w a.succ = true) ∨
      w (Fin.last n) = false ∧ w 0 = true := by
  by_cases he : ∃ a : Fin n, w a.castSucc = false ∧ w a.succ = true
  · exact Or.inl he
  right
  have hm : Antitone (fun k => if w k then 1 else 0) := by
    grind [Fin.antitone_iff_succ_le.mpr]
  have hfirst : w 0 = true := by
    by_contra h
    have h0 := Bool.eq_false_of_not_eq_true h
    apply hM
    funext k
    have hk := hm (Fin.zero_le k)
    aesop
  have hlast : w (Fin.last n) = false := by
    by_contra h
    apply hL
    funext k
    have hk := hm (Fin.le_last k)
    cases hw : w k <;> simp only [hw, Bool.eq_true_of_not_eq_false h, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    omega
  tauto

/-- Companion Lemma `lem:2`, word by word, including the periodic boundary edge. -/
theorem sum_wordTerm_eq_zero_of_nonconstant {N n : ℕ} {c : ℝ} (hc : 2 < c)
    (x : Fin (n + 2) → ℤ) (p : Fin (n + 2) → ℝ) (hp : ∀ j, z t ≠ z (p j))
    (hBE : BetheEquations N (anisotropy c) p) (w : Fin (n + 2) → Bool)
    (hL : w ≠ fun _ => true) (hM : w ≠ fun _ => false) :
    ∑ σ, wordTerm (N := N) c t x p σ w = 0 := by
  rcases nonconstant_word_has_ML w hL hM with ⟨a, ha, hb⟩ | ⟨ha, hb⟩
  · apply sum_wordTerm_eq_zero_of_adjacentML <;> assumption
  · apply sum_wordTerm_eq_zero_of_boundaryML <;> assumption

/-- The all-M coefficient is independent of the permutation. -/
theorem wordCoefficient_false {n : ℕ} (c t : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    wordCoefficient c t p σ (fun _ => false) = ∏ j, specM c t (p j) := Equiv.prod_comp σ (fun j => specM c t (p j))

/-- The all-L coefficient is independent of the permutation. -/
theorem wordCoefficient_true {n : ℕ} (c t : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    wordCoefficient c t p σ (fun _ => true) = ∏ j, specL c t (p j) := Equiv.prod_comp (σ * finRotate (n + 1)) (fun j => specL c t (p j))

/-- The all-M phase is the ordinary plane wave. -/
theorem wordPhase_false {N n : ℕ} (x : Fin (n + 1) → ℤ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    wordPhase (N := N) x p σ (fun _ => false) = planeWave p σ x := rfl

/-- The all-L phase is the plane wave at the lifted predecessor coordinates. -/
theorem wordPhase_true {N n : ℕ} (x : Fin (n + 1) → ℤ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    wordPhase (N := N) x p σ (fun _ => true) =
      planeWave p σ (cyclicPredecessorPositions N x) := rfl

/-- Contribution of the constant M word. -/
theorem sum_wordTerm_false {N n : ℕ} (c t : ℝ) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) :
    ∑ σ, wordTerm (N := N) c t x p σ (fun _ => false) =
      (∏ j, specM c t (p j)) * coordinateWave (anisotropy c) p x := by
  simp [wordTerm, wordCoefficient_false, wordPhase_false, coordinateWave, Finset.mul_sum]
  grind

/-- Contribution of the constant L word, using the toroidal Bethe relation. -/
theorem sum_wordTerm_true {N n : ℕ} {c : ℝ} (hc : 2 < c) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (hBE : BetheEquations N (anisotropy c) p) :
    ∑ σ, wordTerm (N := N) c t x p σ (fun _ => true) =
      (∏ j, specL c t (p j)) * coordinateWave (anisotropy c) p x := by
  rw [coordinateWave_cyclicPredecessor (anisotropy_lt_neg_one hc) p hBE x]
  simp [wordTerm, wordCoefficient_true, wordPhase_true, coordinateWave, Finset.mul_sum]
  grind

private theorem modulation_true (N : ℕ) (x : Fin (n+1) → ℤ) (t : ℝ) :
    modulation N x (fun _ => true) t = z (t * N) := by
  have h : ∑ k, ((x k:ℝ) - cyclicPredecessorPositions N x k) = N := by
    rw [sum_sub_distrib, Fin.sum_univ_succ (fun k => (cyclicPredecessorPositions N x k:ℝ)),
      Fin.sum_univ_castSucc]
    simp; ring
  simp only [modulation, ↓reduceIte, z, ← Complex.exp_sum, ← Finset.mul_sum]
  rw [← h]
  simp only [Complex.ofReal_sum, Finset.mul_sum]

open SixVertex

private theorem expansion (c : ℝ) (x : Fin (n+1) → ℤ)
    (hx : StrictMono x) (hspan : x (Fin.last n) - x 0 < N)
    (p : Fin (n+1) → ℝ) (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi)
    (σ : Equiv.Perm (Fin (n+1))) :
    Tendsto (fun t => ∑ w, wordTerm (N := N) c t x p σ w * modulation N x w t) (𝓝[≠] 0)
      (𝓝 (amplitude (anisotropy c) p σ * cyclicGapSum c N x p σ)) := by
  rw [gap_ie c x p σ hx hspan]
  have h := (tendsto_finsetSum univ.powerset (fun S _ =>
    (restricted_limit c x p σ S hx hspan hp).const_mul ((-1)^S.card))).const_mul
      (amplitude (anisotropy c) p σ)
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [wordTerm, ← inclusionWordCoefficient_eq_wordCoefficient, Finset.mul_sum, sum_mul, sum_mul]
  apply sum_congr rfl
  intros; ring

/-- The two constant words give a single eigenvalue function of the spectral parameter. -/
def specValue (N : ℕ) (c : ℝ) (p : Fin n → ℝ) (t : ℝ) : ℂ :=
  (∏ j, specL c t (p j)) * z (t * N) + ∏ j, specM c t (p j)

private theorem action_limit (hc : 2 < c) (x : Fin (n+1) → ℤ)
    (hx : StrictMono x) (hspan : x (Fin.last n) - x 0 < N)
    (p : Fin (n+1) → ℝ) (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi)
    (hBE : BetheEquations N (anisotropy c) p) :
    Tendsto (fun t => specValue N c p t * coordinateWave (anisotropy c) p x) (𝓝[≠] 0)
      (𝓝 (∑ σ, amplitude (anisotropy c) p σ * cyclicGapSum c N x p σ)) := by
  apply (tendsto_finsetSum univ fun σ _ => expansion c x hx hspan p hp σ).congr'
  have hreg : ∀ᶠ t in 𝓝[≠] 0, ∀ j, z t ≠ z (p j) := eventually_all.mpr fun j => z_reg _
  filter_upwards [hreg] with t ht
  rw [sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_subset (show {(fun _ => true), (fun _ => false)} ⊆ univ by simp)]
  · rw [sum_pair (by intro he; have := congrFun he 0; contradiction),
      sum_wordTerm_true hc x p hBE, sum_wordTerm_false, modulation_true]
    have hf : modulation N x (fun _ => false) t = 1 := by simp [modulation]
    rw [hf]; unfold specValue; ring
  · intro w _ hw
    simp [mem_insert, mem_singleton, not_or] at hw
    cases n with
    | zero =>
      have e : ∀ i, w i = w 0 := fun i => congrArg w (Fin.ext (by omega))
      cases h : w 0
      · exact (hw.2 (funext (e · |>.trans h))).elim
      · exact (hw.1 (funext (e · |>.trans h))).elim
    | succ n => rw [sum_wordTerm_eq_zero_of_nonconstant hc x p ht hBE w hw.1 hw.2, zero_mul]

private theorem regular_value (N : ℕ) (c : ℝ) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi) (h : ∀ j, p j ≠ 0) :
    Tendsto (specValue N c p) (𝓝[≠] 0) (𝓝 (eigenvalueRegular c p)) := by
  have hl (j) := spec_regular c (z_ne_one (hp j) (h j))
  simpa [eigenvalueRegular] using! ((tendsto_finsetProd univ fun j _ => (hl j).1).mul
    ((dz_mul N).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).add
    (tendsto_finsetProd univ fun j _ => (hl j).2)

private theorem spectral_ratio (hc : 2 < c) (p : Fin n → ℝ) (s : Finset (Fin n)) (t : ℝ) :
    ∏ j ∈ s, specL c t (p j) =
      (-1)^s.card * z (∑ j ∈ s, theta (anisotropy c) t (p j)) * ∏ j ∈ s, specM c t (p j) := by
  have h (y) : specL c t y = (-1) * z (theta (anisotropy c) t y) * specM c t y := by
    rw [specL, specM, show z (theta (anisotropy c) t y) = Complex.exp (I * theta (anisotropy c) t y) from rfl, exp_I_theta_eq_scattering (anisotropy_lt_neg_one hc)]
    field_simp [z_ne_zero, scattering_ne_zero (anisotropy_lt_neg_one hc)]
  simp_rw [h, prod_mul_distrib, prod_const]
  simp [z, ofReal_sum, mul_sum, Complex.exp_sum]

/-- The pole of the product is isolated in the single factor at the zero root.
The phase multiplying it is one at `t = 0` by the Bethe equation at that root. -/
private theorem zero_value (hc : 2 < c) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi) (hinj : Function.Injective p)
    (l : Fin n) (hl : p l = 0) (hBE : BetheEquations N (anisotropy c) p) :
    Tendsto (specValue N c p) (𝓝[≠] 0) (𝓝 (eigenvalueZero N c p l)) := by
  let s := univ.erase l
  let f (t : ℝ) := t*N + ∑ j ∈ s, theta (anisotropy c) t (p j)
  let d := N + ∑ j ∈ s, deriv (fun t => theta (anisotropy c) t (p j)) 0
  let g (t : ℝ) := (-1)^s.card * z (f t)
  have h0 : g 0 = 1 := by
    have h := congrArg Inv.inv (hBE l)
    rw [← add_sum_erase univ (fun j => theta (anisotropy c) (p l) (p j)) (mem_univ l),
      theta_self] at h
    simpa [g, f, s, z, hl, Complex.exp_neg, mul_comm, ← inv_pow] using h.symm
  have hf : HasDerivAt f d 0 := by
    have h : HasDerivAt (fun t : ℝ => t*N) N 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const N
    exact h.add (HasDerivAt.fun_sum fun j _ =>
      (analyticAt_theta_left (anisotropy_lt_neg_one hc) 0 (p j)).differentiableAt.hasDerivAt)
  have hg : HasDerivAt g (I * d) 0 := by
    have h := ((hf.ofReal_comp.const_mul I).cexp).const_mul ((-1)^s.card)
    rw [← mul_assoc, show (-1)^s.card * Complex.exp (I * f 0) = 1 from h0, one_mul] at h
    exact h
  have hM : Tendsto (fun t => ∏ j ∈ s, specM c t (p j)) (𝓝[≠] 0)
      (𝓝 (∏ j ∈ s, M c (z (p j)))) := by
    apply tendsto_finsetProd
    intro j hj
    exact (spec_regular c (z_ne_one (hp j) (fun h => (mem_erase.mp hj).1 (hinj (h.trans hl.symm))))).2
  convert (pole c h0 hg).mul hM using 2
  · rename_i t
    rw [specValue, ← mul_prod_erase univ _ (mem_univ l),
      ← mul_prod_erase univ (fun j => specM c t (p j)) (mem_univ l), hl, spectral_ratio hc]
    have he : z (f t) = z (t*N) * z (∑ j ∈ s, theta (anisotropy c) t (p j)) := by
      simp [f,z,ofReal_add,mul_add,Complex.exp_add]
    dsimp [g]; rw [he]; dsimp [s]; ring
  · have e (j) := (analyticAt_theta_left (anisotropy_lt_neg_one hc) 0
      (p j)).differentiableAt.hasDerivAt.ofReal_comp.deriv
    dsimp [eigenvalueZero, d, s]
    push_cast
    simp_rw [e]
    ring

private theorem eigenvector (hc : 2 < c) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi) (hBE : BetheEquations N (anisotropy c) p)
    {v : ℂ} (h : Tendsto (specValue N c p) (𝓝[≠] 0) (𝓝 v)) :
    (transferBlock N c n).map (algebraMap ℝ ℂ) *ᵥ blockWave (anisotropy c) p =
      v • blockWave (anisotropy c) p := by
  funext x
  cases n with
  | succ n =>
    rw [block_gap_sum c (anisotropy_lt_neg_one hc) p hBE x]
    exact tendsto_nhds_unique (action_limit hc (positions x) (positions_strictMono x)
      (positions_span_lt x) p hp hBE) (h.mul_const _)
  | zero =>
    have he (y : State N 0) : y = x := by
      apply Subtype.ext
      rw [card_eq_zero.mp x.property, card_eq_zero.mp y.property]
    simp [Matrix.mulVec, dotProduct]
    rw [sum_eq_single x]
    · norm_num [tendsto_nhds_unique h (regular_value N c p hp (fun j => j.elim0)), eigenvalueRegular]
    · exact fun y _ hy => (hy (he y)).elim
    · simp

/-- Theorem 3.1 on the particle block, when all momenta are nonzero. -/
theorem bethe_regular (hc : 2 < c) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi) (hBE : BetheEquations N (anisotropy c) p)
    (h : ∀ j, p j ≠ 0) :
    (transferBlock N c n).map (algebraMap ℝ ℂ) *ᵥ blockWave (anisotropy c) p =
      eigenvalueRegular c p • blockWave (anisotropy c) p :=
  eigenvector hc p hp hBE (regular_value N c p hp h)

/-- Theorem 3.1 on the particle block, including the derivative correction. -/
theorem bethe_zero (hc : 2 < c) (p : Fin n → ℝ)
    (hp : ∀ j, p j ∈ Set.Ioo (-Real.pi) Real.pi) (hBE : BetheEquations N (anisotropy c) p)
    (hinj : Function.Injective p) (l : Fin n) (hl : p l = 0) :
    (transferBlock N c n).map (algebraMap ℝ ℂ) *ᵥ blockWave (anisotropy c) p =
      eigenvalueZero N c p l • blockWave (anisotropy c) p :=
  eigenvector hc p hp hBE (zero_value hc p hp hinj l hl hBE)

end PottsDiscontinuity.BetheAnsatz
