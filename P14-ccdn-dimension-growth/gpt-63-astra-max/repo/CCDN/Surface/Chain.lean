/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Surface.Smooth
public import CCDN.Surface.CurveComponents
import CCDN.Determinant.SmoothAffineResidueClasses
import CCDN.Hilbert.FilteredComponentDegreeBudget
import CCDN.Hypersurface.IntegerHyperplaneSlices
import CCDN.Plane.Bezout
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount

/-! # Counting by recursive section

For points smooth at all primes still in `R`, take an auxiliary with the
congruences at the primes already removed. Count proper intersections
immediately. Only components contained in this auxiliary survive to the
next step. At the last step even their *total* degree is smaller than
the cutoff defining a large curve. -/

@[expose] public section
namespace CCDN.Surface
noncomputable section
open MvPolynomial Real Finset

abbrev Curve := Ideal (CoordinatePolynomial 3)
abbrev rat (f : Equation) := map (Int.castRingHom ℚ) f

lemma pieces {ι α : Type*} (T : Finset α) (W : Finset ι) (P : ι → α → Prop)
    (h : ∀ x ∈ T, ∃ r ∈ W, P r x)
    {C : ℝ} (hc : ∀ r ∈ W, ∀ t : Finset α, (∀ x ∈ t, x ∈ T ∧ P r x) → (t.card : ℝ) ≤ C) :
    (T.card : ℝ) ≤ W.card * C := by
  classical
  let V r := T.filter (P r)
  have hl : T ⊆ W.biUnion V := fun x hx => by
    obtain ⟨r,hr,he⟩ := h x hx
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hx,he⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hl).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun r hr => hc r hr (V r) fun _ hx => mem_filter.mp hx

variable {f : Equation} {U B E D K : ℝ} {δ : Curve → ℕ}

private lemma split_section (S : Finset Curve) (hS : ∀ I ∈ S, IsSurfaceCurve (rat f) I (δ I))
    (T : Finset (IntPoint 3)) (ht : ∀ x ∈ T, ∃ I ∈ S, rationalPoint x ∈ idealZeroLocus I)
    (g : Equation) (hg : ∀ x ∈ T, InBox x B ∧ eval x g = 0) :
    ∃ S' ⊆ S, (∀ I ∈ S', rat g ∈ I) ∧ ∃ T' ⊆ T,
      (∀ x ∈ T', ∃ I ∈ S', rationalPoint x ∈ idealZeroLocus I) ∧
      T.card ≤ (∑ I ∈ S, δ I) * g.totalDegree + T'.card := by
  classical
  let S' := S.filter fun I => rat g ∈ I
  let T' := T.filter fun x => ∃ I ∈ S', rationalPoint x ∈ idealZeroLocus I
  let A I := integralPoints (idealZeroLocus I ∩ zeroLocus (rat g)) B
  let V := S.filter fun I => rat g ∉ I
  refine ⟨S',filter_subset ..,fun _ h => (mem_filter.mp h).2,T',filter_subset ..,
    fun _ hx => (mem_filter.mp hx).2,?_⟩
  have hcover : T ⊆ V.biUnion A ∪ T' := by
    intro x hx
    obtain ⟨I,hI,hi⟩ := ht x hx
    by_cases he : rat g ∈ I
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,I,mem_filter.mpr ⟨hI,he⟩,hi⟩)
    have hz := mem_integralPoints.mp (mem_integer_zeros.mpr (hg x hx))
    exact mem_union_left _ (mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨hI,he⟩,
      mem_integralPoints.mpr ⟨hz.1,hi,hz.2⟩⟩)
  have ha (I) (hi : I ∈ V) : (A I).card ≤ δ I * g.totalDegree := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have := (hS I hi).isPrime
    simpa [A,count,rat,rational_map_totalDegree] using count_curve_section_le I (hS I hi).degree (rat g) he B
  refine (card_le_card hcover).trans ((card_union_le ..).trans (Nat.add_le_add_right
    (card_biUnion_le.trans ((sum_le_sum ha).trans ?_)) _))
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset (filter_subset ..))

private lemma next_cost (hU : 1 ≤ U) (hK : 1 ≤ K)
    (hc : 16*E^2*(16*D^2+1) ≤ K) (k : ℕ) :
    16 * (E*U)^2 * (16 * (D * U^(k+1+1)) * (D * U^(k+1)) + K^k * U^(2*k+3)) ≤
      K^(k+1) * U^(2*(k+1)+3) := by
  calc
    _ = 16*E^2*(16*D^2+K^k)*U^(2*(k+1)+3) := by ring
    _ ≤ 16*E^2*(16*D^2+1)*K^k*U^(2*(k+1)+3) := by
      rw [mul_assoc (16*E^2) _ (K^k)]
      gcongr
      nlinarith [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr (one_le_pow₀ hK (n := k)))]
    _ ≤ _ := by rw [pow_succ' K]; gcongr


private lemma local_section (hir : Irreducible (rat f)) (htop : HasAbsIrreducibleTopForm f)
    (hd : 0 < f.totalDegree) (hB : 1 ≤ B) (hU : 1 ≤ U) (P : Finset ℕ) (a : ℕ → IntPoint 3)
    (hp : ∀ p ∈ P, p.Prime) (ha : ∀ p ∈ P,
      eval₂ (Int.castRingHom (ZMod p)) (fun i => (a p i : ZMod p)) f = 0 ∧ Smooth f (a p) p)
    (k : ℕ) (hm : log B ≤ degreeRoot 1 f.totalDegree * (logMod P + k * log U) ∨ Tall f B)
    (hc : degreeAllowance 1 f.totalDegree (1+log B+logMod P) ≤ D*U) :
    ∃ g, ¬ f ∣ g ∧ (g.totalDegree : ℝ) ≤ D * U^(k+1) ∧
      ∀ x ∈ affineCongruencePoints f B P a, eval x g = 0 := by
  have hq := logMod_nonneg P
  have hb := log_nonneg hB
  let L := 1+log B+logMod P
  have hl : 1 ≤ L := by unfold L; linarith
  have hl' : L ≤ L * U^k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU)
  have hD := (degreeRoot_bounds 1 hd).1
  have hsize : log B + logMod P ≤ degreeRoot 1 f.totalDegree * (L * U^k) :=
    le_trans (by unfold L at hl' ⊢; linarith : _ ≤ L * U^k)
      (le_mul_of_one_le_left (by positivity) hD)
  obtain ⟨g,hg,hdeg,hz⟩ := affine_congruence_auxiliary f hir hd hB (K := 1)
    (.inr ⟨rfl,.inl htop⟩) P a hp (fun p h => (ha p h).1) (fun p h => (ha p h).2)
    (hl.trans hl') hsize (hm.imp_left (fun h => by
      rw [log_one,log_mul (by positivity) (by positivity),log_pow]
      have he := log_le_log (by positivity : 0 < 1+logMod P) (show _ ≤ L by unfold L; linarith)
      linarith only [h,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ degreeRoot 1 f.totalDegree)]))
  refine ⟨g,hg,hdeg.trans ?_,hz⟩
  rw [degreeAllowance, ← mul_assoc, pow_succ', ← mul_assoc]
  gcongr

/-- The budget on surviving components is renewed at every step. In
particular, it doesn't matter how the original section was chosen. -/
lemma chain (hir : Irreducible (rat f)) (htop : HasAbsIrreducibleTopForm f)
    (hprim : PrimitiveIntegerPolynomial f) (hd : 0 < f.totalDegree) (hd' : f.totalDegree ≤ 16)
    (hB : 1 ≤ B) (hU : 1 ≤ U) (hD : 0 ≤ D) (hK : 1 ≤ K) (hE : 1 ≤ E)
    (hc : 16*E^2*(16*D^2+1) ≤ K)
    (R : Finset ℕ) (hr : ∀ p ∈ R, p.Prime ∧ U ≤ p ∧ (p : ℝ) ≤ E*U)
    (P : Finset ℕ) (a : ℕ → IntPoint 3) (hdj : Disjoint P R)
    (hp : ∀ p ∈ P, p.Prime) (ha : ∀ p ∈ P,
      eval₂ (Int.castRingHom (ZMod p)) (fun i => (a p i : ZMod p)) f = 0 ∧ Smooth f (a p) p)
    (hm : log B ≤ degreeRoot 1 f.totalDegree * (logMod P + R.card * log U) ∨ Tall f B)
    (hs : degreeAllowance 1 f.totalDegree (1+log B+logMod P+R.card*(E*U)) ≤ D*U)
    (S : Finset Curve) (hS : ∀ I ∈ S, IsSurfaceCurve (rat f) I (δ I) ∧ 16*D*U < δ I)
    (T : Finset (IntPoint 3)) (ht : ∀ x ∈ T, x ∈ affineCongruencePoints f B P a ∧
      (∀ p ∈ R, Smooth f x p) ∧ ∃ I ∈ S, rationalPoint x ∈ idealZeroLocus I) :
    (T.card : ℝ) ≤ (↑(∑ I ∈ S, δ I) : ℝ) * (D * U^(R.card+1)) + K^R.card * U^(2*R.card+3) := by
  classical
  have hdR : (f.totalDegree : ℝ) ≤ 16 := by exact_mod_cast hd'
  have hA := auxiliaryConstant_pos 1
  induction R using Finset.strongInductionOn generalizing P a S T with
  | _ R ih =>
  obtain ⟨g,hg,hdeg,hz⟩ := local_section hir htop hd hB hU P a hp ha R.card hm
    ((by unfold degreeAllowance; refine mul_le_mul_of_nonneg_left ?_ (by positivity); exact le_add_of_nonneg_right (by positivity) :
      degreeAllowance 1 f.totalDegree (1+log B+logMod P) ≤ _).trans hs)
  obtain ⟨S',hss,hg',T',htt,ht',hn⟩ := split_section (δ := δ) S (fun I h => (hS I h).1)
    T (fun x h => (ht x h).2.2) g (B := B) (fun x h =>
      ⟨(mem_affineCongruencePoints.mp (ht x h).1).1,hz x (ht x h).1⟩)
  have hb : (↑(∑ I ∈ S', δ I) : ℝ) ≤ 16 * (D * U^(R.card+1)) := by
    have hb := surface_prime_curve_degree_sum_le _ (rat g) hir (mt hprim.rational_map_dvd_iff.mp hg)
      S' δ (fun I h => ⟨(hS I (hss h)).1,hg' I h⟩)
    rw [rat,rat,rational_map_totalDegree,rational_map_totalDegree] at hb
    exact (Nat.cast_le.mpr hb).trans (by rw [Nat.cast_mul]; gcongr)
  apply (Nat.cast_le.mpr hn).trans
  rw [Nat.cast_add,Nat.cast_mul]
  refine add_le_add (by gcongr) ?_
  rcases R.eq_empty_or_nonempty with rfl|⟨p,hpR⟩
  · have ht0 : T' = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
      obtain ⟨I,hI,_⟩ := ht' x hx
      have h := (Nat.cast_le (α := ℝ)).mpr (single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) hI)
      simp only [card_empty,zero_add,pow_one] at hb
      linarith [(hS I (hss hI)).2])
    rw [ht0,card_empty,Nat.cast_zero]; positivity
  let Q := R.erase p
  have hq : Q.card + 1 = R.card := card_erase_add_one hpR
  obtain ⟨hprime,hlo,hhi⟩ := hr p hpR
  have hnp : p ∉ P := fun h => disjoint_left.mp hdj h hpR
  let : Fact p.Prime := ⟨hprime⟩
  have hres : (Fintype.card (SmoothAffineResidue f p) : ℝ) ≤ 16 * (E*U)^2 := by
    apply (Nat.cast_le.mpr (smoothAffineResidue_card_le (p := p) f)).trans
    push_cast
    gcongr
  rw [← hq] at hb ⊢
  apply le_trans _ (next_cost hU hK hc Q.card)
  refine le_trans (pieces T' (univ : Finset (SmoothAffineResidue f p))
    (fun r x => (fun i => (x i : ZMod p)) = r.val) ?_ ?_) (mul_le_mul_of_nonneg_right
      (by rw [card_univ]; exact hres) (by positivity))
  · intro x hx
    obtain ⟨hf,hsx,_⟩ := ht x (htt hx)
    refine ⟨⟨_,?_,hsx p hpR⟩,mem_univ _,rfl⟩
    rw [← eval_map]
    change eval (Int.castRingHom (ZMod p) ∘ x) _ = _
    rw [← map_eval,(mem_affineCongruencePoints.mp hf).2.1,map_zero]
  intro r _ t ht''
  let a' := Function.update a p (fun j => (r.val j).val)
  have he (q) (hq : q ∈ P) : a' q = a q :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have hm' : log B ≤ degreeRoot 1 f.totalDegree * (logMod (insert p P) + Q.card * log U) ∨
      Tall f B := by
    refine hm.imp_left (fun h => h.trans ?_)
    unfold logMod; rw [sum_insert hnp,← hq,Nat.cast_add,Nat.cast_one]
    refine mul_le_mul_of_nonneg_left ?_ (by have := (degreeRoot_bounds 1 hd).1; positivity)
    linarith [log_le_log (by positivity) hlo]
  have hs' : degreeAllowance 1 f.totalDegree (1+log B+logMod (insert p P)+Q.card*(E*U)) ≤ D*U := by
    apply le_trans _ hs
    unfold degreeAllowance logMod
    rw [sum_insert hnp,← hq,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [log_le_self (show (0:ℝ) ≤ p by positivity)]
  refine (ih Q (erase_ssubset hpR) (fun q h => hr q (mem_erase.mp h).2) (insert p P) a'
    (disjoint_insert_left.mpr ⟨notMem_erase _ _,hdj.mono_right (erase_subset ..)⟩)
    (by simpa [hprime] using hp) ?_ hm' hs' S' (fun I h => hS I (hss h)) t ?_).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hb (by positivity)) _)
  · intro q h
    rcases mem_insert.mp h with rfl|h
    · simpa [Smooth,a'] using r.property
    rw [he q h]
    exact ha q h
  intro x hx
  obtain ⟨hxt,hrx⟩ := ht'' x hx
  obtain ⟨hf,hsx,_⟩ := ht x (htt hxt)
  obtain ⟨hxB,hxf,hcong⟩ := mem_affineCongruencePoints.mp hf
  refine ⟨mem_affineCongruencePoints.mpr ⟨hxB,hxf,?_⟩,
    fun q h => hsx q (mem_erase.mp h).2,ht' x hxt⟩
  intro q h j
  rcases mem_insert.mp h with rfl|h
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simp [a',congrFun hrx j]
  rw [he q h]; exact hcong q h j

end
end CCDN.Surface
