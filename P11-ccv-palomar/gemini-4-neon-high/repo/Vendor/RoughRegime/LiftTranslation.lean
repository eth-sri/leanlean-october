module

public import RoughRegime.Upper

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace RoughRegime.UpperCovariance

def kernelSum {Ω : Type*} {n p r : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) : ℝ :=
  ∑ e : Fin r ↪ Fin n, H fun i => X (e i) ω

def kernelStatistic {Ω : Type*} {n p r : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) : ℝ :=
  ((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * kernelSum H X ω

def centeredKernelExpansion {Ω : Type*} {n p R : ℕ} (c : ℝ)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ (fun _ : Fin (r.val + 1) => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) : ℝ :=
  c + ∑ r : Fin R, kernelStatistic (H r) X ω

def centeredDerivativeLift {Ω : Type*} {n p : ℕ} (R : ℕ)
    (F : MvPolynomial (Fin p) ℝ) (m : Fin p → ℝ)
    (Y : Fin n → Ω → Fin p → ℝ) : Ω → ℝ :=
  centeredKernelExpansion (MvPolynomial.eval m F)
    (fun r : Fin R => iteratedFDeriv ℝ (r.val + 1) (fun x => MvPolynomial.eval x F) m) Y

end RoughRegime.UpperCovariance

namespace RoughRegime.LiftTranslation
set_option maxHeartbeats 800000

lemma sum_embedding_restriction {A B : Type*} [Fintype A] [Fintype B]
    (n : ℕ) (f : (A ↪ Fin n) → ℝ) :
    (∑ e : A ⊕ B ↪ Fin n, f (Function.Embedding.inl.trans e)) =
      ((n - Fintype.card A).descFactorial (Fintype.card B) : ℝ) *
        ∑ e : A ↪ Fin n, f e := by
  classical
  let E := Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted (α := A) (β := B) (γ := Fin n)
  calc
    _ = ∑ u : Σ e : A ↪ Fin n, B ↪ ↥(Set.range e)ᶜ, f u.1 := E.sum_comp fun u => f u.1
    _ = ∑ e : A ↪ Fin n, ((n - Fintype.card A).descFactorial (Fintype.card B) : ℝ) * f e := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq]
      rw [show Fintype.card ↥(Set.range e)ᶜ = n - Fintype.card A by
        change Fintype.card {j : Fin n // ¬j ∈ Set.range e} = _
        rw [Fintype.card_subtype_compl, ← Fintype.card_congr e.toEquivRange, Fintype.card_fin]]
    _ = _ := (Finset.mul_sum _ _ _).symm

lemma normalized_embedding_subtype_restriction {A : Type*} [Fintype A]
    (n : ℕ) (hn : Fintype.card A ≤ n) (S : Finset A) (f : (↥S ↪ Fin n) → ℝ) :
    (n.descFactorial (Fintype.card A) : ℝ)⁻¹ *
        (∑ e : A ↪ Fin n, f ((Function.Embedding.subtype (fun i => i ∈ S)).trans e)) =
      (n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, f e := by
  classical
  let E : (↥S ⊕ ↥((S : Set A)ᶜ) ↪ Fin n) ≃ (A ↪ Fin n) :=
    Equiv.embeddingCongr (Equiv.Set.sumCompl (S : Set A)) (Equiv.refl (Fin n))
  have hsum : (∑ e : A ↪ Fin n, f ((Function.Embedding.subtype (fun i => i ∈ S)).trans e)) =
      ((n - S.card).descFactorial (Fintype.card A - S.card) : ℝ) * ∑ e : ↥S ↪ Fin n, f e := by
    rw [← E.sum_comp]
    have hcongr : ∀ e : ↥S ⊕ ↥((S : Set A)ᶜ) ↪ Fin n,
        (Function.Embedding.subtype (fun i => i ∈ S)).trans (E e) = Function.Embedding.inl.trans e := fun e =>
      Function.Embedding.ext fun i => by
        change e ((Equiv.Set.sumCompl (S : Set A)).symm (i : A)) = e (Sum.inl i)
        rw [Equiv.Set.sumCompl_symm_apply_of_mem i.property]; rfl
    simp_rw [hcongr, sum_embedding_restriction]
    rw [show Fintype.card ↥((S : Set A)ᶜ) = Fintype.card A - S.card by
      change Fintype.card {i : A // ¬i ∈ S} = _; rw [Fintype.card_subtype_compl]; simp]
    simp
  rw [hsum, ← mul_assoc]
  have hq : (n.descFactorial (Fintype.card A) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  have hr : (n.descFactorial S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (S.card_le_univ.trans hn)).ne'
  have hprod : ((n - S.card).descFactorial (Fintype.card A - S.card) : ℝ) *
      (n.descFactorial S.card : ℝ) = n.descFactorial (Fintype.card A) := by
    exact_mod_cast Nat.descFactorial_mul_descFactorial S.card_le_univ
  rw [show (n.descFactorial (Fintype.card A) : ℝ)⁻¹ *
      ((n - S.card).descFactorial (Fintype.card A - S.card) : ℝ) =
      (n.descFactorial S.card : ℝ)⁻¹ by field_simp; exact hprod]

lemma range_embedding_of_subset_equiv {A B : Type*} [Fintype A] [Fintype B]
    (S : Finset B) (a : A ≃ ↥S) :
    Set.range (a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))) = S := by
  ext j; exact ⟨fun ⟨i, hi⟩ => hi ▸ (a i).property,
    fun hj => let ⟨i, hi⟩ := a.surjective ⟨j, hj⟩; ⟨i, congrArg Subtype.val hi⟩⟩

lemma sum_embeddings_by_range {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : (A ↪ B) → ℝ) :
    (∑ e : A ↪ B, f e) =
      ∑ S : Finset B, ∑ a : A ≃ ↥S,
        f (a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))) := by
  classical
  let g : (Σ S : Finset B, A ≃ ↥S) → (A ↪ B) :=
    fun u => u.2.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ u.1))
  have hg : Function.Bijective g :=
    ⟨fun ⟨S, a⟩ ⟨T, b⟩ h => by
      have hST : S = T := Finset.coe_injective <| by
        rw [← range_embedding_of_subset_equiv S a, ← range_embedding_of_subset_equiv T b]
        exact congrArg (fun e : A ↪ B => Set.range (e : A → B)) h
      subst T
      have hab : a = b := Equiv.ext fun i => Subtype.ext (congrArg (fun e : A ↪ B => e i) h)
      subst b; rfl,
    fun e =>
      let S := Finset.univ.map e
      ⟨⟨S, e.toEquivRange.trans (Set.equivOfEq (by ext j; simp [S]))⟩,
        Function.Embedding.ext fun _ => rfl⟩⟩
  rw [← (Equiv.ofBijective g hg).sum_comp f, Fintype.sum_sigma]; rfl

lemma normalized_monomial_derivative_sample_sum {n p q r : ℕ} (σ : Fin q → Fin p)
    (m : Fin p → ℝ) (Y : Fin n → Fin p → ℝ) (hrn : r ≤ n) :
    (((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
      iteratedFDeriv ℝ r (PolynomialDerivatives.monomial σ) m fun i => Y (e i)) =
      ∑ S : Finset (Fin q), if S.card = r then
        (∏ j ∈ Sᶜ, m (σ j)) *
          ((n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) (σ i))
        else 0 := by
  classical
  simp_rw [PolynomialDerivatives.monomial_iteratedFDeriv]
  rw [Finset.sum_comm, sum_embeddings_by_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hsamp (a : Fin r ≃ ↥S) :
      (∑ e : Fin r ↪ Fin n,
        ∏ j : Fin q, if h : j ∈ Set.range
            (a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))) then
          Y (e ((a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))).toEquivRange.symm
            ⟨j, h⟩)) (σ j) else m (σ j)) =
        (∏ j ∈ Sᶜ, m (σ j)) * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) (σ i) := by
    let b : Fin r ↪ Fin q := a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))
    have hb := range_embedding_of_subset_equiv S a
    have hterm (e : Fin r ↪ Fin n) :
        (∏ j : Fin q, if h : j ∈ Set.range b then Y (e (b.toEquivRange.symm ⟨j, h⟩)) (σ j) else m (σ j)) =
          (∏ i : Fin r, Y (e i) (σ (a i))) * ∏ j ∈ Sᶜ, m (σ j) := by
      let f : Fin q → ℝ := fun j => if h : j ∈ Set.range b then Y (e (b.toEquivRange.symm ⟨j, h⟩)) (σ j) else m (σ j)
      change (∏ j : Fin q, f j) = _
      rw [← Finset.prod_mul_prod_compl S f]
      congr 1
      · rw [← Finset.prod_coe_sort S f, ← a.prod_comp (fun j : ↥S => f j)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : (a i : Fin q) ∈ Set.range b := ⟨i, rfl⟩
        simp only [f, dite_eq_left hi]
        change Y (e (b.toEquivRange.symm ⟨b i, _⟩)) (σ (a i)) = _; simp
      · refine Finset.prod_congr rfl fun j hj => dite_eq_right (by rw [hb]; simpa using Finset.mem_compl.mp hj)
    change (∑ e : Fin r ↪ Fin n, ∏ j : Fin q,
      if h : j ∈ Set.range b then Y (e (b.toEquivRange.symm ⟨j, h⟩)) (σ j) else m (σ j)) = _
    simp_rw [hterm, ← Finset.sum_mul]
    rw [mul_comm]; congr 1
    let E : (Fin r ↪ Fin n) ≃ (↥S ↪ Fin n) := Equiv.embeddingCongr a (Equiv.refl (Fin n))
    rw [← E.sum_comp fun e : ↥S ↪ Fin n => ∏ i : ↥S, Y (e i) (σ i)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← a.prod_comp (fun i : ↥S => Y ((E e) i) (σ i))]
    exact Finset.prod_congr rfl fun i _ => by
      change Y (e i) (σ (a i)) = Y (e (a.symm (a i))) (σ (a i)); simp
  simp_rw [hsamp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : S.card = r
  · have hcard : Fintype.card (Fin r ≃ ↥S) = r.factorial := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simpa using h.symm))]; simp
    rw [ite_eq_left h, hcard, h]
    have hfac : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    have hdesc : (n.descFactorial r : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hrn).ne'
    field_simp
  · have : IsEmpty (Fin r ≃ ↥S) := ⟨fun a => h (by simpa using (Fintype.card_congr a).symm)⟩
    simp [h, Fintype.card_eq_zero]

def derivativeLiftAt {Ω : Type*} {n p : ℕ} (R : ℕ) (f : (Fin p → ℝ) → ℝ)
    (m : Fin p → ℝ) (Y : Fin n → Ω → Fin p → ℝ) (ω : Ω) : ℝ :=
  ∑ r ∈ Finset.range (R + 1),
    (((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
      iteratedFDeriv ℝ r f m fun i => Y (e i) ω)

theorem polynomialLift_eq_centeredDerivativeLift {Ω : Type*} {n p R : ℕ}
    (F : MvPolynomial (Fin p) ℝ) (X : Fin n → Ω → Fin p → ℝ) (m : Fin p → ℝ)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n) :
    Upper.polynomialLift F X =
      UpperCovariance.centeredDerivativeLift R F m fun j ω => X j ω - m := by
  classical
  funext ω
  let Y : Fin n → Ω → Fin p → ℝ := fun j ω => X j ω - m
  have hX : X = fun j ω => Y j ω + m := funext fun j => funext fun ω => (sub_add_cancel _ _).symm
  have hcenter : ∀ {q : ℕ} (σ : Fin q → Fin p), q ≤ R →
      Upper.monomialLift σ (fun j ω => Y j ω + m) ω =
        derivativeLiftAt R (PolynomialDerivatives.monomial σ) m Y ω := fun {q} σ hqR => by
    have h1 : Upper.monomialLift σ (fun j ω => Y j ω + m) ω =
        ∑ S : Finset (Fin q), (∏ i ∈ Sᶜ, m (σ i)) *
          ((n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) := by
      unfold Upper.monomialLift
      simp only [Pi.add_apply]
      simp_rw [Fintype.prod_add (fun i => Y _ ω (σ i)) (fun i => m (σ i))]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp_rw [← Finset.prod_coe_sort S]
      rw [← Finset.sum_mul]
      have h : (n.descFactorial q : ℝ)⁻¹ * (∑ e : Fin q ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) =
          (n.descFactorial S.card : ℝ)⁻¹ * (∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) := by
        simpa using normalized_embedding_subtype_restriction n (by simpa using hqR.trans hRn) S
          (fun e : ↥S ↪ Fin n => ∏ i : ↥S, Y (e i) ω (σ i))
      linear_combination (∏ i ∈ Sᶜ, m (σ i)) * h
    have h2 : ∑ S : Finset (Fin q), (∏ i ∈ Sᶜ, m (σ i)) *
          ((n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) =
        derivativeLiftAt q (PolynomialDerivatives.monomial σ) m Y ω := by
      unfold derivativeLiftAt
      calc
        _ = ∑ r ∈ Finset.range (q + 1), ∑ S : Finset (Fin q),
            if S.card = r then (∏ j ∈ Sᶜ, m (σ j)) *
              ((n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hS : S.card ∈ Finset.range (q + 1) :=
            Finset.mem_range.mpr (by have := S.card_le_univ; simp at this; omega)
          simp [hS]
        _ = _ := Finset.sum_congr rfl fun r hr =>
          (normalized_monomial_derivative_sample_sum σ m (fun j => Y j ω)
            ((Nat.le_of_lt_succ (Finset.mem_range.mp hr)).trans (hqR.trans hRn))).symm
    have h3 : derivativeLiftAt q (PolynomialDerivatives.monomial σ) m Y ω =
        derivativeLiftAt R (PolynomialDerivatives.monomial σ) m Y ω := by
      unfold derivativeLiftAt
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hqR 1)) fun r _ hr => ?_
      have hqr : q < r := by have := mt Finset.mem_range.mpr hr; omega
      simp [PolynomialDerivatives.monomial_iteratedFDeriv_above_degree σ m _ hqr]
    exact h1.trans (h2.trans h3)
  have hpoly : Upper.polynomialLift F (fun j ω => Y j ω + m) ω =
      derivativeLiftAt R (fun x => MvPolynomial.eval x F) m Y ω := by
    unfold Upper.polynomialLift derivativeLiftAt
    calc
      _ = ∑ α ∈ F.support, F.coeff α * derivativeLiftAt R
            (PolynomialDerivatives.monomial (Upper.exponentCoordinates α)) m Y ω :=
        Finset.sum_congr rfl fun α hα => congrArg (F.coeff α * ·) <|
          hcenter _ (by rw [Upper.exponentSlots_card]; exact (MvPolynomial.le_totalDegree hα).trans hdeg)
      _ = _ := by
        unfold derivativeLiftAt
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp_rw [PolynomialDerivatives.polynomial_iteratedFDeriv_monomial_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
  conv_lhs => rw [hX]
  rw [hpoly]
  unfold derivativeLiftAt UpperCovariance.centeredDerivativeLift
    UpperCovariance.centeredKernelExpansion UpperCovariance.kernelStatistic UpperCovariance.kernelSum
  rw [Finset.sum_range_succ']
  simp only [iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.descFactorial_zero, Nat.cast_one,
    one_mul, inv_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin]
  rw [add_comm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range _ R).symm

end RoughRegime.LiftTranslation
