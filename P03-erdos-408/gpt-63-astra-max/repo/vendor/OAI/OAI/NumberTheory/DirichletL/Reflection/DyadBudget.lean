module

public import OAI.NumberTheory.DirichletL.Reflection.SlotMass
public import OAI.NumberTheory.DirichletL.Reflection.MarkedTuples

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CanonicalQuadraticSieve

lemma subtype_product_le_full {σ : Type*} [Fintype σ] (p : σ→Prop) [DecidablePred p]
    (H : σ→ℝ) (hH : ∀ i,1≤H i) :
    (∏ i : {i // p i},H i.val)≤∏ i,H i := by
  rw [←Finset.prod_subtype (Finset.univ.filter p) (by simp) H]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
    (fun i _ => (zero_le_one.trans <| hH i)) fun i _ _ => hH i

theorem harmonic_product_small_power (rmax : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {σ : Type*} [Fintype σ] (H : σ→ℝ),
      Fintype.card σ≤rmax → (∀ i,1≤H i) →
      (∏ i,256*(columnDyadicLength (H i)+1:ℝ))^2≤C*(∏ i,H i)^ε := by
  let D := max 1 <| 256*(2+1/(ε/2*Real.log 2))
  have hD : 1≤D := le_max_left _ _
  refine ⟨D^(2*rmax),by positivity,?_⟩
  intro σ _ H hcard hH
  have hp : 0<∏ i,H i := Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one <| hH i
  have he (i : σ) : 256*(columnDyadicLength (H i)+1:ℝ)≤D*H i^(ε/2) := by
    apply mul_le_mul_of_nonneg_left (columnDyadicLength_small_power (ε/2) (by positivity) (H i) <| hH i) (by norm_num : (0:ℝ)≤256) |>.trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) <| Real.rpow_nonneg (zero_le_one.trans <| hH i) _
  calc
    _ ≤ (∏ i,D*H i^(ε/2))^2 := by
      apply pow_le_pow_left₀ <| Finset.prod_nonneg fun i _ => by positivity
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => he i
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        Real.finsetProd_rpow Finset.univ H fun i _ => zero_le_one.trans <| hH i,mul_pow,←pow_mul,
        ←Real.rpow_mul_natCast hp.le]
      congr 1
      · congr 1;omega
      simp) <| mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD <| Nat.mul_le_mul_left 2 hcard) <| Real.rpow_nonneg hp.le _

end

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve

lemma pool_subset_choices_small_power (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (J Q Q₀ : EisIdeal),J≠0 → Q≠0 →
      (Fintype.card <| Finset <| FreeReflection.pool J Q Q₀:ℝ)^2≤C*𝒩 (J*Q)^ε := by
  obtain ⟨C,hC,hb⟩ := original_pool_choice_count ε hε
  refine ⟨C,hC,?_⟩
  intro J Q Q₀ hJ hQ
  apply le_trans _ <| hb J Q Q₀ hJ hQ
  simp only [Fintype.card_finset,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  bound

variable {χ : Type*} [Fintype χ] (rmax : ℕ) (ε : ℝ) (hε : 0<ε)
include hε

theorem original_source_cost :
    ∃ C : ℝ,0<C ∧ ∀ {σ : Type*} [Fintype σ] (H : σ→ℝ),
      Fintype.card σ≤rmax → (∀ i,1≤H i) →
    ∀ (J Q Q₀ : EisIdeal),J≠0 → Q≠0 →
      (Fintype.card (χ×Finset (FreeReflection.pool J Q Q₀)×Finset σ):ℝ)^2*
        (∏ i,256*(columnDyadicLength (H i)+1:ℝ))^2≤
      C*𝒩 (J*Q)^ε*(∏ i,H i)^ε := by
  obtain ⟨Cp,hCp,hp⟩ := pool_subset_choices_small_power ε hε
  obtain ⟨Ch,hCh,hh⟩ := harmonic_product_small_power rmax ε hε
  let C := ((Fintype.card χ:ℝ)^2+1)*(2:ℝ)^(2*rmax)*Cp*Ch
  refine ⟨C,by positivity,?_⟩
  intro σ _ H hcard hH J Q Q₀ hJ hQ
  have hs : (Fintype.card <| Finset σ:ℝ)^2≤(2:ℝ)^(2*rmax) := by
    simp only [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    apply pow_le_pow_right₀ <| by norm_num
    omega
  have hcf : (Fintype.card χ:ℝ)^2≤(Fintype.card χ:ℝ)^2+1 := by linarith
  calc
    _ = (Fintype.card χ:ℝ)^2*(Fintype.card <| Finset <| FreeReflection.pool J Q Q₀:ℝ)^2*
        (Fintype.card <| Finset σ:ℝ)^2*(∏ i,256*(columnDyadicLength (H i)+1:ℝ))^2 := by
      simp only [Fintype.card_prod,Nat.cast_mul,mul_pow];ring
    _ ≤ ((Fintype.card χ:ℝ)^2+1)*(Cp*𝒩 (J*Q)^ε)*
        (2:ℝ)^(2*rmax)*(Ch*(∏ i,H i)^ε) := by
      gcongr
      · exact hp J Q Q₀ hJ hQ
      · exact hh H hcard hH
    _ = _ := by ring

theorem original_source_cost_budget :
    ∃ C : ℝ,0<C ∧ ∀ {σ : Type*} [Fintype σ] (H : σ→ℝ),
      Fintype.card σ≤rmax → (∀ i,1≤H i) →
    ∀ (J Q Q₀ : EisIdeal),J≠0 → Q≠0 → ∀ (Z Lpool Lslot loss : ℝ),1<Z →
      𝒩 (J*Q)≤Z^Lpool → (∏ i,H i)≤Z^Lslot → ε*(Lpool+Lslot)≤loss →
      (Fintype.card (χ×Finset (FreeReflection.pool J Q Q₀)×Finset σ):ℝ)^2*
        (∏ i,256*(columnDyadicLength (H i)+1:ℝ))^2≤C*Z^loss := by
  obtain ⟨C,hC,hb⟩ := original_source_cost (χ:=χ) rmax ε hε
  refine ⟨C,hC,?_⟩
  intro σ _ H hcard hH J Q Q₀ hJ hQ Z Lpool Lslot loss hZ hpool hslot hloss
  have hz := lt_trans zero_lt_one hZ
  apply hb H hcard hH J Q Q₀ hJ hQ |>.trans
  calc
    _ ≤ C*(Z^Lpool)^ε*(Z^Lslot)^ε := by
      have hp := Real.rpow_le_rpow (Nat.cast_nonneg <| Ideal.absNorm <| J*Q) hpool hε.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp hC.le) (Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => zero_le_one.trans <| hH i) hslot hε.le)
        (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => zero_le_one.trans <| hH i) _) <| by positivity
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [←Real.rpow_mul hz.le,←Real.rpow_mul hz.le,mul_assoc,←Real.rpow_add hz]
      congr 2
      ring) <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ.le hloss) hC.le

end
open scoped Classical
open CanonicalQuadraticSieve

lemma columnDyadicLength_mono_pos {A B : ℝ} (hA : 0<A) (hAB : A≤B) :
    columnDyadicLength A≤columnDyadicLength B := by
  apply Nat.ceil_mono
  gcongr

theorem actual_dyad_count_budget (L ε : ℝ) (hL : 0≤L) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ Z Hrow Hslot : ℝ,1≤Z → 0<Hrow → 0<Hslot →
      Hrow≤Z^L → Hslot≤Z^L →
      (columnDyadicLength Hrow+1:ℝ)*(columnDyadicLength Hslot+1:ℝ)^2≤C*Z^ε := by
  let a := ε/(3*(L+1))
  have ha : 0<a := div_pos hε <| by positivity
  let B := 2+1/(a*Real.log 2)
  refine ⟨B^3,by positivity,?_⟩
  intro Z Hrow Hslot hZ hR hS hRc hSc
  have hz := lt_of_lt_of_le zero_lt_one hZ
  have hcount := columnDyadicLength_small_power a ha (Z^L) <| Real.one_le_rpow hZ hL
  have hr : (columnDyadicLength Hrow+1:ℝ)≤B*(Z^L)^a := by
    have hle : (columnDyadicLength Hrow+1:ℝ)≤(columnDyadicLength (Z^L)+1:ℝ) := by
      exact_mod_cast Nat.add_le_add_right (columnDyadicLength_mono_pos hR hRc) 1
    exact hle.trans hcount
  have hs : (columnDyadicLength Hslot+1:ℝ)≤B*(Z^L)^a := by
    have hle : (columnDyadicLength Hslot+1:ℝ)≤(columnDyadicLength (Z^L)+1:ℝ) := by
      exact_mod_cast Nat.add_le_add_right (columnDyadicLength_mono_pos hS hSc) 1
    exact hle.trans hcount
  have hexp : L*a*3≤ε := by
    have he : a*(3*(L+1))=ε := by dsimp [a];field_simp
    have hh : 0≤a := ha.le
    nlinarith
  calc
    _ ≤ B*(Z^L)^a*(B*(Z^L)^a)^2 := by gcongr
    _ = B^3*((Z^L)^a)^3 := by ring
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [←Real.rpow_mul hz.le]
      have he := Real.rpow_mul_natCast hz.le (L*a) 3
      norm_num only [Nat.cast_ofNat] at he
      rw [he]) <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ hexp) <| by positivity

end OAI.SevenEighths.InverseReflectedPhase
