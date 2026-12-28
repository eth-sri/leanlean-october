module

public import OAI.NumberTheory.DirichletL.Moments.AddedZeroUniform
public import OAI.NumberTheory.DirichletL.Moments.Counting

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSourceMass

open CenteredMomentAddedZero CenteredMomentRectangle

local notation "O" => ActualEisensteinCubic.O

section
variable (H : ℝ)

def idealBall  :=
  (Ideal.finite_setOfPred_absNorm_le (S := O) (Nat.ceil H)).toFinset.filter
    (fun I => I ≠ 0 ∧ Ideal.absNorm I ≤ H)

@[simp] theorem mem_idealBall (I : Ideal O) :
    I ∈ idealBall H ↔ I ≠ 0 ∧ (Ideal.absNorm I : ℝ) ≤ H := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    apply (Ideal.finite_setOfPred_absNorm_le (S := O) (Nat.ceil H)).mem_toFinset.mpr
    exact_mod_cast h.2.trans (Nat.le_ceil H)

lemma idealBall_card (hH : 0 ≤ H) :
    (idealBall H).card ≤ 128*H := by
  by_cases hs : (idealBall H).Nonempty
  · obtain ⟨I,hI⟩ := hs
    have hI := (mem_idealBall H I).mp hI
    exact DescentFiberCost.finite_ideal_count_real _ H ((show (1:ℝ) ≤ Ideal.absNorm I by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI.1)).trans hI.2)
      (fun J hJ => ((mem_idealBall H J).mp hJ).1)
      (fun J hJ => ((mem_idealBall H J).mp hJ).2)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp only [Finset.card_empty,Nat.cast_zero]
    positivity

end

section
variable {r : ℕ}

section
variable (H : Fin r → ℝ)

def tupleBox  :=
  Fintype.piFinset (fun i => idealBall (H i))

@[simp] lemma mem_tupleBox (v : Fin r → Ideal O) :
    v ∈ tupleBox H ↔ ∀ i, v i ≠ 0 ∧ (Ideal.absNorm (v i):ℝ) ≤ H i := by
  simp [tupleBox]

end

section
variable (W : Fin r → ℝ → ℂ)

def profileProduct (q : Fin r → ℝ)
    (v : Fin r → Ideal O)  := ∏ i, W i (Ideal.absNorm (v i) /q i)

lemma profileProduct_mem_box (b q : Fin r → ℝ)
    (hq : ∀ i, 0<q i) (hzero : ∀ i, W i 0=0)
    (hs : ∀ i x, W i x ≠ 0 → x ≤ b i)
    (v) (hv : profileProduct W q v ≠ 0) :
    v ∈ tupleBox (fun i => b i*q i) := by
  apply (mem_tupleBox _ _).mpr
  intro i
  have hw := (Finset.prod_ne_zero_iff.mp hv) i (Finset.mem_univ i)
  refine ⟨?_,(div_le_iff₀ (hq i)).mp (hs i _ hw)⟩
  intro hz
  apply hw
  simp only [hz,map_zero,Nat.cast_zero,zero_div,hzero]

theorem profileProduct_mass (b q B : Fin r → ℝ)
    (hb : ∀ i, 0≤b i) (hq : ∀ i, 0<q i) (hB : ∀ i, 0≤B i)
    (hzero : ∀ i, W i 0=0) (hs : ∀ i x, W i x ≠ 0 → x≤b i)
    (hW : ∀ i x, ‖W i x‖≤B i) (S) :
    ∑ v ∈ S, ‖profileProduct W q v‖ ≤
      (∏ i, B i) * (128^r * ∏ i, b i*q i) := by
  let F := S.filter (fun v => profileProduct W q v ≠ 0)
  rw [show ∑ v ∈ S, ‖profileProduct W q v‖ = ∑ v ∈ F, ‖profileProduct W q v‖ by
      symm
      apply Finset.sum_filter_of_ne
      simp]
  calc
    _ ≤ _ := Finset.sum_le_sum (fun v _ => show ‖profileProduct W q v‖ ≤ ∏ i, B i by
        rw [profileProduct,norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hW i _))
    _ = F.card* ∏ i, B i := by simp
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card (by
          intro v hv
          exact profileProduct_mem_box W b q hq hzero hs v (Finset.mem_filter.mp hv).2))).trans
            (show ((tupleBox (fun i => b i * q i)).card:ℝ) ≤ 128^r * ∏ i, (fun i => b i * q i) i by
                simp only [tupleBox,Fintype.card_piFinset,Nat.cast_prod]
                calc
                  _ ≤ _ :=
                    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => idealBall_card _ ((fun i => mul_nonneg (hb i) (hq i).le) i))
                  _ = _ := by rw [Finset.prod_mul_distrib]; simp)) (Finset.prod_nonneg (fun i _ => hB i))
    _ = _ := by ring

end

end

section
variable {N : ℕ}

def sourceProfiles (Wslot : Fin N → ℝ → ℂ) (W₁ W₂ : ℝ → ℂ) :
    Fin (N+2) → ℝ → ℂ := Fin.append Wslot ![W₁,W₂]

def sourceScales (P : Fin N → ℝ) (X₁ X₂ : ℝ) (B₁ B₂ : Ideal O) :
    Fin (N+2) → ℝ :=
  Fin.append P ![X₁/ Ideal.absNorm B₁,X₂/ Ideal.absNorm B₂]

def sourceBounds (b : Fin N → ℝ) (b₁ b₂ : ℝ) : Fin (N+2) → ℝ :=
  Fin.append b ![b₁,b₂]

end

lemma sourceProfiles_product {N : ℕ} (Wslot : Fin N → ℝ → ℂ) (W₁ W₂ : ℝ → ℂ)
    (P : Fin N → ℝ) (X₁ X₂ : ℝ) (B₁ B₂ : Ideal O) (v : Fin (N+2) → Ideal O) :
    profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v =
      (∏ j : Fin N, Wslot j ((Ideal.absNorm (v (j.castAdd 2)):ℝ)/P j)) *
      (W₁ ((Ideal.absNorm (B₁*v ⟨N,by omega⟩):ℝ)/X₁) *
       W₂ ((Ideal.absNorm (B₂*v ⟨N+1,by omega⟩):ℝ)/X₂)) := by
  simp only [profileProduct,Fin.prod_univ_add,sourceProfiles,sourceScales,
    Fin.append_left,Fin.append_right,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,map_mul,Nat.cast_mul,div_div_eq_mul_div]
  have h₀ : Fin.natAdd N (0:Fin 2)=⟨N,by omega⟩ := by ext; simp
  have h₁ : Fin.natAdd N (1:Fin 2)=⟨N+1,by omega⟩ := by ext; simp
  grind

section
variable {N : ℕ}

lemma sourceBounds_product (b : Fin N → ℝ) (b₁ b₂) :
    ∏ i, sourceBounds b b₁ b₂ i = (∏ j,b j)*b₁*b₂ := by
  simp only [sourceBounds,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring

lemma sourceScales_product (P : Fin N → ℝ) (X₁ X₂) (B₁ B₂) :
    ∏ i, sourceScales P X₁ X₂ B₁ B₂ i =
      (∏ j,P j)*(X₁*X₂)/((Ideal.absNorm B₁:ℝ)*Ideal.absNorm B₂) := by
  simp only [sourceScales,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring

lemma sourceBounds_nonneg (b : Fin N → ℝ) (b₁ b₂)
    (hb : ∀ j, 0≤b j) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂) :
    ∀ i, 0≤sourceBounds b b₁ b₂ i := by
  simp only [Fin.forall_fin_add,sourceBounds,Fin.append_left,Fin.append_right,Fin.forall_fin_two]
  exact ⟨hb,hb₁,hb₂⟩

lemma sourceScales_pos (P : Fin N → ℝ) (X₁ X₂) (B₁ B₂)
    (hP : ∀ j, 0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hB₁ : B₁≠0) (hB₂ : B₂≠0) :
    ∀ i, 0<sourceScales P X₁ X₂ B₁ B₂ i := by
  simp only [Fin.forall_fin_add,sourceScales,Fin.append_left,Fin.append_right,Fin.forall_fin_two]
  exact ⟨hP,div_pos hX₁ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hB₁)),div_pos hX₂ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hB₂))⟩

end

theorem originalCoefficient_factor (N) (c) (χ)
    (R) (t) (ν)
    (Wslot) (P) (W₁ W₂)
    (X₁ X₂ Y₁ Y₂) (B₁ B₂ s) (v) :
    originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v =
      (∏ j,ν j (v (j.castAdd 2))) * idealWeight c χ R t (tupleProduct v) *
      (profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v -
       profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P Y₁ Y₂ B₁ B₂) v) *
      if s∣tupleProduct v then 1 else 0 := by
  rw [originalCoefficient,Finset.prod_mul_distrib,sourceProfiles_product,sourceProfiles_product]
  unfold idealRectangle
  ring

section
variable {N : ℕ} (ν : Fin N → Ideal O → ℂ) (b P : Fin N → ℝ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : Ideal O)

def sourcePool  :=
  (tupleBox (fun i => sourceBounds b b₁ b₂ i*sourceScales P X₁ X₂ B₁ B₂ i) ∪
    tupleBox (fun i => sourceBounds b b₁ b₂ i*sourceScales P Y₁ Y₂ B₁ B₂ i)).filter
      (fun v => ∀ j,ν j (v (j.castAdd 2)) ≠ 0)

lemma sourcePool_nonzero (v)
    (hv : v ∈ sourcePool ν b P b₁ b₂ X₁ X₂ Y₁ Y₂ B₁ B₂) : tupleProduct v ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hv).1 with h|h <;>
    exact ((mem_tupleBox _ _).mp h i).1

end

theorem originalCoefficient_mem_sourcePool (N) (c)
    (χ) (R) (t)
    (ν) (Wslot) (P b)
    (W₁ W₂) (b₁ b₂ X₁ X₂ Y₁ Y₂) (B₁ B₂ s)
    (hP : ∀ j, 0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (hB₁ : B₁≠0) (hB₂ : B₂≠0)
    (hzero : ∀ i, sourceProfiles Wslot W₁ W₂ i 0=0)
    (hs : ∀ i x, sourceProfiles Wslot W₁ W₂ i x≠0 → x≤sourceBounds b b₁ b₂ i)
    (v)
    (hv : originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v ≠ 0) :
    v ∈ sourcePool ν b P b₁ b₂ X₁ X₂ Y₁ Y₂ B₁ B₂ := by
  rw [originalCoefficient_factor] at hv
  have hd := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1).2
  apply Finset.mem_filter.mpr
  refine ⟨?_,fun j => (Finset.prod_ne_zero_iff.mp ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1).1).1)) j (Finset.mem_univ j)⟩
  apply Finset.mem_union.mpr
  by_cases hx : profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v = 0
  · apply Or.inr
    exact profileProduct_mem_box _ _ _ (sourceScales_pos _ _ _ _ _ hP hY₁ hY₂ hB₁ hB₂) hzero hs v (by grind)
  · exact Or.inl (profileProduct_mem_box _ _ _ (sourceScales_pos _ _ _ _ _ hP hX₁ hX₂ hB₁ hB₂) hzero hs v hx)

section
variable {N : ℕ} (b P : Fin N → ℝ) (b₁ b₂ : ℝ)

def sourceRadius (T) (B₁ B₂ : Ideal O)  :=
  (∏ j,b j)*b₁*b₂*(T/(Ideal.absNorm B₁ *Ideal.absNorm B₂))* ∏ j,P j

lemma source_coordinate_product (X₁ X₂ T) (B₁ B₂) (hT : X₁*X₂=T) :
    ∏ i,sourceBounds b b₁ b₂ i*sourceScales P X₁ X₂ B₁ B₂ i =
      sourceRadius b P b₁ b₂ T B₁ B₂ := by
  rw [Finset.prod_mul_distrib,sourceBounds_product,sourceScales_product,hT]
  unfold sourceRadius
  ring

end

lemma tupleBox_product_bound {r : ℕ} (H : Fin r → ℝ) (v : Fin r → Ideal O)
    (hv : v ∈ tupleBox H) : (Ideal.absNorm (tupleProduct v):ℝ) ≤ ∏ i,H i := by
  simp only [tupleProduct,map_prod,Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => ((mem_tupleBox H v).mp hv i).2)

def sourceMassConstant {N } (b D : Fin N → ℝ) (b₁ b₂ D₁ D₂)  :=
  2*128^(N+2)*(∏ j,D j)*D₁*D₂*(∏ j,b j)*b₁*b₂

theorem originalCoefficient_mass (N) (c) (hc : c≠0)
    (χ) (R) (t)
    (ν) (hν : ∀ j I, ‖ν j I‖≤1)
    (Wslot) (P b D) (W₁ W₂)
    (b₁ b₂ D₁ D₂ X₁ X₂ Y₁ Y₂ T) (B₁ B₂ s)
    (hb : ∀ j, 0≤b j) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂)
    (hD : ∀ j, 0≤D j) (hD₁ : 0≤D₁) (hD₂ : 0≤D₂)
    (hP : ∀ j, 0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (hB₁ : B₁≠0) (hB₂ : B₂≠0) (hX : X₁*X₂=T) (hY : Y₁*Y₂=T)
    (hzero : ∀ i, sourceProfiles Wslot W₁ W₂ i 0=0)
    (hs : ∀ i x, sourceProfiles Wslot W₁ W₂ i x≠0 → x≤sourceBounds b b₁ b₂ i)
    (hW : ∀ i x, ‖sourceProfiles Wslot W₁ W₂ i x‖≤sourceBounds D D₁ D₂ i)
    (S) :
    ∑ v ∈ S, ‖originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖ ≤
      sourceMassConstant b D b₁ b₂ D₁ D₂ *
        (T/(Ideal.absNorm B₁ *Ideal.absNorm B₂))* ∏ j,P j := by
  have hpoint (v : Fin (N+2) → Ideal O) :
      ‖originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖ ≤
        ‖profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v‖+
        ‖profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P Y₁ Y₂ B₁ B₂) v‖ := by
    by_cases hv : originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v=0
    · rw [hv,norm_zero]; positivity
    · rw [originalCoefficient_factor,norm_mul,norm_mul,norm_mul]
      calc
        _ ≤ _ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by simpa  using mul_le_mul (show ‖∏ j,ν j (v _)‖≤1 by
              rw [norm_prod]
              exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hν j _)) (show ‖idealWeight c χ R t (tupleProduct v)‖ ≤ 1 by
                  have hnorm : (0 : ℝ) < Ideal.absNorm (tupleProduct v) := by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (sourcePool_nonzero _ _ _ _ _ _ _ _ _ _ _ v (originalCoefficient_mem_sourcePool N c χ R t ν Wslot P b W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s hP hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ hzero hs v hv)))
                  have hpow := OAI.SevenEighths.CenteredMomentTwist.norm_real_imaginary_power (Ideal.absNorm (tupleProduct v) : ℝ) t hnorm
                  norm_cast at hpow
                  simp only [idealWeight, norm_mul, hpow, mul_one]
                  by_cases hcop : IsCoprime (tupleProduct v) R
                  · simpa only [hcop, ite_true, norm_one, one_mul] using OAI.SevenEighths.CenteredMomentPrimary.primaryIdealCharacter_norm_le_one c hc χ (tupleProduct v)
                  · simp only [hcop, ite_false, norm_zero, zero_mul, zero_le_one]) (norm_nonneg _) zero_le_one) (norm_nonneg _)) (show ‖(if s∣tupleProduct v then 1 else 0 : ℂ)‖≤1 by split_ifs <;> norm_num) (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          simpa  using norm_sub_le
            (profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v)
            (profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P Y₁ Y₂ B₁ B₂) v)
  have hx := profileProduct_mass _ _
    (sourceScales P X₁ X₂ B₁ B₂) _
    (sourceBounds_nonneg b b₁ b₂ hb hb₁ hb₂) (sourceScales_pos _ _ _ _ _ hP hX₁ hX₂ hB₁ hB₂)
    (sourceBounds_nonneg D D₁ D₂ hD hD₁ hD₂) hzero hs hW S
  have hy := profileProduct_mass _ _
    (sourceScales P Y₁ Y₂ B₁ B₂) _
    (sourceBounds_nonneg b b₁ b₂ hb hb₁ hb₂) (sourceScales_pos _ _ _ _ _ hP hY₁ hY₂ hB₁ hB₂)
    (sourceBounds_nonneg D D₁ D₂ hD hD₁ hD₂) hzero hs hW S
  rw [source_coordinate_product b P b₁ b₂ X₁ X₂ T B₁ B₂ hX,sourceBounds_product] at hx
  rw [source_coordinate_product b P b₁ b₂ Y₁ Y₂ T B₁ B₂ hY,sourceBounds_product] at hy
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun v _ => hpoint v)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact (add_le_add hx hy).trans_eq (by unfold sourceRadius sourceMassConstant; ring)

open CenteredMomentAddedZeroUniform

variable {ι : Type*} [Fintype ι]

section
variable (S : Finset (Tuple ι))

def finiteColumns  :=
  S.image finiteTupleProduct

section
variable (β : Tuple ι → ℂ)

def finiteColumnCoefficient (I)  :=
  ∑ v ∈ S.filter (fun v => finiteTupleProduct v=I), β v

lemma finiteColumnCoefficient_mass :
    ∑ I ∈ finiteColumns S, ‖finiteColumnCoefficient S β I‖ ≤ ∑ v ∈ S, ‖β v‖ := by
  calc
    _ ≤ ∑ I ∈ finiteColumns S, ∑ v ∈ S.filter (fun v => finiteTupleProduct v=I), ‖β v‖ :=
      Finset.sum_le_sum (fun I _ => norm_sum_le _ _)
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image.mpr ⟨v,hv,rfl⟩) _

end

end

lemma finite_original_mass_reindex {n } (e)
    (c) (χ) (R) (t)
    (ν) (Wslot) (P)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂) (B₁ B₂ s) (S : Finset (Tuple ι)) :
    ∑ v ∈ S.image (tupleEquiv e), ‖originalCoefficient n c χ R t
      (fun j => ν (e.symm j)) (fun j => Wslot (e.symm j)) (fun j => P (e.symm j))
      W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖ =
    ∑ v ∈ S, ‖originalFiniteCoefficient c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖ := by
  rw [Finset.sum_image (fun v _ w _ he => (tupleEquiv e).injective he)]
  apply Finset.sum_congr rfl
  intro v hv
  rw [originalCoefficient_reindex]
