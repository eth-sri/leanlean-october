module

public import OAI.NumberTheory.DirichletL.Moments.ZeroMode
public import OAI.NumberTheory.DirichletL.Moments.Tail

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAddedZero
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentRectangle UniqueFactorizationMonoid

lemma supported_one_ideal : Supported (1 : EisIdeal) := by
  refine ⟨one_ne_zero, ?_⟩
  intro P hP
  simp only [normalizedFactors_one, Multiset.notMem_zero] at hP

lemma supported_one_element : Supported ⟮(1 : Eis)⟯ := by
  simpa using supported_one_ideal

def tupleProduct {r : ℕ} (v : Fin r → EisIdeal) : EisIdeal := ∏ i, v i

def originalCoefficient (N : ℕ) (c : Eis) (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ)
    (R : EisIdeal) (t : ℝ) (ν : Fin N → EisIdeal → ℂ)
    (Wslot : Fin N → ℝ → ℂ) (P : Fin N → ℝ) (W₁ W₂ : ℝ → ℂ)
    (X₁ X₂ Y₁ Y₂ : ℝ) (b₁ b₂ s : EisIdeal) (v : Fin (N + 2) → EisIdeal) : ℂ :=
  (∏ j : Fin N, ν j (v <| j.castAdd 2) *
      Wslot j (𝒩 (v <| j.castAdd 2) / P j)) *
    idealWeight c χ R t (tupleProduct v) *
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂
      (b₁ * v ⟨N, by omega⟩) (b₂ * v ⟨N + 1, by omega⟩) *
    (if s ∣ tupleProduct v then 1 else 0)

end OAI.SevenEighths.CenteredMomentAddedZero

namespace OAI.SevenEighths.CenteredMomentAddedZeroUniform
open scoped Classical
open CenteredMomentAddedZero CenteredMomentRectangle

abbrev Tuple (ι : Type*) := (ι ⊕ Fin 2) → EisIdeal

variable {ι : Type*}

section
variable {n : ℕ} (e : ι ≃ Fin n)

def coordinateEquiv :
    ι ⊕ Fin 2 ≃ Fin (n + 2) := e.sumCongr (Equiv.refl <| Fin 2) |>.trans finSumFinEquiv

def tupleEquiv :
    Tuple ι ≃ (Fin (n + 2) → EisIdeal) :=
  coordinateEquiv e |>.arrowCongr <| Equiv.refl EisIdeal

end

def finiteTupleProduct [Fintype ι] (v : Tuple ι) : EisIdeal := ∏ i, v i

section
variable {n : ℕ} (e : ι ≃ Fin n) (v : Tuple ι)

lemma tupleEquiv_slot (i : ι) :
    tupleEquiv e v (e i |>.castAdd 2) = v (Sum.inl i) := by
  change v (coordinateEquiv e |>.symm _) = _
  rw [← show coordinateEquiv e (Sum.inl i) = (e i).castAdd 2 by
    simp only [coordinateEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left], Equiv.symm_apply_apply]

lemma tupleEquiv_plain (j : Fin 2) :
    tupleEquiv e v (j.natAdd n) = v (Sum.inr j) := by
  change v (coordinateEquiv e |>.symm _) = _
  rw [← show coordinateEquiv e (Sum.inr j) = j.natAdd n by
    simp only [coordinateEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, finSumFinEquiv_apply_right, Equiv.refl_apply], Equiv.symm_apply_apply]

end

variable [Fintype ι]

theorem tupleProduct_reindex {n : ℕ}
    (e : ι ≃ Fin n) (v : Tuple ι) :
    tupleProduct (tupleEquiv e v) = finiteTupleProduct v := coordinateEquiv e |>.symm.prod_comp v

variable {n : ℕ} (e : ι ≃ Fin n) (c : Eis) (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ) (R : EisIdeal)
  (t : ℝ) (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ) (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ)
  (b₁ b₂ s : EisIdeal) (v : Tuple ι)

def originalFiniteCoefficient : ℂ :=
  (∏ j, ν j (v <| Sum.inl j) * Wslot j (𝒩 (v <| Sum.inl j) / P j)) *
    idealWeight c χ R t (finiteTupleProduct v) *
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (b₁ * v (Sum.inr 0)) (b₂ * v (Sum.inr 1)) *
    (if s ∣ finiteTupleProduct v then 1 else 0)

theorem originalCoefficient_reindex :
    originalCoefficient n c χ R t (fun j => ν <| e.symm j) (fun j => Wslot <| e.symm j)
      (fun j => P <| e.symm j) W₁ W₂ X₁ X₂ Y₁ Y₂ b₁ b₂ s (tupleEquiv e v) =
    originalFiniteCoefficient c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ b₁ b₂ s v := by
  have hslot (j : Fin n) : tupleEquiv e v (j.castAdd 2) = v (Sum.inl <| e.symm j) := by
    simpa only [Equiv.apply_symm_apply] using tupleEquiv_slot e v <| e.symm j
  have hp₀ : (⟨n, by omega⟩ : Fin (n + 2)) = (0 : Fin 2).natAdd n := by ext; simp
  simp only [originalCoefficient, originalFiniteCoefficient, tupleProduct_reindex,
    hslot, hp₀, show (⟨n + 1, by omega⟩ : Fin (n + 2)) = (1 : Fin 2).natAdd n by ext; simp, tupleEquiv_plain]
  rw [e.symm.prod_comp fun j => ν j (v <| Sum.inl j) * Wslot j (𝒩 (v <| Sum.inl j) / P j)]

end OAI.SevenEighths.CenteredMomentAddedZeroUniform

namespace OAI.SevenEighths.CenteredMomentSourceMass
open scoped Classical ContDiff
open CenteredMomentAddedZero CenteredMomentRectangle CenteredMomentExtraction

section
variable (H : ℝ)

def idealBall : EisIdeals :=
  Ideal.finite_setOfPred_absNorm_le (S := Eis) (Nat.ceil H) |>.toFinset.filter
    fun I => I ≠ 0 ∧ 𝒩 I ≤ H

@[simp] theorem mem_idealBall (I : EisIdeal) :
    I ∈ idealBall H ↔ I ≠ 0 ∧ 𝒩 I ≤ H := by
  constructor
  · exact fun h => Finset.mem_filter.mp h |>.2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    apply Ideal.finite_setOfPred_absNorm_le (S := Eis) (Nat.ceil H) |>.mem_toFinset.mpr
    exact_mod_cast h.2.trans <| Nat.le_ceil H

lemma idealBall_card (hH : 0 ≤ H) :
    (idealBall H |>.card : ℝ) ≤ 128*H := by
  by_cases hs : (idealBall H).Nonempty
  · obtain ⟨I,hI⟩ := hs
    have hI := mem_idealBall H I |>.mp hI
    have hn : (1:ℝ) ≤ Ideal.absNorm I := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI.1
    exact DescentFiberCost.finite_ideal_count_real _ H (hn.trans hI.2)
      (fun J hJ => mem_idealBall H J |>.mp hJ |>.1)
      fun J hJ => mem_idealBall H J |>.mp hJ |>.2
  · simp_all

end

section
variable {r : ℕ}

section
variable (H : Fin r → ℝ)

def tupleBox : Finset (Fin r → EisIdeal) :=
  Fintype.piFinset fun i => idealBall <| H i

@[simp] lemma mem_tupleBox (v : Fin r → EisIdeal) :
    v ∈ tupleBox H ↔ ∀ i, v i ≠ 0 ∧ 𝒩 (v i) ≤ H i := by
  simp [tupleBox]

lemma tupleBox_card (hH : ∀ i, 0 ≤ H i) :
    (tupleBox H |>.card:ℝ) ≤ 128^r * ∏ i, H i := by
  simp only [tupleBox,Fintype.card_piFinset,Nat.cast_prod]
  exact le_of_le_of_eq (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => idealBall_card _ <| hH i) <| by rw [Finset.prod_mul_distrib]; simp

end

variable (W : Fin r → ℝ → ℂ)

def profileProduct (q : Fin r → ℝ)
    (v : Fin r → EisIdeal) : ℂ := ∏ i, W i (𝒩 (v i)/q i)

lemma profileProduct_mem_box (b q : Fin r → ℝ)
    (hq : ∀ i, 0<q i) (hzero : ∀ i, W i 0=0)
    (hs : ∀ i x, W i x ≠ 0 → x ≤ b i)
    (v : Fin r → EisIdeal) (hv : profileProduct W q v ≠ 0) :
    v ∈ tupleBox (fun i => b i*q i) := by
  apply mem_tupleBox _ _ |>.mpr
  intro i
  have hw :=
    Finset.prod_ne_zero_iff.mp hv i <| Finset.mem_univ i
  refine ⟨?_,div_le_iff₀ (hq i) |>.mp <| hs i _ hw⟩
  intro hz
  simp_all

lemma profileProduct_norm_le (q B : Fin r → ℝ)
    (hW : ∀ i x, ‖W i x‖ ≤ B i) (v : Fin r → EisIdeal) :
    ‖profileProduct W q v‖ ≤ ∏ i, B i := by
  rw [profileProduct,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hW i _

theorem profileProduct_mass (b q B : Fin r → ℝ)
    (hb : ∀ i, 0≤b i) (hq : ∀ i, 0<q i) (hB : ∀ i, 0≤B i)
    (hzero : ∀ i, W i 0=0) (hs : ∀ i x, W i x ≠ 0 → x≤b i)
    (hW : ∀ i x, ‖W i x‖≤B i) (S : Finset (Fin r → EisIdeal)) :
    (∑ v ∈ S, ‖profileProduct W q v‖) ≤
      (∏ i, B i) * (128^r * ∏ i, b i*q i) := by
  let F := S.filter (profileProduct W q · ≠ 0)
  have hsum : (∑ v ∈ S, ‖profileProduct W q v‖) = ∑ v ∈ F, ‖profileProduct W q v‖ := by
    symm
    apply Finset.sum_filter_of_ne
    intro v _ hv
    exact norm_ne_zero_iff.mp hv
  have hsub : F ⊆ tupleBox (fun i => b i*q i) := fun v hv => profileProduct_mem_box W b q hq hzero hs v (Finset.mem_filter.mp hv).2
  have hcard :=
    Nat.cast_le.mpr (Finset.card_le_card hsub) |>.trans
      <| tupleBox_card _ fun i => mul_nonneg (hb i) (hq i).le
  rw [hsum]
  calc
    _ ≤ (F.card:ℝ)*(∏ i, B i) :=
      le_of_le_of_eq (Finset.sum_le_sum fun v _ => profileProduct_norm_le W q B hW v) <| by simp
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_right hcard <| Finset.prod_nonneg fun i _ => hB i) <| by ring

end

section
variable {N : ℕ}

def sourceProfiles (Wslot : Fin N → ℝ → ℂ) (W₁ W₂ : ℝ → ℂ) :
    Fin (N+2) → ℝ → ℂ := Fin.append Wslot ![W₁,W₂]

def sourceScales (P : Fin N → ℝ) (X₁ X₂ : ℝ) (B₁ B₂ : EisIdeal) :
    Fin (N+2) → ℝ :=
  Fin.append P ![X₁/𝒩 B₁,X₂/𝒩 B₂]

def sourceBounds (b : Fin N → ℝ) (b₁ b₂ : ℝ) : Fin (N+2) → ℝ :=
  Fin.append b ![b₁,b₂]

lemma sourceProfiles_product (Wslot : Fin N → ℝ → ℂ) (W₁ W₂ : ℝ → ℂ)
    (P : Fin N → ℝ) (X₁ X₂ : ℝ) (B₁ B₂ : EisIdeal) (v : Fin (N+2) → EisIdeal) :
    profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v =
      (∏ j : Fin N, Wslot j (𝒩 (v <| j.castAdd 2)/P j)) *
      (W₁ (𝒩 (B₁*v ⟨N,by omega⟩)/X₁) *
       W₂ (𝒩 (B₂*v ⟨N+1,by omega⟩)/X₂)) := by
  simp only [profileProduct,Fin.prod_univ_add,sourceProfiles,sourceScales,
    Fin.append_left,Fin.append_right,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,map_mul,Nat.cast_mul,div_div_eq_mul_div]
  have h₀ : Fin.natAdd N (0:Fin 2)=⟨N,by omega⟩ := by ext; simp
  rw [h₀,show Fin.natAdd N (1:Fin 2)=⟨N+1,by omega⟩ by ext; simp]
  ring

lemma sourceBounds_product (b : Fin N → ℝ) (b₁ b₂ : ℝ) :
    (∏ i, sourceBounds b b₁ b₂ i) = (∏ j,b j)*b₁*b₂ := by
  simp only [sourceBounds,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring

lemma sourceScales_product (P : Fin N → ℝ) (X₁ X₂ : ℝ) (B₁ B₂ : EisIdeal) :
    (∏ i, sourceScales P X₁ X₂ B₁ B₂ i) =
      (∏ j,P j)*(X₁*X₂)/(𝒩 B₁*Ideal.absNorm B₂) := by
  simp only [sourceScales,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring

lemma sourceBounds_nonneg (b : Fin N → ℝ) (b₁ b₂ : ℝ)
    (hb : ∀ j, 0≤b j) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂) :
    ∀ i, 0≤sourceBounds b b₁ b₂ i := by
  simp only [Fin.forall_fin_add,sourceBounds,Fin.append_left,Fin.append_right,Fin.forall_fin_two]
  exact ⟨hb,hb₁,hb₂⟩

lemma sourceScales_pos (P : Fin N → ℝ) (X₁ X₂ : ℝ) (B₁ B₂ : EisIdeal)
    (hP : ∀ j, 0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hB₁ : B₁≠0) (hB₂ : B₂≠0) :
    ∀ i, 0<sourceScales P X₁ X₂ B₁ B₂ i := by
  simp only [Fin.forall_fin_add,sourceScales,Fin.append_left,Fin.append_right,Fin.forall_fin_two]
  exact ⟨hP,div_pos hX₁ <| by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hB₁,div_pos hX₂ <| by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hB₂⟩

end

theorem originalCoefficient_factor (N : ℕ) (c : Eis) (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ)
    (R : EisIdeal) (t : ℝ) (ν : Fin N → EisIdeal → ℂ)
    (Wslot : Fin N → ℝ → ℂ) (P : Fin N → ℝ) (W₁ W₂ : ℝ → ℂ)
    (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : EisIdeal) (v : Fin (N+2) → EisIdeal) :
    originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v =
      (∏ j,ν j (v <| j.castAdd 2)) * idealWeight c χ R t (tupleProduct v) *
      (profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v -
       profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P Y₁ Y₂ B₁ B₂) v) *
      (if s∣tupleProduct v then 1 else 0) := by
  rw [originalCoefficient,Finset.prod_mul_distrib,sourceProfiles_product,sourceProfiles_product]
  unfold idealRectangle
  ring

section
variable {N : ℕ} (ν : Fin N → EisIdeal → ℂ) (b P : Fin N → ℝ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ)
  (B₁ B₂ : EisIdeal)

def sourcePool : Finset (Fin (N+2) → EisIdeal) :=
  ((tupleBox fun i => sourceBounds b b₁ b₂ i*sourceScales P X₁ X₂ B₁ B₂ i) ∪
    tupleBox (fun i => sourceBounds b b₁ b₂ i*sourceScales P Y₁ Y₂ B₁ B₂ i)).filter
      fun v => ∀ j,ν j (v <| j.castAdd 2) ≠ 0

lemma sourcePool_nonzero (v : Fin (N+2) → EisIdeal)
    (hv : v ∈ sourcePool ν b P b₁ b₂ X₁ X₂ Y₁ Y₂ B₁ B₂) : tupleProduct v ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hv).1 with h|h <;>
    exact mem_tupleBox _ _ |>.mp h i |>.1

end

theorem originalCoefficient_mem_sourcePool (N : ℕ) (c : Eis)
    (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ) (R : EisIdeal) (t : ℝ)
    (ν : Fin N → EisIdeal → ℂ) (Wslot : Fin N → ℝ → ℂ) (P b : Fin N → ℝ)
    (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : EisIdeal)
    (hP : ∀ j, 0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (hB₁ : B₁≠0) (hB₂ : B₂≠0)
    (hzero : ∀ i, sourceProfiles Wslot W₁ W₂ i 0=0)
    (hs : ∀ i x, sourceProfiles Wslot W₁ W₂ i x≠0 → x≤sourceBounds b b₁ b₂ i)
    (v : Fin (N+2) → EisIdeal)
    (hv : originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v ≠ 0) :
    v ∈ sourcePool ν b P b₁ b₂ X₁ X₂ Y₁ Y₂ B₁ B₂ := by
  rw [originalCoefficient_factor] at hv
  have hslots := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1).1 |>.1
  have hd := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).1 |>.2
  apply Finset.mem_filter.mpr
  refine ⟨?_,fun j => Finset.prod_ne_zero_iff.mp hslots j <| Finset.mem_univ j⟩
  apply Finset.mem_union.mpr
  by_cases hx : profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v = 0
  · apply Or.inr
    exact profileProduct_mem_box _ _ _ (sourceScales_pos _ _ _ _ _ hP hY₁ hY₂ hB₁ hB₂) hzero hs v <| by
      intro hy; exact hd <| by rw [hx,hy,sub_self]
  · exact Or.inl <| profileProduct_mem_box _ _ _ (sourceScales_pos _ _ _ _ _ hP hX₁ hX₂ hB₁ hB₂) hzero hs v hx

section
variable {N : ℕ} (b P : Fin N → ℝ)

def sourceRadius (b₁ b₂ T : ℝ) (B₁ B₂ : EisIdeal) : ℝ :=
  (∏ j,b j)*b₁*b₂*(T/(𝒩 B₁*Ideal.absNorm B₂))*(∏ j,P j)

lemma source_coordinate_product
    (b₁ b₂ X₁ X₂ T : ℝ) (B₁ B₂ : EisIdeal) (hT : X₁*X₂=T) :
    (∏ i,sourceBounds b b₁ b₂ i*sourceScales P X₁ X₂ B₁ B₂ i) =
      sourceRadius b P b₁ b₂ T B₁ B₂ := by
  rw [Finset.prod_mul_distrib,sourceBounds_product,sourceScales_product,hT]
  unfold sourceRadius
  ring

end

lemma tupleBox_product_bound {r : ℕ} (H : Fin r → ℝ) (v : Fin r → EisIdeal)
    (hv : v ∈ tupleBox H) : 𝒩 (tupleProduct v) ≤ ∏ i,H i := by
  simp only [tupleProduct,map_prod,Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    fun i _ => mem_tupleBox H v |>.mp hv i |>.2

theorem sourcePool_product_bound {N : ℕ} (ν : Fin N → EisIdeal → ℂ) (b P : Fin N → ℝ)
    (b₁ b₂ X₁ X₂ Y₁ Y₂ T : ℝ) (B₁ B₂ : EisIdeal)
    (hX : X₁*X₂=T) (hY : Y₁*Y₂=T) (v : Fin (N+2) → EisIdeal)
    (hv : v ∈ sourcePool ν b P b₁ b₂ X₁ X₂ Y₁ Y₂ B₁ B₂) :
    𝒩 (tupleProduct v) ≤ sourceRadius b P b₁ b₂ T B₁ B₂ := by
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hv).1 with hx|hy
  · exact tupleBox_product_bound _ v hx |>.trans_eq <| source_coordinate_product b P b₁ b₂ X₁ X₂ T B₁ B₂ hX
  · exact tupleBox_product_bound _ v hy |>.trans_eq <| source_coordinate_product b P b₁ b₂ Y₁ Y₂ T B₁ B₂ hY

theorem originalCoefficient_profile_norm_le (N : ℕ) (c : Eis) (hc : c≠0)
    (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ) (R : EisIdeal) (t : ℝ)
    (ν : Fin N → EisIdeal → ℂ) (hν : ∀ j I, ‖ν j I‖≤1)
    (Wslot : Fin N → ℝ → ℂ) (P : Fin N → ℝ) (W₁ W₂ : ℝ → ℂ)
    (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : EisIdeal) (v : Fin (N+2) → EisIdeal)
    (hv : tupleProduct v≠0) :
    ‖originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖ ≤
      ‖profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v‖+
      ‖profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P Y₁ Y₂ B₁ B₂) v‖ := by
  have hn : ‖∏ j,ν j (v <| j.castAdd 2)‖≤1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hν j _
  have hw := idealWeight_norm_le_one c hc χ R t (tupleProduct v) hv
  rw [originalCoefficient_factor,norm_mul,norm_mul,norm_mul]
  have hm : ‖(if s∣tupleProduct v then 1 else 0 : ℂ)‖≤1 := by split_ifs <;> norm_num
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (by
        simpa only [one_mul] using mul_le_mul hn hw (norm_nonneg _) zero_le_one) <| norm_nonneg _) hm (norm_nonneg _) <| by positivity) <| by
      simpa using norm_sub_le
        (profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v)
        <| profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P Y₁ Y₂ B₁ B₂) v

def sourceMassConstant {N : ℕ} (b D : Fin N → ℝ) (b₁ b₂ D₁ D₂ : ℝ) : ℝ :=
  2*128^(N+2)*(∏ j,D j)*D₁*D₂*(∏ j,b j)*b₁*b₂

section
variable (N : ℕ) (c : Eis) (hc : c≠0) (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ) (R : EisIdeal) (t : ℝ)
  (ν : Fin N → EisIdeal → ℂ) (hν : ∀ j I, ‖ν j I‖≤1) (Wslot : Fin N → ℝ → ℂ)

include hc hν in
theorem originalCoefficient_mass (P b D : Fin N → ℝ) (W₁ W₂ : ℝ → ℂ)
    (b₁ b₂ D₁ D₂ X₁ X₂ Y₁ Y₂ T : ℝ) (B₁ B₂ s : EisIdeal)
    (hb : ∀ j, 0≤b j) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂)
    (hD : ∀ j, 0≤D j) (hD₁ : 0≤D₁) (hD₂ : 0≤D₂)
    (hP : ∀ j, 0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (hB₁ : B₁≠0) (hB₂ : B₂≠0) (hX : X₁*X₂=T) (hY : Y₁*Y₂=T)
    (hzero : ∀ i, sourceProfiles Wslot W₁ W₂ i 0=0)
    (hs : ∀ i x, sourceProfiles Wslot W₁ W₂ i x≠0 → x≤sourceBounds b b₁ b₂ i)
    (hW : ∀ i x, ‖sourceProfiles Wslot W₁ W₂ i x‖≤sourceBounds D D₁ D₂ i)
    (S : Finset (Fin (N+2) → EisIdeal)) :
    (∑ v ∈ S, ‖originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖) ≤
      sourceMassConstant b D b₁ b₂ D₁ D₂ *
        (T/(𝒩 B₁*Ideal.absNorm B₂))*(∏ j,P j) := by
  have hpoint (v : Fin (N+2) → EisIdeal) :
      ‖originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖ ≤
        ‖profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P X₁ X₂ B₁ B₂) v‖+
        ‖profileProduct (sourceProfiles Wslot W₁ W₂) (sourceScales P Y₁ Y₂ B₁ B₂) v‖ := by
    by_cases hv : originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v=0
    · rw [hv,norm_zero]; positivity
    · exact originalCoefficient_profile_norm_le N c hc χ R t ν hν Wslot P W₁ W₂
        X₁ X₂ Y₁ Y₂ B₁ B₂ s v <| sourcePool_nonzero _ _ _ _ _ _ _ _ _ _ _ v <| originalCoefficient_mem_sourcePool N c χ R t ν Wslot P b W₁ W₂ b₁ b₂
            X₁ X₂ Y₁ Y₂ B₁ B₂ s hP hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ hzero hs v hv
  have hx := profileProduct_mass (sourceProfiles Wslot W₁ W₂) (sourceBounds b b₁ b₂)
    (sourceScales P X₁ X₂ B₁ B₂) (sourceBounds D D₁ D₂)
    (sourceBounds_nonneg b b₁ b₂ hb hb₁ hb₂) (sourceScales_pos _ _ _ _ _ hP hX₁ hX₂ hB₁ hB₂)
    (sourceBounds_nonneg D D₁ D₂ hD hD₁ hD₂) hzero hs hW S
  have hy := profileProduct_mass (sourceProfiles Wslot W₁ W₂) (sourceBounds b b₁ b₂)
    (sourceScales P Y₁ Y₂ B₁ B₂) (sourceBounds D D₁ D₂)
    (sourceBounds_nonneg b b₁ b₂ hb hb₁ hb₂) (sourceScales_pos _ _ _ _ _ hP hY₁ hY₂ hB₁ hB₂)
    (sourceBounds_nonneg D D₁ D₂ hD hD₁ hD₂) hzero hs hW S
  rw [source_coordinate_product b P b₁ b₂ X₁ X₂ T B₁ B₂ hX,sourceBounds_product] at hx
  rw [source_coordinate_product b P b₁ b₂ Y₁ Y₂ T B₁ B₂ hY,sourceBounds_product] at hy
  exact le_trans (Finset.sum_le_sum fun v _ => hpoint v) <| by
      rw [Finset.sum_add_distrib]
      exact add_le_add hx hy |>.trans_eq <| by unfold sourceRadius sourceMassConstant; ring

theorem originalCoefficient_product_bound (P b : Fin N → ℝ)
    (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ T : ℝ) (B₁ B₂ s : EisIdeal)
    (hP : ∀ j, 0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (hB₁ : B₁≠0) (hB₂ : B₂≠0) (hX : X₁*X₂=T) (hY : Y₁*Y₂=T)
    (hzero : ∀ i, sourceProfiles Wslot W₁ W₂ i 0=0)
    (hs : ∀ i x, sourceProfiles Wslot W₁ W₂ i x≠0 → x≤sourceBounds b b₁ b₂ i)
    (v : Fin (N+2) → EisIdeal)
    (hv : originalCoefficient N c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v≠0) :
    tupleProduct v≠0 ∧ 𝒩 (tupleProduct v)≤sourceRadius b P b₁ b₂ T B₁ B₂ := by
  have hm := originalCoefficient_mem_sourcePool N c χ R t ν Wslot P b W₁ W₂ b₁ b₂
    X₁ X₂ Y₁ Y₂ B₁ B₂ s hP hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ hzero hs v hv
  exact ⟨sourcePool_nonzero _ _ _ _ _ _ _ _ _ _ _ v hm,
    sourcePool_product_bound _ _ _ _ _ _ _ _ _ _ _ _ hX hY v hm⟩

end
open CenteredMomentAddedZeroUniform

variable {ι : Type*} [Fintype ι]

section
variable (S : Finset <| Tuple ι)

def finiteColumns : EisIdeals :=
  S.image finiteTupleProduct

variable (β : Tuple ι → ℂ)

def finiteColumnCoefficient (I : EisIdeal) : ℂ :=
  ∑ v ∈ S.filter fun v => finiteTupleProduct v=I, β v

lemma finiteColumnCoefficient_mass :
    (∑ I ∈ finiteColumns S, ‖finiteColumnCoefficient S β I‖) ≤ ∑ v ∈ S, ‖β v‖ := le_of_le_of_eq (Finset.sum_le_sum fun I _ => norm_sum_le _ _)
    <| Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image.mpr ⟨v,hv,rfl⟩) _

end

lemma finite_original_mass_reindex {n : ℕ} (e : ι≃Fin n)
    (c : Eis) (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ) (R : EisIdeal) (t : ℝ)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : EisIdeal) (S : Finset <| Tuple ι) :
    (∑ v ∈ S.image <| tupleEquiv e, ‖originalCoefficient n c χ R t
      (fun j => ν <| e.symm j) (fun j => Wslot <| e.symm j) (fun j => P <| e.symm j)
      W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖) =
    ∑ v ∈ S, ‖originalFiniteCoefficient c χ R t ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖ := by
  rw [Finset.sum_image fun v _ w _ he => tupleEquiv e |>.injective he]
  apply Finset.sum_congr rfl
  intro v hv
  rw [originalCoefficient_reindex]

end OAI.SevenEighths.CenteredMomentSourceMass

namespace OAI.SevenEighths.CenteredMomentSourceProfileMass
open scoped Classical ContDiff
open ActualEisensteinCubic CenteredMomentPrimary CenteredMomentRectangle
open CenteredMomentAddedZeroUniform

section
variable (χ : MulChar (Eis ⧸ ⟮(1:Eis)⟯) ℂ)

theorem primary_mod_one (I : EisIdeal) :
    primaryIdealCharacter 1 χ I=1 := by
  rw [primaryIdealCharacter_apply]
  rw [show Ideal.Quotient.mk ⟮(1:Eis)⟯ (CompletedGauss.primaryGenerator I)=1 by
    rw [← map_one <| Ideal.Quotient.mk ⟮(1:Eis)⟯]
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.span_singleton_one]
    trivial,map_one]

theorem idealWeight_mod_one (R I : EisIdeal) :
    CenteredMomentRectangle.idealWeight 1 χ R 0 I=(if IsCoprime I R then 1 else 0) := by
  simp only [idealWeight,primary_mod_one,Complex.ofReal_zero,mul_zero,Complex.cpow_zero,mul_one]

end

variable {ι : Type*} [Fintype ι] (R : EisIdeal) (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ)
  (P : ι → ℝ) (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ s : EisIdeal) (v : Tuple ι)

def profileCoefficient : ℂ :=
  (∏ j,ν j (v <| Sum.inl j)*Wslot j (𝒩 (v <| Sum.inl j)/P j))*
    (if IsCoprime (finiteTupleProduct v) R then 1 else 0)*
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*v (Sum.inr 0)) (B₂*v (Sum.inr 1))*
    (if s∣finiteTupleProduct v then 1 else 0)

theorem profileCoefficient_eq_original :
    profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v=
      originalFiniteCoefficient 1 (1 : MulChar (Eis ⧸ ⟮(1:Eis)⟯) ℂ) R 0
        ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v := by
  rw [originalFiniteCoefficient,idealWeight_mod_one]
  rfl

end OAI.SevenEighths.CenteredMomentSourceProfileMass

namespace OAI.SevenEighths.CenteredMomentSourceProfileMassUniform
open scoped Classical ContDiff
open ActualEisensteinCubic CenteredMomentAddedZeroUniform CenteredMomentSourceMass
open CenteredMomentSourceProfileMass

theorem profile_mass_explicit {ι : Type*} [Fintype ι]
    (Wslot : ι → ℝ → ℂ) (W₁ W₂ : ℝ → ℂ)
    (b D : ι → ℝ) (b₁ b₂ D₁ D₂ : ℝ)
    (hb : ∀ j,0≤b j) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂)
    (hD : ∀ j,0≤D j) (hD₁ : 0≤D₁) (hD₂ : 0≤D₂)
    (hzSlot : ∀ j,Wslot j 0=0) (hz₁ : W₁ 0=0) (hz₂ : W₂ 0=0)
    (hsSlot : ∀ j x,Wslot j x≠0→x≤b j)
    (hs₁ : ∀ x,W₁ x≠0→x≤b₁) (hs₂ : ∀ x,W₂ x≠0→x≤b₂)
    (hbound : ∀ j x,‖Wslot j x‖≤D j)
    (hbound₁ : ∀ x,‖W₁ x‖≤D₁) (hbound₂ : ∀ x,‖W₂ x‖≤D₂)
    (R : EisIdeal) (ν : ι → EisIdeal → ℂ) (hν : ∀ j I,‖ν j I‖≤1)
    (P : ι → ℝ) (X₁ X₂ Y₁ Y₂ T : ℝ) (B₁ B₂ s : EisIdeal)
    (hP : ∀ j,0<P j) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (hB₁ : B₁≠0) (hB₂ : B₂≠0) (hX : X₁*X₂=T) (hY : Y₁*Y₂=T)
    (S : Finset <| Tuple ι) :
    (∑v∈S,‖profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v‖)≤
      2*128^(Fintype.card ι+2)*(∏j,D j)*D₁*D₂*(∏j,b j)*b₁*b₂*
        (T/(𝒩 B₁*Ideal.absNorm B₂))*(∏j,P j) := by
  let e := Fintype.equivFin ι
  have hzero : ∀ i,sourceProfiles (fun j => Wslot <| e.symm j) W₁ W₂ i 0=0 := by
    simpa only [Fin.forall_fin_add,sourceProfiles,Fin.append_left,Fin.append_right,
      Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      using And.intro (fun j => hzSlot <| e.symm j) <| And.intro hz₁ hz₂
  have hs : ∀ i x,sourceProfiles (fun j => Wslot <| e.symm j) W₁ W₂ i x≠0→
      x≤sourceBounds (fun j => b <| e.symm j) b₁ b₂ i := by
    simpa only [Fin.forall_fin_add,sourceProfiles,sourceBounds,Fin.append_left,Fin.append_right,
      Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      using And.intro (fun j => hsSlot <| e.symm j) <| And.intro hs₁ hs₂
  have hm := originalCoefficient_mass (Fintype.card ι) 1 one_ne_zero
    (1 : MulChar (Eis ⧸ ⟮(1:Eis)⟯) ℂ) R 0 (fun j => ν <| e.symm j)
    (fun j I => hν _ I) (fun j => Wslot <| e.symm j) (fun j => P <| e.symm j)
    (fun j => b <| e.symm j) (fun j => D <| e.symm j) W₁ W₂
    b₁ b₂ D₁ D₂ X₁ X₂ Y₁ Y₂ T B₁ B₂ s
    (fun j => hb _) hb₁ hb₂ (fun j => hD _) hD₁ hD₂
    (fun j => hP _) hX₁ hX₂ hY₁ hY₂ hB₁ hB₂ hX hY hzero hs (by
      simpa only [Fin.forall_fin_add,sourceProfiles,sourceBounds,Fin.append_left,Fin.append_right,
        Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
        using And.intro (fun j => hbound <| e.symm j) <| And.intro hbound₁ hbound₂)
    <| S.image <| tupleEquiv e
  rw [finite_original_mass_reindex] at hm
  simp_rw [profileCoefficient_eq_original]
  simpa only [sourceMassConstant,e.symm.prod_comp D,e.symm.prod_comp b,e.symm.prod_comp P] using hm

end OAI.SevenEighths.CenteredMomentSourceProfileMassUniform
