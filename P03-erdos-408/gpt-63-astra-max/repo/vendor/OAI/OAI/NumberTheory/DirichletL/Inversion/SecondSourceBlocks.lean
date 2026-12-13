module

public import OAI.NumberTheory.DirichletL.Descent.WholeRetainedSource
public import OAI.NumberTheory.DirichletL.Descent.SecondDeletedPhysicalRecursive
public import OAI.NumberTheory.DirichletL.Descent.SecondOriginalMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseSecondSourceBlocks
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseMoment
open ConcreteTraceCRT (eisEmbedding)
variable {ι σ κ : Type*} [DecidableEq ι] [DecidableEq σ] [DecidableEq κ]

abbrev BlockIndex := Fin 4 → ℕ

section
variable (p : ι → Eis)

def outerNorms {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn) : Fin 4 → ℝ :=
  ![primeProductNorm p x.second.sourceCommon, primeProductNorm p x.second.divisor,
    primeProductNorm p x.second.overlap, ‖eisEmbedding x.second.frequency‖^2]

omit [DecidableEq ι] in
theorem outerNorms_ge_one (hp : ∀ i,p i ≠ 0)
    [MaximalSpans p]
    {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn) (hk : x.second.frequency ≠ 0) :
    ∀ i,1 ≤ outerNorms p x i := by
  intro i
  fin_cases i
  · exact primeProductNorm_ge_one p hp _
  · exact primeProductNorm_ge_one p hp _
  · exact primeProductNorm_ge_one p hp _
  · exact element_norm_ge_one _ hk

end

theorem frequency_ne_zero_of_gate (a : Eis) (R : ℝ) {k : Eis}
    (hk : k ∈ nonzeroChildFrequencyBall a R) : k ≠ 0 :=
  Finset.mem_erase.mp hk |>.1

def dyadIndex (r : ℝ) : ℕ := ⌊Real.logb 2 r⌋₊
def dyadScale (n : ℕ) : ℝ := 2^n
theorem dyadScale_pos (n : ℕ) : 0 < dyadScale n := by unfold dyadScale; positivity

theorem dyadIndex_bounds (r : ℝ) (hr : 1 ≤ r) :
    dyadScale (dyadIndex r) ≤ r ∧ r < 2*dyadScale (dyadIndex r) := by
  have hr0 := lt_of_lt_of_le zero_lt_one hr
  constructor
  · have h := Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hr0 |>.mp <| Nat.floor_le <| Real.logb_nonneg (by norm_num) hr
    simpa only [dyadScale,dyadIndex,Real.rpow_natCast] using h
  · have ht : r < (2:ℝ)^(dyadIndex r+1) := by
      rw [←Real.rpow_natCast]
      simpa only [Nat.cast_add,Nat.cast_one,dyadIndex] using (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) hr0 |>.mp
          <| Nat.lt_floor_add_one <| Real.logb 2 r)
    simpa only [dyadScale,pow_succ,mul_comm] using ht

section
variable (p : ι → Eis)

section
variable {Jo Jn : ℕ}

def index (x : MarkedSecondSource ι Jo Jn) : BlockIndex :=
  fun i => dyadIndex <| outerNorms p x i

variable (source : Finset <| MarkedSecondSource ι Jo Jn)

def keys : Finset BlockIndex :=
  source.image <| index p

variable (d : BlockIndex)

def cell : Finset <| MarkedSecondSource ι Jo Jn := source.filter fun x => index p x = d

omit [DecidableEq ι] in
@[simp] theorem mem_cell (x : MarkedSecondSource ι Jo Jn) :
    x ∈ cell p source d ↔ x ∈ source ∧ index p x = d := Finset.mem_filter

omit [DecidableEq ι] in
theorem cell_subset : cell p source d ⊆ source := Finset.filter_subset _ _

end

theorem cell_conditions [MaximalSpans p] {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn)
    (hs : ActualSecondSourceConditions p source) (d : BlockIndex) :
    ActualSecondSourceConditions p <| cell p source d := ActualSecondSourceConditions.mono p hs <| cell_subset p source d

omit [DecidableEq ι] in
theorem mem_keys_iff {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn)
    (d : BlockIndex) : d ∈ keys p source ↔ (cell p source d).Nonempty := by
  simp only [keys,Finset.mem_image,Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨x,hx,he⟩
    exact Finset.nonempty_iff_ne_empty.mp ⟨x,mem_cell p source d x |>.mpr ⟨hx,he⟩⟩
  · intro h
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact ⟨x,mem_cell p source d x |>.mp hx⟩

omit [DecidableEq ι] in
theorem cell_ratios (hp : ∀ i,p i ≠ 0)
    [MaximalSpans p] {Jo Jn : ℕ}
    (source : Finset <| MarkedSecondSource ι Jo Jn) (hk : ∀ x∈source,x.second.frequency ≠ 0)
    (d : BlockIndex) (x : MarkedSecondSource ι Jo Jn) (hx : x∈cell p source d) (i : Fin 4) :
    1 ≤ outerNorms p x i / dyadScale (d i) ∧ outerNorms p x i / dyadScale (d i) < 2 := by
  obtain ⟨hxs,he⟩ := mem_cell p source d x |>.mp hx
  have hb := dyadIndex_bounds _ <| outerNorms_ge_one p hp x (hk x hxs) i
  have hi : dyadIndex (outerNorms p x i) = d i := congrFun he i
  rw [hi] at hb
  exact ⟨le_div_iff₀ (dyadScale_pos _) |>.mpr <| by simpa using hb.1,
    div_lt_iff₀ (dyadScale_pos _) |>.mpr hb.2⟩

omit [DecidableEq ι] in
theorem sum_cells {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn)
    {β : Type*} [AddCommMonoid β] (f : MarkedSecondSource ι Jo Jn → β) :
    (∑ x∈source,f x) = ∑ d∈keys p source,∑ x∈cell p source d,f x := Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (index p) hx) f |>.symm

end

def scales (d : BlockIndex) : Fin 4 → ℝ := fun i => dyadScale <| d i

theorem physical_source_partition
    (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [MaximalSpans p]
    (hcop : CoprimeSpans p)
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)
    {Jo : ℕ} (source : Finset <| MarkedSecondSource ι Jo 0)
    (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (ray : SecondRayIndex)
    (slots₁ slots₂ : Finset σ) (lists₁ lists₂ : σ → Finset ι) (a₁ a₂ : σ → ι → ℂ)
    (deleted₁ deleted₂ : MarkedSecondSource ι Jo 0 → Finset ι)
    (w : MarkedSecondSource ι Jo 0 → ℂ) (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (Y X : ℝ) :
    (Y:ℂ)*secondRayCoefficient ray *
      (∑ x∈source,w x * actualSecondSignedWeight p hp hcop hg Ψ
        (m*ConcretePrimeRowBridge.idealGenerator x.quotient) ray x *
        actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m ray)
          slots₁ slots₂ (lists₁ ·\deleted₁ x) (lists₂ ·\deleted₂ x)
          a₁ a₂ W₁ W₂ Φ Y X) =
    ∑ d∈keys p source,(Y:ℂ)*secondRayCoefficient ray *
      (∑ x∈cell p source d,w x * actualSecondSignedWeight p hp hcop hg Ψ
        (m*ConcretePrimeRowBridge.idealGenerator x.quotient) ray x *
        actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m ray)
          slots₁ slots₂ (lists₁ ·\deleted₁ x) (lists₂ ·\deleted₂ x)
          a₁ a₂ W₁ W₂ Φ Y X) := by
  rw [sum_cells p source]
  exact Finset.mul_sum _ _ _

def capBox (A : Fin 4 → ℝ) (Z : ℝ) : Finset BlockIndex :=
  Fintype.piFinset fun i => Finset.range <| dyadIndex (Z^A i)+1

section
variable (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [MaximalSpans p] {Jo Jn : ℕ}
  (source : Finset <| MarkedSecondSource ι Jo Jn) (hk : ∀ x∈source,x.second.frequency ≠ 0)
  (A : Fin 4 → ℝ) (Z : ℝ) (hcaps : ∀ x∈source,∀ i,outerNorms p x i ≤ Z^A i)
include hp hk hcaps

omit [DecidableEq ι] in
theorem keys_subset_capBox :
    keys p source ⊆ capBox A Z := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_of_le
  exact Nat.floor_mono <| Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (lt_of_lt_of_le zero_lt_one <| outerNorms_ge_one p hp x (hk x hx) i) <| hcaps x hx i

omit [DecidableEq ι] in
theorem keys_card_le_product :
    (keys p source).card ≤ ∏ i : Fin 4,(dyadIndex (Z^A i)+1) := by
  simpa [capBox,Fintype.card_piFinset] using (Finset.card_le_card <| keys_subset_capBox p hp source hk A Z hcaps)

end

variable (A : Fin 4 → ℝ)

def capConstant : ℝ := (∑ i,A i)/Real.log 2

variable (hA : ∀ i,0 ≤ A i)
include hA

theorem capConstant_nonneg :
    0 ≤ capConstant A := by
  exact div_nonneg (Finset.sum_nonneg fun i _ => hA i) (Real.log_pos <| by norm_num).le

theorem cap_bin_bound (Z : ℝ) (hZ : 2 ≤ Z)
    (i : Fin 4) : (dyadIndex <| Z^A i : ℝ)+1 ≤ 1+capConstant A*Real.log Z := by
  have hZ0 : 0 < Z := by linarith
  have hf := Nat.floor_le <| Real.logb_nonneg (by norm_num : (1:ℝ)<2) <| Real.one_le_rpow (by linarith) <| hA i
  have hc := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Finset.single_le_sum (fun j _ => hA j) <| Finset.mem_univ i)
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le) <| Real.log_nonneg (by linarith : 1 ≤ Z)
  dsimp [dyadIndex,capConstant]
  calc
    _ ≤ 1+Real.logb 2 (Z^A i) := by linarith
    _ = 1+A i/Real.log 2*Real.log Z := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos hZ0,Real.logb]
      ring
  linarith

end OAI.SevenEighths.InverseSecondSourceBlocks
