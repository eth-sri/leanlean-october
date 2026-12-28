module

public import OAI.NumberTheory.DirichletL.Descent.WholeRetainedSource
public import OAI.NumberTheory.DirichletL.Descent.SecondDeletedMovingMass

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.InverseSecondSourceBlocks

open FirstPassCubeLabels SecondPassArithmetic InverseMoment

open ConcreteTraceCRT (eisEmbedding)

local notation "O" => ActualEisensteinCubic.O

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]

abbrev BlockIndex := Fin 4 → ℕ

section
variable (p : ι → O)

def outerNorms {Jo Jn } (x : MarkedSecondSource ι Jo Jn) : Fin 4 → ℝ :=
  ![primeProductNorm p x.second.sourceCommon, primeProductNorm p x.second.divisor,
    primeProductNorm p x.second.overlap, ‖eisEmbedding x.second.frequency‖^2]

omit [DecidableEq ι] in
theorem outerNorms_ge_one (hp : ∀ i,p i ≠ 0)
    [∀ i,(Ideal.span {p i}).IsMaximal]
    {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn) (hk : x.second.frequency ≠ 0) :
    ∀ i,1 ≤ outerNorms p x i := by
  intro i
  fin_cases i
  · exact primeProductNorm_ge_one p hp _
  · exact primeProductNorm_ge_one p hp _
  · exact primeProductNorm_ge_one p hp _
  · exact element_norm_ge_one _ hk

end

theorem frequency_ne_zero_of_gate (a) (R) {k }
    (hk : k ∈ nonzeroChildFrequencyBall a R) : k ≠ 0 :=
  (Finset.mem_erase.mp hk).1

def dyadIndex (r)  := ⌊Real.logb 2 r⌋₊

section
variable (n : ℕ)

def dyadScale : ℝ := 2^n

theorem dyadScale_pos : 0 < dyadScale n := by unfold dyadScale; positivity

end

theorem dyadIndex_bounds (r) (hr : 1 ≤ r) :
    dyadScale (dyadIndex r) ≤ r ∧ r < 2*dyadScale (dyadIndex r) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog : 0 ≤ Real.logb 2 r := Real.logb_nonneg (by norm_num) hr
  constructor
  · have h := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hr0).mp (Nat.floor_le hlog)
    simpa only [dyadScale,dyadIndex,Real.rpow_natCast] using h
  · have h := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) hr0).mp
      (Nat.lt_floor_add_one (Real.logb 2 r))
    have ht : r < (2:ℝ)^(dyadIndex r+1) := by
      rw [←Real.rpow_natCast]
      simpa only [Nat.cast_add,Nat.cast_one,dyadIndex] using h
    simpa only [dyadScale,pow_succ,mul_comm] using ht

section
variable (p : ι → O)

section
variable {Jo Jn : ℕ}

def index (x : MarkedSecondSource ι Jo Jn) : BlockIndex :=
  fun i => dyadIndex (outerNorms p x i)

section
variable (source : Finset (MarkedSecondSource ι Jo Jn))

def keys  :=
  source.image (index p)

section
variable (d : BlockIndex)

def cell  := source.filter (fun x => index p x = d)

omit [DecidableEq ι] in
@[simp] theorem mem_cell (x : MarkedSecondSource ι Jo Jn) :
    x ∈ cell p source d ↔ x ∈ source ∧ index p x = d := Finset.mem_filter

omit [DecidableEq ι] in
theorem cell_subset : cell p source d ⊆ source := Finset.filter_subset _ _

omit [DecidableEq ι] in
theorem mem_keys_iff : d ∈ keys p source ↔ (cell p source d).Nonempty := by
  simp only [keys,Finset.mem_image,Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨x,hx,he⟩
    exact Finset.nonempty_iff_ne_empty.mp ⟨x,(mem_cell p source d x).mpr ⟨hx,he⟩⟩
  grind [mem_cell]

end

end

end

omit [DecidableEq ι] in
theorem cell_ratios (hp : ∀ i,p i ≠ 0)
    [∀ i,(Ideal.span {p i}).IsMaximal] {Jo Jn : ℕ}
    (source : Finset (MarkedSecondSource ι Jo Jn)) (hk : ∀ x∈source,x.second.frequency ≠ 0)
    (d) (x : MarkedSecondSource ι Jo Jn) (hx : x∈cell p source d) (i) :
    1 ≤ outerNorms p x i / dyadScale (d i) ∧ outerNorms p x i / dyadScale (d i) < 2 := by
  obtain ⟨hxs,he⟩ := (mem_cell p source d x).mp hx
  have hb := dyadIndex_bounds _ (outerNorms_ge_one p hp x (hk x hxs) i)
  rw [show dyadIndex (outerNorms p x i) = d i from congrFun he i] at hb
  exact ⟨(le_div_iff₀ (dyadScale_pos _)).mpr (by simpa using hb.1),
    (div_lt_iff₀ (dyadScale_pos _)).mpr hb.2⟩

end

def scales (d : BlockIndex)  := fun i => dyadScale (d i)

theorem physical_source_partition
    (p : ι → O) (hp : ∀ i,p i ≠ 0) [∀ i,(Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})
    {Jo } (source)
    (pool) (Ψ : O →* ℂ) (m) (ray)
    (slots₁ slots₂) (lists₁ lists₂ : σ → Finset ι) (a₁ a₂)
    (deleted₁ deleted₂ : MarkedSecondSource ι Jo 0 → Finset ι)
    (w : MarkedSecondSource ι Jo 0 → ℂ) (W₁ W₂) (Φ) (Y X : ℝ) :
    (Y:ℂ)*secondRayCoefficient ray *
      ∑ x∈source, w x * actualSecondSignedWeight p hp hcop hg Ψ
        (m*ConcretePrimeRowBridge.idealGenerator x.quotient) ray x *
        actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m ray)
          slots₁ slots₂ (fun i=>lists₁ i\deleted₁ x) (fun i=>lists₂ i\deleted₂ x)
          a₁ a₂ W₁ W₂ Φ Y X =
    ∑ d∈keys p source,(Y:ℂ)*secondRayCoefficient ray *
      ∑ x∈cell p source d, w x * actualSecondSignedWeight p hp hcop hg Ψ
        (m*ConcretePrimeRowBridge.idealGenerator x.quotient) ray x *
        actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m ray)
          slots₁ slots₂ (fun i=>lists₁ i\deleted₁ x) (fun i=>lists₂ i\deleted₂ x)
          a₁ a₂ W₁ W₂ Φ Y X := by
  rw [fun f => (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (index p) hx) f).symm]
  exact Finset.mul_sum _ _ _

variable (A : Fin 4 → ℝ)

def capBox (Z : ℝ) : Finset BlockIndex :=
  Fintype.piFinset (fun i => Finset.range (dyadIndex (Z^ A i)+1))

def capConstant  := (∑ i,A i)/Real.log 2

theorem cap_bin_bound (hA : ∀ i,0 ≤ A i) (Z) (hZ : 2 ≤ Z)
    (i) : dyadIndex (Z^ A i) +1 ≤ 1+capConstant A*Real.log Z := by
  have hZ0 : 0 < Z := by linarith
  have hf := Nat.floor_le (Real.logb_nonneg (by norm_num : (1:ℝ)<2) (Real.one_le_rpow (by linarith) (hA i)))
  have hc := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i))
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le) (Real.log_nonneg (by linarith : 1 ≤ Z))
  dsimp [dyadIndex,capConstant]
  calc
    _ ≤ 1+Real.logb 2 (Z^ A i) := by linarith
    _ = 1+ A i/Real.log 2 *Real.log Z := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos hZ0,Real.logb]
      ring
    _ ≤ _ := by linarith
