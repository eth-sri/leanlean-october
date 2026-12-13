module

public import OAI.NumberTheory.DirichletL.PrimeRows.LargeSaving
public import OAI.NumberTheory.DirichletL.PrimeRows.PhysicalDyad

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical
open Set HeckeFamily HeckeInverseAmplification ProbePhysical

theorem large_original_physical_tail (K : ℕ) (δ a b B ζ saving : ℝ)
    (hδ : 0<δ) (hδ' : δ≤1) (hζ : 0<ζ)
    (ha : 0<a) (hb : 0<b) (hB : 0≤B)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀R : ℕ→Finset FreeRow,
      (∀n u,u∈R n → u.val≠1 ∧ Z^((13/16:ℝ)+ζ)*(2:ℝ)^n≤𝒩 (⟮u.val⟯:HeckeIdeal) ∧
        𝒩 (⟮u.val⟯:HeckeIdeal)≤2*(Z^((13/16:ℝ)+ζ)*(2:ℝ)^n)) →
      ∀(T : Fin K→Finset PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective fun i=>P i |>.val) →
      ∀length : Fin K→ℝ,(∀i,0≤length i) → (∑i,length i)=(1/6:ℝ) →
      ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) →
      Summable (fun n=>finitePhysicalRows S hmax η (R n) T W (fun i=>Z^length i) W0 W1
        (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z) ∧
      (∑'n,‖finitePhysicalRows S hmax η (R n) T W (fun i=>Z^length i) W0 W1
        (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z‖)
      ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(-saving) := by
  obtain ⟨r,C,hr,hC,hmain⟩ := large_physical_tail_arbitrary_saving K δ a b B ζ saving hδ hδ' hζ ha hb hB
    S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
  let N := ‖((1/(2*Real.pi):ℝ):ℂ)^3‖
  have hN : 0≤N := norm_nonneg _
  refine ⟨(1+N)*C,by positivity,?_⟩
  intro η Z hZ R hR T hT hdis length hl0 hl W hWS hWB
  obtain ⟨hgs,hgb⟩ := hmain η Z hZ R hR T hT hdis length hl0 hl W hWS hWB
  have hZ0 := lt_of_lt_of_le zero_lt_one hZ
  let f := fun n=>finitePhysicalRows S hmax η (R n) T W (fun i=>Z^length i) W0 W1
    (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z
  let g := fun n=>absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^length i) W0 W1
    (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z 2 2 r
  have hbnd (n : ℕ) : ‖f n‖≤N*g n := norm_finitePhysicalRows_le_absolute
    (1/2000) 2 2 r (by norm_num) (by norm_num) (by norm_num)
    (by linarith [HeckeZeroSupremum.beta_le_one]) (by norm_num) (by norm_num) (by norm_num) hr
    S hS hmax hfirst η (R n) (fun u hu=>hR n u hu |>.1) T hT hdis W _ W0 W1
    a0 b0 a1 b1 ha0 ha1 hW0 hW1 _ _ Z (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0
  have hns := Summable.of_nonneg_of_le (fun n=>norm_nonneg _) hbnd <| hgs.mul_left N
  refine ⟨hns.of_norm,?_⟩
  exact le_trans
    (le_of_le_of_eq (hns.tsum_le_tsum hbnd <| hgs.mul_left N) tsum_mul_left)
    <| le_trans (mul_le_mul_of_nonneg_left hgb hN) <| le_of_le_of_eq (mul_le_mul_of_nonneg_right (by linarith : N≤1+N) <| by positivity) <| by ring

def rowNorm (u : FreeRow) : ℝ := (⟮u.val⟯:HeckeIdeal).absNorm

lemma rowNorm_ge_one (u : FreeRow) : 1≤rowNorm u := by
  unfold rowNorm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr u.property.1

lemma finite_bounded_freeRows (H : ℝ) : {u : FreeRow | rowNorm u≤H}.Finite := by
  by_contra hs
  obtain ⟨n,hn⟩ := exists_nat_gt <| 128*max 1 H
  have hinf : Set.Infinite {u : FreeRow | rowNorm u≤H} := hs
  obtain ⟨T,hT,hcard⟩ := hinf.exists_subset_card_eq n
  have hc := freeRow_count T (max 1 H) (le_max_left _ _) fun u hu=>hT hu |>.trans <| le_max_right _ _
  rw [hcard] at hc
  exact not_le_of_gt hn hc

def boundedFreeRows (H : ℝ) : Finset FreeRow := finite_bounded_freeRows H |>.toFinset

@[simp] lemma mem_boundedFreeRows {H : ℝ} {u : FreeRow} : u∈boundedFreeRows H ↔ rowNorm u≤H :=
  Set.Finite.mem_toFinset _

def rowBand (A B : ℝ) : Finset FreeRow := boundedFreeRows B |>.filter fun u=>u.val≠1 ∧ A≤rowNorm u ∧ rowNorm u<B

@[simp] lemma mem_rowBand {A B : ℝ} {u : FreeRow} :
    u∈rowBand A B ↔ u.val≠1 ∧ A≤rowNorm u ∧ rowNorm u<B := by
  simp only [rowBand,Finset.mem_filter,mem_boundedFreeRows]
  constructor
  · exact And.right
  grind

def dyadicRows (A : ℝ) (n : ℕ) : Finset FreeRow := rowBand (A*(2:ℝ)^n) <| A*(2:ℝ)^(n+1)

lemma mem_dyadicRows {A : ℝ} {n : ℕ} {u : FreeRow} :
    u∈dyadicRows A n ↔ u.val≠1 ∧ A*(2:ℝ)^n≤rowNorm u ∧ rowNorm u<2*(A*(2:ℝ)^n) := by
  simp only [dyadicRows,mem_rowBand,pow_succ]
  ring_nf

variable (A : ℝ) (hA : 0<A)
include hA

lemma dyadicRows_disjoint : Pairwise fun m n=>Disjoint (dyadicRows A m) <| dyadicRows A n := by
  intro m n hmn
  apply Finset.disjoint_left.mpr
  intro u hm hn
  rw [mem_dyadicRows] at hm hn
  have hpow (j k : ℕ) (hjk : j<k) : 2*(A*(2:ℝ)^j)≤A*(2:ℝ)^k := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) <| Nat.succ_le_iff.mpr hjk) hA.le
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using this
  rcases lt_or_gt_of_ne hmn with h|h
  · grind
  grind

lemma exists_dyadicRows (u : FreeRow) (hu : u.val≠1) (hU : A≤rowNorm u) :
    ∃n : ℕ,u∈dyadicRows A n := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (le_div_iff₀ hA |>.mpr <| by simpa using hU) (by norm_num : (1:ℝ)<2)
  refine ⟨n,mem_dyadicRows.mpr ⟨hu,?_,?_⟩⟩
  · simpa only [mul_comm] using (le_div_iff₀ hA |>.mp hn)
  · simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using (div_lt_iff₀ hA |>.mp hn')

def dyadicRowEquiv :
    (Σn : ℕ,dyadicRows A n) ≃ {u : FreeRow // u.val≠1 ∧ A≤rowNorm u} :=
  Equiv.ofBijective (fun p=>⟨p.2.val,(mem_dyadicRows.mp p.2.property).1,
    (le_mul_of_one_le_right hA.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans (mem_dyadicRows.mp p.2.property).2.1⟩) (by
    constructor
    · rintro ⟨m,u⟩ ⟨n,v⟩ heq
      have huv : u.val=v.val := congrArg Subtype.val heq
      have hmn : m=n := by
        by_contra h
        exact (Finset.disjoint_left.mp <| dyadicRows_disjoint A hA h) u.property <| huv.symm ▸ v.property
      subst n
      exact Sigma.ext rfl <| heq_of_eq <| Subtype.ext huv
    · intro u
      obtain ⟨n,hn⟩ := exists_dyadicRows A hA u.val u.property.1 u.property.2
      exact ⟨⟨n,⟨u.val,hn⟩⟩,rfl⟩)

theorem tsum_dyadicRows (f : FreeRow→ℂ) (hf : Summable f) :
    Summable (fun n=>∑u∈dyadicRows A n,f u) ∧
      (∑'u : FreeRow,if u.val≠1 ∧ A≤rowNorm u then f u else 0)=
        ∑'n : ℕ,∑u∈dyadicRows A n,f u := by
  let e := dyadicRowEquiv A hA
  have hs : Summable fun p : Σn : ℕ,dyadicRows A n=>f p.2.val :=
    e.summable_iff.mpr <| hf.subtype fun u=>u.val≠1 ∧ A≤rowNorm u
  have heq : (fun n : ℕ=>∑'u : dyadicRows A n,f u.val)=(fun n=>∑u∈dyadicRows A n,f u) := by
    funext n
    exact Finset.tsum_subtype _ _
  refine ⟨by simpa only [heq] using hs.sigma,?_⟩
  calc
    _ = ∑'u : {u : FreeRow // u.val≠1 ∧ A≤rowNorm u},f u.val := by
      have hh := tsum_subtype {u : FreeRow | u.val≠1 ∧ A≤rowNorm u} f |>.symm
      convert hh using 1
      · apply tsum_congr
        intro u
        by_cases h : u.val≠1 ∧ A≤rowNorm u
        · simp [h]
        · simp [h]
      · rfl
    _ = ∑'p : Σn : ℕ,dyadicRows A n,f p.2.val := e.tsum_eq (fun u=>f u.val) |>.symm
    _ = _ := by rw [hs.tsum_sigma];simp_rw [Finset.tsum_subtype]

end
open scoped Classical
open HeckeInverseAmplification

def smallDyadicIndices (L : ℝ) : Finset ℕ :=
  Finset.range (Nat.find <| pow_unbounded_of_one_lt L (by norm_num : (1:ℝ)<2)) |>.filter fun n=>(2:ℝ)^n≤L

@[simp] lemma mem_smallDyadicIndices {L : ℝ} {n : ℕ} : n∈smallDyadicIndices L ↔ (2:ℝ)^n≤L := by
  simp only [smallDyadicIndices,Finset.mem_filter,Finset.mem_range]
  constructor
  · exact And.right
  · intro hn
    refine ⟨?_,hn⟩
    by_contra h
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) <| not_lt.mp h
    grind

def smallDyadicRows (L : ℝ) (n : ℕ) : Finset FreeRow := dyadicRows 1 n |>.filter fun u=>rowNorm u<L

@[simp] lemma mem_smallDyadicRows {L : ℝ} {n : ℕ} {u : FreeRow} :
    u∈smallDyadicRows L n ↔ u∈dyadicRows 1 n ∧ rowNorm u<L := Finset.mem_filter

section
variable (L : ℝ)

lemma smallDyadicRows_disjoint : Pairwise fun m n=>Disjoint (smallDyadicRows L m) <| smallDyadicRows L n := fun m n hmn => dyadicRows_disjoint 1 (by norm_num) hmn |>.mono (Finset.filter_subset _ _) <| Finset.filter_subset _ _

lemma small_rows_biUnion :
    (smallDyadicIndices L).biUnion (smallDyadicRows L)=rowBand 1 L := by
  ext u
  constructor
  · intro hu
    obtain ⟨n,hn,hu⟩ := Finset.mem_biUnion.mp hu
    have hh := mem_smallDyadicRows.mp hu
    exact mem_rowBand.mpr ⟨mem_dyadicRows.mp hh.1 |>.1,rowNorm_ge_one u,hh.2⟩
  · intro hu
    have hh := mem_rowBand.mp hu
    obtain ⟨n,hn⟩ := exists_dyadicRows 1 (by norm_num) u hh.1 hh.2.1
    refine Finset.mem_biUnion.mpr ⟨n,?_,mem_smallDyadicRows.mpr ⟨hn,hh.2.2⟩⟩
    rw [mem_smallDyadicIndices]
    have hlo := mem_dyadicRows.mp hn |>.2.1
    simpa using hlo.trans hh.2.2.le

lemma sum_small_dyadicRows (f : FreeRow→ℂ) :
    (∑u∈rowBand 1 L,f u)=∑n∈smallDyadicIndices L,∑u∈smallDyadicRows L n,f u := by
  rw [←small_rows_biUnion L]
  exact Finset.sum_biUnion fun m hm n hn hmn=>smallDyadicRows_disjoint L hmn

end
open Set

theorem nonprincipal_rows_partition (L U : ℝ) (hL : 1≤L) (hLU : L≤U)
    (f : FreeRow→ℂ) (hf : Summable f) :
    (∑'u : FreeRow,if u.val=1 then 0 else f u)=
      (∑n∈smallDyadicIndices L,∑u∈smallDyadicRows L n,f u)+
        (∑u∈rowBand L U,f u)+(∑'n : ℕ,∑u∈dyadicRows U n,f u) := by
  let g1 := (↑(rowBand 1 L):Set FreeRow).indicator f
  let g2 := (↑(rowBand L U):Set FreeRow).indicator f
  let g3 := {u : FreeRow | u.val≠1 ∧ U≤rowNorm u}.indicator f
  have hg1 : Summable g1 := hf.indicator _
  have hg2 : Summable g2 := hf.indicator _
  have hg3 : Summable g3 := hf.indicator _
  have hpoint (u : FreeRow) : (if u.val=1 then 0 else f u)=g1 u+g2 u+g3 u := by
    have hnorm := rowNorm_ge_one u
    by_cases hu : u.val=1
    · simp [g1,g2,g3,mem_rowBand,hu]
    · by_cases hsmall : rowNorm u<L
      · simp [g1,g2,g3,mem_rowBand,hu,hnorm,hsmall,not_le.mpr hsmall,not_le.mpr <| hsmall.trans_le hLU]
      · have hL' := le_of_not_gt hsmall
        by_cases hlarge : U≤rowNorm u
        · simp [g1,g2,g3,mem_rowBand,hu,hnorm,hsmall,hL',hlarge,not_lt.mpr hlarge]
        · simp [g1,g2,g3,mem_rowBand,hu,hnorm,hsmall,hL',hlarge,lt_of_not_ge hlarge]
  have hsum1 : (∑'u,g1 u)=∑u∈rowBand 1 L,f u := by
    rw [tsum_eq_sum (s:=rowBand 1 L) fun u hu=>Set.indicator_of_notMem hu f]
    apply Finset.sum_congr rfl
    intro u hu
    exact Set.indicator_of_mem hu f
  have hsum2 : (∑'u,g2 u)=∑u∈rowBand L U,f u := by
    rw [tsum_eq_sum (s:=rowBand L U) fun u hu=>Set.indicator_of_notMem hu f]
    apply Finset.sum_congr rfl
    intro u hu
    exact Set.indicator_of_mem hu f
  have hsum3 : (∑'u,g3 u)=∑'n : ℕ,∑u∈dyadicRows U n,f u := by
    convert tsum_dyadicRows U (by linarith) f hf |>.2 using 1
    apply tsum_congr
    intro u
    by_cases h : u.val≠1 ∧ U≤rowNorm u <;> simp [g3,h]
  simp_rw [hpoint]
  rw [hg1.add hg2 |>.tsum_add hg3,hg1.tsum_add hg2,hsum1,hsum2,hsum3,sum_small_dyadicRows]

end OAI.SevenEighths.ProbeHighRowFamily
