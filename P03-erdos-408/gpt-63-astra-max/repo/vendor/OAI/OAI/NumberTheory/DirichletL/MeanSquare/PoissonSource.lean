module

public import OAI.NumberTheory.DirichletL.MeanSquare.InputEnergy

@[expose] public noncomputable section

namespace OAI.InitialMeanSquare
open scoped Topology
open Finset
open scoped Classical LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open ConcretePrimeRowBridge CanonicalQuadraticSieve
open FirstPassCubeLabels (primeProductNorm columnLog)

variable (S : Finset <| Ideal O) (D : ℕ)

def outsideSquarefreeIdeals : Finset <| Ideal O :=
  outsideIdealsUpTo S D |>.filter Squarefree

theorem outsideSquarefree_admissible
    (hbad : fixedBadPrimes ⊆ S) : ∀ I ∈ outsideSquarefreeIdeals S D, Admissible I := by
  intro I hI
  obtain ⟨ho,hs⟩ := Finset.mem_filter.mp hI
  have hn := outsideIdealsUpTo_ne_bot S D I ho
  refine ⟨hn,hs,?_⟩
  intro P hP
  obtain ⟨hp,hd⟩ := UniqueFactorizationMonoid.mem_normalizedFactors_iff hn |>.mp hP
  let := Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
  apply prime_good_iff_not_bad P |>.mpr
  intro hPb
  exact mem_outsideIdealsUpTo.mp ho |>.2.2 P (hbad hPb) hd

theorem outside_pool_product_not_dvd
    (hSp : ∀ P ∈ S, Prime P) (T : Finset <| primePool <| outsideSquarefreeIdeals S D) :
    ∀ P ∈ S, ¬ P ∣ ∏ i ∈ T,i.val := by
  intro P hPS hdiv
  obtain ⟨i,hi,hPi⟩ := hSp P hPS |>.dvd_finsetProd_iff
    (fun i : primePool <| outsideSquarefreeIdeals S D => i.val) |>.mp hdiv
  obtain ⟨I,hIF,hiI⟩ := mem_primePool_iff.mp i.property
  have ho := Finset.mem_filter.mp hIF |>.1
  have hn := outsideIdealsUpTo_ne_bot S D I ho
  exact mem_outsideIdealsUpTo.mp ho |>.2.2 P hPS <| hPi.trans ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hn).mp hiI |>.2)

theorem selectedIdealTest_outside
    (hbad : fixedBadPrimes ⊆ S) (hSp : ∀ P ∈ S, Prime P)
    (W : ℝ → ℂ) (b Z : ℝ) (hZ : 0 < Z)
    (hs : ∀ t, W t ≠ 0 → t ≤ b) (hD : b*Z ≤ D)
    (T : Finset <| primePool <| outsideSquarefreeIdeals S D) :
    selectedIdealTest (outsideSquarefreeIdeals S D) (fun n => W <| n/Z) T =
    W (primeProductNorm (poolPrimary <| outsideSquarefreeIdeals S D) T/Z) := by
  let F := outsideSquarefreeIdeals S D
  have hF := outsideSquarefree_admissible S D hbad
  rw [poolPrimary_norm F hF T]
  unfold selectedIdealTest
  by_cases hw : W (𝒩 (∏ i ∈ T,i.val)/Z)=0
  · split_ifs
    · rfl
    · exact hw.symm
  · rw [ite_eq_left]
    have ha := poolProduct_admissible F hF T
    apply Finset.mem_filter.mpr
    refine ⟨mem_outsideIdealsUpTo.mpr ⟨?_,?_,outside_pool_product_not_dvd S D hSp T⟩,ha.2.1⟩
    · exact Nat.one_le_iff_ne_zero.mpr fun hz => ha.1 <| Ideal.absNorm_eq_zero_iff.mp hz
    · exact_mod_cast div_le_iff₀ hZ |>.mp (hs _ hw) |>.trans hD

end OAI.InitialMeanSquare

namespace OAI
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace FiniteOverlapDecomposition
variable {ι : Type*} [DecidableEq ι]

variable {β : Type*} [AddCommMonoid β] (F B : Finset ι) (hB : B⊆F)
include hB

theorem sum_powerset_split (f : Finset ι→β) :
    (∑S∈F.powerset,f S)=∑A∈B.powerset,∑U∈(F\B).powerset,f (A∪U) := by
  have hsplit (S : Finset ι) : S∩B∪S\B=S := by
    ext i
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have he : (∑S∈F.powerset,f S)=
      ∑AU∈B.powerset ×ˢ (F\B).powerset,f (AU.1∪AU.2) := by
    apply Finset.sum_bij fun S _ => (S∩B,S\B)
    · grind
    · grind
    · intro AU hAU
      rcases Finset.mem_product.mp hAU with ⟨hA,hU⟩
      have hAB := Finset.mem_powerset.mp hA
      have hUFB := Finset.mem_powerset.mp hU
      refine ⟨AU.1∪AU.2,Finset.mem_powerset.mpr <| Finset.union_subset (hAB.trans hB) <| hUFB.trans Finset.sdiff_subset,?_⟩
      apply Prod.ext <;> ext i
      · grind
      grind
    · intro S hS
      rw [hsplit]
  simpa only [Finset.sum_product] using he

theorem sum_pair_split_cube (f : Finset ι→Finset ι→β) :
    (∑S∈F.powerset,∑T∈F.powerset,f S T)=
      ∑A₂∈B.powerset,∑A₁∈B.powerset,∑C∈(F\B).powerset,
        ∑N∈((F\B)\C).powerset,∑P∈((F\B)\C).powerset,
          if Disjoint N P then f (A₂∪C∪N) <| A₁∪C∪P else 0 := by
  rw [sum_powerset_split F B hB]
  apply Finset.sum_congr rfl
  intro A₂ hA₂
  simp_rw [sum_powerset_split F B hB]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A₁ hA₁
  rw [sum_pair_eq_overlap]
  simp

end FiniteOverlapDecomposition

namespace SecondPassArithmetic
open MixedCrossSeparation (columnCoefficient)
open FirstPassCubeLabels
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,lambda∉⟮p i⟯)

section
variable (hpr : ∀ i,lambda^2∣p i-1) (Ψ : O→*ℂ) (m f : O) (H : Finset ι→ℂ)

def canonicalSourceCoefficient (S : Finset ι) : ℂ :=
  columnCoefficient p hp hcop hg S * Ψ (∏i∈S,p i) *
    rowCoprimeMask (spans p) S m *
    finiteSquarefreeRow (spans p) hg S f^4 * H S

include hpr in
theorem canonicalSourceCoefficient_union (D S : Finset ι) (hd : Disjoint D S) :
    canonicalSourceCoefficient p hp hcop hg Ψ m f H (D∪S) =
      canonicalSourceCoefficient p hp hcop hg Ψ m f (fun _ => 1) D *
      (columnCoefficient p hp hcop hg S *
        multiplicativeCoreColumn p Ψ m (fun U => H <| D∪U) S *
        finiteSquarefreeRow (spans p) hg S (∏i∈D,p i)^4 *
        finiteSquarefreeRow (spans p) hg S f^4) := by
  have hA := columnCoefficient_union_row_four p hp hcop hg hpr S D hd.symm
  rw [Finset.union_comm S D] at hA
  simp only [canonicalSourceCoefficient,hA,Finset.prod_union hd,map_mul,
    row_union _ hg D S hd,mask_union _ hg D S hd,mul_pow,multiplicativeCoreColumn]
  ring

end

theorem canonicalCube_pair_row
    (B C N P : Finset ι) (v₁ v₂ : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (hcover : ∀ i∈B,0<v₁ i+v₂ i)
    (hCB : Disjoint C B) (hNC : Disjoint N C) (hPC : Disjoint P C)
    (hNB : Disjoint N B) (hPB : Disjoint P B) (hNP : Disjoint N P)
    (z : O) :
    star (finiteSquarefreeRow (spans p) hg
      (((B.filter fun i => ε₂ i)∪C)∪N) z) *
      finiteSquarefreeRow (spans p) hg
        (((B.filter fun i => ε₁ i)∪C)∪P) z *
      star (multiplicityRow (spans p) hg B v₂ z^3) *
      multiplicityRow (spans p) hg B v₁ z^3 =
    rowCoprimeMask (spans p)
      (C∪cubePrincipalSupport B v₁ v₂ ε₁ ε₂) z *
    blockRow p hg ((N∪P)∪cubeActiveSupport B (fun i => v₁ i+v₂ i) ε₁ ε₂)
      (threeBlockExponent N P (fun i => v₁ i+v₂ i) ε₁ ε₂) z := by
  have hA₁C : Disjoint (B.filter fun i => ε₁ i) C := hCB.symm.mono_left <| Finset.filter_subset _ _
  have hA₂C : Disjoint (B.filter fun i => ε₂ i) C := hCB.symm.mono_left <| Finset.filter_subset _ _
  have hA₁P : Disjoint (B.filter fun i => ε₁ i) P := hPB.symm.mono_left <| Finset.filter_subset _ _
  have hA₂N : Disjoint (B.filter fun i => ε₂ i) N := hNB.symm.mono_left <| Finset.filter_subset _ _
  have hCp : Disjoint C <| cubePrincipalSupport B v₁ v₂ ε₁ ε₂ :=
    hCB.mono_right <| Finset.filter_subset _ _
  have hsel : cubePairRow (spans p) hg B v₁ v₂ ε₁ ε₂ z =
      rowCoprimeMask (spans p) (cubePrincipalSupport B v₁ v₂ ε₁ ε₂) z *
      blockRow p hg (cubeActiveSupport B (fun i => v₁ i+v₂ i) ε₁ ε₂)
        (fun i => (conductorExponent (parity <| v₁ i+v₂ i) (ε₁ i) (ε₂ i)).val) z := by
    exact cubePairRow_conductor_selection (spans p) hg B v₁ v₂ ε₁ ε₂
      (fun i hi => by have := hcover i hi;omega) z
  rw [row_union _ hg _ N <| Finset.disjoint_union_left.mpr ⟨hA₂N,hNC.symm⟩,
    row_union _ hg _ P <| Finset.disjoint_union_left.mpr ⟨hA₁P,hPC.symm⟩,
    row_union _ hg _ C hA₂C,row_union _ hg _ C hA₁C]
  simp only [star_mul]
  calc
    _ = (star (finiteSquarefreeRow (spans p) hg C z)*
        finiteSquarefreeRow (spans p) hg C z)*
      (star (finiteSquarefreeRow (spans p) hg N z)*
        finiteSquarefreeRow (spans p) hg P z)*
      cubePairRow (spans p) hg B v₁ v₂ ε₁ ε₂ z := by
        simp only [cubePairRow];ring
    _ = _ := by
      rw [ActualEisensteinCubic.finiteSquarefreeRow_self_pair (spans p) hg C z,
        hsel,
        threeBlockRow_factor p hg N P B hNP hNB hPB,
        mask_union _ hg C _ hCp]
      ring

theorem canonicalSourceCoefficient_cube_split
    (hinj : Function.Injective <| spans p)
    (hpr : ∀ i,lambda^2∣p i-1) (Ψ : O→*ℂ) (m f : O)
    (H : Finset ι→ℂ) (B C S : Finset ι) (ε₁ ε₂ : ι→Bool) (negative : Bool)
    (hCB : Disjoint C B) (hSC : Disjoint S C) (hSB : Disjoint S B) :
    let A := B.filter fun i => if negative then ε₂ i else ε₁ i
    canonicalSourceCoefficient p hp hcop hg Ψ m f H (A∪C∪S) =
      canonicalSourceCoefficient p hp hcop hg Ψ m f (fun _ => 1) (A∪C) *
      (columnCoefficient p hp hcop hg S *
        originalLabelColumn p hg B ε₁ ε₂ negative
          (multiplicativeCoreColumn p Ψ m fun U => H <| A∪C∪U)
          (∏i∈C,p i) f S) := by
  dsimp only
  rw [canonicalSourceCoefficient_union p hp hcop hg hpr Ψ m f H _ S
    <| Finset.disjoint_union_left.mpr ⟨(hSB.symm.mono_left <| Finset.filter_subset _ _),hSC.symm⟩]
  have hA : (∏i∈B.filter fun i => if negative then ε₂ i else ε₁ i,p i) =
      aLabel p B (if negative then ε₂ else ε₁) := by
    cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true,aLabel,primeProduct,
      Finset.prod_filter,bit]
    all_goals
      simp
  rw [Finset.prod_union <| hCB.symm.mono_left <| Finset.filter_subset _ _,hA]
  simp only [originalLabelColumn,cubeRadical,commonProduct_mask p hg hinj S B,ite_eq_left hSB,mul_one]
  ring

end SecondPassArithmetic

namespace FirstPassCubeLabels
open EisensteinSchwartzPoisson (paperRadialFourier)
open MixedCrossSeparation (columnCoefficient columnPrimeCoprime)
variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,lambda∉⟮p i⟯)

section
variable (N P B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool) (C₁ C₂ : Finset ι→ℂ) (W : 𝒮ℂ)
  (V₁ V₂ : ℝ→ℂ) (X₁ X₂ K : ℝ)

def canonicalPairMode (d h : O) : ℂ :=
  V₁ (columnLog p X₁ N)*V₂ (columnLog p X₂ P)*
    ((K:ℂ)/(‖eisEmbedding <| ∏i∈N∪P∪cubeActiveSupport B v ε₁ ε₂,p i‖:ℂ))*
    paperRadialFourier W (K*‖eisEmbedding h‖^2/
      (‖eisEmbedding d‖^2*primeProductNorm p (N∪P∪cubeActiveSupport B v ε₁ ε₂)))*
    threeGaussRowFactor p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ d h

lemma canonicalPairMode_summable (hK : 0<K) (d : O) (hd : d≠0) :
    Summable <| canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d := by
  let S := N∪P∪cubeActiveSupport B v ε₁ ε₂
  let e := threeBlockExponent N P v ε₁ ε₂
  let t := K/(‖eisEmbedding d‖^2*primeProductNorm p S)
  have hs : Summable fun h : O => paperRadialFourier W (t*‖eisEmbedding h‖^2)*star (blockRow p hg S e h) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      <| EisensteinSchwartzPoisson.paperRadialFourier_lattice_summable_norm W t <| div_pos hK <| mul_pos
        (sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hd) <| primeProductNorm_pos p hp S
    intro h
    rw [norm_mul,norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) <| blockRow_norm_le_one p hg S e h
  let a := V₁ (columnLog p X₁ N)*V₂ (columnLog p X₂ P)*
    ((K:ℂ)/(‖eisEmbedding <| ∏i∈S,p i‖:ℂ))*
    (star (columnCoefficient p hp hcop hg N*C₁ N)*(columnCoefficient p hp hcop hg P*C₂ P)*
    FiniteGaussPhase.canonicalProductGauss (fun i:S => p i.val) (fun i=>hp i.val)
      (columnPrimeCoprime p hcop S) (fun i=>hg i.val) (fun i=>e i.val))*blockRow p hg S e d
  apply hs.mul_left a |>.congr
  intro h
  dsimp only [canonicalPairMode,threeGaussRowFactor,a,t,S,e]
  grind

end

lemma actualFirstKernel_summable (F B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (C₁ C₂ : Finset ι→ℂ) (W : 𝒮ℂ) (V₁ V₂ : ℝ→ℂ)
    (X₁ X₂ K : ℝ) (hK : 0<K) (d : O) (hd : d≠0) :
    Summable <| actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d := by
  apply summable_sum
  intro N hN
  apply summable_sum
  intro P hP
  by_cases hNP : Disjoint N P
  · simp only [hNP,ite_true]
    exact
      canonicalPairMode_summable p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K hK d hd
  · simp_all

theorem canonicalPair_first_poisson
    (hinj : Function.Injective <| spans p)
    (hc : ∀i,ringChar (O⧸⟮p i⟯)≠2)
    (M N P B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (C₁ C₂ : Finset ι→ℂ) (W : 𝒮ℂ) (V₁ V₂ : ℝ→ℂ)
    (X₁ X₂ K : ℝ) (hK : 0<K) :
    V₁ (columnLog p X₁ N)*V₂ (columnLog p X₂ P)*
      (star (columnCoefficient p hp hcop hg N*C₁ N)*(columnCoefficient p hp hcop hg P*C₂ P))*
      (∑'z:O,rowCoprimeMask (spans p) M z*
        blockRow p hg (N∪P∪cubeActiveSupport B v ε₁ ε₂)
          (threeBlockExponent N P v ε₁ ε₂) z*W (‖eisEmbedding z‖^2/K)) =
    ∑D∈M.powerset,(UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)/
      (primeProductNorm p D:ℂ)*
      ∑'h:O,canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K
        (primeSubsetGenerator (spans p) D) h := by
  have he : ∀i∈N∪P∪cubeActiveSupport B v ε₁ ε₂,threeBlockExponent N P v ε₁ ε₂ i≠0 := by
    intro i hi
    by_cases hn:i∈N
    · simp [threeBlockExponent,hn]
    by_cases hp':i∈P
    · simp [threeBlockExponent,hn,hp']
    · have hiC:i∈cubeActiveSupport B v ε₁ ε₂ := by simpa [hn,hp'] using hi
      simp only [threeBlockExponent,ite_eq_right hn,ite_eq_right hp']
      exact ZMod.val_eq_zero _ |>.not.mpr (Finset.mem_filter.mp hiC).2
  rw [masked_block_radial_poisson_product p hp hinj hcop hg hc M _ _ he (by
    intro i hi
    unfold threeBlockExponent
    split_ifs <;> first | omega | exact ZMod.val_lt _) W K hK]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  simp only [←tsum_mul_left]
  apply tsum_congr
  intro h
  dsimp only [canonicalPairMode,threeGaussRowFactor]
  rw [SecondPassArithmetic.primeSubsetGenerator_norm_eq_productNorm p D]
  simp only [primeProductNorm]
  ring

lemma tsum_actualFirstKernel (F B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (C₁ C₂ : Finset ι→ℂ) (W : 𝒮ℂ) (V₁ V₂ : ℝ→ℂ)
    (X₁ X₂ K : ℝ) (hK : 0<K) (d : O) (hd : d≠0) :
    (∑'h:O,actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h)=
      ∑N∈F.powerset,∑P∈F.powerset,if Disjoint N P then
        ∑'h:O,canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h else 0 := by
  have hs (N P : Finset ι) : Summable fun h:O => if Disjoint N P then
      canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h else 0 := by
    by_cases hNP : Disjoint N P
    · simp only [hNP,ite_true]
      apply canonicalPairMode_summable <;> assumption
    · simp_all
  change (∑'h:O,∑N∈F.powerset,∑P∈F.powerset,if Disjoint N P then
      canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h else 0)=_
  rw [Summable.tsum_finsetSum fun N hN => summable_sum fun P hP => hs N P]
  apply Finset.sum_congr rfl
  intro N hN
  rw [Summable.tsum_finsetSum fun P hP => hs N P]
  apply Finset.sum_congr rfl
  intro P hP
  split_ifs <;> simp

variable (hinj : Function.Injective <| spans p) (hc : ∀i,ringChar (O⧸⟮p i⟯)≠2)
  (F M B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool) (C₁ C₂ : Finset ι→ℂ) (W : 𝒮ℂ) (V₁ V₂ : ℝ→ℂ)
  (X₁ X₂ K : ℝ)

def disjointCanonicalSource : ℂ :=
  ∑N∈F.powerset,∑P∈F.powerset,if Disjoint N P then
    V₁ (columnLog p X₁ N)*V₂ (columnLog p X₂ P)*
      (star (columnCoefficient p hp hcop hg N*C₁ N)*(columnCoefficient p hp hcop hg P*C₂ P))*
      (∑'z:O,rowCoprimeMask (spans p) M z*
        blockRow p hg (N∪P∪cubeActiveSupport B v ε₁ ε₂)
          (threeBlockExponent N P v ε₁ ε₂) z*W (‖eisEmbedding z‖^2/K)) else 0

include hinj hc in
theorem disjointCanonicalSource_poisson (hK : 0<K) :
    disjointCanonicalSource p hp hcop hg F M B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K =
    ∑D∈M.powerset,(UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)/
      (primeProductNorm p D:ℂ)*
      ∑'h:O,actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K
        (primeSubsetGenerator (spans p) D) h := by
  simp_rw [tsum_actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K hK _
    <| primeSubsetGenerator_ne_zero _ _]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro N hN
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  by_cases hNP : Disjoint N P
  · simp only [hNP,ite_true]
    apply canonicalPair_first_poisson <;> assumption
  · simp [*]

end FirstPassCubeLabels

namespace SecondPassArithmetic
open FirstPassCubeLabels
open MixedCrossSeparation (columnCoefficient)
variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,lambda∉⟮p i⟯)

def canonicalCubeSourcePair (B S T : Finset ι) (v₁ v₂ : ι→ℕ)
    (Ψ₁ Ψ₂ : O→*ℂ) (m₁ m₂ f : O) (H₁ H₂ : Finset ι→ℂ)
    (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  star (canonicalSourceCoefficient p hp hcop hg Ψ₁ m₁ f H₁ S)*
    canonicalSourceCoefficient p hp hcop hg Ψ₂ m₂ f H₂ T*
    ∑'z:O,star (finiteSquarefreeRow (spans p) hg S z)*
      finiteSquarefreeRow (spans p) hg T z*
      star (multiplicityRow (spans p) hg B v₂ z^3)*
      multiplicityRow (spans p) hg B v₁ z^3*W (‖eisEmbedding z‖^2/K)

section
variable (b : CubeCoordinates ι) (C : Finset ι)

def canonicalCubeOuter (Ψ₁ Ψ₂ : O→*ℂ) (m₁ m₂ f : O) : ℂ :=
  star (canonicalSourceCoefficient p hp hcop hg Ψ₁ m₁ f (fun _=>1) <| b.rightDivisor∪C)*
    canonicalSourceCoefficient p hp hcop hg Ψ₂ m₂ f (fun _=>1) (b.leftDivisor∪C)

def canonicalCubeResidual (negative : Bool)
    (Ψ : O→*ℂ) (m f : O) (H : Finset ι→ℂ) : Finset ι→ℂ :=
  originalLabelColumn p hg b.support b.leftBit b.rightBit negative
    (multiplicativeCoreColumn p Ψ m fun S=>H <| (if negative then b.rightDivisor else b.leftDivisor)∪C∪S)
    (∏i∈C,p i) f

end

def canonicalCubeBeforePoisson (pool : Finset ι) (b : CubeCoordinates ι) (C : Finset ι)
    (Ψ₁ Ψ₂ : O→*ℂ) (m₁ m₂ f : O) (H₁ H₂ : Finset ι→ℂ)
    (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ f*
    disjointCanonicalSource p hp hcop hg (pool\(b.support∪C))
      (C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit)
      b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
      (canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁)
      (canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂)
      W (fun _=>1) (fun _=>1) 1 1 K

section
variable (b : CubeCoordinates ι) (hb : b.Admissible)
include hb

lemma cube_filter_left :
    b.support.filter (fun i=>b.leftBit i)=b.leftDivisor := by
  ext i
  simp only [CubeCoordinates.leftBit,Finset.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp (hb.1 ·)

lemma cube_filter_right :
    b.support.filter (fun i=>b.rightBit i)=b.rightDivisor := by
  ext i
  simp only [CubeCoordinates.rightBit,Finset.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp (hb.2 ·)

end

theorem canonicalCubeSourcePair_factor
    (hinj : Function.Injective <| spans p)
    (hpr : ∀i,lambda^2∣p i-1)
    (b : CubeCoordinates ι) (hb : b.Admissible) (C N P : Finset ι)
    (hCB : Disjoint C b.support) (hNC : Disjoint N C) (hPC : Disjoint P C)
    (hNB : Disjoint N b.support) (hPB : Disjoint P b.support) (hNP : Disjoint N P)
    (Ψ₁ Ψ₂ : O→*ℂ) (m₁ m₂ f : O) (H₁ H₂ : Finset ι→ℂ)
    (W : 𝒮ℂ) (K : ℝ) :
    canonicalCubeSourcePair p hp hcop hg b.support (b.rightDivisor∪C∪N) (b.leftDivisor∪C∪P)
      b.leftExponent b.rightExponent Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K =
    canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ f*
      (star (columnCoefficient p hp hcop hg N*canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁ N)*
        (columnCoefficient p hp hcop hg P*canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂ P))*
      ∑'z:O,rowCoprimeMask (spans p)
        (C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit) z*
        blockRow p hg (N∪P∪cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit)
          (threeBlockExponent N P (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit) z*
        W (‖eisEmbedding z‖^2/K) := by
  have hN := canonicalSourceCoefficient_cube_split p hp hcop hg hinj hpr Ψ₁ m₁ f H₁
    b.support C N b.leftBit b.rightBit true hCB hNC hNB
  have hP := canonicalSourceCoefficient_cube_split p hp hcop hg hinj hpr Ψ₂ m₂ f H₂
    b.support C P b.leftBit b.rightBit false hCB hPC hPB
  simp only [Bool.false_eq_true,ite_true,ite_false,cube_filter_left b hb,cube_filter_right b hb] at hN hP
  have hz (z : O) := canonicalCube_pair_row p hg b.support C N P b.leftExponent b.rightExponent
    b.leftBit b.rightBit b.support_pos hCB hNC hPC hNB hPB hNP z
  simp only [cube_filter_left b hb,cube_filter_right b hb] at hz
  simp only [canonicalCubeSourcePair,hN,hP,star_mul,canonicalCubeOuter,canonicalCubeResidual]
  simp only [Bool.false_eq_true,ite_true,ite_false]
  simp_rw [hz]
  ring

def canonicalCubeCorrelation (pool B : Finset ι) (v₁ v₂ : ι→ℕ)
    (Ψ₁ Ψ₂ : O→*ℂ) (m₁ m₂ f : O) (H₁ H₂ : Finset ι→ℂ)
    (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  ∑S∈pool.powerset,∑T∈pool.powerset,
    canonicalCubeSourcePair p hp hcop hg B S T v₁ v₂ Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K

section
variable (hinj : Function.Injective <| spans p)
include hinj

theorem canonicalCubeCorrelation_eq_blocks
    (hpr : ∀i,lambda^2∣p i-1) (pool : Finset ι) (v₁ v₂ : ι→₀ℕ)
    (hB : v₁.support∪v₂.support⊆pool)
    (Ψ₁ Ψ₂ : O→*ℂ) (m₁ m₂ f : O) (H₁ H₂ : Finset ι→ℂ)
    (W : 𝒮ℂ) (K : ℝ) :
    canonicalCubeCorrelation p hp hcop hg pool (v₁.support∪v₂.support) v₁ v₂ Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K =
      ∑A₂∈(v₁.support∪v₂.support).powerset,∑A₁∈(v₁.support∪v₂.support).powerset,
        ∑C∈(pool\(v₁.support∪v₂.support)).powerset,
          canonicalCubeBeforePoisson p hp hcop hg pool ⟨v₁,v₂,A₁,A₂⟩ C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K := by
  unfold canonicalCubeCorrelation
  rw [FiniteOverlapDecomposition.sum_pair_split_cube pool _ hB]
  apply Finset.sum_congr rfl
  intro A₂ hA₂
  apply Finset.sum_congr rfl
  intro A₁ hA₁
  apply Finset.sum_congr rfl
  intro C hC
  let b : CubeCoordinates ι:=⟨v₁,v₂,A₁,A₂⟩
  have hb : b.Admissible:=⟨Finset.mem_powerset.mp hA₁,Finset.mem_powerset.mp hA₂⟩
  have hCB := Finset.disjoint_left.mpr fun i hiC hiB =>
    Finset.mem_sdiff.mp (Finset.mem_powerset.mp hC hiC) |>.2 hiB
  rw [show (pool\(v₁.support∪v₂.support))\C=pool\(b.support∪C) by
    ext i
    simp only [CubeCoordinates.support,b,Finset.mem_sdiff,Finset.mem_union]
    tauto]
  change _=canonicalCubeBeforePoisson p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K
  simp only [canonicalCubeBeforePoisson,disjointCanonicalSource,Finset.mul_sum,one_mul]
  apply Finset.sum_congr rfl
  intro N hN
  apply Finset.sum_congr rfl
  intro P hP
  by_cases hNP : Disjoint N P
  · simp only [hNP,ite_true]
    have hNC :=Finset.disjoint_left.mpr fun i hiN hiC =>
      Finset.mem_sdiff.mp (Finset.mem_powerset.mp hN hiN) |>.2 <| Finset.mem_union_right _ hiC
    have hPC :=Finset.disjoint_left.mpr fun i hiP hiC =>
      Finset.mem_sdiff.mp (Finset.mem_powerset.mp hP hiP) |>.2 <| Finset.mem_union_right _ hiC
    have hNB :=Finset.disjoint_left.mpr fun i hiN hiB =>
      Finset.mem_sdiff.mp (Finset.mem_powerset.mp hN hiN) |>.2 <| Finset.mem_union_left _ hiB
    simpa only [mul_assoc,b,CubeCoordinates.support] using canonicalCubeSourcePair_factor p hp hcop hg hinj hpr b hb C N P
      hCB hNC hPC hNB (Finset.disjoint_left.mpr fun i hiP hiB =>
        Finset.mem_sdiff.mp (Finset.mem_powerset.mp hP hiP) |>.2 <| Finset.mem_union_left _ hiB) hNP Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K
  · simp only [hNP,ite_false,mul_zero]

theorem canonicalCubeBeforePoisson_eq_all_modes
    (hc : ∀i,ringChar (O⧸⟮p i⟯)≠2)
    (pool:Finset ι) (b:CubeCoordinates ι) (C:Finset ι)
    (Ψ₁ Ψ₂:O→*ℂ) (m₁ m₂ f:O) (H₁ H₂:Finset ι→ℂ)
    (W:𝒮ℂ) (K:ℝ) (hK:0<K) :
    canonicalCubeBeforePoisson p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K =
      canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ f *
      ∑D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,
        (UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)/(primeProductNorm p D:ℂ)*
        ∑'h:O,actualFirstKernel p hp hcop hg (pool\(b.support∪C)) b.support
          (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
          (canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁)
          (canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂)
          W (fun _=>1) (fun _=>1) 1 1 K
          (primeSubsetGenerator (spans p) D) h := by
  unfold canonicalCubeBeforePoisson
  rw [disjointCanonicalSource_poisson p hp hcop hg hinj hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK]

end

variable (hc:∀i,ringChar (O⧸⟮p i⟯)≠2)
include hc

lemma canonicalSourceCoefficient_norm_le_one
    (Ψ:O→*ℂ) (hΨ:∀u,‖Ψ u‖≤1) (m f:O) (S:Finset ι) :
    ‖canonicalSourceCoefficient p hp hcop hg Ψ m f (fun _=>1) S‖≤1 := by
  have hm : ‖rowCoprimeMask (spans p) S m‖≤1 := by
    unfold rowCoprimeMask
    split_ifs <;> simp
  simp only [canonicalSourceCoefficient,norm_mul,norm_pow,mul_one,
    columnCoefficient_norm_one p hp hcop hg hc,one_mul]
  calc
    _ ≤ (1:ℝ)*1*1^4 := mul_le_mul
        (mul_le_mul (hΨ _) hm (norm_nonneg _) <| by norm_num)
        (pow_le_pow_left₀ (norm_nonneg _) (finiteSquarefreeRow_norm_le_one _ hg _ _) 4)
        (pow_nonneg (norm_nonneg _) 4) <| by norm_num
    _ = 1 := by norm_num

lemma canonicalCubeOuter_norm_le_one
    (b:CubeCoordinates ι) (C:Finset ι) (Ψ₁ Ψ₂:O→*ℂ)
    (hΨ₁:∀u,‖Ψ₁ u‖≤1) (hΨ₂:∀u,‖Ψ₂ u‖≤1) (m₁ m₂ f:O) :
    ‖canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ f‖≤1 := by
  simp only [canonicalCubeOuter,norm_mul,norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (canonicalSourceCoefficient_norm_le_one p hp hcop hg hc Ψ₁ hΨ₁ m₁ f _) |>.trans
    <| canonicalSourceCoefficient_norm_le_one p hp hcop hg hc Ψ₂ hΨ₂ m₂ f _

end SecondPassArithmetic

end OAI
