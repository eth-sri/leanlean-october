module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerSource
public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailScale

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialPhysicalReassembly
open scoped Classical SchwartzMap
open ActualEisensteinCubic SecondPassArithmetic InverseInitialArithmetic
open InverseInitialRayAttachment InverseInitialPhysicalMeasure InverseInitialEnergyCallerSource
variable {ι:Type*}[DecidableEq ι](p:ι→Eis)(hp:∀i,p i≠0)
  [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

section
variable (Ψ:Eis→*ℂ)

theorem initialColumn_zero_common (j d h:Eis)(H:Finset ι→ℂ)
    (G U:Finset ι)(hd:¬Disjoint G U):
    initialColumn p hp hcop hg Ψ j (∏i∈G,p i) d h H U=0:=by
  obtain ⟨i,hiG,hiU⟩:=Finset.not_disjoint_iff.mp hd
  have hm:rowCoprimeMask (spans p) U (j*∏i∈G,p i)=0:=by
    have hh:∃i∈U,j*∏k∈G,p k∈⟮p i⟯:=
      ⟨i,hiU,Ideal.mem_span_singleton.mpr <| dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p hiG) j⟩
    simp only [rowCoprimeMask,ite_eq_left hh]
  simp only [initialColumn,hm,mul_zero,zero_mul]

variable (j:Eis) (σ:Finset ι→ℂ) (W₁ W₂:ℝ→ℂ) (Φ:𝒮ℂ) (Z D m:ℝ) (G E V N M:Finset ι) (h:Eis)
  (ρ:SecondRayIndex)

theorem physicalTerm_zero_left_common (hd:¬Disjoint G (V∪N)):
    physicalTerm p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m ⟨G,E,V,N,M,h⟩ ρ=0:=by
  simp only [physicalTerm,initialColumn_zero_common p hp hcop hg _ _ _ _ _ _ _ hd,
    star_zero,mul_zero,zero_mul]

theorem physicalTerm_zero_right_common (hd:¬Disjoint G (V∪M)):
    physicalTerm p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m ⟨G,E,V,N,M,h⟩ ρ=0:=by
  simp only [physicalTerm,initialColumn_zero_common p hp hcop hg _ _ _ _ _ _ _ hd,
    mul_zero,zero_mul]

end

private theorem missing_residual_common (pool G V N:Finset ι)
    (hN:N∈(pool\V).powerset)(hn:N∉((pool\G)\V).powerset):¬Disjoint G (V∪N):=by
  intro hd
  apply hn
  apply Finset.mem_powerset.mpr
  intro i hi
  have hh:=Finset.mem_sdiff.mp <| Finset.mem_powerset.mp hN hi
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hh.1,
    fun hG=>Finset.disjoint_left.mp hd hG <| Finset.mem_union_right V hi⟩,hh.2⟩

theorem rectangle_restore_common
    (Ψ:Eis→*ℂ)(j:Eis)(σ:Finset ι→ℂ)(W₁ W₂:ℝ→ℂ)(Φ:𝒮ℂ)
    (Z D m:ℝ)(pool G E V:Finset ι)(h:Eis):
    (∑N∈((pool\G)\V).powerset,∑M∈((pool\G)\V).powerset,∑ρ:SecondRayIndex,
      physicalTerm p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m ⟨G,E,V,N,M,h⟩ ρ)=
    ∑N∈(pool\V).powerset,∑M∈(pool\V).powerset,∑ρ:SecondRayIndex,
      physicalTerm p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m ⟨G,E,V,N,M,h⟩ ρ:=by
  have hs:((pool\G)\V).powerset⊆(pool\V).powerset:=
    Finset.powerset_mono.mpr <| Finset.sdiff_subset_sdiff Finset.sdiff_subset <| Finset.Subset.refl _
  calc
    _=∑N∈(pool\V).powerset,∑M∈((pool\G)\V).powerset,∑ρ:SecondRayIndex,
        physicalTerm p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m ⟨G,E,V,N,M,h⟩ ρ:=by
      apply Finset.sum_subset hs
      intro N hN hn
      apply Finset.sum_eq_zero
      intro M hM
      apply Finset.sum_eq_zero
      intro ρ hρ
      exact physicalTerm_zero_left_common p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m G E V N M h ρ
        <| missing_residual_common pool G V N hN hn
    _=_:=by
      apply Finset.sum_congr rfl
      intro N hN
      apply Finset.sum_subset hs
      intro M hM hm
      apply Finset.sum_eq_zero
      intro ρ hρ
      exact physicalTerm_zero_right_common p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m G E V N M h ρ
        <| missing_residual_common pool G V M hM hm

def sourceCodes (pool:Finset ι)(T:Finset Eis):
    Finset (Σ _G:Finset ι,Σ _E:Finset ι,Finset ι×Eis):=
  pool.powerset.sigma fun G=>G.powerset.sigma fun _E=>(pool\G).powerset×ˢT

def sourceOfCode (x:Σ _G:Finset ι,Σ _E:Finset ι,Finset ι×Eis):Source (ι:=ι) 0 where
  common:=x.1
  divisor:=x.2.1
  overlap:=x.2.2.1
  frequency:=x.2.2.2
  assigned:=Fin.elim0

omit [DecidableEq ι] in
theorem sourceOfCode_injective:Function.Injective <| sourceOfCode (ι:=ι):=by
  rintro ⟨G,E,V,h⟩ ⟨G',E',V',h'⟩ he
  have hG:=congrArg Source.common he
  have hE:=congrArg Source.divisor he
  have hV:=congrArg Source.overlap he
  have hh:=congrArg Source.frequency he
  dsimp only [sourceOfCode] at hG hE hV hh
  subst G';subst E';subst V';subst h'
  rfl

def finiteSource (pool:Finset ι)(T:Finset Eis):Finset <| Source (ι:=ι) 0:=
  sourceCodes pool T |>.image sourceOfCode

theorem finiteSource_sum {A:Type*}[AddCommMonoid A]
    (pool:Finset ι)(T:Finset Eis)(f:Source (ι:=ι) 0→A):
    (∑x∈finiteSource pool T,f x)=
      ∑G∈pool.powerset,∑E∈G.powerset,∑V∈(pool\G).powerset,∑h∈T,
        f ⟨G,E,V,h,Fin.elim0⟩:=by
  rw [finiteSource,Finset.sum_image fun _ _ _ _ he=>sourceOfCode_injective he]
  simp only [sourceCodes,Finset.sum_sigma,Finset.sum_product,sourceOfCode]

section
variable (pool:Finset ι) (T:Finset Eis)

theorem mem_finiteSource (x:Source (ι:=ι) 0):
    x∈finiteSource pool T ↔ x.common⊆pool ∧ x.divisor⊆x.common ∧
      x.overlap⊆pool\x.common ∧ x.frequency∈T:=by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    simpa only [sourceCodes,Finset.mem_sigma,Finset.mem_product,Finset.mem_powerset,
      sourceOfCode,and_assoc] using ha
  · rintro ⟨hG,hE,hV,hh⟩
    refine Finset.mem_image.mpr ⟨⟨x.common,x.divisor,x.overlap,x.frequency⟩,?_,?_⟩
    · simpa only [sourceCodes,Finset.mem_sigma,Finset.mem_product,Finset.mem_powerset]
        using And.intro hG <| And.intro hE <| And.intro hV hh
    · apply Source.ext <;> try rfl
      funext i
      exact Fin.elim0 i

theorem finiteSource_divisor :
    ∀x∈finiteSource pool T,x.divisor⊆x.common:=fun x hx => (mem_finiteSource pool T x).mp hx |>.2.1

theorem finiteSource_nonzero (hT:(0:Eis)∉T):
    ∀x∈finiteSource pool T,x.frequency≠0:=fun x hx he => hT <| he ▸ (mem_finiteSource pool T x |>.mp hx).2.2.2

end

theorem finite_physical_reassembly
    (hinj:Function.Injective <| spans p)
    (pool:Finset ι)(freqT:Finset Eis)(Ψ:Eis→*ℂ)(j:Eis)(σ:Finset ι→ℂ)
    (W:ℝ→ℂ)(Φ:𝒮ℂ)(Z D m:ℝ):
    (∑G∈pool.powerset,∑U∈(pool\G).powerset,∑T∈(pool\G).powerset,
      if Disjoint U T then ∑E∈G.powerset,∑h∈freqT,
        initialPhysicalMode p hp hcop hg Ψ j σ W Φ Z D m G U T E h else 0)=
    physicalBlock p hp hcop hg (pointSource pool <| finiteSource pool freqT)
      (fun _=>1) Ψ j σ (fun x=>star <| W x) W Φ Z D m:=by
  unfold physicalBlock
  rw [pointSource_sum,finiteSource_sum]
  simp only [one_mul]
  apply Finset.sum_congr rfl
  intro G hG
  have hif (U T:Finset ι):
      (if Disjoint U T then ∑E∈G.powerset,∑h∈freqT,
        initialPhysicalMode p hp hcop hg Ψ j σ W Φ Z D m G U T E h else 0)=
      ∑E∈G.powerset,∑h∈freqT,if Disjoint U T then
        initialPhysicalMode p hp hcop hg Ψ j σ W Φ Z D m G U T E h else 0:=by
    split_ifs <;> simp
  simp_rw [hif,Finset.sum_comm (s:=(pool\G).powerset) (t:=G.powerset)]
  apply Finset.sum_congr rfl
  intro E hE
  simp_rw [Finset.sum_comm (s:=(pool\G).powerset) (t:=freqT)]
  apply Finset.sum_congr rfl
  intro h hh
  rw [original_ray_common_insertion p hp hcop hg hinj]
  apply Finset.sum_congr rfl
  intro V hV
  apply rectangle_restore_common

end OAI.SevenEighths.InverseInitialPhysicalReassembly

namespace OAI.SevenEighths.InverseInitialPhysicalLimit
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT SecondPassArithmetic InverseInitialRayAttachment
open InverseInitialPhysicalMeasure InverseInitialEnergyCallerSource
open InverseInitialPhysicalReassembly
variable {ι:Type*}[DecidableEq ι](p:ι→Eis)(hp:∀i,p i≠0)
  [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

def physicalFrequency (pool:Finset ι)(Ψ:Eis→*ℂ)(j:Eis)(marks:Finset ι→ℂ)
    (W:ℝ→ℂ)(Φ:𝒮ℂ)(Z D m:ℝ)(h:Eis):ℂ:=
  ∑G∈pool.powerset,∑U∈(pool\G).powerset,∑T∈(pool\G).powerset,
    if Disjoint U T then ∑E∈G.powerset,
      initialPhysicalMode p hp hcop hg Ψ j marks W Φ Z D m G U T E h else 0

variable (hinj:Function.Injective <| spans p)
include hinj

theorem physicalFrequency_finite
    (pool:Finset ι)(freqT:Finset Eis)(Ψ:Eis→*ℂ)(j:Eis)(marks:Finset ι→ℂ)
    (W:ℝ→ℂ)(Φ:𝒮ℂ)(Z D m:ℝ):
    (∑h∈freqT,physicalFrequency p hp hcop hg pool Ψ j marks W Φ Z D m h)=
    physicalBlock p hp hcop hg (pointSource pool <| finiteSource pool freqT)
      (fun _=>1) Ψ j marks (fun x=>star <| W x) W Φ Z D m:=by
  rw [←finite_physical_reassembly p hp hcop hg hinj]
  unfold physicalFrequency
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G hG
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  by_cases hd:Disjoint U T
  · simp only [hd,ite_true]
    exact Finset.sum_comm
  · simp only [hd,ite_false,Finset.sum_const_zero]

variable (hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
  (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool:Finset ι) (Ψ:Eis→*ℂ) (j:Eis)
  (marks:Finset ι→ℂ) (W:ℝ→ℂ) (Φ:𝒮ℂ)
include hc hpr

section
variable (Z D m:ℝ) (hZ:0<Z)
include hZ

theorem physicalFrequency_hasSum :
    HasSum (physicalFrequency p hp hcop hg pool Ψ j marks W Φ Z D m)
      <| ∑G∈pool.powerset,∑U∈(pool\G).powerset,∑T∈(pool\G).powerset,
        if Disjoint U T then ∑E∈G.powerset,∑'h:Eis,
          initialPhysicalMode p hp hcop hg Ψ j marks W Φ Z D m G U T E h else 0:=by
  unfold physicalFrequency
  apply hasSum_sum
  intro G hG
  apply hasSum_sum
  intro U hU
  apply hasSum_sum
  intro T hT
  by_cases hd:Disjoint U T
  · simp only [hd,ite_true]
    apply hasSum_sum
    intro E hE
    exact initialPhysicalMode_summable p hp hcop hg hinj hc hpr Ψ j marks W Φ hZ D m
      G U T E
      (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hU) Finset.disjoint_sdiff)
      (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hT) Finset.disjoint_sdiff) hd |>.hasSum
  · simp [*]

theorem original_input_zero_nonzero :
    (∑'u:Eis,Φ (‖eisEmbedding u‖^2/Z^m)*
      (‖((Z^(-D/2):ℝ):ℂ)*inputConjugateRow p hg pool Ψ j 1 1
        (initialTest p marks W Z D) u‖^2:ℝ))=
    physicalFrequency p hp hcop hg pool Ψ j marks W Φ Z D m 0+
      ∑'h:Eis,if h=0 then 0 else physicalFrequency p hp hcop hg pool Ψ j marks W Φ Z D m h:=by
  rw [initial_input_physical p hp hcop hg hinj hc hpr pool Ψ j marks W Φ hZ D m]
  have hs:=physicalFrequency_hasSum p hp hcop hg hinj hc hpr pool Ψ j marks W Φ Z D m hZ
  rw [←hs.tsum_eq]
  exact hs.summable.tsum_eq_add_tsum_ite 0

end

theorem nonzero_frequency_norm_le (Z D m B:ℝ)(hZ:0<Z)
    (hfinite:∀freqT:Finset Eis,(0:Eis)∉freqT→
      ‖physicalBlock p hp hcop hg (pointSource pool <| finiteSource pool freqT)
        (fun _=>1) Ψ j marks (fun x=>star <| W x) W Φ Z D m‖≤B):
    ‖∑'h:Eis,if h=0 then 0 else physicalFrequency p hp hcop hg pool Ψ j marks W Φ Z D m h‖≤B:=by
  have hs:=physicalFrequency_hasSum p hp hcop hg hinj hc hpr pool Ψ j marks W Φ Z D m hZ
  apply InverseInitialHighFrequencyTail.norm_tsum_of_finite_bound _ <| by
    apply hs.summable.indicator {h:Eis|h≠0} |>.congr
    intro h
    by_cases he:h=0 <;> simp [Set.indicator,he]
  intro T
  let freqT:=T.filter (·≠0)
  have he:(∑h∈T,if h=0 then (0:ℂ) else physicalFrequency p hp hcop hg pool Ψ j marks W Φ Z D m h)=
      ∑h∈freqT,physicalFrequency p hp hcop hg pool Ψ j marks W Φ Z D m h:=by
    simp only [freqT,Finset.sum_filter,ite_not]
  rw [he,physicalFrequency_finite p hp hcop hg hinj]
  exact hfinite freqT <| by simp [freqT]

end OAI.SevenEighths.InverseInitialPhysicalLimit
