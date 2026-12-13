module

public import OAI.NumberTheory.DirichletL.Reflection.SlotMass
public import OAI.NumberTheory.DirichletL.Reflection.GlobalEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open InverseMoment
variable {σ φ : Type*} [Fintype σ] [DecidableEq σ]

section
variable (L : σ→EisIdeals) (F : φ→EisIdeal)

def fixedSlotTupleSet : Finset (σ→EisIdeal) :=
  Fintype.piFinset L |>.filter fun p => ∀ j i,p i≠F j

lemma mem_fixedSlotTupleSet (p : σ→EisIdeal) :
    p∈fixedSlotTupleSet L F ↔ (∀ i,p i∈L i) ∧ ∀ j i,p i≠F j := by
  simp only [fixedSlotTupleSet,Finset.mem_filter,Fintype.mem_piFinset]

lemma fixedSlotTupleSet_product_injective
    (hL : Pairwise fun i j => Disjoint (L i) <| L j) (hprime : ∀ i,∀ P∈L i,Prime P) :
    Set.InjOn slotTupleProduct (↑(fixedSlotTupleSet L F) : Set (σ→EisIdeal)) :=
  slotTupleProduct_injective_on L hL hprime |>.mono fun p hp => (mem_fixedSlotTupleSet L F p).mp hp |>.1

def supportedSlotTupleEquiv (K : EisIdeal) :
    supportedSlotChoices L F K ≃ {p : fixedSlotTupleSet L F // IsCoprime K (slotTupleProduct p.val)} where
  toFun p := ⟨⟨fun i => p.val i |>.val,mem_fixedSlotTupleSet L F _ |>.mpr ⟨fun i => p.val i |>.property,p.property.2⟩⟩,p.property.1⟩
  invFun p := ⟨fun i => ⟨p.val.val i,mem_fixedSlotTupleSet L F _ |>.mp p.val.property |>.1 i⟩,
    ⟨p.property,mem_fixedSlotTupleSet L F _ |>.mp p.val.property |>.2⟩⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    rfl
  right_inv p := rfl

end
open CanonicalQuadraticSieve

def inactiveRowSet (rows : EisIdeals) (L : σ→EisIdeals) (T : Finset σ)
    (F : φ→EisIdeal) (b : ∀ i : {i // i∉T},L i.val) : EisIdeals :=
  rows.filter fun K => IsCoprime K (∏ i : {i // i∉T},(b i).val) ∧ ∀ j i,(b i).val≠F j

lemma subtype_zero_extension_energy {κ : Type*} [DecidableEq κ]
    (rows small : Finset κ) (hs : small⊆rows) (f : small→ℂ) :
    (∑ k∈rows,‖if hk:k∈small then f ⟨k,hk⟩ else 0‖^2)=∑ k : small,‖f k‖^2 := by
  have he : (∑ k∈rows,‖if hk:k∈small then f ⟨k,hk⟩ else 0‖^2)=
      ∑ k∈small,‖if hk:k∈small then f ⟨k,hk⟩ else 0‖^2 := by
    symm
    apply Finset.sum_subset hs
    intro k hk hks
    simp only [dite_eq_right hks,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
  rw [he,←Finset.sum_coe_sort small]
  apply Finset.sum_congr rfl
  simp

theorem original_inactive_restricted_energy
    (rows : EisIdeals) (L : σ→EisIdeals) (T : Finset σ)
    (F : φ→EisIdeal) (H : σ→ℝ)
    (hzero : ∀ i,∀ P∈L i,P≠0) (hH : ∀ i,∀ P∈L i,𝒩 P≤H i)
    (w : ∀ i,L i→ℂ) (hw : ∀ i P,‖w i P‖≤1)
    (f : ∀ b : ∀ i : {i // i∉T},L i.val,inactiveRowSet rows L T F b→ℂ)
    (E : ℝ) (hE : 0≤E)
    (hf : ∀ b,(∑ k : inactiveRowSet rows L T F b,‖f b k‖^2)≤E) :
    (∑ k∈rows,‖∑ b : ∀ i : {i // i∉T},L i.val,
      (∏ i : {i // i∉T},(Ideal.absNorm (b i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b i))*
        (if hk:k∈inactiveRowSet rows L T F b then f b ⟨k,hk⟩ else 0)‖^2)≤
    (∏ i : {i // i∉T},256*(columnDyadicLength (H i.val)+1:ℝ))^2*E := by
  let wt := fun b : ∀ i : {i // i∉T},L i.val =>
    (∏ i : {i // i∉T},(Ideal.absNorm (b i).val:ℂ)⁻¹)*(∏ i : {i // i∉T},w i.val (b i))
  let g := fun (b : ∀ i : {i // i∉T},L i.val) k =>
    if hk:k∈inactiveRowSet rows L T F b then f b ⟨k,hk⟩ else 0
  have hg (b) : (∑ k∈rows,‖g b k‖^2)≤E := by
    rw [show (∑ k∈rows,‖g b k‖^2)=∑ k : inactiveRowSet rows L T F b,‖f b k‖^2 from
      subtype_zero_extension_energy rows _ (Finset.filter_subset _ _) (f b)]
    exact hf b
  have hm : (∑ b,‖wt b‖)≤∏ i : {i // i∉T},256*(columnDyadicLength (H i.val)+1:ℝ) := by
    apply Finset.sum_le_sum (fun b hb => ?_) |>.trans <| inactive_choices_mass_bound L T H hzero hH
    change ‖_*_‖≤_
    rw [norm_mul]
    apply mul_le_of_le_one_right <| norm_nonneg _
    exact slot_coefficient_norm (fun i : {i // i∉T} => L i.val) (fun i => w i.val) (fun i => hw i.val) b
  apply weighted_finite_row_energy_uniform Finset.univ rows wt g E (fun b hb => hg b) |>.trans
  gcongr

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {φ σ : Type*} [Fintype φ] [Fintype σ]
variable (tuples : Finset (σ→EisIdeal))
    (hmax : ∀ p∈tuples,∀ i,p i |>.IsMaximal)
    (hgood : ∀ p∈tuples,∀ i,ConcretePrimeRowBridge.goodLambda∉p i)

def memberTupleFamily (p : tuples) : PrimeFamily σ where
  ideal := p.val
  maximal := hmax p.val p.property
  good := hgood p.val p.property

lemma tuplePrimeFamily_at_member (hne : tuples.Nonempty)
    (hinj : Set.InjOn slotTupleProduct (↑tuples : Set (σ→EisIdeal))) (p : tuples) :
    tuplePrimeFamily tuples hne hmax hgood (slotTupleProduct p.val)=memberTupleFamily tuples hmax hgood p := by
  apply PrimeFamily.eq_of_ideal_eq
  exact tuplePrimeFamily_at_product tuples hne hmax hgood hinj p.val p.property

variable {N a c : Eis} {mode : Bool}
    (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K) (hne : tuples.Nonempty)
    (hinj : Set.InjOn slotTupleProduct (↑tuples : Set (σ→EisIdeal)))
    (D : ∀ P : tuples.image slotTupleProduct,IsCoprime K P.val→
      ControlledStratumArithmetic (F.reflected K hK <| tuplePrimeFamily tuples hne hmax hgood P.val).generator N a c mode)

section
variable (p : tuples) (hp : IsCoprime K <| slotTupleProduct p.val)

def memberTupleControlled :
    ControlledStratumArithmetic (F.reflected K hK <| memberTupleFamily tuples hmax hgood p).generator N a c mode :=
  castControlled (congrArg (fun S => F.reflected K hK S |>.generator)
    <| tuplePrimeFamily_at_member tuples hmax hgood hne hinj p)
    <| D ⟨slotTupleProduct p.val,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩ hp

lemma memberTupleControlled_value
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (j : φ→ℕ) (W : ℝ→ℂ) (X : ℝ) :
    mixedReflectedValue (memberTupleControlled tuples hmax hgood F K hK hne hinj D p hp) s
      (F.reflected K hK <| memberTupleFamily tuples hmax hgood p).generator_ne_zero hc
      (F.reflected K hK <| memberTupleFamily tuples hmax hgood p).generator_good
      (reflectedExponent j) (slotIndices φ (PrimeIndex K) σ) W X=
    mixedReflectedValue (D ⟨slotTupleProduct p.val,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩ hp) s
      (F.reflected K hK <| tuplePrimeFamily tuples hne hmax hgood <| slotTupleProduct p.val).generator_ne_zero hc
      (F.reflected K hK <| tuplePrimeFamily tuples hne hmax hgood <| slotTupleProduct p.val).generator_good
      (reflectedExponent j) (slotIndices φ (PrimeIndex K) σ) W X :=
  mixedReflectedValue_cast _ _ s _ _ hc _ _ _ _ W X

end

variable (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
  (j : φ→ℕ) (W : ℝ→ℂ) (θ X : ℝ) (r : EisIdeal→ℂ) (aw : (σ→EisIdeal)→ℂ)

def memberTupleRow : ℂ :=
    ∑ p : tuples,if hp:IsCoprime K (slotTupleProduct p.val) then
      r K*aw p.val*mixedReflectedValue (memberTupleControlled tuples hmax hgood F K hK hne hinj D p hp) s
        (F.reflected K hK <| memberTupleFamily tuples hmax hgood p).generator_ne_zero hc
        (F.reflected K hK <| memberTupleFamily tuples hmax hgood p).generator_good
        (reflectedExponent j) (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X else 0

theorem literalWholeRow_eq_member_tuples :
    literalWholeRow F K hK (tuplePrimeFamily tuples hne hmax hgood) j
      (tuples.image slotTupleProduct) D s hc W θ X r (slotProductCoefficient tuples aw)=
    ∑ p : tuples,if hp:IsCoprime K (slotTupleProduct p.val) then
      r K*aw p.val*mixedReflectedValue (memberTupleControlled tuples hmax hgood F K hK hne hinj D p hp) s
        (F.reflected K hK <| memberTupleFamily tuples hmax hgood p).generator_ne_zero hc
        (F.reflected K hK <| memberTupleFamily tuples hmax hgood p).generator_good
        (reflectedExponent j) (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X else 0 := by
  let hr : ∀ k∈({K}:EisIdeals),Admissible k := fun k hk => (Finset.mem_singleton.mp hk).symm ▸ hK
  let Ds : ∀ k : ({K}:EisIdeals),∀ P : tuples.image slotTupleProduct,IsCoprime k.val P.val→
      ControlledStratumArithmetic (F.reflected k.val (hr k.val k.property)
        <| tuplePrimeFamily tuples hne hmax hgood P.val).generator N a c mode := by
    intro k
    rcases k with ⟨k,hk⟩
    have hh := Finset.mem_singleton.mp hk
    subst k
    exact D
  convert (literalWholeRow_eq_active_tuples F {K} tuples hne hmax hgood hinj
    hr j Ds s hc W θ X r aw ⟨K,Finset.mem_singleton_self K⟩) using 1
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hk : IsCoprime K (slotTupleProduct p.val)
  · simp only [dite_eq_left hk]
    rw [memberTupleControlled_value]
  · simp only [dite_eq_right hk]

end
open scoped Classical
open CanonicalQuadraticSieve InverseMoment
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

section
variable (tuples : Finset (σ→EisIdeal)) (H : ℝ)

def activeTupleDyad (i : Fin <| columnDyadicLength H+1) : Finset (σ→EisIdeal) :=
  tuples.filter fun p => divisorDyadicLabel H (slotTupleProduct p)=i

variable (hn : ∀ p∈tuples,1≤𝒩 (slotTupleProduct p) ∧ 𝒩 (slotTupleProduct p)≤H)
  (i : Fin <| columnDyadicLength H+1)
include hn

omit [DecidableEq σ] in
lemma activeTupleDyad_bounds (p : σ→EisIdeal) (hp : p∈activeTupleDyad tuples H i) :
    divisorDyadicScale i.val≤𝒩 (slotTupleProduct p) ∧
      𝒩 (slotTupleProduct p)≤2*divisorDyadicScale i.val := by
  obtain ⟨hpt,he⟩ := Finset.mem_filter.mp hp
  have hh := divisorDyadicLabel_bounds H (slotTupleProduct p) (hn p hpt).1 (hn p hpt).2
  rw [he] at hh
  constructor
  · exact max_le (hn p hpt).1 hh.1.le
  · have ht : (2:ℝ)^i.val/2≤divisorDyadicScale i.val := le_max_right _ _
    linarith [hh.2]

omit [DecidableEq σ] in
lemma activeTupleDyad_scale_le (hi : activeTupleDyad tuples H i |>.Nonempty) :
    divisorDyadicScale i.val≤H := by
  obtain ⟨p,hp⟩ := hi
  exact activeTupleDyad_bounds tuples H hn i p hp |>.1.trans (hn p (Finset.mem_filter.mp hp).1).2

end

omit [DecidableEq σ] in
lemma slotTupleProduct_norm_bound (L : σ→EisIdeals) (H : σ→ℝ)
    (hzero : ∀ i,∀ P∈L i,P≠0) (hH : ∀ i,∀ P∈L i,𝒩 P≤H i)
    (p : σ→EisIdeal) (hp : ∀ i,p i∈L i) :
    1≤𝒩 (slotTupleProduct p) ∧ 𝒩 (slotTupleProduct p)≤∏ i,H i := by
  refine ⟨QuadraticMainBoundary.norm_one_le <| Finset.prod_ne_zero_iff.mpr fun i _ => hzero i _ <| hp i,?_⟩
  change 𝒩 (∏ i,p i)≤_
  rw [map_prod,Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => hH i _ <| hp i

end OAI.SevenEighths.InverseReflectedPhase
