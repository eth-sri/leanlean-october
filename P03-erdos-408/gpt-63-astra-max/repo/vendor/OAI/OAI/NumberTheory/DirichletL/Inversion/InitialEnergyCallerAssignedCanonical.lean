module

public import OAI.NumberTheory.DirichletL.Descent.SecondSquarefree
public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialEnergyCallerAssigned
open scoped Classical
open SevenEighths.InverseMoment SevenEighths.InverseInitialArithmetic
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]

def attach {J : ℕ} (x : Source (ι:=ι) 0) (q : Fin J→ι) : Source (ι:=ι) J where
  common := x.common
  divisor := x.divisor
  overlap := x.overlap
  frequency := x.frequency
  assigned := q

def erase {J : ℕ} (x : Source (ι:=ι) J) : Source (ι:=ι) 0 where
  common := x.common
  divisor := x.divisor
  overlap := x.overlap
  frequency := x.frequency
  assigned := Fin.elim0

omit [DecidableEq ι] in
@[simp] theorem erase_attach {J : ℕ} (x : Source (ι:=ι) 0) (q : Fin J→ι) :
    erase (attach x q) = x := by
  apply Source.ext <;> try rfl
  funext i
  exact Fin.elim0 i

omit [DecidableEq ι] in
theorem attach_injective {J : ℕ} :
    Function.Injective fun z : Source (ι:=ι) 0 × (Fin J→ι) => attach z.1 z.2 := by
  intro x y h
  apply Prod.ext
  · simpa using congrArg erase h
  · exact congrArg Source.assigned h

section
variable (J₁ J₂ : Finset σ)

def attachPair (z : Source (ι:=ι) 0 × (∀ i∈J₁,ι) × (∀ i∈J₂,ι)) :
    Source (ι:=ι) <| J₁.card+J₂.card :=
  attach z.1 <| pairedSlotAssignment J₁ J₂ z.2

omit [DecidableEq ι] [DecidableEq σ] in
theorem attachPair_injective :
    Function.Injective <| attachPair (ι:=ι) J₁ J₂ := by
  intro x y h
  have he := @attach_injective ι (J₁.card + J₂.card)
    (x.1,pairedSlotAssignment J₁ J₂ x.2) (y.1,pairedSlotAssignment J₁ J₂ y.2) h
  exact Prod.ext (congrArg (·.1) he)
    (pairedSlotAssignment_injective J₁ J₂
      (congrArg (·.2) he))

end

def assignedSource (S : Finset <| Source (ι:=ι) 0) (J₁ J₂ : Finset σ)
    (L₁ L₂ : σ→Finset ι) : Finset <| Source (ι:=ι) <| J₁.card+J₂.card :=
  (S ×ˢ ((J₁.pi L₁) ×ˢ (J₂.pi L₂))).filter
    (fun z=>∀ i,pairedSlotAssignment J₁ J₂ z.2 i∈z.1.common∪z.1.overlap) |>.image
      <| attachPair J₁ J₂

section
variable (J₁ J₂ : Finset σ) (a₁ a₂ : σ→ι→ℂ)

def coefficient (x : Source (ι:=ι) <| J₁.card+J₂.card) : ℂ :=
  star (slotAssignmentWeight J₁ a₁
    fun i hi=>x.assigned <| Fin.castAdd J₂.card <| J₁.equivFin ⟨i,hi⟩) *
    slotAssignmentWeight J₂ a₂
    (fun i hi=>x.assigned <| Fin.natAdd J₁.card <| J₂.equivFin ⟨i,hi⟩)

omit [DecidableEq ι] [DecidableEq σ] in
@[simp] theorem coefficient_attach
    (x : Source (ι:=ι) 0) (q : (∀ i∈J₁,ι) × (∀ i∈J₂,ι)) :
    coefficient J₁ J₂ a₁ a₂ (attachPair J₁ J₂ (x,q)) = pairedSlotWeight J₁ J₂ a₁ a₂ q := by
  simp only [coefficient,attachPair,attach,pairedSlotAssignment,
    Fin.addCases_left,Fin.addCases_right,indexedSlotAssignment_apply,pairedSlotWeight]

end

theorem assignedSource_sum (S : Finset <| Source (ι:=ι) 0) (J₁ J₂ : Finset σ)
    (L₁ L₂ : σ→Finset ι) (F : Source (ι:=ι) (J₁.card+J₂.card)→ℂ) :
    ∑ x∈assignedSource S J₁ J₂ L₁ L₂,F x =
      ∑ y∈S,∑ q∈(J₁.pi (L₁ ·∩(y.common∪y.overlap))) ×ˢ
        (J₂.pi (L₂ ·∩(y.common∪y.overlap))),F (attachPair J₁ J₂ (y,q)) := by
  rw [assignedSource,Finset.sum_image fun x _ y _ he=>attachPair_injective J₁ J₂ he,
    Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro y hy
  rw [←Finset.sum_filter]
  dsimp only
  rw [paired_assignment_filter]

theorem original_marks_eq_assigned (S : Finset <| Source (ι:=ι) 0)
    (J₁ J₂ : Finset σ) (L₁ L₂ : σ→Finset ι) (a₁ a₂ : σ→ι→ℂ)
    (w P : Source (ι:=ι) 0→ℂ) :
    (∑ y∈S,w y*(star (primeMark J₁ L₁ a₁ <| y.common∪y.overlap)*
      primeMark J₂ L₂ a₂ (y.common∪y.overlap))*P y) =
    ∑ x∈assignedSource S J₁ J₂ L₁ L₂,
      w (erase x)*coefficient J₁ J₂ a₁ a₂ x*P (erase x) := by
  rw [assignedSource_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [paired_primeMark_assignments]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [coefficient_attach]
  simp only [attachPair,erase_attach]

theorem assignedSource_support (S : Finset <| Source (ι:=ι) 0)
    (J₁ J₂ : Finset σ) (L₁ L₂ : σ→Finset ι)
    (hdiv : ∀ x∈S,x.divisor⊆x.common)
    {x : Source (ι:=ι) <| J₁.card+J₂.card} (hx : x∈assignedSource S J₁ J₂ L₁ L₂) :
    erase x∈S ∧ x.divisor⊆x.common ∧ ∀ i,x.assigned i∈x.common∪x.overlap := by
  obtain ⟨⟨y,q⟩,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hmem,hq⟩ := Finset.mem_filter.mp hy
  have hyS := Finset.mem_product.mp hmem |>.1
  exact ⟨by simpa only [attachPair,erase_attach] using hyS,hdiv y hyS,hq⟩

theorem coefficient_norm_le_one (S : Finset <| Source (ι:=ι) 0)
    (J₁ J₂ : Finset σ) (L₁ L₂ : σ→Finset ι) (a₁ a₂ : σ→ι→ℂ)
    (ha₁ : ∀ i∈J₁,∀ q∈L₁ i,‖a₁ i q‖≤1)
    (ha₂ : ∀ i∈J₂,∀ q∈L₂ i,‖a₂ i q‖≤1)
    {x : Source (ι:=ι) <| J₁.card+J₂.card} (hx : x∈assignedSource S J₁ J₂ L₁ L₂) :
    ‖coefficient J₁ J₂ a₁ a₂ x‖≤1 := by
  obtain ⟨⟨y,q⟩,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hmem,hq⟩ := Finset.mem_filter.mp hy
  have hq' : q∈(J₁.pi L₁ ×ˢ J₂.pi L₂).filter
      (∀ i,pairedSlotAssignment J₁ J₂ · i∈y.common∪y.overlap) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mp hmem |>.2,hq⟩
  rw [paired_assignment_filter] at hq'
  rw [coefficient_attach]
  apply pairedSlotWeight_norm_le_one <;> assumption

end OAI.SevenEighths.InverseInitialEnergyCallerAssigned

namespace OAI.SevenEighths.InverseInitialEnergyCallerSupport
open scoped Classical
open IdealMobiusDivisorSum SevenEighths.InverseMoment SevenEighths.InverseInitialArithmetic
open SevenEighths.InverseInitialQuotientGeometry
variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  (hp : ∀ i, p i ≠ 0) [MaximalSpans p]

variable {J : ℕ} (hinj : Function.Injective <| spans p)
  (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
include hinj hpr

include hp in

theorem actual_sector_energy (S : Finset <| Source (ι:=ι) J) (u : Eisˣ)
    (hdiv : ∀ x ∈ S, x.divisor ⊆ x.common)
    (hsupport : ∀ x ∈ S, ∀i,x.assigned i∈x.common∪x.overlap)
    (labels : EisIdeals) (rows : Finset Eis)
    (hlabels : ∀ f ∈ labels, f ≠ 0)
    (hchild : ∀ x ∈ S,
      (initialChild <| toTuple p <| sectorSource u x).2.1 ∈ labels ∧
      (initialChild <| toTuple p <| sectorSource u x).2.2 ∈ rows)
    (F : InitialChild → ℂ) :
    (∑ x ∈ S, ‖F <| initialChild <| toTuple p <| sectorSource u x‖^2) ≤
      ∑ t ∈ quotientSet p S, (idealDivisors t |>.card : ℝ)^J *
        ∑ f ∈ labels, (idealDivisors f |>.card : ℝ)^(J+1) *
          ∑ k ∈ rows, ‖F (t,f,k)‖^2 := by
  let T := S.image fun x => toTuple p <| sectorSource u x
  have hvalid : ∀ y ∈ T, InitialSourceValid y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact sourceTuple_valid p hp hpr x.common x.divisor x.overlap
      ((u:Eis)^5*x.frequency) x.assigned (hdiv x hx) <| hsupport x hx
  have he := initial_energy_projection T hvalid labels rows hlabels (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hchild x hx)
    (fun _ => 1) (fun _ _ => le_rfl) F
  simp only [one_mul] at he
  rw [show initialQuotientSet T = quotientSet p S from
    quotientSet_eq_initial p hp S u hdiv] at he
  have hs : (∑ y ∈ T, ‖F <| initialChild y‖^2) =
      ∑ x ∈ S, ‖F <| initialChild <| toTuple p <| sectorSource u x‖^2 := Finset.sum_image fun x _ y _ he => sectorSource_injective u <| toTuple_injective p hinj he
  linarith

include hp in

theorem actual_sector_signed_pair (S : Finset <| Source (ι:=ι) J) (u : Eisˣ)
    (hdiv : ∀ x ∈ S, x.divisor ⊆ x.common)
    (hsupport : ∀ x ∈ S, ∀i,x.assigned i∈x.common∪x.overlap)
    (labels : EisIdeals) (rows : Finset Eis)
    (hlabels : ∀ f ∈ labels, f ≠ 0)
    (hchild : ∀ x ∈ S,
      (initialChild <| toTuple p <| sectorSource u x).2.1 ∈ labels ∧
      (initialChild <| toTuple p <| sectorSource u x).2.2 ∈ rows)
    (c : Source (ι:=ι) J → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ x ∈ S, ‖c x‖ ≤ A) (F G : InitialChild → ℂ) :
    ‖∑ x ∈ S, c x * star (F <| initialChild <| toTuple p <| sectorSource u x) *
        G (initialChild <| toTuple p <| sectorSource u x)‖ ≤
      A * (Real.sqrt (∑ t ∈ quotientSet p S, (idealDivisors t |>.card : ℝ)^J *
        ∑ f ∈ labels, (idealDivisors f |>.card : ℝ)^(J+1) * ∑ k ∈ rows, ‖F (t,f,k)‖^2) *
        Real.sqrt (∑ t ∈ quotientSet p S, (idealDivisors t |>.card : ℝ)^J *
        ∑ f ∈ labels, (idealDivisors f |>.card : ℝ)^(J+1) * ∑ k ∈ rows, ‖G (t,f,k)‖^2)) := by
  let child := fun x : Source (ι:=ι) J => initialChild <| toTuple p <| sectorSource u x
  have hF := actual_sector_energy p hp hinj hpr S u hdiv hsupport labels rows hlabels hchild F
  calc
    _ ≤ ∑ x ∈ S, A * (‖F <| child x‖ * ‖G <| child x‖) :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro x hx
      simp only [norm_mul, norm_star]
      nlinarith [mul_le_mul_of_nonneg_right (hc x hx)
        (mul_nonneg (norm_nonneg <| F <| child x) <| norm_nonneg <| G <| child x)]
    _ = _ := by rw [Finset.mul_sum]
    _ ≤ _ :=
      le_trans (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt S _ _) hA) <| mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt <| actual_sector_energy p hp hinj hpr S u hdiv hsupport labels rows hlabels hchild G)
        (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _) hA

end OAI.SevenEighths.InverseInitialEnergyCallerSupport

namespace OAI.SevenEighths.InverseInitialEnergyCallerAssignedPair
open scoped Classical
open IdealMobiusDivisorSum InverseMoment InverseInitialArithmetic InverseInitialQuotientGeometry
open InverseInitialEnergyCallerAssigned
variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
  (p:ι→Eis)(hp:∀i,p i≠0) [MaximalSpans p]

omit [DecidableEq ι] in
theorem child_erase {J:ℕ}(u:Eisˣ)(x:Source (ι:=ι) J) :
    initialChild (toTuple p <| sectorSource u <| erase x)=
      initialChild (toTuple p <| sectorSource u x) := rfl

include hp in

theorem original_assigned_pair
    (hinj:Function.Injective <| spans p)
    (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (S:Finset <| Source (ι:=ι) 0)(u:Eisˣ)
    (J₁ J₂:Finset σ)(L₁ L₂:σ→Finset ι)(a₁ a₂:σ→ι→ℂ)
    (ha₁:∀i∈J₁,∀q∈L₁ i,‖a₁ i q‖≤1)
    (ha₂:∀i∈J₂,∀q∈L₂ i,‖a₂ i q‖≤1)
    (hdiv:∀x∈S,x.divisor⊆x.common)
    (labels:EisIdeals)(rows:Finset Eis)
    (hlabels:∀f∈labels,f≠0)
    (hchild:∀x∈S,(initialChild <| toTuple p <| sectorSource u x).2.1∈labels ∧
      (initialChild <| toTuple p <| sectorSource u x).2.2∈rows)
    (c:Source (ι:=ι) 0→ℂ)(A:ℝ)(hA:0≤A)(hc:∀x∈S,‖c x‖≤A)
    (F G:InitialChild→ℂ) :
    ‖∑x∈S,c x*(star (primeMark J₁ L₁ a₁ <| x.common∪x.overlap)*
      primeMark J₂ L₂ a₂ (x.common∪x.overlap))*
      (star (F <| initialChild <| toTuple p <| sectorSource u x)*
        G (initialChild <| toTuple p <| sectorSource u x))‖≤
      A*(Real.sqrt (∑t∈quotientSet p <| assignedSource S J₁ J₂ L₁ L₂,
        (idealDivisors t |>.card:ℝ)^(J₁.card+J₂.card)*
        ∑f∈labels,(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1)*
          ∑k∈rows,‖F (t,f,k)‖^2)*
        Real.sqrt (∑t∈quotientSet p <| assignedSource S J₁ J₂ L₁ L₂,
        (idealDivisors t |>.card:ℝ)^(J₁.card+J₂.card)*
        ∑f∈labels,(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1)*
          ∑k∈rows,‖G (t,f,k)‖^2)) := by
  let T := assignedSource S J₁ J₂ L₁ L₂
  have hs (x:Source (ι:=ι) <| J₁.card+J₂.card)(hx:x∈T) :=
    assignedSource_support S J₁ J₂ L₁ L₂ hdiv hx
  have hcoeff (x:Source (ι:=ι) <| J₁.card+J₂.card)(hx:x∈T) :
      ‖c (erase x)*coefficient J₁ J₂ a₁ a₂ x‖≤A := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (coefficient_norm_le_one S J₁ J₂ L₁ L₂ a₁ a₂ ha₁ ha₂ hx)
      (norm_nonneg _) |>.trans <| by simpa using hc (erase x) (hs x hx).1
  rw [original_marks_eq_assigned S J₁ J₂ L₁ L₂ a₁ a₂ c
    fun x=>star (F <| initialChild <| toTuple p <| sectorSource u x)*
      G (initialChild <| toTuple p <| sectorSource u x)]
  simp only [child_erase,←mul_assoc]
  simpa only [←mul_assoc] using InverseInitialEnergyCallerSupport.actual_sector_signed_pair p hp hinj hpr T u
    (fun x hx=>hs x hx |>.2.1) (fun x hx=>hs x hx |>.2.2) labels rows hlabels
    (fun x hx=>hchild (erase x) (hs x hx).1)
    (fun x=>c (erase x)*coefficient J₁ J₂ a₁ a₂ x) A hA hcoeff F G

end OAI.SevenEighths.InverseInitialEnergyCallerAssignedPair

namespace OAI.SevenEighths.InverseInitialEnergyCallerAssignedCanonical
open scoped Classical
open CompletedGauss IdealMobiusDivisorSum InverseMoment InverseInitialArithmetic
open InverseInitialQuotientGeometry InverseInitialEnergyCallerAssigned
open InverseInitialEnergyCallerOpposite InverseInitialEnergyCallerCanonical
open InverseInitialClippedColumns
variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
  (p:ι→Eis)(hp:∀i,p i≠0) [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem original_assigned_canonical_pair
    (hinj:Function.Injective <| spans p)
    (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (S:Finset <| Source (ι:=ι) 0)(u:Eisˣ)
    (J₁ J₂:Finset σ)(L₁ L₂:σ→Finset ι)(a₁ a₂:σ→ι→ℂ)
    (ha₁:∀i∈J₁,∀q∈L₁ i,‖a₁ i q‖≤1)
    (ha₂:∀i∈J₂,∀q∈L₂ i,‖a₂ i q‖≤1)
    (hdiv:∀x∈S,x.divisor⊆x.common)
    (labels:EisIdeals)(rows:Finset Eis)
    (hlabels:∀f∈labels,f≠0)(hneg:∀k∈rows,-k∈rows)
    (hchild:∀x∈S,(initialChild <| toTuple p <| sectorSource u x).2.1∈labels ∧
      (initialChild <| toTuple p <| sectorSource u x).2.2∈rows)
    (c:Source (ι:=ι) 0→ℂ)(A:ℝ)(hA:0≤A)(hc:∀x∈S,‖c x‖≤A)
    (pool:Finset ι)(Ψ₁ Ψ₂:Eis→*ℂ)(j:Eis)(slots₁ slots₂:Finset σ)
    (W₁ W₂:ℝ→ℂ)(X₁ X₂:ℝ){Z:ℝ}(hZ:0<Z)(F B₁ B₂:ℝ)
    (hmoment₁:∀t∈quotientSet p <| assignedSource S J₁ J₂ L₁ L₂,
      normalizedColumnEnergy p hp hcop hg pool Ψ₁ (j*primaryGenerator t)
        slots₁ L₁ a₁ labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
        W₁ X₁ Z F≤B₁)
    (hmoment₂:∀t∈quotientSet p <| assignedSource S J₁ J₂ L₁ L₂,
      normalizedColumnEnergy p hp hcop hg pool Ψ₂ (j*primaryGenerator t)
        slots₂ L₂ a₂ labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
        W₂ X₂ Z F≤B₂) :
    ‖∑x∈S,c x*(star (primeMark J₁ L₁ a₁ <| x.common∪x.overlap)*
      primeMark J₂ L₂ a₂ (x.common∪x.overlap))*
      (star (child p hp hcop hg pool Ψ₁ j slots₁ L₁ a₁ W₁ X₁
          <| initialChild <| toTuple p <| sectorSource u x)*
        child p hp hcop hg pool Ψ₂ j slots₂ L₂ a₂ W₂ X₂
          (negativeChild <| initialChild <| toTuple p <| sectorSource u x))‖≤
      A*(Z^F*∑t∈quotientSet p <| assignedSource S J₁ J₂ L₁ L₂,
        (idealDivisors t |>.card:ℝ)^(J₁.card+J₂.card))*(Real.sqrt B₁*Real.sqrt B₂) := by
  let T := quotientSet p <| assignedSource S J₁ J₂ L₁ L₂
  let f := child p hp hcop hg pool Ψ₁ j slots₁ L₁ a₁ W₁ X₁
  let g := child p hp hcop hg pool Ψ₂ j slots₂ L₂ a₂ W₂ X₂
  have h₁ := energy_le_moment p hp hcop hg pool Ψ₁ j slots₁ L₁ a₁ W₁ X₁
    (J₁.card+J₂.card) T labels rows hZ F B₁ hmoment₁
  have h₂ := energy_le_moment p hp hcop hg pool Ψ₂ j slots₂ L₂ a₂ W₂ X₂
    (J₁.card+J₂.card) T labels rows hZ F B₂ hmoment₂
  rw [←energy_neg_rows T labels rows hneg (J₁.card+J₂.card) g] at h₂
  apply InverseInitialEnergyCallerAssignedPair.original_assigned_pair p hp hinj hpr
    S u J₁ J₂ L₁ L₂ a₁ a₂ ha₁ ha₂ hdiv labels rows hlabels hchild c A hA hc f
    (fun k=>g <| negativeChild k) |>.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt h₁)
        (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _) hA) <| by
      rw [sqrt_pair_mass _ B₁ B₂ <| mul_nonneg (Real.rpow_nonneg hZ.le _)
        <| Finset.sum_nonneg fun t ht=>by positivity]
      ring

end OAI.SevenEighths.InverseInitialEnergyCallerAssignedCanonical
