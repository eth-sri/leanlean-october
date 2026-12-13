module

public import OAI.NumberTheory.DirichletL.Inversion.FirstPriorityParents
public import OAI.NumberTheory.DirichletL.Descent.PrincipalSelectorMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentGlobalPrincipalMass
open scoped Classical
open InverseFirstPriorityParents InverseInitialArithmetic ActualEisensteinCubic FirstPassCubeLabels
open SecondPassArithmetic
open IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open ConcreteTraceCRT (eisEmbedding)

abbrev Core (ι : Type*) := CubeCoordinates ι×Finset ι×Finset ι

section
variable {ι : Type*}

def core {Jo : ℕ} (x : Source ι Jo) : Core ι :=
  (x.cube,x.firstCommon,x.quotientSupport)

variable [DecidableEq ι] (p : ι→Eis)

def divisorTarget (q : Core ι) : EisIdeal :=
  sourceIdeal p q.1.support*sourceIdeal p q.2.1*sourceIdeal p q.2.2

lemma divisorTarget_ne_zero (hp : ∀i,p i≠0)
    [MaximalSpans p] (q : Core ι) : divisorTarget p q≠0 :=
  mul_ne_zero (mul_ne_zero (sourceIdeal_ne_zero p hp _) <| sourceIdeal_ne_zero p hp _)
    <| sourceIdeal_ne_zero p hp _

variable (hp : ∀i,p i≠0) [MaximalSpans p]
  (hinj : Function.Injective <| spans p) {Jo : ℕ}

lemma firstDivisor_dvd_target (x : Source ι Jo) (hx : SourceValid p x) :
    sourceIdeal p x.firstDivisor∣divisorTarget p (core x) := by
  have hd := sourceIdeal_dvd p _ _ hx.first_divisor
  rw [sourceIdeal_union p _ _ hx.common_disjoint] at hd
  apply hd.trans
  rw [mul_comm <| sourceIdeal p x.firstCommon]
  exact dvd_mul_right _ _

include hp hinj in
theorem core_fiber_card (S : Finset <| Source ι Jo) (q : Core ι)
    (hS : ∀x∈S,SourceValid p x) (hq : ∀x∈S,core x=q) :
    S.card≤(idealDivisors <| divisorTarget p q).card^(Jo+1) := by
  let D := idealDivisors <| divisorTarget p q
  have hD := divisorTarget_ne_zero p hp q
  let encode (x : S) : D×(Fin Jo→D) :=
    (⟨sourceIdeal p x.val.firstDivisor,mem_idealDivisors hD |>.mpr <| by
      simpa only [hq x.val x.property] using firstDivisor_dvd_target p x.val <| hS x.val x.property⟩,
      fun i=>⟨x.val.oldAssigned i |>.val,mem_idealDivisors hD |>.mpr <| by
        have hh := hS x.val x.property |>.old_support i
        change (x.val.oldAssigned i).val∣divisorTarget p (core x.val) at hh
        simpa only [hq x.val x.property] using hh⟩)
  have hi : Function.Injective encode := by
    intro x y he
    have hk := hq x.val x.property |>.trans (hq y.val y.property).symm
    have hd : x.val.firstDivisor=y.val.firstDivisor :=
      sourceIdeal_injective p hinj (congrArg (·.1.val) he)
    have ho : x.val.oldAssigned=y.val.oldAssigned := by
      funext i
      apply Subtype.ext
      exact congrArg (fun z=>z.2 i |>.val) he
    apply Subtype.ext
    exact Source.ext (congrArg Prod.fst hk) (congrArg (·.2.1) hk) hd
      (congrArg (·.2.2) hk) ho
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,D,pow_succ,mul_comm] using (Fintype.card_le_of_injective encode hi)

end

theorem core_fiber_small_power (Jmax : ℕ) (eps : ℝ) (heps : 0<eps) :
    ∃C : ℝ,0<C ∧ ∀{ι : Type*}[DecidableEq ι](p : ι→Eis)(_hp : ∀i,p i≠0)
    [MaximalSpans p]
    (_hinj : Function.Injective <| spans p)
    (Jo : ℕ),Jo≤Jmax → ∀(S : Finset <| Source ι Jo)(q : Core ι),
    (∀x∈S,SourceValid p x) → (∀x∈S,core x=q) →
    (S.card:ℝ)≤C*𝒩 (divisorTarget p q)^eps := by
  obtain ⟨D,hD,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power
    (eps/(Jmax+1)) <| by positivity
  refine ⟨D^(Jmax+1),by positivity,?_⟩
  intro ι _ p hp _ hinj Jo hJo S q hS hq
  have h0 := divisorTarget_ne_zero p hp q
  have hcard :=
    core_fiber_card p hp hinj S q hS hq |>.trans
      <| Nat.pow_le_pow_right (InverseInitialFibers.divisor_card_pos _ h0) <| Nat.add_le_add_right hJo 1
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv _ h0) <| Jmax+1
  apply (show (S.card:ℝ)≤(idealDivisors (divisorTarget p q) |>.card:ℝ)^(Jmax+1) by exact_mod_cast hcard).trans
  apply hb.trans_eq
  rw [mul_pow]
  congr 1
  rw [←Real.rpow_natCast,←Real.rpow_mul <| Nat.cast_nonneg _]
  congr 1
  push_cast
  field_simp

section
variable {ι : Type*} [DecidableEq ι] (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
include hp

lemma divisorTarget_norm_bound (q : Core ι) (B V T : ℝ)
    (hB : 0≤B) (hV : 0≤V) (_hT : 0≤T)
    (hb₁ : ‖eisEmbedding <| primeProduct p q.1.support q.1.leftExponent‖^2≤B)
    (hb₂ : ‖eisEmbedding <| primeProduct p q.1.support q.1.rightExponent‖^2≤B)
    (hC : primeProductNorm p q.2.1≤V) (ht : primeProductNorm p q.2.2≤T) :
    𝒩 (divisorTarget p q)≤B^2*V*T := by
  unfold divisorTarget
  simp only [map_mul,Nat.cast_mul,sourceIdeal,←eisEmbedding_norm_sq_eq_absNorm_span]
  change primeProductNorm p q.1.support*primeProductNorm p q.2.1*primeProductNorm p q.2.2≤_
  exact mul_le_mul (mul_le_mul (cubeCoordinates_radical_bound p hp q.1 B hB hb₁ hb₂)
    hC (primeProductNorm_pos p hp _).le <| sq_nonneg _) ht (primeProductNorm_pos p hp _).le
    <| mul_nonneg (sq_nonneg _) hV

lemma support_family_card (hinj : Function.Injective <| spans p)
    (S : Finset <| Finset ι) (U : ℝ) (hU : 0<U) (hS : ∀A∈S,primeProductNorm p A≤U) :
    (S.card:ℝ)≤128*U := by
  by_cases h1 : 1≤U
  · simpa only [Finset.card_image_of_injective S <| sourceIdeal_injective p hinj] using (DescentFiberCost.finite_ideal_count_real (S.image <| sourceIdeal p) U h1
        (by intro I hI;obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hI;exact sourceIdeal_ne_zero p hp A)
        <| by
          intro I hI
          obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hI
          simpa only [sourceIdeal,←eisEmbedding_norm_sq_eq_absNorm_span,primeProductNorm] using hS A hA)

  · rw [show S=∅ by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro A hA
        exact h1 <| primeProductNorm_ge_one p hp A |>.trans <| hS A hA]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end

theorem original_source_card (Jmax : ℕ) (eps : ℝ) (heps : 0<eps) :
    ∃C : ℝ,0<C ∧ ∀{ι : Type*}[DecidableEq ι](p : ι→Eis)(_hp : ∀i,p i≠0)
    [MaximalSpans p]
    (_hinj : Function.Injective <| spans p)
    (Jo : ℕ),Jo≤Jmax → ∀(S : Finset <| Source ι Jo)(B H V T : ℝ),
    1≤B → 0≤H → 0<V → 0<T → (∀x∈S,SourceValid p x) →
    (∀x∈S,‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤B) →
    (∀x∈S,‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤B) →
    (∀x∈S,‖eisEmbedding <| ∏i∈cubeActiveSupport x.cube.support
      (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit,p i‖≤H) →
    (∀x∈S,primeProductNorm p x.firstCommon≤V) →
    (∀x∈S,primeProductNorm p x.quotientSupport≤T) →
    (S.card:ℝ)≤C*B^(1+eps)*H*V*T*(B^2*V*T)^eps := by
  obtain ⟨Cf,hCf,hfiber⟩ := core_fiber_small_power Jmax eps heps
  obtain ⟨Cb,hCb,hcube⟩ := cube_coordinates_parity_count eps heps
  refine ⟨Cf*Cb*128^2,by positivity,?_⟩
  intro ι _ p hp _ hinj Jo hJo S B H V T hB hH hV hT hS hleft hright hactive hcommon hquot
  let Q := S.image core
  let bs := S.image Source.cube
  let cs := S.image Source.firstCommon
  let ts := S.image Source.quotientSupport
  have hbcount := hcube p hp hinj bs B H hB hH
    (by intro b hb;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb;exact hS x hx |>.admissible)
    (by intro b hb;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb;exact hleft x hx)
    (by intro b hb;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb;exact hright x hx)
    <| by intro b hb;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb;exact hactive x hx
  have hccount := support_family_card p hp hinj cs V hV
    <| by intro A hA;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hA;exact hcommon x hx
  have htcount := support_family_card p hp hinj ts T hT
    <| by intro A hA;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hA;exact hquot x hx
  have hsub : Q⊆bs×ˢ(cs×ˢts) := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hx⟩⟩
  have hQcard : (Q.card:ℝ)≤Cb*B^(1+eps)*H*(128*V)*(128*T) := by
    have hh : (Q.card:ℝ)≤(bs.card:ℝ)*((cs.card:ℝ)*(ts.card:ℝ)) := by
      exact_mod_cast Finset.card_le_card hsub |>.trans_eq <| by simp
    apply hh.trans
    calc
      _ ≤ Cb*B^(1+eps)*H*(128*V*(128*T)) := by gcongr
      _ = _ := by ring
  have hF (q : Core ι) (hq : q∈Q) :
      ((S.filter (core ·=q)).card:ℝ)≤Cf*(B^2*V*T)^eps := by
    have hf := hfiber p hp hinj Jo hJo (S.filter (core ·=q)) q
      (fun x hx=>hS x (Finset.mem_filter.mp hx).1) fun x hx=>Finset.mem_filter.mp hx |>.2
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    apply hf.trans
    apply mul_le_mul_of_nonneg_left _ hCf.le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (divisorTarget_norm_bound p hp (core x) B V T (zero_le_one.trans hB) hV.le hT.le
        (hleft x hx) (hright x hx) (hcommon x hx) <| hquot x hx) heps.le
  have he : (S.card:ℝ)=∑q∈Q,((S.filter (core ·=q)).card:ℝ) := by
    calc
      _ = ∑q∈Q,∑_x∈S.filter fun x=>core x=q,(1:ℝ) :=
        Eq.trans (by simp) (Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem core hx) _).symm
      _ = _ := by simp
  rw [he]
  calc
    _ ≤ (Q.card:ℝ)*(Cf*(B^2*V*T)^eps) :=
      le_of_le_of_eq (Finset.sum_le_sum hF) <| by simp
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_right hQcard <| by positivity) <| by ring

open InverseMoment

section
variable {ι : Type*} [DecidableEq ι]

def principalSupport {Jo : ℕ}
    (extra : CubeCoordinates ι→Finset ι) (negative : Bool) (x : Source ι Jo) : Finset ι :=
  extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon)∪x.quotientSupport

lemma principalSupport_norm (p : ι→Eis) (hp : ∀i,p i≠0)
    [MaximalSpans p] {Jo : ℕ}
    (extra : CubeCoordinates ι→Finset ι) (negative : Bool) (x : Source ι Jo)
    (hx : SourceValid p x) (hextra : extra x.cube⊆x.cube.support)
    (B V T : ℝ) (hB : 0≤B) (hV : 0≤V)
    (hb₁ : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤B)
    (hb₂ : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤B)
    (hC : primeProductNorm p x.firstCommon≤V) (ht : primeProductNorm p x.quotientSupport≤T) :
    primeProductNorm p (principalSupport extra negative x)≤B^2*V*T := by
  have hh := first_whole_extracted_norm p hp x.cube hx.admissible x.firstCommon (extra x.cube)
    hextra negative B hB hb₁ hb₂
  unfold principalSupport
  apply primeProductNorm_union_le_mul p hp _ _ |>.trans
  exact mul_le_mul (hh.trans <| mul_le_mul_of_nonneg_left hC <| sq_nonneg _) ht
    (primeProductNorm_pos p hp _).le <| mul_nonneg (sq_nonneg _) hV

end

theorem original_weighted_mass (Jmax : ℕ) (eps : ℝ) (heps : 0<eps) :
    ∃C : ℝ,0<C ∧ ∀{ι : Type*}[DecidableEq ι](p : ι→Eis)(_hp : ∀i,p i≠0)
    [MaximalSpans p]
    (_hinj : Function.Injective <| spans p)
    (Jo : ℕ),Jo≤Jmax → ∀(S : Finset <| Source ι Jo)(B H V T a : ℝ),
    1≤B → 0≤H → 0<V → 0<T → 0≤a → (∀x∈S,SourceValid p x) →
    (∀x∈S,‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤B) →
    (∀x∈S,‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤B) →
    (∀x∈S,‖eisEmbedding <| ∏i∈cubeActiveSupport x.cube.support
      (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit,p i‖≤H) →
    (∀x∈S,primeProductNorm p x.firstCommon≤V) →
    (∀x∈S,primeProductNorm p x.quotientSupport≤T) →
    ∀(extra : CubeCoordinates ι→Finset ι)(negative : Bool),
    (∀x∈S,extra x.cube⊆x.cube.support) →
    (∑x∈S,(primeProductNorm p <| principalSupport extra negative x)^a)≤
      C*B^(1+eps)*H*V*T*(B^2*V*T)^(eps+a) := by
  obtain ⟨C,hC,hcount⟩ := original_source_card Jmax eps heps
  refine ⟨C,hC,?_⟩
  intro ι _ p hp _ hinj Jo hJo S B H V T a hB hH hV hT ha hS hb₁ hb₂ hactive hcommon hquot extra negative hextra
  have hcard := hcount p hp hinj Jo hJo S B H V T hB hH hV hT hS hb₁ hb₂ hactive hcommon hquot
  calc
    _ ≤ (S.card:ℝ)*(B^2*V*T)^a :=
      le_of_le_of_eq (Finset.sum_le_sum fun x hx=>
      Real.rpow_le_rpow (primeProductNorm_pos p hp _).le
        (principalSupport_norm p hp extra negative x (hS x hx) (hextra x hx) B V T (zero_lt_one.trans_le hB).le hV.le
          (hb₁ x hx) (hb₂ x hx) (hcommon x hx) <| hquot x hx) ha) <| by simp
    _ ≤ _ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hcard <| by positivity) <| by rw [mul_assoc,←Real.rpow_add (by positivity : 0<B^2*V*T)]

lemma weighted_mass_power (Z ell R Bfirst t eta eps a : ℝ) (hZ : 0<Z) :
    (Z^(ell+eta))^(1+eps)*Z^((R+eta)/2)*Z^(Bfirst+eta)*Z^(t+eta)*
      ((Z^(ell+eta))^2*Z^(Bfirst+eta)*Z^(t+eta))^(eps+a)=
    Z^(ell+R/2+Bfirst+t+7*eta/2+eps*(3*ell+Bfirst+t+5*eta)+a*(2*ell+Bfirst+t+4*eta)) := by
  rw [←Real.rpow_mul hZ.le,←Real.rpow_mul_natCast hZ.le]
  repeat rw [←Real.rpow_add hZ]
  rw [←Real.rpow_mul hZ.le,←Real.rpow_add hZ]
  congr 1
  norm_num
  ring

end OAI.SevenEighths.InverseMomentGlobalPrincipalMass
