module

public import OAI.NumberTheory.DirichletL.Descent.ShortReflectedPower
public import OAI.NumberTheory.DirichletL.Descent.SecondNormalizedEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseShortCanonicalNormalization
open scoped Classical ContDiff
open IdealMobiusDivisorSum

lemma normalization_norm_sq (Z N V : ℝ) (hZ : 0<Z) (x : ℂ) :
    ‖((Z^(-(N+V)/2):ℝ):ℂ)*((Real.sqrt <| Z^N:ℝ):ℂ)*x‖^2 =
      Z^(-V)*‖x‖^2 := by
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg <| Real.rpow_nonneg hZ.le _,Real.norm_of_nonneg <| Real.sqrt_nonneg _,mul_pow,mul_pow,
    Real.sq_sqrt <| Real.rpow_nonneg hZ.le _,←Real.rpow_mul_natCast hZ.le _ 2,
    ←Real.rpow_add hZ]
  congr 2
  norm_num

lemma divisor_weight_sum (K : ℕ) (L ε : ℝ) (hL : 0≤L) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (Z V : ℝ),1≤Z → 0≤V → V≤L →
      ∀ labels : EisIdeals,
      (∀ f∈labels,f≠0 ∧ 𝒩 f≤Z^V) →
      (∑ f∈labels,(idealDivisors f |>.card:ℝ)^(9+4*K))≤C*Z^(V+ε) := by
  let n := 9+4*K
  have hn : (0:ℝ)<n := by dsimp [n]; positivity
  let δ := ε/((L+1)*(n:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨D,hD,hd⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
  refine ⟨128*D^n,by positivity,?_⟩
  intro Z V hZ hV hVL labels hf
  have hz := zero_lt_one.trans_le hZ
  have hbudget : L*(δ*(n:ℝ))≤ε := by
    have heq : (L+1)*(δ*(n:ℝ))=ε := by dsimp [δ]; field_simp
    nlinarith [mul_pos hδ hn]
  have hb (f : EisIdeal) (hfl : f∈labels) :
      (idealDivisors f |>.card:ℝ)^n≤D^n*Z^ε := by
    have hfN : 𝒩 f≤Z^L :=
      hf f hfl |>.2.trans <| Real.rpow_le_rpow_of_exponent_le hZ hVL
    calc
      _ ≤ (D*𝒩 f^δ)^n := by gcongr; exact hd f (hf f hfl).1
      _ = D^n*𝒩 f^(δ*(n:ℝ)) := by
        rw [mul_pow,Real.rpow_mul_natCast <| Nat.cast_nonneg _]
      _ ≤ D^n*(Z^L)^(δ*(n:ℝ)) := by gcongr
      _ = D^n*Z^(L*(δ*(n:ℝ))) := by rw [←Real.rpow_mul hz.le]
    gcongr
  exact le_trans
    (le_of_le_of_eq (Finset.sum_le_sum hb) <| by rw [Finset.sum_const,nsmul_eq_mul])
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_right (DescentFiberCost.finite_ideal_count_real labels (Z^V)
      (Real.one_le_rpow hZ hV) (fun f hfl => hf f hfl |>.1) fun f hfl => hf f hfl |>.2) <| by positivity) <| by rw [Real.rpow_add hz]; ring

lemma rowTwist_label_transfer (Ψ : Eis→*ℂ) (m a f k : Eis) :
    CanonicalRowCompletion.rowTwist Ψ m (a*f) k =
      CanonicalRowCompletion.rowTwist Ψ m f (a^4*k) := by
  have he : m^6*(a*f)^4*k=m^6*f^4*(a^4*k) := by ring
  unfold CanonicalRowCompletion.rowTwist
  rw [he]

lemma label_eq_rowUnit_generator (f : EisIdeal) (hf : f≠0) (g : Eis)
    (hg : ⟮g⟯=f) :
    g=(CompletedUnitRows.rowUnit g).val*ConcretePrimeRowBridge.idealGenerator f := by
  have hh := CompletedUnitRows.rowUnit_spec g <| by
    intro he
    apply hf
    rw [←hg,he,Ideal.span_singleton_zero]
    rfl
  rw [hg] at hh
  exact hh.symm

end OAI.SevenEighths.InverseShortCanonicalNormalization

namespace OAI.SevenEighths.InverseCanonicalShortAttachment
open scoped Classical ContDiff
open ConcretePrimeRowBridge CanonicalQuadraticSieve InverseMoment
universe u v

variable {σ : Type u}

section
variable (F : EisIdeals)

def idealLists (lists : σ→Finset (primePool F)) (j : σ) : EisIdeals :=
  lists j |>.image Subtype.val

section
variable (a : σ→primePool F→ℂ) (j : σ)

def transportCoeff (P : EisIdeal) : ℂ :=
  if h:P∈primePool F then a j ⟨P,h⟩ else 0

@[simp] theorem transportCoeff_val (i : primePool F) :
    transportCoeff F a j i.val=a j i := by simp [transportCoeff]

end

def idealWeights (lists : σ→Finset (primePool F)) (a : σ→primePool F→ℂ)
    (j : σ) (P : idealLists F lists j) : ℂ := transportCoeff F a j P.val

end

lemma tuple_mark_product [Fintype σ] [DecidableEq σ]
    (lists : σ→EisIdeals) (w : ∀j,lists j→ℂ) (A : EisIdeal) :
    tupleDivisibilityMark lists w A=
      ∏j,∑P:lists j,if P.val∣A then w j P else 0 := by
  unfold tupleDivisibilityMark
  exact Eq.trans (by
      apply Finset.sum_congr rfl
      intro p hp
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      simp)
    (Fintype.prod_sum fun j (P : lists j)=>if P.val∣A then w j P else 0).symm

section
variable [DecidableEq σ] (F : EisIdeals) (slots : Finset σ)
  (lists : σ→Finset (primePool F))

theorem indexed_mark_eq_tuple (a : σ→primePool F→ℂ) (A : EisIdeal) :
    indexedIdealMark (fun i:primePool F=>i.val) slots lists a A=
      tupleDivisibilityMark (fun j:slots=>idealLists F lists j.val)
        (idealWeights F lists a ·.val) A := by
  rw [tuple_mark_product]
  unfold indexedIdealMark
  rw [←Finset.prod_coe_sort slots]
  apply Finset.prod_congr rfl
  intro j hj
  change _ = ∑P:idealLists F lists j.val,if P.val∣A then transportCoeff F a j.val P.val else 0
  rw [Finset.sum_coe_sort (idealLists F lists j.val) fun P =>if P∣A then transportCoeff F a j.val P else 0]
  change (∑i∈lists j.val,if i.val∣A then a j.val i else 0)=
    ∑P∈lists j.val |>.image Subtype.val,if P∣A then transportCoeff F a j.val P else 0
  simp

lemma idealLists_disjoint
    (h : (slots:Set σ).Pairwise fun j k=>Disjoint (lists j) <| lists k) :
    Pairwise fun j k:slots=>Disjoint (idealLists F lists j.val) <| idealLists F lists k.val := by
  intro j k hjk
  apply Finset.disjoint_left.mpr
  intro P hP hQ
  obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hP
  obtain ⟨i',hi',he'⟩:=Finset.mem_image.mp hQ
  have hii := Subtype.ext <| he.trans he'.symm
  exact Finset.disjoint_left.mp (h j.property k.property fun he=>hjk <| Subtype.ext he) hi <| hii.symm ▸ hi'

end

lemma idealLists_prime_data (F : EisIdeals)
    (hF : ∀I∈F,Admissible I) (lists : σ→Finset (primePool F))
    (j : σ) (P : EisIdeal) (hP : P∈idealLists F lists j) :
    P.IsMaximal ∧ goodLambda∉P ∧ Prime P ∧ ringChar (Eis⧸P)≠2 := by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hP
  refine ⟨inferInstance,poolGood F hF i,?_,poolOdd F hF i⟩
  exact Ideal.prime_of_isPrime (NeZero.ne i.val) inferInstance

end OAI.SevenEighths.InverseCanonicalShortAttachment
