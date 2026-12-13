module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryRelativeSlots
public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryUniformTests
public import OAI.NumberTheory.DirichletL.Moments.AllocatedNaturalSource
public import OAI.NumberTheory.DirichletL.Moments.NaturalRadialCutoff

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentOriginalReflectionErrorMass
open scoped Classical ContDiff
open HeckeFamily HeckeDyadic HeckePrimeAnnular CenteredMomentCounting
open CenteredMomentComparisonReflection

lemma annularWeight_zero_norm (W : ℝ→ℂ) (D freq : ℝ) (hD : 0<D)
    (I : HeckeIdeal) (hI : I≠0) :
    ‖annularWeight W D 0 freq I‖=‖W <| 𝒩 I/D‖ := by
  rw [annularWeight,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos <| div_pos (by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI) hD]
  simp

section
variable (χ : Character) (W : ℝ→ℂ)

lemma actual_coefficient_norm (D freq B : ℝ)
    (hD : 0<D) (hB : 0≤B) (hW : ∀x,‖W x‖≤B) (I : HeckeIdeal) :
    ‖idealCoeff χ I*annularWeight W D 0 freq I‖≤B := by
  by_cases hI:I=0
  · subst I
    simpa only [idealCoeff_zero,zero_mul,norm_zero] using hB
  rw [norm_mul,annularWeight_zero_norm W D freq hD I hI]
  exact mul_le_mul (idealCoeff_norm_le_one χ I) (hW _) (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul B

lemma actual_coefficient_support (b D freq : ℝ)
    (hD : 0<D) (hs : Function.support W⊆Set.Iic b) (I : HeckeIdeal)
    (hne : idealCoeff χ I*annularWeight W D 0 freq I≠0) :
    𝒩 I≤max 1 b*D := by
  exact div_le_iff₀ hD |>.mp (hs <| by
    intro hz
    exact hne <| by simp only [annularWeight,hz,zero_mul,mul_zero]) |>.trans
    <| mul_le_mul_of_nonneg_right (le_max_right 1 b) hD.le

lemma polynomial_all_ideals (D freq : ℝ) :
    polynomial χ false W D 0 freq=
      (D:ℂ)^(-(1/2:ℂ))*∑'I:HeckeIdeal,idealCoeff χ I*annularWeight W D 0 freq I := by
  unfold polynomial
  congr 1
  have he:(∑'I:NonzeroIdeal,idealCoeff χ I.val*annularWeight W D 0 freq I.val)=
      ∑'I:HeckeIdeal,idealCoeff χ I*annularWeight W D 0 freq I:=by
    apply tsum_subtype_eq_of_support_subset (s:={I:HeckeIdeal|I≠0})
      (f:=fun I:HeckeIdeal=>idealCoeff χ I*annularWeight W D 0 freq I)
    intro I hI hz
    subst I
    exact hI <| by norm_num
  simpa only [summand,coefficient,Bool.false_eq_true,ite_false,HeckeDyadic.norm,
    annularWeight,mul_assoc] using he

end

lemma normalized_linear_bound (D c : ℝ) (hD : 0<D) (v : ℂ)
    (hv : ‖v‖≤c*D) : ‖(D:ℂ)^(-(1/2:ℂ))*v‖≤c*Real.sqrt D := by
  rw [inverse_half_power D hD.le,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg <| Real.sqrt_nonneg D]
  have hd:D/Real.sqrt D=Real.sqrt D:=by
    apply div_eq_iff (Real.sqrt_pos.mpr hD).ne' |>.mpr
    simpa only [pow_two] using Real.sq_sqrt hD.le |>.symm
  calc
    _ ≤ _:=mul_le_mul_of_nonneg_left hv <| inv_nonneg.mpr <| Real.sqrt_nonneg D
    _ = c*(D/Real.sqrt D):=by ring
  rw [hd]

theorem plain_polynomial_bound (χ : Character) (W : ℝ→ℂ) (b B D freq : ℝ)
    (hB : 0≤B) (hD : 0<D) (hW : ∀x,‖W x‖≤B)
    (hs : Function.support W⊆Set.Iic b) :
    ‖polynomial χ false W D 0 freq‖≤128*max 1 b*B*Real.sqrt D := by
  rw [polynomial_all_ideals]
  apply normalized_linear_bound D _ hD
  have hh:=norm_tsum_ideal_ball (fun I =>idealCoeff χ I*annularWeight W D 0 freq I)
    (max 1 b*D) B (by positivity) hB (by
      change idealCoeff χ (0:HeckeIdeal)*_ = 0
      rw [idealCoeff_zero,zero_mul])
    (actual_coefficient_norm χ W D freq B hD hB hW)
    <| actual_coefficient_support χ W b D freq hD hs
  convert hh using 1; ring

section
variable {α : Type*} (F : Finset α) (bshort Bshort : ℝ) (b B : α→ℝ)

def errorConstant : ℝ :=
  (1+(128*max 1 bshort*Bshort)^2)*∏j∈F,max 1 ((128*max 1 (b j)*B j)^2)

lemma errorConstant_pos :
    0<errorConstant F bshort Bshort b B := by
  apply mul_pos
  · positivity
  positivity

end

lemma compact_norm_bound (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a)
    (hs : Function.support W⊆Set.Icc a b) (hW : Continuous W) :
    ∃B:ℝ,0<B ∧ ∀x,‖W x‖≤B := by
  obtain ⟨B,hB,hbound⟩:=fixed_profile_norm_bound W hW a b 0 0 ha
  refine ⟨B,hB,?_⟩
  intro x
  by_cases hx:W x=0
  · simpa only [hx,norm_zero] using hB.le
  · simpa using hbound 0 (by simp) x <| hs hx

end OAI.SevenEighths.CenteredMomentOriginalReflectionErrorMass

namespace OAI.SevenEighths.CenteredMomentNaturalFixedRaySource

section
open scoped Classical
open HeckeFamily
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

variable (η₀ : Character) (θ : RayQuotient.Characters M H)

def relativeCharacter : Character :=
  HeckeRayQuotient.character M H hH θ |>.product η₀.inverse

lemma relativeCharacter_ideal (I : HeckeIdeal) :
    idealCoeff (relativeCharacter M H hH η₀ θ) I=
      idealCoeff (HeckeRayQuotient.character M H hH θ) I*idealCoeff η₀.inverse I :=
  idealCoeff_product _ _ _

lemma relativeCharacter_fixedQ (Q : HeckeIdeal) (hQM : Q≤M) (hQη : Q≤η₀.modulus) :
    Q≤(relativeCharacter M H hH η₀ θ).modulus := le_inf hQM hQη

end
open scoped Classical
open HeckeFamily

section
variable (Q : HeckeIdeal)

def internalQ (η₀ : Character) : HeckeIdeal := Q⊓η₀.modulus

lemma internalQ_ne_zero (hQ : Q≠0) (η₀ : Character) : internalQ Q η₀≠0 :=
  Ideal.inf_ne_bot_of_ne_bot hQ η₀.modulus_ne_bot

lemma internalQ_ne_top (hQ : Q≠⊤) (η₀ : Character) : internalQ Q η₀≠⊤ := fun h => hQ <| top_le_iff.mp <| h ▸ (inf_le_left : internalQ Q η₀≤Q)

end
open scoped SchwartzMap ContDiff
open ConcreteTraceCRT CenteredMomentCommonMaskExpansion CenteredMomentCounting
open CenteredMomentComparisonReflection CenteredMomentOriginalReflectionErrorMass

theorem naturalSlot_ideal_bound (χ : Character) (pool : HeckeIdeals)
    (β : HeckeIdeal→ℂ) (b M P : ℝ) (hM : 0≤M) (hP : 0<P)
    (hβ : ∀I∈pool,‖β I‖≤M)
    (hs : ∀I∈pool,β I≠0 → 𝒩 I≤b*P) :
    ‖naturalSlot χ pool β P‖≤128*max 1 b*M*Real.sqrt P := by
  let f :=fun I=>if I∈pool then idealCoeff χ I*β I else 0
  have hf0 : f 0=0:=by simp only [f,idealCoeff_zero,zero_mul,ite_self]
  have hf : ∀I,‖f I‖≤M := by
    intro I
    by_cases hi : I∈pool
    · simp only [f,ite_eq_left hi,norm_mul]
      exact mul_le_mul (idealCoeff_norm_le_one χ I) (hβ I hi) (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul M
    · simpa only [f,ite_eq_right hi,norm_zero] using hM
  have hsup : ∀I,f I≠0 → 𝒩 I≤max 1 b*P := by
    intro I hi
    have hm : I∈pool:=by by_contra hn;exact hi <| by simp only [f,ite_eq_right hn]
    have hb : β I≠0:=fun hz => hi <| by simp only [f,ite_eq_left hm,hz,mul_zero]
    exact hs I hm hb |>.trans <| mul_le_mul_of_nonneg_right (le_max_right 1 b) hP.le
  have he : (∑'I:HeckeIdeal,f I)=∑I∈pool,idealCoeff χ I*β I := by
    rw [tsum_eq_sum (s:=pool) fun I hi=>by simp only [f,ite_eq_right hi]]
    exact Finset.sum_congr rfl fun I hi=>by simp only [f,ite_eq_left hi]
  have hh:=norm_tsum_ideal_ball f (max 1 b*P) M (by positivity) hM hf0 hf hsup
  rw [he] at hh
  unfold naturalSlot
  rw [←inverse_half_power P hP.le]
  apply normalized_linear_bound P _ hP
  convert hh using 1 ; ring

theorem radialEnergy_le_absolute_mass (R : HeckeO→ℂ) (keep : HeckeO→Prop)
    (Φ : 𝒮ℂ) (K : ℝ) (hPhi : ∀z:HeckeO,0≤(Φ <| ‖eisEmbedding z‖^2/K).re)
    (hs : Summable fun z:HeckeO=>‖Φ <| ‖eisEmbedding z‖^2/K‖*‖R z‖^2) :
    CenteredMomentOriginalRadialComparison.radialEnergy R keep Φ K≤
      ∑'z:HeckeO,‖Φ <| ‖eisEmbedding z‖^2/K‖*‖R z‖^2 := by
  let f:=fun z:HeckeO=>if keep z then ‖R z‖^2*(Φ <| ‖eisEmbedding z‖^2/K).re else 0
  have hn (z:HeckeO):0≤f z:=by dsimp only [f];split_ifs;exact mul_nonneg (sq_nonneg _) <| hPhi z;exact le_rfl
  have hb (z:HeckeO):f z≤‖Φ <| ‖eisEmbedding z‖^2/K‖*‖R z‖^2 := by
    dsimp only [f]
    split_ifs
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (Complex.re_le_norm <| Φ <| ‖eisEmbedding z‖^2/K) <| sq_nonneg ‖R z‖
    · positivity
  exact Summable.of_nonneg_of_le hn hb hs |>.tsum_le_tsum hb hs

end OAI.SevenEighths.CenteredMomentNaturalFixedRaySource
