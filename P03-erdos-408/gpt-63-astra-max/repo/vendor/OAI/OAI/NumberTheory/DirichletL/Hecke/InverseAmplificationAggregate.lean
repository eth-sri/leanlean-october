module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowwisePolynomial
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowwiseChain
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorRowwiseMarked
open scoped Classical
open Set Complex HeckeFamily HeckeDyadic HeckeDetectorRowwise HeckeDetectorRowwisePolynomial

theorem marked_rowwise {ι : Type*} (rows : Finset ι) (χ : ι→Character)
    (inv : Bool) (W : ℝ→ℂ) (D : ℝ) (hD : 0<D) (S : Finset <| Ideal O)
    (hc : ∀ J : Ideal O, J≠0 → W (𝒩 J/D)≠0 → J∈S)
    (P : ι→ℂ) (a b c d E : ℝ) (hab : a≤b) (hcd : c≤d)
    (σ freq : ι→ℝ) (hσ : ∀ i∈rows, σ i∈Icc a b)
    (hf : ∀ i∈rows, freq i∈Icc c d)
    (h0 : ∀ x∈Icc a b, ∀ y∈Icc c d,
      ∑ i∈rows, ‖polynomial (χ i) inv W D x y*P i‖^2≤E)
    (h1 : ∀ x∈Icc a b, ∀ y∈Icc c d,
      ∑ i∈rows, ‖polynomial (χ i) inv (logProfile W) D x y*P i‖^2≤E)
    (h2 : ∀ x∈Icc a b, ∀ y∈Icc c d,
      ∑ i∈rows, ‖polynomial (χ i) inv (logProfile <| logProfile W) D x y*P i‖^2≤E) :
    ∑ i∈rows, ‖polynomial (χ i) inv W D (σ i) (freq i)*P i‖^2≤
      (1+2*(b-a))*((1+2*(d-c))*E) := by
  let M (n : ℕ) (i : ι) (x y : ℝ) :=
    polynomial (χ i) inv ((logProfile^[n]) W) D x y*P i
  have hc1 := logProfile_cover W D S hc
  have hc2 := logProfile_cover (logProfile W) D S hc1
  have cm (n : ℕ) (i : ι) (hn : n≤2) : Continuous <| Function.uncurry <| M n i := by
    interval_cases n
    all_goals
      dsimp [M,Function.uncurry]
      apply Continuous.mul_const
    · apply polynomial_continuous <;> assumption
    · apply polynomial_continuous <;> assumption
    · apply polynomial_continuous <;> assumption
  have dx (n : ℕ) (i : ι) (x y : ℝ) (hn : n≤1) :
      HasDerivAt (M n i · y) (-M (n+1) i x y) x := by
    interval_cases n
    · simpa [M] using polynomial_sigma_deriv (χ i) inv W D x y hD S hc |>.mul_const <| P i
    · simpa [M] using polynomial_sigma_deriv (χ i) inv (logProfile W) D x y hD S hc1 |>.mul_const <| P i
  have dy (n : ℕ) (i : ι) (x y : ℝ) (hn : n≤1) :
      HasDerivAt (M n i x) (I*M (n+1) i x y) y := by
    interval_cases n
    · simpa [M,mul_assoc] using polynomial_freq_deriv (χ i) inv W D x y hD S hc |>.mul_const <| P i
    · simpa [M,mul_assoc] using polynomial_freq_deriv (χ i) inv (logProfile W) D x y hD S hc1 |>.mul_const <| P i
  have he (n : ℕ) (hn : n≤2) (x : ℝ) (hx : x∈Icc a b) (y : ℝ) (hy : y∈Icc c d) :
      ∑ i∈rows, ‖M n i x y‖^2≤E := by
    interval_cases n
    · exact h0 x hx y hy
    · exact h1 x hx y hy
    · exact h2 x hx y hy
  exact chain_rowwise rows M cm dx dy a b c d E hab hcd σ freq hσ hf he

end OAI.SevenEighths.HeckeDetectorRowwiseMarked

namespace OAI.SevenEighths.HeckeDetectorRowwisePlain
open scoped Classical
open Set Complex HeckeFamily HeckeDyadic HeckeDetectorRowwise HeckeDetectorRowwisePolynomial

lemma norm_sum_sq_le (u v : ℂ) : ‖u+v‖^2≤2*(‖u‖^2+‖v‖^2) := by
  have h := norm_add_le u v
  nlinarith [norm_nonneg (u+v),norm_nonneg u,norm_nonneg v,sq_nonneg (‖u‖-‖v‖)]

theorem plain_squared_rowwise {ι : Type*} (rows : Finset ι) (χ : ι→Character)
    (W : ℝ→ℂ) (D : ℝ) (hD : 0<D) (S : Finset <| Ideal O)
    (hc : ∀ J : Ideal O, J≠0 → W (𝒩 J/D)≠0 → J∈S)
    (P : ι→ℂ) (a b c d E : ℝ) (hab : a≤b) (hcd : c≤d) (hE : 0≤E)
    (σ freq : ι→ℝ) (hσ : ∀ i∈rows, σ i∈Icc a b)
    (hf : ∀ i∈rows, freq i∈Icc c d)
    (henergy : ∀ j k : ℕ, j+k≤2 → ∀ x∈Icc a b, ∀ y∈Icc c d,
      ∑ i∈rows, ‖polynomial (χ i) false ((logProfile^[j]) W) D x y*
        polynomial (χ i) false ((logProfile^[k]) W) D x y*P i‖^2≤E) :
    ∑ i∈rows, ‖polynomial (χ i) false W D (σ i) (freq i)*
      polynomial (χ i) false W D (σ i) (freq i)*P i‖^2≤
      (1+2*(b-a))*((1+2*(d-c))*(16*E)) := by
  let Q (n : ℕ) (i : ι) (x y : ℝ) := polynomial (χ i) false ((logProfile^[n]) W) D x y
  let M (n : ℕ) (i : ι) (x y : ℝ) :=
    if n=0 then Q 0 i x y*Q 0 i x y*P i
    else if n=1 then 2*Q 0 i x y*Q 1 i x y*P i
    else 2*(Q 1 i x y*Q 1 i x y+Q 0 i x y*Q 2 i x y)*P i
  have hc1 := logProfile_cover W D S hc
  have hc2 := logProfile_cover (logProfile W) D S hc1
  have cq (n : ℕ) (i : ι) (hn : n≤2) : Continuous <| Function.uncurry <| Q n i := by
    interval_cases n
    · apply polynomial_continuous <;> assumption
    · apply polynomial_continuous <;> assumption
    · apply polynomial_continuous <;> assumption
  have qx (n : ℕ) (i : ι) (x y : ℝ) (hn : n≤1) :
      HasDerivAt (fun u => Q n i u y) (-Q (n+1) i x y) x := by
    interval_cases n
    · apply polynomial_sigma_deriv <;> assumption
    · apply polynomial_sigma_deriv <;> assumption
  have qy (n : ℕ) (i : ι) (x y : ℝ) (hn : n≤1) :
      HasDerivAt (Q n i x) (I*Q (n+1) i x y) y := by
    interval_cases n
    · apply polynomial_freq_deriv <;> assumption
    · apply polynomial_freq_deriv <;> assumption
  have cm (n : ℕ) (i : ι) (hn : n≤2) : Continuous <| Function.uncurry <| M n i := by
    have c0 := cq 0 i <| by norm_num
    have c1 := cq 1 i <| by norm_num
    have c2 := cq 2 i <| by norm_num
    change Continuous fun p : ℝ×ℝ => M n i p.1 p.2
    change Continuous fun p : ℝ×ℝ => Q 0 i p.1 p.2 at c0
    change Continuous fun p : ℝ×ℝ => Q 1 i p.1 p.2 at c1
    change Continuous fun p : ℝ×ℝ => Q 2 i p.1 p.2 at c2
    interval_cases n <;> dsimp [M] <;> fun_prop
  have dx (n : ℕ) (i : ι) (x y : ℝ) (hn : n≤1) :
      HasDerivAt (fun u => M n i u y) (-M (n+1) i x y) x := by
    interval_cases n
    · convert qx 0 i x y (by norm_num) |>.mul (qx 0 i x y <| by norm_num) |>.mul_const <| P i using 1
      · simp [M]
      · simp [M]; ring
    · convert qx 0 i x y (by norm_num) |>.mul (qx 1 i x y <| by norm_num) |>.const_mul 2 |>.mul_const <| P i using 1
      · ext u; dsimp [M]; ring
      · simp [M]; ring
  have dy (n : ℕ) (i : ι) (x y : ℝ) (hn : n≤1) :
      HasDerivAt (M n i x) (I*M (n+1) i x y) y := by
    interval_cases n
    · convert qy 0 i x y (by norm_num) |>.mul (qy 0 i x y <| by norm_num) |>.mul_const <| P i using 1
      · simp [M]
      · simp [M]; ring
    · convert qy 0 i x y (by norm_num) |>.mul (qy 1 i x y <| by norm_num) |>.const_mul 2 |>.mul_const <| P i using 1
      · ext u; dsimp [M]; ring
      · simp [M]; ring
  have he (n : ℕ) (hn : n≤2) (x : ℝ) (hx : x∈Icc a b) (y : ℝ) (hy : y∈Icc c d) :
      ∑ i∈rows, ‖M n i x y‖^2≤16*E := by
    have e00 := henergy 0 0 (by norm_num) x hx y hy
    have e01 := henergy 0 1 (by norm_num) x hx y hy
    have e11 := henergy 1 1 (by norm_num) x hx y hy
    have e02 := henergy 0 2 (by norm_num) x hx y hy
    change ∑ i∈rows, ‖Q 0 i x y*Q 0 i x y*P i‖^2≤E at e00
    change ∑ i∈rows, ‖Q 0 i x y*Q 1 i x y*P i‖^2≤E at e01
    change ∑ i∈rows, ‖Q 1 i x y*Q 1 i x y*P i‖^2≤E at e11
    change ∑ i∈rows, ‖Q 0 i x y*Q 2 i x y*P i‖^2≤E at e02
    interval_cases n
    · exact e00.trans <| show E≤16*E by linarith
    · have heq : (∑ i∈rows, ‖M 1 i x y‖^2)=4*∑ i∈rows, ‖Q 0 i x y*Q 1 i x y*P i‖^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [show M 1 i x y=2*(Q 0 i x y*Q 1 i x y*P i) by simp [M]; ring,norm_mul,mul_pow]
        norm_num
      linarith
    · have hh : (∑ i∈rows, ‖M 2 i x y‖^2)≤
          8*((∑ i∈rows, ‖Q 1 i x y*Q 1 i x y*P i‖^2)+
          ∑ i∈rows, ‖Q 0 i x y*Q 2 i x y*P i‖^2) := by
        rw [←Finset.sum_add_distrib,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        rw [show M 2 i x y=2*(Q 1 i x y*Q 1 i x y*P i+Q 0 i x y*Q 2 i x y*P i) by simp [M]; ring,norm_mul,mul_pow]
        norm_num
        have hh := norm_sum_sq_le (Q 1 i x y*Q 1 i x y*P i) <| Q 0 i x y*Q 2 i x y*P i
        simp only [norm_mul] at hh
        nlinarith
      linarith
  exact chain_rowwise rows M cm dx dy a b c d (16*E) hab hcd σ freq hσ hf he

end OAI.SevenEighths.HeckeDetectorRowwisePlain

namespace OAI.SevenEighths.HeckeInverseAmplification
open scoped Classical ContDiff Topology
open Set Complex HeckeFamily HeckeDyadic HeckeDetectorDyadicBridge

def scaleProfile (W : ℝ→ℂ) (y : ℝ) : ℂ := -W y/2-(y : ℂ)*deriv W y

def scaleSum (χ : Character) (W : ℝ→ℂ) (S : Finset <| Ideal O) (l : ℝ) : ℂ :=
  Complex.exp (-(l : ℂ)/2)*∑ J∈S,
    coefficient χ true J*W (𝒩 J*Real.exp (-l))

section
variable (W : ℝ→ℂ)

theorem scaleProfile_continuous (hW : ContDiff ℝ ∞ W) :
    Continuous <| scaleProfile W := by
  have hd := hW.continuous_deriv <| by simp
  unfold scaleProfile
  fun_prop

theorem scaleProfile_support (a b : ℝ)
    (hs : Function.support W⊆Icc a b) : Function.support (scaleProfile W)⊆Icc a b := by
  intro y hy
  by_contra hn
  have hw : W y=0 := by by_contra hw; exact hn <| hs hw
  exact hy <| by simp [scaleProfile,hw,show deriv W y=0 by
    apply deriv_of_notMem_tsupport
    exact fun h => hn <| closure_minimal hs isClosed_Icc h]

end

section
variable (χ : Character) (W : ℝ→ℂ) (S : Finset <| Ideal O)

theorem scaleSum_continuous
    (hW : Continuous W) : Continuous <| scaleSum χ W S := by
  unfold scaleSum
  fun_prop

theorem scaleSum_deriv (hW : Differentiable ℝ W) (l : ℝ) :
    HasDerivAt (scaleSum χ W S) (scaleSum χ (scaleProfile W) S l) l := by
  have hE : HasDerivAt (fun t : ℝ => Complex.exp <| -(t : ℂ)/2)
      (Complex.exp (-(l : ℂ)/2)*(-(1 : ℂ)/2)) l := by
    convert Complex.ofRealCLM.hasDerivAt (x:=l) |>.neg.div_const (2 : ℂ) |>.cexp using 1
    all_goals rfl
  have hd (J : Ideal O) (hJ : J∈S) :
      HasDerivAt (fun t => coefficient χ true J*W (𝒩 J*Real.exp (-t)))
        (coefficient χ true J*(deriv W (𝒩 J*Real.exp (-l))*
          (-(𝒩 J*Real.exp (-l)) : ℝ))) l := by
    convert hW _ |>.hasDerivAt.scomp l ((hasDerivAt_id l |>.neg.exp).const_mul 𝒩 J) |>.const_mul <| coefficient χ true J using 1
    · rfl
    · change coefficient χ true J*(deriv W (𝒩 J*Real.exp (-l))*
          (-(𝒩 J*Real.exp (-l)) : ℝ))=
        coefficient χ true J*(𝒩 J*(Real.exp (-l)*(-1))) •
          deriv W (𝒩 J*Real.exp (-l))
      rw [Complex.real_smul]
      push_cast
      ring
  convert hE.mul <| HasDerivAt.sum (u:=S) hd using 1
  · ext t
    simp only [scaleSum,Pi.mul_apply,Finset.sum_apply]
  · dsimp [scaleSum,scaleProfile]
    simp only [Finset.sum_apply]
    simp_rw [Finset.mul_sum]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    push_cast
    ring

end

theorem scale_normalization (l : ℝ) :
    ((Real.exp l : ℝ) : ℂ)^(-(1/2 : ℂ))=Complex.exp (-(l : ℂ)/2) := by
  rw [Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr (Real.exp_pos l).ne',
    ←Complex.ofReal_log (Real.exp_pos l).le,Real.log_exp]
  congr 1
  ring

theorem scaleSum_eq_polynomial (χ : Character) (W : ℝ→ℂ) (S : Finset <| Ideal O)
    (l : ℝ) (hc : ∀ J : Ideal O, J≠0 → W (𝒩 J/Real.exp l)≠0 → J∈S) :
    scaleSum χ W S l=polynomial χ true W (Real.exp l) 0 0 := by
  rw [polynomial_eq_finite χ true W (Real.exp l) 0 0 S hc,scale_normalization]
  simp only [HeckeDyadic.shift,ofReal_zero,zero_mul,sub_self,neg_zero,Complex.cpow_zero,mul_one]
  unfold scaleSum
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Real.exp_neg,div_eq_mul_inv]

open HeckeDetectorRowwise
open ConcretePrimeRowBridge hiding O

def scaleSupport (upper b : ℝ) : Finset <| Ideal O := idealsUpTo ⌈Real.exp upper*b⌉₊

theorem scaleSupport_cover (W : ℝ→ℂ) (a b upper l : ℝ) (hb : 0≤b)
    (hWs : Function.support W⊆Icc a b) (hl : l≤upper) :
    ∀ J : Ideal O, J≠0 → W (𝒩 J/Real.exp l)≠0 → J∈scaleSupport upper b := by
  intro J hJ hw
  apply mem_idealsUpTo.mpr
  refine ⟨Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hJ,?_⟩
  have hh := div_le_iff₀ (Real.exp_pos l) |>.mp (hWs hw).2
  have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl) hb
  have hn : 𝒩 J≤Real.exp upper*b := by nlinarith
  exact_mod_cast hn.trans <| Nat.le_ceil _

section
variable {ι : Type*} (rows : Finset ι) (χ : ι→Character) (W : ℝ→ℂ) (a b : ℝ) (hb : 0≤b)
  (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) (lo hi E : ℝ) (hlh : lo≤hi) (l : ι→ℝ)
  (hl : ∀ i∈rows, l i∈Icc lo hi)
  (h0 : ∀ t∈Icc lo hi, ∑ i∈rows, ‖polynomial (χ i) true W (Real.exp t) 0 0‖^2≤E)
  (h1 : ∀ t∈Icc lo hi, ∑ i∈rows,
    ‖polynomial (χ i) true (scaleProfile W) (Real.exp t) 0 0‖^2≤E)
include hb hWs hW hlh h0 h1

include hl in
theorem rowwise_scales :
    ∑ i∈rows, ‖polynomial (χ i) true W (Real.exp <| l i) 0 0‖^2≤(1+2*(hi-lo))*E := by
  let S := scaleSupport hi b
  have hsp := scaleProfile_support W a b hWs
  have eq0 (i : ι) (t : ℝ) (ht : t∈Icc lo hi) :=
    scaleSum_eq_polynomial (χ i) W S t <| scaleSupport_cover W a b hi t hb hWs ht.2
  have eq1 (i : ι) (t : ℝ) (ht : t∈Icc lo hi) :=
    scaleSum_eq_polynomial (χ i) (scaleProfile W) S t
      <| scaleSupport_cover (scaleProfile W) a b hi t hb hsp ht.2
  have hh := rowwise_energy rows (fun i => scaleSum (χ i) W S)
    (fun i => scaleSum (χ i) (scaleProfile W) S)
    (fun i hi => scaleSum_continuous (χ i) W S hW.continuous)
    (fun i hi => scaleSum_continuous (χ i) (scaleProfile W) S <| scaleProfile_continuous W hW)
    (fun i hi t => scaleSum_deriv (χ i) W S (hW.differentiable <| by simp) t)
    lo hi E hlh l hl
    (fun t ht => by simp [*])
    fun t ht => by simp [*]
  convert hh using 1
  apply Finset.sum_congr rfl
  grind

theorem exists_scale_majorant :
    ∃ B : ι→ℝ, (∀ i, 0≤B i) ∧
      (∀ i, ∀ t∈Icc lo hi, ‖polynomial (χ i) true W (Real.exp t) 0 0‖^2≤B i) ∧
      (∑ i∈rows, B i)≤(1+2*(hi-lo))*E := by
  let S := scaleSupport hi b
  have hm (i : ι) : ∃ t∈Icc lo hi, ∀ u∈Icc lo hi,
      ‖scaleSum (χ i) W S u‖^2≤‖scaleSum (χ i) W S t‖^2 := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlh)
      (scaleSum_continuous (χ i) W S hW.continuous |>.norm.pow 2).continuousOn
  choose t ht hmax using hm
  refine ⟨fun i => ‖polynomial (χ i) true W (Real.exp <| t i) 0 0‖^2,
    fun i => sq_nonneg _,?_,?_⟩
  · intro i u hu
    have hh := hmax i u hu
    rw [scaleSum_eq_polynomial (χ i) W S u <| scaleSupport_cover W a b hi u hb hWs hu.2,
      scaleSum_eq_polynomial (χ i) W S (t i) <| scaleSupport_cover W a b hi (t i) hb hWs (ht i).2] at hh
    exact hh
  · exact rowwise_scales rows χ W a b hb hWs hW lo hi E hlh t (fun i hi => ht i) h0 h1

end

abbrev PrimeIdeal := SmoothMobiusCorrection.PrimeIdeal

def primeRowMap (p : FreeRow×PrimeIdeal) : NonzeroElement :=
  amplifiedElement ⟨p.1.val,p.1.property.1⟩ ⟨p.2.val,p.2.property.ne_zero⟩

theorem primeRowMap_injective : Function.Injective primeRowMap := by
  intro p q hpq
  have he : rowMap (p.1,⟨p.2.val,p.2.property.ne_zero⟩)=
      rowMap (q.1,⟨q.2.val,q.2.property.ne_zero⟩) := congrArg Subtype.val hpq
  have hh := rowMap_injective he
  apply Prod.ext
  · exact congrArg (fun r : FreeRow×NonzeroIdeal => r.1) hh
  · apply Subtype.ext
    exact congrArg (fun r : FreeRow×NonzeroIdeal => r.2.val) hh

theorem primeRowMap_norm_bound (p : FreeRow×PrimeIdeal) (U V : ℝ)
    (hU : ⟮p.1.val⟯.absNorm≤U) (hV : (p.2.val.absNorm : ℝ)≤V) :
    𝒩 ⟮(primeRowMap p).val⟯≤U*V^6 := by
  have hn := rowMap_norm (p.1,⟨p.2.val,p.2.property.ne_zero⟩)
  change 𝒩 ⟮rowMap (p.1,⟨p.2.val,p.2.property.ne_zero⟩)⟯≤_
  rw [hn,Nat.cast_mul,Nat.cast_pow]
  bound

theorem averaged_energy (data : RowData) (rows : Finset FreeRow) (primes : Finset PrimeIdeal)
    (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hb : 0≤b)
    (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D U V E : ℝ) (hD : 0<D) (hV : 1≤V)
    (hrows : ∀ u∈rows, 𝒩 ⟮u.val⟯≤U)
    (hprimes : ∀ P∈primes, (P.val.absNorm : ℝ)≤V)
    (hraw0 : ∀ R : Finset NonzeroElement,
      (∀ v∈R, 𝒩 ⟮v.val⟯≤U*V^6) →
      ∀ l∈Icc (Real.log D-Real.log V) <| Real.log D,
      ∑ v∈R, ‖polynomial (data.character v) true W (Real.exp l) 0 0‖^2≤E)
    (hraw1 : ∀ R : Finset NonzeroElement,
      (∀ v∈R, 𝒩 ⟮v.val⟯≤U*V^6) →
      ∀ l∈Icc (Real.log D-Real.log V) <| Real.log D,
      ∑ v∈R, ‖polynomial (data.character v) true (scaleProfile W) (Real.exp l) 0 0‖^2≤E) :
    (primes.card : ℝ)*∑ u∈rows,
      ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2≤
      4*(1+2*Real.log V)*E := by
  let R := (rows×ˢprimes).image primeRowMap
  have hR : ∀ v∈R, 𝒩 ⟮v.val⟯≤U*V^6 := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hu,hP⟩ := Finset.mem_product.mp hp
    exact primeRowMap_norm_bound p U V (hrows p.1 hu) <| hprimes p.2 hP
  have hl : Real.log D-Real.log V≤Real.log D := by linarith [Real.log_nonneg hV]
  obtain ⟨B,hB,hmajor,henergy⟩ := exists_scale_majorant R data.character W a b hb hWs hW
    (Real.log D-Real.log V) (Real.log D) E hl (hraw0 R hR) <| hraw1 R hR
  have hamp (u : FreeRow) (hu : u∈rows) (P : PrimeIdeal) (hP : P∈primes) :
      ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2≤4*B (primeRowMap (u,P)) := by
    have hN : (1 : ℝ)≤P.val.absNorm := by
      exact_mod_cast (show 1≤P.val.absNorm from (SmoothMobiusCorrection.prime_norm_two_le P).trans' (by norm_num))
    have hNp : (0 : ℝ)<P.val.absNorm := by linarith
    have hlog : Real.log (P.val.absNorm : ℝ)≤Real.log V :=
      Real.log_le_log hNp <| hprimes P hP
    have hDV : Real.log (D/(P.val.absNorm : ℝ))∈Icc (Real.log D-Real.log V) (Real.log D) := by
      rw [Real.log_div hD.ne' hNp.ne']
      constructor <;> linarith [Real.log_nonneg hN]
    have hbase := hmajor (primeRowMap (u,P)) (Real.log D) ⟨hl,le_refl _⟩
    have hlow := hmajor (primeRowMap (u,P)) (Real.log <| D/(P.val.absNorm : ℝ)) hDV
    rw [Real.exp_log hD] at hbase
    rw [Real.exp_log <| div_pos hD hNp] at hlow
    have hh := data.prime_energy ⟨u.val,u.property.1⟩ P W a b ha hWs hW D 0 0 hD
    change ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2≤
      2*(‖polynomial (data.character <| primeRowMap (u,P)) true W D 0 0‖^2+
        ‖polynomial (data.character <| primeRowMap (u,P)) true W (D/(P.val.absNorm : ℝ)) 0 0‖^2) at hh
    linarith
  have hs : (primes.card : ℝ)*∑ u∈rows,
      ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2≤4*∑ v∈R, B v := by
    calc
      _ = ∑ p∈rows×ˢprimes,
          ‖polynomial (data.character ⟨p.1.val,p.1.property.1⟩) true W D 0 0‖^2 := by
        rw [Finset.sum_product, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        change (primes.card : ℝ) *
          ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2 =
          ∑ _P∈primes, ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2
        simp
      _ ≤ ∑ p∈rows×ˢprimes, 4*B (primeRowMap p) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hu,hP⟩ := Finset.mem_product.mp hp
        exact hamp p.1 hu p.2 hP
      _ = _ := by
        rw [Finset.mul_sum,Finset.sum_image]
        exact fun p hp q hq h => primeRowMap_injective h
  nlinarith

end OAI.SevenEighths.HeckeInverseAmplification
