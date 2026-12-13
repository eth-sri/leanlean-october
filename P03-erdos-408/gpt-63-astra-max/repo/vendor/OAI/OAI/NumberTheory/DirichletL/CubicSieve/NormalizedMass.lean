module

public import OAI.NumberTheory.DirichletL.Eisenstein.SmoothTests

@[expose] public noncomputable section

namespace OAI.SecondPassArithmetic
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

lemma parity_pair_norm_bounds (s u : Ideal O) (B : ℝ) (hB : 0<B)
    (hs : s≠0) (hu : u≠0)
    (h : 𝒩 u^2*Ideal.absNorm s≤B^2) :
    𝒩 s≤B^2 ∧ 𝒩 u≤B/Real.sqrt (Ideal.absNorm s) := by
  have hs1 : 1≤𝒩 s := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun hz => hs <| Ideal.absNorm_eq_zero_iff.mp hz
  have hu1 : 1≤𝒩 u := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun hz => hu <| Ideal.absNorm_eq_zero_iff.mp hz
  have hs0 : 0<𝒩 s := by linarith
  have hsqrt := Real.sqrt_pos.mpr hs0
  refine ⟨le_mul_of_one_le_left hs0.le (one_le_pow₀ hu1) |>.trans h,?_⟩
  apply le_div_iff₀ hsqrt |>.mpr
  have hh : (𝒩 u*Real.sqrt 𝒩 s)^2≤B^2 := by
    simpa only [mul_pow,Real.sq_sqrt hs0.le] using h
  nlinarith [mul_nonneg (Nat.cast_nonneg <| Ideal.absNorm u) hsqrt.le]

section
variable (S : Finset (Ideal O × Ideal O))

lemma parity_pair_fiber_count (B : ℝ) (hB : 0<B)
    (hS : ∀ x∈S,x.1≠0 ∧ x.2≠0 ∧ 𝒩 x.2^2*Ideal.absNorm x.1≤B^2)
    (s : Ideal O) (hs : s∈S.image Prod.fst) :
    ((S.filter (·.1=s)).card : ℝ)≤128*B/Real.sqrt (Ideal.absNorm s) := by
  obtain ⟨x,hx,hxs⟩ := Finset.mem_image.mp hs
  have hnx := parity_pair_norm_bounds x.1 x.2 B hB (hS x hx).1 (hS x hx).2.1 (hS x hx).2.2
  have hu1 : 1≤𝒩 x.2 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun hz => hS x hx |>.2.1 <| Ideal.absNorm_eq_zero_iff.mp hz
  have hscale : 1≤B/Real.sqrt (Ideal.absNorm s) := by simpa only [hxs] using hu1.trans hnx.2
  let T := S.filter (·.1=s)
  have hi : Set.InjOn (·.2) (↑T : Set (Ideal O × Ideal O)) := fun x hx y hy he => Prod.ext (Finset.mem_filter.mp hx |>.2.trans (Finset.mem_filter.mp hy).2.symm) he
  have hcount := DescentFiberCost.finite_ideal_count_real (T.image Prod.snd)
    (B/Real.sqrt (Ideal.absNorm s)) hscale (fun u hu => by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      exact hS x (Finset.mem_filter.mp hx).1 |>.2.1) fun u hu => by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      simpa only [Finset.mem_filter.mp hx |>.2] using parity_pair_norm_bounds x.1 x.2 B hB (hS x (Finset.mem_filter.mp hx).1).1
        (hS x (Finset.mem_filter.mp hx).1).2.1 (hS x (Finset.mem_filter.mp hx).1).2.2 |>.2
  rw [Finset.card_image_iff.mpr hi] at hcount
  simpa only [mul_div_assoc] using hcount

theorem parity_ideal_pair_count (B H : ℝ)
    (hB : 0<B) (hH : 0≤H)
    (hS : ∀ x∈S,x.1≠0 ∧ x.2≠0 ∧ 𝒩 x.2^2*Ideal.absNorm x.1≤B^2)
    (hactive : ∀ x∈S,𝒩 x.1≤H^2) :
    (S.card : ℝ)≤16384*Real.exp 1*B*H*(normLogBin (B^2)+1 : ℝ) := by
  let A := S.image Prod.fst
  have hA (s : Ideal O) (hs : s∈A) : s≠0 ∧ 𝒩 s≤B^2 ∧ 𝒩 s≤H^2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨hS x hx |>.1,parity_pair_norm_bounds x.1 x.2 B hB (hS x hx).1 (hS x hx).2.1 (hS x hx).2.2 |>.1,hactive x hx⟩
  have he : (S.card : ℝ)=∑s∈A,(S.filter (fun x => x.1=s) |>.card : ℝ) := by
    calc
      _ = ∑_x∈S,(1 : ℝ) := by simp
      _ = ∑s∈A,∑_x∈S.filter fun x => x.1=s,(1 : ℝ) :=
        Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem Prod.fst hx) _ |>.symm
      _ = _ := by simp
  rw [he]
  have hpoint (s : Ideal O) (hs : s∈A) :
      1/Real.sqrt 𝒩 s≤H/𝒩 s := by
    have hs0 : 0<𝒩 s := by
      exact_mod_cast Nat.pos_of_ne_zero fun hz => hA s hs |>.1 <| Ideal.absNorm_eq_zero_iff.mp hz
    have hroot : 0<Real.sqrt 𝒩 s := Real.sqrt_pos.mpr hs0
    have hrootle : Real.sqrt 𝒩 s≤H := by nlinarith [Real.sq_sqrt hs0.le,(hA s hs).2.2]
    apply div_le_div_iff₀ hroot hs0 |>.mpr
    nlinarith [Real.sq_sqrt hs0.le]
  calc
    _ ≤ ∑s∈A,128*B/Real.sqrt (Ideal.absNorm s) :=
      Finset.sum_le_sum <| parity_pair_fiber_count S B hB hS
    _ ≤ ∑s∈A,128*B*H*(1/𝒩 s) := by
      apply Finset.sum_le_sum
      intro s hs
      convert (mul_le_mul_of_nonneg_left (hpoint s hs) (by positivity : 0≤128*B)) using 1 <;> ring
    _ = 128*B*H*∑s∈A,1/𝒩 s := Finset.mul_sum _ _ _ |>.symm
    _ ≤ 128*B*H*(128*Real.exp 1*(normLogBin (B^2)+1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (descent_ideal_inverse_sum A (B^2) (fun s hs => hA s hs |>.1)
        fun s hs => hA s hs |>.2.1) <| by positivity
    _ = _ := by ring

end
open FirstPassCubeLabels (primeProductNorm primeProduct aLabel squarefreeLabel cubeActiveSupport)
open IdealMobiusDivisorSum (idealDivisors)

section
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i,p i≠0) [MaximalSpans p]

omit [∀ (i : ι), span {p i} |>.IsMaximal] in
theorem cubeParityKey_norm_product (x : CubeCoordinates ι) :
    𝒩 (cubeParityKey p x).2^2*Ideal.absNorm (cubeParityKey p x).1 =
      ‖eisEmbedding <| primeProduct p x.support x.leftExponent‖^2*
        ‖eisEmbedding <| primeProduct p x.support x.rightExponent‖^2 := by
  have h := congrArg (fun I => 𝒩 I) <| cubeParityKey_product p x
  simpa only [cubeProductIdeal,map_mul,map_pow,Nat.cast_mul,Nat.cast_pow,
    ←eisEmbedding_norm_sq_eq_absNorm_span] using h.symm

include hp in
omit [∀ (i : ι), span {p i} |>.IsMaximal] in
theorem cubeParityKey_active_bound (x : CubeCoordinates ι) (H : ℝ)
    (ha : ‖eisEmbedding <| ∏ i∈cubeActiveSupport x.support
      (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit,p i‖≤H) :
    𝒩 (cubeParityKey p x).1≤H^2 := by
  have h := squarefreeLabel_active_bound p hp x.support
    (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit
  change ‖eisEmbedding _‖^2≤‖eisEmbedding _‖^2 at h
  exact (show 𝒩 (cubeParityKey p x).1≤‖eisEmbedding
    <| ∏ i∈cubeActiveSupport x.support (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit,p i‖^2 from
    by simpa only [cubeParityKey,←eisEmbedding_norm_sq_eq_absNorm_span] using h).trans
      <| pow_le_pow_left₀ (norm_nonneg _) ha 2

end

theorem cube_coordinates_parity_count (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {ι : Type*} [DecidableEq ι]
      (p : ι → O) (_hp : ∀ i,p i≠0) [MaximalSpans p]
      (_hinj : Function.Injective <| spans p)
      (s : Finset <| CubeCoordinates ι) (B H : ℝ),
      1≤B → 0≤H → (∀ x∈s,x.Admissible) →
      (∀ x∈s,‖eisEmbedding <| primeProduct p x.support x.leftExponent‖^2≤B) →
      (∀ x∈s,‖eisEmbedding <| primeProduct p x.support x.rightExponent‖^2≤B) →
      (∀ x∈s,‖eisEmbedding <| ∏ i∈cubeActiveSupport x.support
        (fun i => x.leftExponent i+x.rightExponent i) x.leftBit x.rightBit,p i‖≤H) →
      (s.card : ℝ)≤C*B^(1+ε)*H := by
  obtain ⟨D,hD,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power (ε/12) <| by positivity
  let C := D^3*(16384*Real.exp 1)*(1+1/(ε/4))
  refine ⟨C,by positivity,?_⟩
  intro ι _ p hp _ hinj s B H hB hH hs hb1 hb2 ha
  have hB0 : 0<B := by linarith
  have hprod (x : CubeCoordinates ι) (hx : x∈s) :
      𝒩 (cubeParityKey p x).2^2*Ideal.absNorm (cubeParityKey p x).1≤B^2 := by
    rw [cubeParityKey_norm_product]
    simpa only [pow_two] using mul_le_mul (hb1 x hx) (hb2 x hx) (sq_nonneg _) hB0.le
  let Q := s.image <| cubeParityKey p
  have hQ (q : Ideal O × Ideal O) (hq : q∈Q) :
      q.1≠0 ∧ q.2≠0 ∧ 𝒩 q.2^2*Ideal.absNorm q.1≤B^2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨cubeParityKey_ne_zero p hp x |>.1,cubeParityKey_ne_zero p hp x |>.2,hprod x hx⟩
  have hQactive (q : Ideal O × Ideal O) (hq : q∈Q) : 𝒩 q.1≤H^2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact cubeParityKey_active_bound p hp x H <| ha x hx
  have hfiber (q : Ideal O × Ideal O) (hq : q∈Q) :
      ((s.filter (cubeParityKey p ·=q)).card : ℝ)≤D^3*B^(ε/2) := by
    have hq0 := hQ q hq
    have hqprod0 : q.2^2*q.1≠0 := mul_ne_zero (pow_ne_zero _ hq0.2.1) hq0.1
    have hc : ((s.filter (cubeParityKey p ·=q)).card : ℝ)≤
        (idealDivisors (q.2^2*q.1) |>.card : ℝ)^3 := by
      exact_mod_cast cubeParityKey_fiber_card p hp hinj (s.filter (cubeParityKey p ·=q)) q
        hq0.1 hq0.2.1 (fun x hx => hs x (Finset.mem_filter.mp hx).1)
        fun x hx => Finset.mem_filter.mp hx |>.2
    have hn : 𝒩 (q.2^2*q.1)≤B^2 := by
      simpa only [map_mul,map_pow,Nat.cast_mul,Nat.cast_pow] using hq0.2.2
    calc
      _ ≤ _ := hc
      _ ≤ (D*(B^2)^(ε/12))^3 :=
        le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv _ hqprod0) 3) <| by gcongr
      _ = _ := by
        rw [mul_pow]
        congr 1
        rw [←Real.rpow_natCast,←Real.rpow_mul <| sq_nonneg B,
          ←Real.rpow_natCast,←Real.rpow_mul hB0.le]
        congr 1
        ring
  have hqcard := parity_ideal_pair_count Q B H hB0 hH hQ hQactive
  have hlog' : (normLogBin (B^2)+1 : ℝ)≤(1+1/(ε/4))*B^(ε/2) := by
    convert (descent_normLogBin_small_power (ε/4) (by positivity) (B^2) <| one_le_pow₀ hB) using 1
    rw [←Real.rpow_natCast,←Real.rpow_mul hB0.le]
    congr 2
    ring
  have hsum : (s.card : ℝ)=∑q∈Q,((s.filter (cubeParityKey p ·=q)).card : ℝ) := by
    calc
      _ = ∑q∈Q,∑_x∈s.filter fun x => cubeParityKey p x=q,(1 : ℝ) :=
        Eq.trans (by simp) (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (cubeParityKey p) hx) _).symm
      _ = _ := by simp
  rw [hsum]
  calc
    _ ≤ (Q.card : ℝ)*(D^3*B^(ε/2)) :=
      le_of_le_of_eq (Finset.sum_le_sum hfiber) <| by simp
    _ ≤ 16384*Real.exp 1*B*H*(normLogBin (B^2)+1 : ℝ)*(D^3*B^(ε/2)) := by gcongr
    _ ≤ 16384*Real.exp 1*B*H*((1+1/(ε/4))*B^(ε/2))*(D^3*B^(ε/2)) := by gcongr
    _ = _ := by
      rw [Real.rpow_add hB0,Real.rpow_one]
      have he : B^(ε/2)*B^(ε/2)=B^ε := by rw [←Real.rpow_add hB0]; congr 1; ring
      grind

end OAI.SecondPassArithmetic

namespace OAI.CompletedGauss
open MulChar AddChar Filter Asymptotics MeasureTheory
open scoped Topology
open Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open scoped ContDiff
open Set

section
open LocalReflectionBrackets

variable (P : Ideal O) [P.IsMaximal] (hg : lambda∉P)

theorem bracket_one_eq_quadratic (z : O) :
    bracket (actualSextic P hg) 1 (Ideal.Quotient.mk P z)=
      (actualSextic P hg <| Ideal.Quotient.mk P z)^3 := by
  simp only [bracket,show (1:ℕ)≠4 by decide,show (1:ℕ)≠0 by decide,↓reduceIte]
  rw [show (1:ℕ)+2=3 by rfl,MulChar.inv_apply_eq_inv',MulChar.pow_apply' _ (by decide : (3:ℕ)≠0)]
  by_cases hz : z∈P
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
  · have h6 := canonicalSextic_sixth_power_mask P hg z
    simp only [map_pow,ite_eq_right hz] at h6
    apply inv_eq_of_mul_eq_one_right
    exact Eq.trans (by ring) h6

theorem quadratic_value_cube (b : O) :
    (actualSextic P hg <| Ideal.Quotient.mk P <| b^3)^3=
      (actualSextic P hg <| Ideal.Quotient.mk P b)^3 := by
  simp only [map_pow]
  by_cases hb : b∈P
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
  · have h6 := canonicalSextic_sixth_power_mask P hg b
    simp only [map_pow,ite_eq_right hb] at h6
    trans (actualSextic P hg <| Ideal.Quotient.mk P b)^3 *
          (actualSextic P hg <| Ideal.Quotient.mk P b)^6
    · ring
    · rw [h6,mul_one]

theorem residual_bracket_cube (z n b : O) :
    bracket (actualSextic P hg) 1 (Ideal.Quotient.mk P <| z*n*b^3)=
      (actualSextic P hg <| Ideal.Quotient.mk P z)^3 *
      (actualSextic P hg <| Ideal.Quotient.mk P <| n*b)^3 := by
  rw [bracket_one_eq_quadratic]
  simp only [map_mul,mul_pow]
  rw [quadratic_value_cube]
  ring

end

theorem prime_square_dvd_powerful (I P : Ideal O) (hI : PowerfulIdeal I)
    (hP : Prime P) (hd : P∣I) : P^2∣I := by
  have hm := UniqueFactorizationMonoid.mem_normalizedFactors_iff hI.1 |>.mpr ⟨hP,hd⟩
  apply dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero 2 hP.ne_zero) hI.1 |>.mpr
  rw [normalizedFactors_pow,normalizedFactors_irreducible hP.irreducible,normalize_eq]
  apply Multiset.le_iff_count.mpr
  intro Q
  by_cases hQP : Q=P
  · subst Q
    simpa using hI.2 P hm
  · simp [hQP]

theorem nonresidual_prime_square_dvd (I Q P : Ideal O) (hI : I≠0) (hP : Prime P)
    (hd : P∣I) (hr : ¬P∣rowResidualPart I Q) :
    P^2∣rowPowerfulPart I*rowMaskPart I Q^2 := by
  have hh : P∣rowPowerfulPart I*rowMaskPart I Q := by
    rw [←row_powerful_mask_residual_product I Q hI] at hd
    exact hP.dvd_mul.mp hd |>.resolve_right hr
  rcases hP.dvd_mul.mp hh with ha|ht
  · exact dvd_mul_of_dvd_left (prime_square_dvd_powerful _ _ (rowPowerfulPart_powerful I) hP ha) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht 2) _

def nonresidualGain (I P : Ideal O) : Ideal O := if P∣I then P^2 else P

theorem nonresidual_gain_product_dvd {ι : Type*} [Fintype ι]
    (I Q : Ideal O) (hI : I≠0) (P : ι→Ideal O) [∀i,P i |>.IsMaximal]
    (hcop : Pairwise fun i j => IsCoprime (P i) <| P j)
    (hpool : ∀i,P i∣I*Q) (hres : ∀i,¬P i∣rowResidualPart I Q) :
    (∏i,nonresidualGain I (P i)) ∣ rowPowerfulPart I*rowMaskPart I Q^2*Q := by
  apply Fintype.prod_dvd_of_coprime
  · intro i j hij
    change IsCoprime (nonresidualGain I <| P i) <| nonresidualGain I <| P j
    unfold nonresidualGain
    by_cases hi : P i∣I
    · rw [ite_eq_left hi]
      by_cases hj : P j∣I
      · rw [ite_eq_left hj]
        exact hcop hij |>.pow
      · rw [ite_eq_right hj]
        exact hcop hij |>.pow_left
    · rw [ite_eq_right hi]
      by_cases hj : P j∣I
      · rw [ite_eq_left hj]
        exact hcop hij |>.pow_right
      · rw [ite_eq_right hj]
        exact hcop hij
  · intro i
    have hp := Ideal.prime_of_isPrime (NeZero.ne <| P i) inferInstance
    by_cases hi : P i∣I
    · rw [nonresidualGain,ite_eq_left hi]
      exact dvd_mul_of_dvd_left (nonresidual_prime_square_dvd I Q (P i) hI hp hi <| hres i) Q
    · rw [nonresidualGain,ite_eq_right hi]
      exact dvd_mul_of_dvd_right (hp.dvd_mul.mp (hpool i) |>.resolve_left hi) _

def completedLocalExponent (I F P : Ideal O) : ℕ :=
  ((normalizedFactors I).count P+4*(if P∣F then 1 else 0))%6

def reflectionExtractedPrime (P : Ideal O) (j : ℕ) (e v : Fin 3) : Ideal O :=
  if j=4 ∧ e=v ∨ j=0 ∧ v=0 then P else 1

section
variable {ι : Type*} [Fintype ι] (P : ι→Ideal O) (j : ι→ℕ) (e : ι→Fin 3)

def reflectionExtractedDivisor (v : Fin 3) : Ideal O :=
  ∏i,reflectionExtractedPrime (P i) (j i) (e i) v

def reflectionConductorCost : ℝ :=
  𝒩 (∏i,P i)^2/
    (𝒩 (reflectionExtractedDivisor P j e 1)*
     𝒩 (reflectionExtractedDivisor P j e 0)*
     𝒩 (reflectionExtractedDivisor P j e 2)^4)

end

def reflectionLocalCost (q : ℝ) (j : ℕ) (e : Fin 3) : ℝ :=
  if j=4 then (if e=2 then 1/q^2 else q)
  else if j=0 then q else q^2

theorem reflectionConductorCost_eq_prod {ι : Type*} [Fintype ι]
    (P : ι→Ideal O) (hP : ∀i,P i≠0) (j : ι→ℕ) (e : ι→Fin 3) :
    reflectionConductorCost P j e=∏i,reflectionLocalCost 𝒩 (P i) (j i) (e i) := by
  simp only [reflectionConductorCost,reflectionExtractedDivisor,map_prod,Nat.cast_prod,
    ←Finset.prod_pow,←Finset.prod_mul_distrib,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hj4 : j i=4
  · rw [hj4]
    generalize he : e i=v
    fin_cases v <;> simp [reflectionExtractedPrime,reflectionLocalCost] <;> field_simp
  · by_cases hj0 : j i=0
    · simp [reflectionExtractedPrime,reflectionLocalCost,hj0]
      field_simp
    · simp [reflectionExtractedPrime,reflectionLocalCost,hj4,hj0]

section
variable (q : ℝ)

theorem reflectionLocalCost_nonneg (hq : 0≤q) (j : ℕ) (e : Fin 3) :
    0≤reflectionLocalCost q j e := by
  unfold reflectionLocalCost
  split_ifs <;> positivity

variable (hq : 1≤q) (j : ℕ) (e : Fin 3)
include hq

theorem reflectionLocalCost_le_square :
    reflectionLocalCost q j e≤q^2 := by
  have hq2 : 1≤q^2 := one_le_pow₀ hq
  unfold reflectionLocalCost
  split_ifs
  · exact (div_le_one <| by positivity).mpr hq2 |>.trans hq2
  · nlinarith
  · nlinarith
  · rfl

theorem reflectionLocalCost_le_single
    (hj : j=0 ∨ j=4) : reflectionLocalCost q j e≤q := by
  rcases hj with rfl|rfl
  · simp [reflectionLocalCost]
  · simp only [reflectionLocalCost,ite_true]
    split_ifs
    · exact div_le_one (by positivity) |>.mpr (one_le_pow₀ hq) |>.trans hq
    · rfl

end

section
variable (I F P : Ideal O) (hI : I≠0)
include hI

theorem completedLocalExponent_of_not_dvd (_hP : Prime P)
    (hn : ¬P∣I) : completedLocalExponent I F P=0 ∨ completedLocalExponent I F P=4 := by
  have hm : P∉normalizedFactors I := fun h => hn (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI |>.mp h).2
  simp only [completedLocalExponent,Multiset.count_eq_zero.mpr hm,zero_add]
  split_ifs <;> norm_num

theorem reflectionLocalCost_le_gain (hP : Prime P) (e : Fin 3) :
    reflectionLocalCost 𝒩 P (completedLocalExponent I F P) e≤
      𝒩 (nonresidualGain I P) := by
  have hq : 1≤𝒩 P := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun hz => hP.ne_zero <| Ideal.absNorm_eq_zero_iff.mp hz
  by_cases hd : P∣I
  · rw [nonresidualGain,ite_eq_left hd,map_pow,Nat.cast_pow]
    exact reflectionLocalCost_le_square _ hq _ _
  · rw [nonresidualGain,ite_eq_right hd]
    exact reflectionLocalCost_le_single _ hq _ _ <| completedLocalExponent_of_not_dvd I F P hI hP hd

end

theorem reflectionConductorCost_bound {ι : Type*} [Fintype ι]
    (I F Q : Ideal O) (hI : I≠0) (hQ : Q≠0)
    (P : ι→Ideal O) [∀i,P i |>.IsMaximal]
    (hcop : Pairwise fun i j => IsCoprime (P i) <| P j)
    (hpool : ∀i,P i∣I*Q) (hres : ∀i,¬P i∣rowResidualPart I Q) (e : ι→Fin 3) :
    reflectionConductorCost P (fun i => completedLocalExponent I F <| P i) e≤
      𝒩 (rowPowerfulPart I)*𝒩 (rowMaskPart I Q)^2*𝒩 Q := by
  rw [reflectionConductorCost_eq_prod P fun i => NeZero.ne <| P i]
  have hfirst : (∏i,reflectionLocalCost 𝒩 (P i) (completedLocalExponent I F <| P i) (e i))≤
      𝒩 (∏i,nonresidualGain I (P i)) := by
    rw [map_prod,Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun i _ => reflectionLocalCost_nonneg _ (Nat.cast_nonneg _) _ _)
      fun i _ => reflectionLocalCost_le_gain I F (P i) hI (Ideal.prime_of_isPrime (NeZero.ne <| P i) inferInstance) <| e i
  apply hfirst.trans
  have hd := nonresidual_gain_product_dvd I Q hI P hcop hpool hres
  have hb := Nat.le_of_dvd (by
    apply Nat.pos_of_ne_zero
    intro hz
    have hne := mul_ne_zero (mul_ne_zero (rowPowerfulPart_ne_zero I)
      <| pow_ne_zero 2 <| squarefreeMaskPart_ne_zero (rowSimplePart I) Q) hQ
    exact hne <| Ideal.absNorm_eq_zero_iff.mp hz) <| map_dvd Ideal.absNorm hd
  have hr : 𝒩 (∏i,nonresidualGain I (P i))≤
      𝒩 (rowPowerfulPart I*rowMaskPart I Q^2*Q) := by exact_mod_cast hb
  simpa only [map_mul,map_pow,Nat.cast_mul,Nat.cast_pow] using hr

end OAI.CompletedGauss
