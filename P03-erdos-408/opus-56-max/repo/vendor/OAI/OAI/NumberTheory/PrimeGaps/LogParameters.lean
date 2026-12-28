module

public import OAI.NumberTheory.PrimeGaps.ConductorBounds
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

namespace OAI.LargePrimeGaps

open Filter Set

theorem endpoint_errors_nat_log_bound {A M : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    {X Q : ℕ} (hX : 16 ≤ X) (hL : 2 ≤ Real.log X)
    (hpower : Real.log X ^(A+10) ≤ X ^(1/32:ℝ))
    (hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)* Real.log (X:ℝ) ^(-A-10))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ Real.log (X:ℝ) ^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (X:ℝ) χ‖ ≤ M*(X:ℝ)* Real.log X ^(-2*A-14)) :
    ∑ q∈Finset.Icc 1 Q,(endpointError (X:ℝ) q:ℝ) ≤
      (8*M+192024)*(X:ℝ)* Real.log (X:ℝ) ^(-A) := by
  obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
    show ∃ T k r n : ℕ, X+1 ≤ 2^k ∧ 2*(X:ℝ)^(1/2:ℝ)* Real.log (X:ℝ) ^(-A-10) ≤ ((2^(r+n):ℕ):ℝ) ∧ 2^(r+n) ≤ X ∧ ((2^(r+n):ℕ):ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)* Real.log (X:ℝ) ^(-A-10) ∧ Real.log (X:ℝ) ^(A+10) ≤ ((2^r:ℕ):ℝ) ∧ ((2^r:ℕ):ℝ) ≤ 2* Real.log (X:ℝ) ^(A+10) ∧ (n:ℝ) ≤ 6*Real.log (X:ℝ) ∧ (k:ℝ) ≤ 6*Real.log (X:ℝ) ∧ (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ) ∧ (X:ℝ)^(1/32:ℝ) ≤ Real.sqrt (T+1:ℕ) by
        let x : ℝ := X
        let L : ℝ := Real.log x
        let B : ℝ := A+10
        let y : ℝ := 2*x^(1/2:ℝ)*L^(-B)
        let T : ℕ := ⌊x^(1/16:ℝ)⌋₊
        let k : ℕ := dyadicExponent (X+1:ℕ)
        let r : ℕ := dyadicExponent (L^B)
        let m : ℕ := dyadicExponent y
        have hx16 : 16 ≤ x := by dsimp [x]; exact_mod_cast hX
        have hx : 0 < x := by linarith
        have hL1 : 1 ≤ L := by linarith
        have hL0 : 0 < L := by linarith
        have hB : 0 < B := by positivity
        have hLB := Real.one_le_rpow hL1 hB.le
        have hneg : L^(-B) ≤ 1 := by
          simpa  using Real.rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
        have hLL : L^B*L^B ≤ x^(1/2:ℝ) := by
          calc
            _ ≤ _ := mul_le_mul hpower hpower (by positivity) (by positivity)
            _ = x^(1/16:ℝ) := by rw [←Real.rpow_add hx]; norm_num
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have heB : -B = -A-10 := by ring
        have hyeq : y = 2*(X:ℝ)^(1/2:ℝ)* Real.log (X:ℝ) ^(-A-10) := by
          grind
        have hLy : L^B ≤ y := by
          have he : L^B*L^(-B)=1 := by rw [←Real.rpow_add hL0]; simp
          calc
            _ = L^B*L^B *L^(-B) := by grind
            _ ≤ x^(1/2:ℝ)*L^(-B) := mul_le_mul_of_nonneg_right hLL (by positivity)
            _ ≤ y := by dsimp [y]; nlinarith
        have hy1 : 1 ≤ y := hLB.trans hLy
        have hry : r ≤ m := dyadicExponent_mono hLy
        have hrbounds := dyadicUpper_bounds hLB
        have hmbounds := dyadicUpper_bounds hy1
        have hsqrt : 4*x^(1/2:ℝ) ≤ x := by
          rw [←Real.sqrt_eq_rpow]
          have hs : Real.sqrt x ≤ x/4 := by
            apply (Real.sqrt_le_left (by positivity)).mpr
            nlinarith
          linarith
        have hymX : 2*y ≤ x := by
          calc
            _ = 4*x^(1/2:ℝ)*L^(-B) := by ring
            _ ≤ 4*x^(1/2:ℝ) := (mul_le_mul_of_nonneg_left hneg (by positivity)).trans_eq (mul_one _)
            _ ≤ _ := hsqrt
        have hmX : 2^m ≤ X := by
          have hh : (2^m:ℕ) ≤ (X:ℝ) := hmbounds.2.trans hymX
          exact_mod_cast hh
        have hymk : y ≤ (X+1:ℕ) := by
          grind
        have hmk : m ≤ k := dyadicExponent_mono hymk
        have hkbounds := vaughanBinaryExponent_bounds (show 2 ≤ X by omega) (show 1 ≤ Real.log (X:ℝ) by linarith)
        have hrnm : r+(m-r)=m := Nat.add_sub_of_le hry
        refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_, (by exact_mod_cast (Nat.sub_le m r).trans hmk : ((m-r:ℕ):ℝ) ≤ k).trans hkbounds.2,hkbounds.2,?_,?_⟩
        · grind
        · grind
        · grind
        · exact hrbounds.1.le
        · exact hrbounds.2
        · exact Nat.floor_le (Real.rpow_nonneg hx.le _)
        · have hh := Real.sqrt_le_sqrt ((Nat.lt_floor_add_one (x^(1/16:ℝ))).le)
          change Real.sqrt (x^(1/16:ℝ)) ≤ Real.sqrt (T+1) at hh
          rw [Real.sqrt_eq_rpow,←Real.rpow_mul hx.le] at hh
          grind
  let P : ℕ := 2^(r+n)
  let R : ℕ := 2^r
  let x : ℝ := X
  let L : ℝ := Real.log x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast by omega
  have hL1 : 1 ≤ L := by grind
  have hL0 := lt_of_lt_of_le zero_lt_one hL1
  have hH : harmonic P ≤ 2*L := harmonic_le_twice_log hPX hL1
  have hH2 : harmonic P ^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg P]
  have hsmallTotal : (∑ d∈Finset.Icc 1 R,primitiveErrorMass x d/d.totient) *
      harmonic P ^2 ≤ 8*M*x*L^(-A) := by
    calc
      _ ≤ _ := by
        apply mul_le_mul ((show ∑ d∈Finset.Icc 1 R,primitiveErrorMass x d/d.totient ≤ R*(M*x*L^(-2*A-14)) by
            apply small_conductor_mass_le (by positivity)
            intro d hd hdR χ hχ
            apply hsmall d hd ?_ χ hχ
            calc
              (d:ℝ) ≤ R := by exact_mod_cast hdR
              _ ≤ 2*L^(A+10) := hRhi
              _ ≤ L*L^(A+10) := mul_le_mul_of_nonneg_right hL (by positivity)
              _ = L^(A+11) := by rw [show A+11=1+(A+10) by ring,Real.rpow_add hL0 1 (A+10),Real.rpow_one]).trans (mul_le_mul_of_nonneg_right hRhi (by positivity))) hH2
          (sq_nonneg _) (by positivity)
      _ = 8*M*x*L^(-A-2) := by
        conv_rhs => rw [show -A-2= A+10 +(-2*A-14)+2 by ring,
          Real.rpow_add hL0,Real.rpow_add hL0,Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
  have hhi := highConductorBlockBound_log_le hA (by omega) hL1 hPX
    hP hRlo hkL hT hTroot hpower
  have hhighTotal : n*highConductorBlockBound P X T R k * harmonic P ^2 ≤
      192000*x*L^(-A) := by
    calc
      _ ≤ _ := by
        apply mul_le_mul (mul_le_mul hn hhi (by
            have hs:=vaughanShortBound_nonneg (2 ^ (r + n)) X T
            have hh:=(conductorHarmonicBound_pos (2 ^ (r + n))).le
            unfold highConductorBlockBound
            positivity) (by positivity))
          hH2 (sq_nonneg _) (by positivity)
      _ = _ := by
        conv_rhs => rw [show -A= -A-3 +1+2 by ring,Real.rpow_add hL0,Real.rpow_add hL0,
          Real.rpow_one,Real.rpow_two]
        ring
  have hlog2 : Nat.log 2 X ≤ 6*L := by
    have hmono : Nat.log 2 X ≤ dyadicExponent (X+1:ℕ) := by
      unfold dyadicExponent
      rw [Nat.floor_natCast]
      exact (Nat.log_mono_right (Nat.le_succ X)).trans (Nat.le_succ _)
    exact (by exact_mod_cast hmono : (Nat.log 2 X:ℝ) ≤ dyadicExponent (X+1:ℕ)).trans
      (vaughanBinaryExponent_bounds (by omega) hL1).2
  have hlogP : Real.log P ≤ L := log_nat_monotone hPX
  have hcost : P* Nat.log 2 X *Real.log P ≤ 24*x*L^(-A) := by
    calc
      _ ≤ 4*x^(1/2:ℝ)*L^(-A-10) *(6*L)*L := by
        gcongr
      _ = 24*x^(1/2:ℝ)*L^(-A-8) := by
        rw [show -A-8= -A-10 +1+1 by ring,Real.rpow_add hL0,Real.rpow_add hL0,Real.rpow_one]
        ring
      _ ≤ _ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
              (by norm_num : (1/2:ℝ) ≤ 1)) (by norm_num : (0:ℝ) ≤ 24))
          (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity) (by positivity)
  have hfinite := show ∑ q∈Finset.Icc 1 Q,(endpointError (X:ℝ) q:ℝ) ≤ (∑ d∈Finset.Icc 1 (2^r),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ) + (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+ ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*Real.log (2^(r+n):ℕ) by
      have hQ : Q ≤ 2^(r+n) := (by
            exact_mod_cast hQ.trans hcover)
      apply le_trans ?_ (by
          have hR : 2^r ≤ 2^(r+n) := pow_le_pow_right₀ (by omega) (by omega)
          have hRpos : 1 ≤ 2^r := by grind
          have h:=endpointErrors_le_primitive_weighted_sum X (2^(r+n))
          simp only [Nat.floor_natCast] at h
          apply h.trans
          rw [show Finset.Icc 1 (2^(r+n))=Finset.Icc 1 (2^r)∪Finset.Ioc (2^r) (2^(r+n)) by grind,Finset.sum_union (by
              apply Finset.disjoint_left.mpr
              grind)]
          exact add_le_add (mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (by
                rw [sum_Ioc_dyadic]
                calc
                  _ ≤ ∑ _j∈Finset.range n,highConductorBlockBound (2^(r+n)) X T (2^r) k := by
                    apply Finset.sum_le_sum
                    intro j hj
                    have hjn:=Finset.mem_range.mp hj
                    have hD : 1 ≤ 2^(r+j) := by grind
                    have hpow : 2^(r+j+1)=2*2^(r+j) := by omega
                    rw [hpow]
                    apply (conductor_doubling_error_le _ X T k _ hD ?_ hk).trans
                    · have hR : 1 ≤ 2 ^ r := (one_le_pow₀ (by omega))
                      have hRD : 2 ^ r ≤ 2 ^ (r + j) := (pow_le_pow_right₀ (by omega) (by omega))
                      have hdiv : 4*X/ 2 ^ (r + j) ≤ 4*X/(2 ^ r :ℝ) :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity)
                          (by exact_mod_cast hRD)
                      unfold highConductorBlockBound
                      gcongr
                    · rw [←hpow]
                      exact pow_le_pow_right₀ (by omega) (by omega)
                  _ = _ := by simp)) (sq_nonneg _)) le_rfl)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · gcongr
      simp
  grind

theorem endpoint_errors_real_log_bound {A M x : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hX : 16 ≤ ⌊x⌋₊) (hL : 2 ≤ Real.log (⌊x⌋₊))
    (hpower : Real.log (⌊x⌋₊) ^(A+10) ≤ ⌊x⌋₊ ^(1/32:ℝ))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ Real.log (⌊x⌋₊:ℝ) ^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (⌊x⌋₊:ℝ) χ‖ ≤ M* ⌊x⌋₊ * Real.log (⌊x⌋₊) ^(-2*A-14)) :
    ∑ q∈Finset.Icc 1 ⌊x^(1/2:ℝ)* Real.log x ^(-(A+10))⌋₊,(endpointError x q:ℝ) ≤
      (8*M+192028)*(2:ℝ)^A *x* Real.log x ^(-A) := by
  let X : ℕ := ⌊x⌋₊
  let Q : ℕ := ⌊x^(1/2:ℝ)* Real.log x ^(-(A+10))⌋₊
  let L : ℝ := Real.log (X:ℝ)
  have hX16 : (16:ℝ) ≤ X := by
    exact_mod_cast hX
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  have hfloor : (X:ℝ) ≤ x := Nat.floor_le hx
  have hceil : x < (X:ℝ)+1 := Nat.lt_floor_add_one x
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hloglo : L ≤ Real.log x := Real.log_le_log hX0 hfloor
  have hlogx0 : 0 < Real.log x := hL0.trans_le hloglo
  have hloghi : Real.log x ≤ 2*L :=
    calc
      _ ≤ Real.log (X+1:ℕ) := Real.log_le_log (hX0.trans_le hfloor) (by push_cast; linarith)
      _ ≤ _ := log_add_one_le_twice (by omega)
  have hroot : x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow]
    calc
      _ ≤ Real.sqrt (4*(X:ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) := by
    calc
      _ ≤ x^(1/2:ℝ)* Real.log x ^(-(A+10)) := Nat.floor_le (by positivity)
      _ ≤ 2*(X:ℝ)^(1/2:ℝ) *L^(-(A+10)) := mul_le_mul hroot
        (Real.rpow_le_rpow_of_nonpos hL0 hloglo (by linarith)) (by positivity) (by positivity)
      _ = _ := by ring
  have hneg : L^(-A-10) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL1
      (show -A-10 ≤ 0 by linarith)
  have hQX : Q ≤ X := by
    have hrootsmall : 2*(X:ℝ)^(1/2:ℝ) ≤ X := by
      rw [←Real.sqrt_eq_rpow]
      have hs : Real.sqrt (X:ℝ) ≤ (X:ℝ)/2 := by
        apply (Real.sqrt_le_left (by positivity)).mpr
        nlinarith
      linarith
    have hh₁ : 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
      simpa  using mul_le_mul_of_nonneg_left hneg
        (by positivity : 0 ≤ 2*(X:ℝ)^(1/2:ℝ))
    have hh : (Q:ℝ) ≤ X := by grind
    exact_mod_cast hh
  have hnat := endpoint_errors_nat_log_bound hA hM hX hL hpower hQ hsmall
  have hH : (harmonic Q:ℝ) ≤ 2*L := harmonic_le_twice_log hQX hL1
  have habs : L^2 ≤ (X:ℝ)*L^(-A) := by
    convert rpow_absorption_of_exponents (c:=2) hX1 hL1 hpower
      (show A+2 ≤ A+10 by linarith) (show 1/32 ≤ 1 by norm_num) using 1 <;> norm_num
  have htotal : ∑ q∈Finset.Icc 1 Q,(endpointError x q:ℝ) ≤
      (8*M+192028)*(X:ℝ)*L^(-A) := by
    have hh := show ∑ q∈Finset.Icc 1 Q,(endpointError x q:ℝ) ≤ ∑ q∈Finset.Icc 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ) +(harmonic Q:ℝ)^2 by
        apply (show ∑ q∈Finset.Icc 1 Q,(endpointError x q:ℝ) ≤ ∑ q∈Finset.Icc 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ) + |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2 by
            apply (Finset.sum_le_sum (fun q _ => show (endpointError x q:ℝ) ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+ |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) by
                have hb : 0 ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
                  positivity
                change (endpointError x q:ℝ) ≤
                  ((⟨(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
                apply NNReal.coe_le_coe.mpr
                apply Finset.sup_le
                intro c hc
                split_ifs with hcop
                · apply NNReal.coe_le_coe.mp
                  calc
                    _ ≤ |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
                        |(⌊x⌋₊:ℝ)/q.totient-x/q.totient| := abs_sub_le _ _ _
                    _ ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
                      apply add_le_add (by
                          simpa only [ite_eq_left hcop, NNReal.coe_mk, Nat.floor_natCast, endpointError] using NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun c => if Nat.Coprime c q then
                                NNReal.mk (|residuePrefix ArithmeticFunction.vonMangoldt ⌊(⌊x⌋₊ :ℝ)⌋₊ q c -
                                  (⌊x⌋₊ :ℝ)/q.totient|) (abs_nonneg _) else 0) (Finset.mem_range.mpr (Finset.mem_range.mp hc))))
                      rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from Nat.cast_nonneg _),abs_sub_comm]
                · exact bot_le)).trans
            rw [Finset.sum_add_distrib]
            apply add_le_add le_rfl
            calc
              _ = _ := by
                rw [Finset.mul_sum]
                ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q) (abs_nonneg _)).trans
        apply add_le_add le_rfl
        have h2 : |x-(⌊x⌋₊)| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx))]
          linarith [Nat.lt_floor_add_one x]
        nlinarith
    have hH2 : (harmonic Q:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg Q]
    grind
  have hlogscale : L^(-A) ≤ (2:ℝ)^A* Real.log x ^(-A) := by
    calc
      _ ≤ (Real.log x/2)^(-A) := Real.rpow_le_rpow_of_nonpos (by linarith)
        (by linarith) (by linarith)
      _ = _ := by
        rw [Real.div_rpow (by linarith : 0 ≤ Real.log x) (by norm_num : (0:ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
        ring
  apply htotal.trans
  calc
    _ ≤ (8*M+192028)*x*((2:ℝ)^A* Real.log x ^(-A)) := by gcongr
    _ = _ := by ring

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

noncomputable def poleRemovedL  :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction

noncomputable def primeLogDerivativeRegular (s)  :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s

theorem poleRemovedL_differentiable : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  fun_prop

theorem poleRemovedL_ne_zero {s } (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
