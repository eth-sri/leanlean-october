module

public import OAI.NumberTheory.DirichletL.Detector.LowGaussianRemote

public section

namespace OAI

open scoped Classical ContDiff

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

theorem low_central_gaussian_dyads (η) (S : Finset Id)
    (hS : ∀P∈S,P.IsMaximal) (hbad : fixedBadPrimes⊆S)
    {K } (ell) (hell : ∀i,0≤ell i) (hsum : ∑i,ell i≤1/6)
    (a b ε) (ha : 0<a) (hε : 0<ε) (hε1 : ε<1)
    (V : SchwartzMap ℝ ℂ) (hV : HasCompactSupport V)
    (W0 W1) (a0 b0 a1 b1 M) (ha0 : 0<a0) (ha1 : 0<a1)
    (hab1 : a1<b1) (hM : 0≤M)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀x,‖W1 x‖≤M) :
    ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧
    ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→
      (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) (T j))→
      (∀i P,P∈T i→a*Z^ ell i ≤(Ideal.absNorm P.val:ℝ) ∧ (Ideal.absNorm P.val:ℝ)≤b*Z^ ell i)→
    ∀(J : Finset (Fin K))(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→
      let f := fun j : ℕ=>if lowRemote Z (lowSelectedLength ell J) ε ((2:ℝ)^j) then 0 else
        ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i=>canonicalSlotSupport (T i))
          W (fun i=>Z^ ell i) J (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) ((2:ℝ)^j)
            (Z^(1+lowSelectedLength ell J)) V hV‖
      Summable f ∧ ∑'j : ℕ,f j ≤C*Z^(3/16+256*ε) := by
  obtain ⟨degree,C,hC,he⟩ := show ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧ ∀(T : Fin K→Finset PrimeIdeal),(∀i P,P∈T i→Supported P.val)→ (∀i P,P∈T i→P.val∉S)→Pairwise (fun i j=>Disjoint (T i) (T j))→ (∀i P,P∈T i→a*Z^ ell i ≤(Ideal.absNorm P.val:ℝ) ∧ (Ideal.absNorm P.val:ℝ)≤b*Z^ ell i)→ ∀(J : Finset (Fin K))(U : ℝ),0<U→ Z^(1+lowSelectedLength ell J-ε/2)≤U→U≤Z^(1+lowSelectedLength ell J+ε/2)→ ∀(W : Fin K→ℝ→ℂ),(∀i x,‖W i x‖≤1)→ ∀(V : SchwartzMap ℝ ℂ)(hV : HasCompactSupport (V:ℝ→ℂ)), ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i=>canonicalSlotSupport (T i)) W (fun i=>Z^ ell i) J (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) U (Z^(1+lowSelectedLength ell J)) V hV‖≤ C*Z^(3/16+254*ε)*gaussianJointMoment V hV degree (U/Z^(1+lowSelectedLength ell J)) by
      obtain ⟨degree,C,hC,he⟩ := low_central_compensated_tuple η S hS hbad ell hell hsum
        a b ε ha hε hε1 W0 W1 a0 b0 a1 b1 M ha0 ha1 hab1 hM hW0 hW1 hW0s hW1s hWM
      refine ⟨degree,C,hC,?_⟩
      filter_upwards [he] with Z hZ
      refine ⟨hZ.1,?_⟩
      intro T hT hout hdis hnorm J U hU hlo hhi W hW V hV
      apply lowCommonDyad_norm_of_bound
      intro t
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hZ.2 T hT hout hdis hnorm J U hU hlo hhi W hW t
  obtain ⟨Cm,hCm,hm⟩ := gaussianJointMoment_summed V hV degree ε hε
  refine ⟨C*Cm,mul_pos hC hCm,?_⟩
  filter_upwards [he] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro T hT hout hdis hnorm J W hW
  let R := Z^(1+lowSelectedLength ell J)
  let f := fun j : ℕ=>if lowRemote Z (lowSelectedLength ell J) ε ((2:ℝ)^j) then 0 else
    ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i=>canonicalSlotSupport (T i))
      W (fun i=>Z^ ell i) J (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) ((2:ℝ)^j) R V hV‖
  have hz := lt_trans zero_lt_one hZ.1
  obtain ⟨hsm,hmb⟩ := hm R (by positivity)
  have hb (j : ℕ) : f j≤ C*Z^(3/16+254*ε) *
      (((2:ℝ)^j)^ε*gaussianJointMoment V hV degree ((2:ℝ)^j/R)) := by
    dsimp only [f]
    split_ifs with hj
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (gaussianJointMoment_nonneg V hV degree _))
    · obtain ⟨hlo,hhi⟩ := by
        simp only [lowRemote,not_or,not_le] at hj
        apply lowCentral_ratio_bounds Z ((2:ℝ)^j) (lowSelectedLength ell J) ε hz
        · have he : Z^(-ε/2)=(Z^(ε/2))⁻¹ := by
            rw [show -ε/2=-(ε/2) by ring,Real.rpow_neg hz.le]
          linarith
        · exact hj.2.le
      apply (hZ.2 T hT hout hdis hnorm J (2^j) (by positivity) hlo hhi W hW V hV).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_left (gaussianJointMoment_nonneg V hV degree _) (Real.one_le_rpow (one_le_pow₀ (by norm_num)) hε.le)
  have hn (j : ℕ) : 0≤f j := by positivity
  have hsumf := Summable.of_nonneg_of_le hn hb (hsm.mul_left (C*Z^(3/16+254*ε)))
  refine ⟨hsumf,?_⟩
  calc
    _≤_ :=
      hsumf.tsum_le_tsum hb (hsm.mul_left _)
    _=_ := tsum_mul_left
    _≤ C*Z^(3/16+254*ε) *(Cm*R^ε) := mul_le_mul_of_nonneg_left hmb (by positivity)
    _≤_ := by
      rw [←Real.rpow_mul hz.le]
      calc
        _= C*Cm *(Z^(3/16+254*ε)*Z^((1+lowSelectedLength ell J)*ε)) := by ring
        _≤_ := by
          rw [←Real.rpow_add hz]
          apply mul_le_mul_of_nonneg_left _ (mul_pos hC hCm).le
          have hh := lowLength_bounds ell hell hsum J
          exact Real.rpow_le_rpow_of_exponent_le hZ.1.le (by nlinarith)
