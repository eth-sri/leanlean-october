module

public import OAI.NumberTheory.DirichletL.Moments.FirstExtractedLedger
public import OAI.NumberTheory.DirichletL.Moments.FirstScale
public import OAI.NumberTheory.DirichletL.Moments.SectorLocalization
public import OAI.NumberTheory.DirichletL.Moments.AmplificationSlotGap
public import OAI.NumberTheory.DirichletL.Moments.AmplificationOriginalErrors
public import OAI.NumberTheory.DirichletL.Moments.AmplificationAllocationScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstAmplificationChoice

open HeckeFamily CanonicalQuadraticSieve ConcreteTraceCRT CenteredMomentSectorLocalization CenteredMomentPrimePool CenteredMomentPrimeElements CenteredMomentAmplificationEligibility CenteredMomentAmplificationEnergy CenteredMomentGaussEnergy CenteredMomentSourceRow CenteredMomentGaussNormalization CenteredMomentAmplificationErrorEnergy CenteredMomentAmplificationSlotGap

local notation "O" => ActualEisensteinCubic.O

abbrev ballProfile  := QuadraticInitialBound.sieveCutoff

section
variable (x : ℝ)

theorem ballProfile_nonneg : 0 ≤ (ballProfile x).re := by
  simpa 
    using QuadraticInitialBound.sieveBump.nonneg (x:=x)

theorem ballProfile_one (hx : 0≤x) (hx1 : x≤1) : ballProfile x=1 := by
  simp only [ballProfile,QuadraticInitialBound.sieveCutoff_apply,
    QuadraticInitialBound.sieveBump_eq_one hx hx1,Complex.ofReal_one]

end

theorem ballProfile_majorizes (Y) (hY : 0<Y) (z)
    (hz : normValue z≤Y) : 1≤(ballProfile (‖eisEmbedding z‖^2/Y)).re := by
  rw [←normValue_eq_embedding]
  have he := ballProfile_one (normValue z/Y)
    (div_nonneg (by unfold normValue; positivity) hY.le) ((div_le_one hY).mpr hz)
  rw [he]
  norm_num

def primeTest : ContDiffBump (3/4 : ℝ) where
  rIn := 1/16
  rOut := 1/8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem primeTest_support : Function.support primeTest ⊆ Set.Ioo (1/2) 1 := by
  intro x hx
  rw [primeTest.support_eq,Metric.mem_ball,Real.dist_eq] at hx
  change |x-3/4|<1/8 at hx
  grind

theorem primeTest_tsupport : tsupport primeTest ⊆ Set.Ioi 0 := by
  intro x hx
  rw [primeTest.tsupport_eq,Metric.mem_closedBall,Real.dist_eq] at hx
  change |x-3/4|≤1/8 at hx
  grind

theorem primeTest_ne_zero : (primeTest : ℝ→ℝ)≠0 := by
  have h : primeTest (3/4)=1 := primeTest.one_of_mem_closedBall
    (by simp [primeTest,Metric.mem_closedBall])
  intro hz
  have he := congrFun hz (3/4)
  change primeTest (3/4)=0 at he
  linarith

theorem eventually_log_card_power (c ell loss : ℝ)
    (hc : 0<c) (hell : 0<ell) (hloss : 0<loss) :
    ∀ᶠ Z : ℝ in atTop,
      Z^(ell-loss)≤c*Z^ell/Real.log (Z^ell) := by
  filter_upwards [(isLittleO_log_rpow_atTop hloss).bound (div_pos hc hell),eventually_gt_atTop 1] with Z hbound hZ
  have hz := zero_lt_one.trans hZ
  have hlog := Real.log_pos hZ
  have hpow : 0<Z^loss := Real.rpow_pos_of_pos hz _
  rw [Real.log_rpow hz]
  apply (le_div_iff₀ (mul_pos hell hlog)).mpr
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (show ell*Real.log Z≤c*Z^loss by
          calc
            _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos hpow] using hbound) hell.le
            _ = _ := by field_simp) (Real.rpow_nonneg hz.le _)
    _ = _ := by rw [mul_left_comm,←Real.rpow_add hz,sub_add_cancel]

section

variable (M : Ideal O) [NeZero M]

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

include hH

variable (Sbad : Finset (Ideal O))

theorem eventually_actual_pool_card
    (ell loss : ℝ) (hell : 0<ell) (hloss : 0<loss) :
    ∀ᶠ Z : ℝ in atTop,
      Z^(ell-loss)≤(primePool M H Sbad (1/2) 1 (Z^ell)).card := by
  obtain ⟨c,hc,hcard⟩ := eventually_primePool_card M H hH Sbad primeTest
    primeTest.contDiff primeTest.hasCompactSupport primeTest_tsupport
    (fun _ => primeTest.nonneg) primeTest_ne_zero (1/2) 1 1
    (by norm_num) (by norm_num) (by norm_num) primeTest_support (fun _ => primeTest.le_one)
  filter_upwards [(tendsto_rpow_atTop hell).eventually hcard,
    eventually_log_card_power c ell loss hc hell hloss] with Z hcard hpower
  exact hpower.trans hcard

theorem eventually_actual_pool
    (hbad : fixedBadPrimes⊆Sbad) (ell loss cap b eta : ℝ)
    (hell : 0<ell) (hloss : 0<loss) (hgap : eta<ell/2) :
    ∀ᶠ Z : ℝ in atTop,
      1<Z ∧
      let P := primePool M H Sbad (1/2) 1 (Z^ell)
      P.Nonempty ∧ Z^(ell-loss)≤ P.card ∧
      2*(cap/(ell/2))≤ P.card ∧ b*Z^eta<Z^(ell/2) ∧
      ∀ Q∈P,Prime Q ∧ Q∉fixedBadPrimes ∧
        Z^(ell/2)≤ Ideal.absNorm Q ∧ Ideal.absNorm Q ≤Z^ell := by
  have he : 0<ell/2 := by linarith
  filter_upwards [eventually_actual_pool_card M H hH Sbad ell loss hell hloss,
    eventually_actual_pool_card M H hH Sbad ell _ hell he,
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (2*(cap/(ell/2)))),
    show ∀ᶠ Z : ℝ in atTop, 1 ≤ Z ∧ b*Z^eta < Z^(ell/2) by
        filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hgap)).eventually (eventually_gt_atTop b),eventually_ge_atTop 1] with Z hz hZ
        refine ⟨hZ,?_⟩
        have hZ0 := zero_lt_one.trans_le hZ
        have hh := mul_lt_mul_of_pos_right hz (Real.rpow_pos_of_pos hZ0 eta)
        rwa [← Real.rpow_add hZ0,sub_add_cancel] at hh,eventually_gt_atTop 1]
    with Z hcard hlarge htwo hcap hslot hZ
  have hz := zero_lt_one.trans hZ
  have hlarge' : Z^(ell/2)≤(primePool M H Sbad (1/2) 1 (Z^ell)).card := by
    grind
  refine ⟨hZ,by
      apply Finset.card_pos.mp
      exact_mod_cast (Real.rpow_pos_of_pos hz (ell/2)).trans_le hlarge',hcard,hcap.trans hlarge',hslot.2,?_⟩
  intro Q hQ
  have hdata := primePool_data M H Sbad hbad (1/2) 1 (Z^ell) Q hQ
  have hn := PNT.AnnularPrimeMass.norm_bounds_of_mem_annularPrimeIdeals
    (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos hz ell) (Finset.mem_sdiff.mp hQ).1
  refine ⟨hdata.1,hdata.2,?_,?_⟩
  · rw [show Z^ell=(Z^(ell/2))^2 by
      rw [←Real.rpow_mul_natCast hz.le]
      congr 1
      ring] at hn
    nlinarith
  grind

end

section
variable (n : ℤ)

def dyadRows  :=
  (ShortDraftLatticeCount.rowNormBall ⌈dyadicScale n⌉₊).filter
    (fun h => dyadicWeight n (normValue h)≠0)

section
variable (h : O)

@[simp] theorem mem_dyadRows :
    h∈dyadRows n ↔ dyadicWeight n (normValue h)≠0 := by
  constructor
  · exact fun hh => (Finset.mem_filter.mp hh).2
  · intro hh
    refine Finset.mem_filter.mpr ⟨?_,hh⟩
    apply ShortDraftLatticeCount.mem_rowNormBall_of_absNorm_le
    have hn := (dyadicWeight_support n hh).2.le.trans (Nat.le_ceil (dyadicScale n))
    unfold normValue at hn
    exact_mod_cast hn

section
variable (hh : h∈dyadRows n)
include hh

theorem dyadRows_ne_zero : h≠0 := by
  intro he
  have hn := (mem_dyadRows n h).mp hh
  subst h
  exact hn (by simpa [normValue] using dyadicWeight_zero_nonpos n 0 le_rfl)

theorem dyadRows_norm_lt :
    normValue h<dyadicScale n :=
  (dyadicWeight_support n ((mem_dyadRows n h).mp hh)).2

end

end

theorem dyadic_energy_eq_sum (f : O→ℂ) :
    ∑' h : O,dyadicWeight n (normValue h)*‖f h‖^2 =
      ∑ h∈dyadRows n,dyadicWeight n (normValue h)*‖f h‖^2 := by
  apply tsum_eq_sum
  grind [mem_dyadRows]

end

def mainGain (D0 c sigma : ℝ)  := max (D0-c) 0+2*sigma

section
variable (p : O) (Z : ℝ) (k : ℕ)

def errorRemoval  :=
  k *Real.logb Z (normValue p)

def errorMoving  :=
  if k=6 then 0 else Real.logb Z (normValue p)

end

section
variable (D0 c sigma Z : ℝ) (p : O) (k : ℕ)

def errorGain  :=
  max (D0-c-2*errorRemoval p Z k+errorMoving p Z k) 0+sigma

theorem errorGain_bounds (hs : 0≤sigma) :
    sigma≤errorGain D0 c sigma Z p k ∧
    D0-c-2*errorRemoval p Z k+errorMoving p Z k+sigma≤errorGain D0 c sigma Z p k ∧
    errorGain D0 c sigma Z p k≤
      max (D0-c-2*errorRemoval p Z k+errorMoving p Z k) 0+2*sigma := by
  have h0 := le_max_right (D0-c-2*errorRemoval p Z k+errorMoving p Z k) 0
  have h1 := le_max_left (D0-c-2*errorRemoval p Z k+errorMoving p Z k) 0
  unfold errorGain
  grind

end

theorem dyadRows_norm_power (Z) (hZ : 1<Z) (n)
    (h : O) (hh : h∈dyadRows n) :
    normValue h≤Z^ Real.logb Z (dyadicScale n) := by
  rw [Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ) (dyadicScale_pos n)]
  exact (dyadRows_norm_lt n h hh).le

section
variable {α : Type*} (S : Finset α) (a : α→O) (ha : ∀i,Supported (Ideal.span {a i})) (c : α→ℂ)

theorem eligible_error_sum
    (rows P) (allow) :
    ∑x∈eligiblePairs rows P allow,errorEnergy S a ha c x.1 x.2 =
      ∑p∈P,∑h∈rows.filter (fun h => allow h p),errorEnergy S a ha c h p := by
  rw [←sum_eligiblePairs]
  simp only [Finset.sum_filter]
  exact Finset.sum_comm

theorem dyadic_amplification_to_ball
    (P : Finset (Ideal O)) (hp : ∀Q∈P,Prime Q) (hbad : ∀Q∈P,Q∉fixedBadPrimes)
    (hP : P.Nonempty) (R s : Ideal O) (hR0 : R≠0) (hs0 : s≠0)
    (Z sigma BR Bs Mmax D0 cLog : ℝ) (hZ : 1<Z) (hsigma : 0<sigma) (hM : 0≤Mmax)
    (hlower : ∀Q∈P,Z^(sigma/6)≤(Ideal.absNorm Q:ℝ))
    (hupper : ∀Q∈P,(Ideal.absNorm Q:ℝ)≤Z^(sigma/3))
    (hR : (Ideal.absNorm R:ℝ)≤Z^BR) (hs : (Ideal.absNorm s:ℝ)≤Z^Bs)
    (hsize : 2*((BR+Bs+Mmax)/(sigma/6))≤(P.card:ℝ))
    (n : ℤ) (hK : Real.logb Z (dyadicScale n)≤Mmax) :
    ∑' h : O,dyadicWeight n (normValue h)*‖gaussPolynomial S a ha c h‖^2 ≤
      8/(P.card:ℝ) *
        ((Mmax+2*sigma)/(sigma/6) *
          (gaussEnergy S a ha c ballProfile
            (Z^(Real.logb Z (dyadicScale n)+mainGain D0 cLog sigma))).re+
          ∑p∈elementPool P,∑h∈(dyadRows n).filter (fun h => eligible R s h p),
            errorEnergy S a ha c h p) := by
  let K := Real.logb Z (dyadicScale n)
  have hY : 0<Z^(K+mainGain D0 cLog sigma) :=
    by positivity
  have henergy := show 0≤(gaussEnergy S a ha c ballProfile (Z ^ (K + OAI.SevenEighths.CenteredMomentFirstAmplificationChoice.mainGain D0 cLog sigma))).re by
      rw [←(CenteredMomentSmoothedWindowEnergy.gaussEnergy_hasSum_re S a ha c ballProfile (Z ^ (K + OAI.SevenEighths.CenteredMomentFirstAmplificationChoice.mainGain D0 cLog sigma)) hY).tsum_eq]
      exact tsum_nonneg (fun h => mul_nonneg (sq_nonneg _) (ballProfile_nonneg _))
  by_cases hn : (dyadRows n).Nonempty
  · have hK0 := show 0≤Real.logb Z (dyadicScale n) by
      obtain ⟨h,hh⟩ := hn
      exact Real.logb_nonneg hZ
        ((normValue_ge_one h (dyadRows_ne_zero n h hh)).trans (dyadRows_norm_lt n h hh).le)
    apply (show ∑' h : O,dyadicWeight n (normValue h)*‖(OAI.SevenEighths.CenteredMomentGaussEnergy.gaussPolynomial S a ha c) h‖^2 ≤ ∑ h∈dyadRows n,‖(OAI.SevenEighths.CenteredMomentGaussEnergy.gaussPolynomial S a ha c) h‖^2 by
        rw [dyadic_energy_eq_sum]
        exact Finset.sum_le_sum (fun h _ =>
          mul_le_of_le_one_left (sq_nonneg _) (dyadicWeight_bounds n (normValue h)).2)).trans ((show ∑ h ∈ dyadRows n, ‖CenteredMomentGaussEnergy.gaussPolynomial S a ha c h‖^2 ≤ 8/(P.card:ℝ) * ((K+6*(sigma/3))/(sigma/6) * ∑ y ∈ (eligiblePairs (dyadRows n) (elementPool P) (eligible R s)).image outputRow, ‖CenteredMomentGaussEnergy.gaussPolynomial S a ha c y‖^2 + ∑ x ∈ eligiblePairs (dyadRows n) (elementPool P) (eligible R s),errorEnergy S a ha c x.1 x.2) by
        have hrows := (dyadRows_ne_zero n)
        have hell : 0 < sigma/6 := (by linarith)
        have hsize : 2*((BR+Bs+K)/(sigma/6)) ≤ P.card := (by
              apply le_trans _ hsize
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              gcongr)
        have hrowNorm := (dyadRows_norm_power Z hZ n)
        linarith [gauss_energy_amplification S a ha c (dyadRows n) (elementPool P) (eligible R s) hrows (fun p hpP => (elementPool_data P hp hbad p hpP).1) (fun p hpP => (elementPool_data P hp hbad p hpP).2.2.2.1) (fun p hpP => (elementPool_data P hp hbad p hpP).2.2.2.2.1) (fun p hpP => (elementPool_data P hp hbad p hpP).2.2.2.2.2) (fun p hpP => (elementPool_data P hp hbad p hpP).2.2.1) (fun h hh p hpP he => eligible_not_dvd_row R s h p he) (P.card/2) (by positivity) (fun h hh => by
            unfold eligible
            convert show (P.card : ℝ)/2 ≤ ((elementPool P).filter (fun p => ¬Ideal.span {p} ∣ exclusionIdeal R s h)).card by
                rw [show (elementPool P).filter (fun p => ¬Ideal.span {p} ∣ exclusionIdeal R s h) = elementPool (OAI.SevenEighths.CenteredMomentPrimePool.eligiblePool P (exclusionIdeal R s h)) by
                    ext p
                    simp only [elementPool,OAI.SevenEighths.CenteredMomentPrimePool.eligiblePool,Finset.mem_filter,Finset.mem_image]
                    grind [primaryPrime_data],elementPool_card (OAI.SevenEighths.CenteredMomentPrimePool.eligiblePool P (exclusionIdeal R s h))
                  (fun Q hQ => hp Q (Finset.mem_filter.mp hQ).1)
                  (fun Q hQ => hbad Q (Finset.mem_filter.mp hQ).1)]
                linarith [show (P.card : ℝ) - (BR+Bs+K)/(sigma/6) ≤ (OAI.SevenEighths.CenteredMomentPrimePool.eligiblePool P (exclusionIdeal R s h)).card by
                    have hbad := OAI.SevenEighths.CenteredMomentAmplificationCount.large_prime_divisor_count (P.filter (fun Q => Q ∣ exclusionIdeal R s h))
                      (fun Q hQ => hp Q (Finset.mem_filter.mp hQ).1) (exclusionIdeal R s h) (mul_ne_zero (mul_ne_zero hR0 hs0) (Ideal.span_singleton_eq_bot.not.mpr (hrows h hh)))
                      (fun Q hQ => (Finset.mem_filter.mp hQ).2) Z (sigma/6) (BR+Bs+K) hZ hell
                      (fun Q hQ => hlower Q (Finset.mem_filter.mp hQ).1) (by
                          have hZ := (zero_lt_one.trans hZ)
                          simp only [exclusionIdeal,map_mul,Nat.cast_mul]
                          calc
                            _ ≤ _ := mul_le_mul
                              (mul_le_mul hR hs (Nat.cast_nonneg _) (Real.rpow_nonneg hZ.le _)) (hrowNorm h hh)
                              (Nat.cast_nonneg _) (by positivity)
                            _ = _ := by rw [← Real.rpow_add hZ,← Real.rpow_add hZ])
                    have he := Finset.card_filter_add_card_filter_not (s := P) (fun Q => Q ∣ exclusionIdeal R s h)
                    have her : ((P.filter (fun Q => Q ∣ exclusionIdeal R s h)).card : ℝ) + (OAI.SevenEighths.CenteredMomentPrimePool.eligiblePool P (exclusionIdeal R s h)).card = P.card := by
                      exact_mod_cast he
                    linarith]) Z (sigma/6) K (sigma/3) hZ hell (fun p hpP => hlower _ (elementPool_data P hp hbad p hpP).2.1) (fun p hpP => hupper _ (elementPool_data P hp hbad p hpP).2.1) hrowNorm]).trans ?_)
    rw [eligible_error_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add _ le_rfl
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (by
            apply finite_energy_le_gaussEnergy S a ha c ballProfile _ hY _
              (fun _ => ballProfile_nonneg _) _
            intro y hy
            obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
            have hx' := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
            apply ballProfile_majorizes _ (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _)
            have hb := outputRow_norm (x.1,x.2) Z (Real.logb Z (dyadicScale n)) (sigma/3)
              (zero_lt_one.trans hZ) (dyadRows_norm_power Z hZ n x.1 hx'.1) (hupper _ (elementPool_data P hp hbad x.2 hx'.2).2.1)
            exact hb.trans (Real.rpow_le_rpow_of_exponent_le hZ.le
              (by linarith [(show 2*sigma≤mainGain D0 cLog sigma ∧ D0-cLog+sigma≤mainGain D0 cLog sigma by
                  have h0 := le_max_right (D0-cLog) 0
                  have h1 := le_max_left (D0-cLog) 0
                  unfold mainGain
                  grind).1]))) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (by linarith)) henergy
  · rw [show ∑' z : O,dyadicWeight n (normValue z)*‖(OAI.SevenEighths.CenteredMomentGaussEnergy.gaussPolynomial S a ha c) z‖^2 =0 by rw [dyadic_energy_eq_sum, Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]]
    apply mul_nonneg (by positivity)
    apply add_nonneg
    · positivity
    · exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg
        (fun h _ => by
            unfold errorEnergy
            positivity))

end

theorem eventually_dyadic_amplification (M : Ideal O) [NeZero M]
    (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)
    (Sbad : Finset (Ideal O)) (hbad : fixedBadPrimes⊆Sbad)
    (sigma loss BR Bs Mmax b eta : ℝ)
    (hsigma : 0<sigma) (hloss : 0<loss) (hM : 0≤Mmax) (hgap : eta<sigma/6) :
    ∀ᶠ Z : ℝ in atTop, 1<Z ∧
      let P := primePool M H Sbad (1/2) 1 (Z^(sigma/3))
      P.Nonempty ∧ Z^(sigma/3-loss)≤ P.card ∧ b*Z^eta<Z^(sigma/6) ∧
      (∀ Q∈P,Prime Q ∧ Q∉fixedBadPrimes ∧
        Z^(sigma/6)≤ Ideal.absNorm Q ∧ Ideal.absNorm Q ≤Z^(sigma/3)) ∧
      ∀ {α : Type*} (S : Finset α) (a : α→O) (ha : ∀i,Supported (Ideal.span {a i}))
        (c : α→ℂ) (R s : Ideal O), R≠0 → s≠0 →
        Ideal.absNorm R ≤Z^BR → Ideal.absNorm s ≤Z^Bs →
        ∀ (n : ℤ),Real.logb Z (dyadicScale n)≤Mmax → ∀ (D0 cLog : ℝ),
        ∑' h : O,dyadicWeight n (normValue h)*‖gaussPolynomial S a ha c h‖^2 ≤
          8/ P.card *
            ((Mmax+2*sigma)/(sigma/6) *
              (gaussEnergy S a ha c ballProfile
                (Z^(Real.logb Z (dyadicScale n)+mainGain D0 cLog sigma))).re+
              ∑p∈elementPool P,∑h∈(dyadRows n).filter (fun h => eligible R s h p),
                errorEnergy S a ha c h p) := by
  have he := eventually_actual_pool M H hH Sbad hbad (sigma/3) loss
    (BR+Bs+Mmax) b eta (by linarith) hloss (by linarith)
  simp only [show sigma/3/2=sigma/6 by ring] at he
  filter_upwards [he] with Z hz
  obtain ⟨hZ,hP,hcard,hsize,hslot,hdata⟩ := hz
  refine ⟨hZ,hP,hcard,hslot,hdata,?_⟩
  intro α S a ha c R s hR0 hs0 hR hs n hK D0 cLog
  exact dyadic_amplification_to_ball S a ha c _ (fun Q hQ => (hdata Q hQ).1)
    (fun Q hQ => (hdata Q hQ).2.1) hP R s hR0 hs0 Z sigma BR Bs Mmax D0 cLog
    hZ hsigma hM (fun Q hQ => (hdata Q hQ).2.2.1)
    (fun Q hQ => (hdata Q hQ).2.2.2) hR hs hsize n hK

open CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentAddedZeroUniform CenteredMomentOriginalChildEnergy CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn CenteredMomentAmplificationLiveMask CenteredMomentHeckeExpansion ConcretePrimeRowBridge RayFourExpansion CenteredMomentHeckeColumnWindow

local instance {ι : Type*} : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

structure OriginalData (ι : Type*) [Fintype ι] where
  S : ι ⊕ Fin 2 → Finset (Ideal O)
  R : Ideal O
  s : Ideal O
  nu : ι → Ideal O → ℂ
  slot : ι → ℝ → ℂ
  lengths : ι → ℝ
  W₁ : ℝ → ℂ
  W₂ : ℝ → ℂ
  X₁ : ℝ
  X₂ : ℝ
  Y₁ : ℝ
  Y₂ : ℝ
  B₁ : Ideal O
  B₂ : Ideal O

namespace OriginalData

variable {ι : Type*} [Fintype ι]

variable (D : OriginalData ι)

def profile  :=
  profileCoefficient D.R D.nu D.slot D.lengths D.W₁ D.W₂
    D.X₁ D.X₂ D.Y₁ D.Y₂ D.B₁ D.B₂ D.s

def columns  :=
  finiteColumns (Fintype.piFinset D.S)

def beta  :=
  finiteColumnCoefficient (Fintype.piFinset D.S) D.profile

section
variable (η : Character) (m : O) (t T : ℝ)

def coefficient
    : supportedColumns D.columns → ℂ :=
  fun I => (Real.sqrt T:ℂ)⁻¹*(D.beta I*rowWeight η m 1 1 t I)

theorem coefficient_eq :
    D.coefficient η m t T = fun I : supportedColumns D.columns =>
      (Real.sqrt T:ℂ)⁻¹*(D.beta I*rowWeight η m 1 1 t I) := rfl

end

variable (τ : RayCharacter → Character) (p : O) (n : ℕ) (t T K : ℝ)

def childEnergy  :=
  let C := Ideal.span {p} ^(n+1)
  16*(n+2)*localErrorCost p n *
    ((∑ χ : RayCharacter,∑ B : actualAllocations D.S C,
      (sourceGaussEnergy
        (finiteColumns (liveBox D.S B (allocation_data D.S C B (Finset.mem_filter.mp B.property).1).1))
        (finiteColumnCoefficient
          (liveBox D.S B (allocation_data D.S C B (Finset.mem_filter.mp B.property).1).1)
          (maskedLiveProfile B C D.R D.s D.nu D.slot D.lengths D.W₁ D.W₂
            D.X₁ D.X₂ D.Y₁ D.Y₂ D.B₁ D.B₂))
        (heightCoeff (τ χ) t) ballProfile K).re) /
      (T/ Ideal.absNorm (Ideal.span {p}) ^(n+1)))

theorem childEnergy_nonneg (hT : 0≤T) (hK : 0<K) :
    0≤D.childEnergy τ p n t T K := by
  apply mul_nonneg (mul_nonneg (by positivity) (localErrorCost_nonneg p n))
  apply div_nonneg _ (div_nonneg hT (by positivity))
  exact Finset.sum_nonneg (fun χ _ => Finset.sum_nonneg (fun B _ =>
    sourceGaussEnergy_nonneg _ _ _ ballProfile K hK (fun _ => ballProfile_nonneg _)))

end OriginalData

section
variable (i : Fin 3)

def errorIndex  := ![0,5,6] i

theorem errorIndex_cases : errorIndex i=0 ∨ errorIndex i=5 ∨ errorIndex i=6 := by
  fin_cases i <;> simp [errorIndex]

end

theorem original_slot_coprime {ι } [Fintype ι]
    (D : OriginalData ι) (Z sigma b eta : ℝ) (hZ : 1≤Z) (hb : 0≤b)
    (hgap : b*Z^eta<Z^(sigma/6))
    (z : ι → ℝ) (hz : ∀i,z i≤eta) (hlen : ∀i,D.lengths i=Z^ z i)
    (hsupp : ∀i,Function.support (D.slot i)⊆Set.Iic b)
    (hslot : ∀i,∀I∈D.S (Sum.inl i),D.slot i ((Ideal.absNorm I:ℝ)/D.lengths i)≠0)
    (hprime : ∀i,∀I∈D.S (Sum.inl i),Prime I)
    (Q) (hQ : Prime Q) (hQN : Z^(sigma/6)≤(Ideal.absNorm Q:ℝ)) :
    ∀i,∀I∈D.S (Sum.inl i),IsCoprime Q I := by
  intro i I hI
  have hW := hslot i I hI
  rw [hlen] at hW
  exact ((HeckeInverseAmplification.prime_coprime_iff ⟨Q,hQ⟩ I).mpr
    (amplifier_not_dvd_slot Q I hQ (hprime i I hI) Z (sigma/6) eta b hgap hQN (((div_le_iff₀ (by positivity)).mp ((hsupp i) hW)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (hz i)) hb)))).symm

namespace OriginalData

variable {ι : Type*} [Fintype ι]

section
variable (D : OriginalData ι)

def active  :=
  { D with S := fun i => match i with
    | Sum.inl j => (D.S i).filter (fun I => D.slot j (Ideal.absNorm I /D.lengths j)≠0)
    | Sum.inr _ => D.S i }

theorem active_subset (i) : D.active.S i⊆D.S i := by
  cases i <;> simp only [active]
  · simp
  simp

theorem active_profile : D.active.profile=D.profile := rfl

theorem active_slot (i) (I) (hI : I∈D.active.S (Sum.inl i)) :
    D.active.slot i (Ideal.absNorm I /D.active.lengths i)≠0 :=
  (Finset.mem_filter.mp hI).2

end

theorem active_profile_zero (D : OriginalData ι) (v : Tuple ι)
    (hv : v∈Fintype.piFinset D.S) (hn : v∉Fintype.piFinset D.active.S) : D.profile v=0 := by
  have hn' : ¬∀i,v i∈D.active.S i := by grind
  obtain ⟨i,hi⟩ := not_forall.mp hn'
  have hvi := Fintype.mem_piFinset.mp hv i
  cases i with
  | inr j => exact False.elim (hi hvi)
  | inl j =>
    have hz : D.slot j (Ideal.absNorm (v (Sum.inl j)) /D.lengths j)=0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨hvi,hne⟩)
    simp only [profile,profileCoefficient,show ∏k,D.nu k (v (Sum.inl k))*D.slot k (Ideal.absNorm (v (Sum.inl k)) /D.lengths k) =0 by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        grind,zero_mul]

variable (D : OriginalData ι)

theorem active_beta : D.active.beta=D.beta := by
  funext I
  unfold beta finiteColumnCoefficient
  rw [active_profile]
  apply Finset.sum_subset (Finset.filter_subset_filter _
    (Fintype.piFinset_subset _ _ D.active_subset))
  intro v hv hn
  apply D.active_profile_zero v (Finset.mem_filter.mp hv).1
  grind

variable (η : Character) (m : O) (t T : ℝ)

theorem active_gaussPolynomial (h : O) :
    gaussPolynomial Finset.univ (sourceGenerator D.active.columns)
      (sourceGenerator_supported D.active.columns) (D.active.coefficient η m t T) h=
    gaussPolynomial Finset.univ (sourceGenerator D.columns)
      (sourceGenerator_supported D.columns) (D.coefficient η m t T) h := by
  unfold coefficient
  rw [D.active_beta, CenteredMomentLiveDomain.source_gaussPolynomial D.active.columns
    (fun I => (Real.sqrt T:ℂ)⁻¹*(D.beta I*rowWeight η m 1 1 t I)) h,
    CenteredMomentLiveDomain.source_gaussPolynomial D.columns
    (fun I => (Real.sqrt T:ℂ)⁻¹*(D.beta I*rowWeight η m 1 1 t I)) h]
  apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.image_subset_image (Fintype.piFinset_subset _ _ D.active_subset)))
  intro I hI hn
  have hz : D.beta I=0 := by
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨CenteredMomentLiveDomain.finite_column_mem
          (Fintype.piFinset D.active.S) D.active.profile I
          (by change D.active.beta I≠0;rwa [D.active_beta]),(Finset.mem_filter.mp hI).2⟩)
  grind

theorem active_gaussEnergy (W) (K) :
    gaussEnergy Finset.univ (sourceGenerator D.active.columns)
      (sourceGenerator_supported D.active.columns) (D.active.coefficient η m t T) W K=
    gaussEnergy Finset.univ (sourceGenerator D.columns)
      (sourceGenerator_supported D.columns) (D.coefficient η m t T) W K := by
  unfold gaussEnergy
  simp_rw [D.active_gaussPolynomial]

end OriginalData

open CenteredMomentFirstScale CenteredMomentCanonicalFirst ActualEisensteinCubic

def nominalLog (I J E) (K X Z)  :=
  Real.logb Z (firstNominalScale I J E K X)

theorem canonical_active_log_le (η τ : Character) (m : O) (I J)
    (E) (Z) (hZ : 1<Z)
    (hmod : τ.modulus=η.modulus*Ideal.span {m}*Ideal.span {(72:O)}*
      Ideal.span {primeSubsetGenerator (fun P : CommonIndex I J => P.val) E*activeConductor I J}) :
    0≤Real.logb Z (τ.modulus.absNorm:ℝ) ∧
    Real.logb Z ((Ideal.span {activeConductor I J}).absNorm)≤
      Real.logb Z τ.modulus.absNorm := by
  have hpos := Nat.pos_of_ne_zero
    (Ideal.absNorm_eq_zero_iff.not.mpr τ.modulus_ne_bot)
  refine ⟨Real.logb_nonneg hZ (by exact_mod_cast hpos),?_⟩
  exact Real.logb_le_logb_of_le hZ (active_norm_pos I J) (by exact_mod_cast Nat.le_of_dvd hpos (map_dvd Ideal.absNorm (by
      rw [hmod,←Ideal.span_singleton_mul_span_singleton]
      exact (dvd_mul_left (Ideal.span {activeConductor I J}) _).trans (dvd_mul_left _ _))))

theorem pool_prime_log_range (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (Sbad : Finset (Ideal O)) (hbad : fixedBadPrimes⊆Sbad)
    (Z sigma) (hZ : 1<Z) (p)
    (hp : p∈elementPool (primePool M H Sbad (1/2) 1 (Z^(sigma/3)))) :
    0≤Real.logb Z (normValue p) ∧ Real.logb Z (normValue p)≤sigma/3 := by
  have hd := elementPool_data _
    (fun Q hQ => (primePool_data M H Sbad hbad (1/2) 1 (Z^(sigma/3)) Q hQ).1)
    (fun Q hQ => (primePool_data M H Sbad hbad (1/2) 1 (Z^(sigma/3)) Q hQ).2) p hp
  have hb := PNT.AnnularPrimeMass.norm_bounds_of_mem_annularPrimeIdeals
    (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) (sigma/3)) (Finset.mem_sdiff.mp hd.2.1).1
  refine ⟨Real.logb_nonneg hZ (normValue_ge_one p hd.1.ne_zero),?_⟩
  have hh := Real.logb_le_logb_of_le hZ (normValue_pos p hd.1.ne_zero) (by simpa only [normValue,mul_one] using hb.2)
  rwa [Real.logb_rpow (zero_lt_one.trans hZ) (ne_of_gt hZ)] at hh

theorem errorRemoval_power (p) (hp : p≠0) (Z) (hZ : 1<Z) (k) :
    Z^ errorRemoval p Z k = normValue p ^k := by
  unfold errorRemoval
  rw [mul_comm,Real.rpow_mul_natCast (zero_lt_one.trans hZ).le,
    Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ) (normValue_pos p hp)]
