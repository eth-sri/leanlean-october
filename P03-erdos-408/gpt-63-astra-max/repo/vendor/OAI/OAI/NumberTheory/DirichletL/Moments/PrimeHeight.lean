module

public import OAI.NumberTheory.DirichletL.Hecke.PrimeScale

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentPrimeGlobal
open scoped Classical ContDiff
open Set HeckeFamily HeckePrimeRay HeckeZeroSupremum

lemma zeroMaximum_le_beta {ι : Type*} [Fintype ι]
    (χ : ι→Character) (hχ : ∀i,(χ i).residue≠1) (T : ℝ)
    (hbeta : (51/100:ℝ)≤beta) :
    HeckeDetectorZeros.zeroMaximum χ hχ T≤beta := by
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact hbeta
  · obtain ⟨⟨i,s⟩,hs,rfl⟩ := Finset.mem_image.mp hx
    have hz := HeckeDetectorZeros.mem_familyZeros χ hχ T i s |>.mp hs
    exact zero_re_le_beta (χ i) (by linarith [hz.1]) (Or.inr <| hχ i) hz.2.2.2

variable (M : Ideal O) [NeZero M]

local instance : Finite <| O ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem ray_prime_global_squared (W : ℝ→ℂ) (A B : ℝ) (hA : 0<A)
    (hWs : Function.support W⊆Icc A B) (hW : ContDiff ℝ ∞ W)
    (R dmax τ ε e slack η σmin σmax κ : ℝ)
    (hR : 0≤R) (hdmax : 0≤dmax) (hτ : 0<τ) (hε : 0<ε) (he : 0<e)
    (he' : e<1/1000) (hslack : 0<slack) (hη : 0≤η)
    (hbudget : 8*e*R+slack≤ε) (hbeta : (51/100:ℝ)≤beta)
    (hκ : 2*beta-1≤κ) :
    ∃ C : ℝ,0<C ∧ ∀ Z d : ℝ,1≤Z → 0≤d → d≤dmax → 2≤Z^d → 2<Z^τ →
    ∀ (χ : Character) (_hn : ∀θ : RayQuotient.Characters M H,
      (twistedFamily M H hH χ θ).residue≠1) (i : ℕ),
    ∀ r σ freq : ℝ,0≤r → r≤R → σmin≤σ → σ≤σmax →
      2*(|Real.log A|+|Real.log B|)+1≤Real.log ((Z^d)^r) →
      (∀θ : RayQuotient.Characters M H,
        (twistedFamily M H hH χ θ).modulus.absNorm≤Z^d) →
      |freq|+Z^τ/2≤(3*i+2 : ℕ)*Z^τ →
      (3+(3*i+2 : ℕ)*Z^τ)^2≤(Z^d)^η →
      ‖rayPrimePolynomial M H χ W B ((Z^d)^r) σ freq‖^2≤
        C*(Z^d)^(κ*r+2*ε) := by
  obtain ⟨C,hC,hbound⟩ := ray_prime_bin_bound M H hH W A B hA hWs hW
    R dmax τ ε e slack η σmin σmax hR hdmax hτ hε he he' hslack hη hbudget
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  intro Z d hZ hd hdmax hU hT χ hn i r σ freq hr hrR hσ hσmax hlarge hQ hf ht
  have hmax := zeroMaximum_le_beta (twistedFamily M H hH χ) hn
    (3*(i+1:ℕ)*Z^τ) hbeta
  have hb := hbound Z d hZ hd hdmax hU hT χ hn beta i hbeta beta_le_one
    (by linarith) r σ freq hr hrR hσ hσmax hlarge hQ hf ht
  have hUp : 0<Z^d := by linarith
  have hp : ((Z^d)^((beta-1/2)*r+ε))^2 = (Z^d)^(2*((beta-1/2)*r+ε)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hUp.le]
    congr 1
    ring
  exact le_trans
    (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    <| le_of_eq_of_le
      (by rw [mul_pow,hp])
      <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤Z^d)
        <| by nlinarith [mul_le_mul_of_nonneg_right hκ hr]) <| sq_nonneg _

end OAI.SevenEighths.CenteredMomentPrimeGlobal

namespace OAI.SevenEighths.CenteredMomentPrimeHeight
open scoped Classical ContDiff
open Set HeckeFamily HeckePrimeRay HeckePrimeAnnular HeckeDyadic HeckeZeroSupremum
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

omit [NeZero M] in
theorem ray_prime_bounded_scale (W : ℝ→ℂ) (A B lo hi D : ℝ) (hA : 0<A)
    (hWs : Function.support W⊆Icc A B) (hW : Continuous W) (_hD : 1≤D) :
    ∃C : ℝ,0<C ∧ ∀(χ : Character)(P σ freq : ℝ),1≤P → P≤D → lo≤σ → σ≤hi →
      ‖rayPrimePolynomial M H χ W B P σ freq‖≤C := by
  obtain ⟨Cw,hCw,hprofile⟩ := fixed_profile_norm_bound W hW A B lo hi hA
  let S := annulusSet B D
  refine ⟨((S.card:ℝ)+1)*Cw,by positivity,?_⟩
  intro χ P σ freq hP hPD hσ hσhi
  have hp := zero_lt_one.trans_le hP
  have hsub : (annulusSet B P).filter (fun I=>Prime I ∧ I∈RayQuotient.identityClass M H)⊆S := by
    intro I hI
    have hi := ConcretePrimeRowBridge.mem_idealsUpTo.mp (Finset.mem_filter.mp hI).1
    apply ConcretePrimeRowBridge.mem_idealsUpTo.mpr
    exact ⟨hi.1,hi.2.trans <| Nat.floor_mono <| mul_le_mul_of_nonneg_left hPD <| le_trans zero_le_one <| le_max_left _ _⟩
  have hn (I : HeckeIdeal) : ‖idealCoeff χ I*annularWeight W P σ freq I‖≤Cw := by
    apply (show ‖idealCoeff χ I*annularWeight W P σ freq I‖≤‖annularWeight W P σ freq I‖ by
      rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) <| idealCoeff_norm_le_one χ I).trans
    by_cases hz : W (𝒩 I/P)=0
    · simp [annularWeight,hz,hCw.le]
    · have hs := hWs hz
      rw [annularWeight,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos <| hA.trans_le hs.1]
      simpa using hprofile σ ⟨hσ,hσhi⟩ _ hs
  have hpow : ‖(P:ℂ)^(-(1/2:ℂ))‖≤1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]
    norm_num only [Complex.neg_re,show (1/2:ℂ).re=1/2 by norm_num]
    exact Real.rpow_le_one_of_one_le_of_nonpos hP <| by norm_num
  unfold rayPrimePolynomial
  rw [norm_mul]
  exact le_trans
    (le_trans
      (mul_le_of_le_one_left (norm_nonneg _) hpow)
      <| norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun I _=>hn I)
    <| le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>hCw.le) <| by simp only [Finset.sum_const,nsmul_eq_mul];nlinarith

lemma lifted_scale_power (Z T D P κ loss : ℝ) (hZ : 0<Z) (hT : 0<T) (hD : D≠0)
    (hU : 1<(Z*T)^D) (hP : 0<P) :
    ((Z*T)^D)^(κ*Real.logb ((Z*T)^D) P+2*(loss/(2*D)))=
      P^κ*Z^loss*T^loss := by
  have hu := zero_lt_one.trans hU
  rw [Real.rpow_add hu]
  rw [show ((Z*T)^D)^(κ*Real.logb ((Z*T)^D) P)=P^κ by
    rw [mul_comm κ,Real.rpow_mul hu.le,Real.rpow_logb hu (ne_of_gt hU) hP],←Real.rpow_mul (mul_pos hZ hT).le]
  rw [show D*(2*(loss/(2*D)))=loss by field_simp,Real.mul_rpow hZ.le hT.le]
  ring

variable (W : ℝ→ℂ) (A B : ℝ) (hA : 0<A) (hWs : Function.support W⊆Icc A B) (hW : ContDiff ℝ ∞ W)
  (Lmod Lslot loss lo hi κ : ℝ) (hLm : 0≤Lmod) (_hLs : 0≤Lslot) (hLs : 0≤Lslot) (hloss : 0<loss)
  (hbeta : (51/100:ℝ)≤beta) (hκ : 2*beta-1≤κ)
include hA hWs hW hLm hloss hbeta hκ

include _hLs in
theorem ray_prime_all_height_large :
    ∃C Z₀ : ℝ,0<C ∧ 1<Z₀ ∧ ∀ Z P : ℝ,Z₀≤Z → 1≤P → P≤Z^Lslot →
    ∀χ : Character,(χ.modulus.absNorm:ℝ)≤Z^Lmod →
      (∀θ : RayQuotient.Characters M H,(twistedFamily M H hH χ θ).residue≠1) →
    ∀σ freq : ℝ,lo≤σ → σ≤hi →
      2*(|Real.log A|+|Real.log B|)+1≤Real.log P →
      ‖rayPrimePolynomial M H χ W B P σ freq‖^2≤C*P^κ*Z^loss*(3+|freq|)^loss := by
  let d := max Lmod Lslot+2
  have hd : 0<d := by dsimp [d];have := le_max_left Lmod Lslot;linarith
  have hd1 : 1≤d := by dsimp [d];have := le_max_left Lmod Lslot;linarith
  have hmd : Lmod+1≤d := by dsimp [d];have := le_max_left Lmod Lslot;linarith
  have hsd : Lslot≤d := by dsimp [d];have := le_max_right Lmod Lslot;linarith
  let eps := loss/(2*d)
  have heps : 0<eps := by dsimp [eps];positivity
  let e := min (eps/32) <| 1/2000
  have he : 0<e := lt_min (by positivity) <| by norm_num
  obtain ⟨C,hC,hbound⟩ := CenteredMomentPrimeGlobal.ray_prime_global_squared M H hH W A B hA hWs hW
    1 d 1 eps e (eps/2) (4/d) lo hi κ (by norm_num) hd.le (by norm_num) heps he (min_le_right _ _ |>.trans_lt <| by norm_num)
    (by positivity) (by positivity) (by have := min_le_left (eps/32) <| 1/2000;dsimp [e];linarith) hbeta hκ
  let Z₀ := max 2 𝒩 M
  refine ⟨C,Z₀,hC,lt_of_lt_of_le (by norm_num : (1:ℝ)<2) <| le_max_left _ _,?_⟩
  intro Z P hZ hP hPcap χ hχ hn σ freq hσ hσhi hlarge
  have hz2 := le_max_left _ _ |>.trans hZ
  have hz : 0<Z := by linarith
  have hz1 : 1≤Z := by linarith
  have hMZ := le_max_right _ _ |>.trans hZ
  let T := 3+|freq|
  let Zt := Z*T
  let U := Zt^d
  have hT3 : 3≤T := by dsimp [T];linarith [abs_nonneg freq]
  have hT : 0<T := by linarith
  have hzt6 : 6≤Zt := by dsimp [Zt];nlinarith
  have hzt : 0<Zt := by linarith
  have hzt1 : 1≤Zt := by linarith
  have hZzt : Z≤Zt := by dsimp [Zt];nlinarith
  have hTzt : T≤Zt := by dsimp [Zt];nlinarith
  have hztU : Zt≤U := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hzt1 hd1
  have hU : 1<U := by linarith
  have hUp : 0<U := by linarith
  have hPU := hPcap.trans <| Real.rpow_le_rpow_of_exponent_le hz1 hsd |>.trans
    <| Real.rpow_le_rpow hz.le hZzt hd.le
  let r := Real.logb U P
  have hr := Real.logb_nonneg hU hP
  have hr1 : r≤1 := Real.logb_le_iff_le_rpow hU (zero_lt_one.trans_le hP) |>.mpr
    <| by simpa using hPU
  have hPr := Real.rpow_logb hUp (ne_of_gt hU) <| zero_lt_one.trans_le hP
  have hQ (θ : RayQuotient.Characters M H) : (twistedFamily M H hH χ θ |>.modulus.absNorm:ℝ)≤U := by
    have ht : (twistedFamily M H hH χ θ |>.modulus.absNorm:ℝ)≤(χ.modulus.absNorm:ℝ)*M.absNorm := by
      exact_mod_cast HeckePrimeScale.twisted_modulus_bound M H hH χ θ
    apply ht.trans
    exact le_trans
      (le_of_le_of_eq (mul_le_mul hχ hMZ (Nat.cast_nonneg _) <| Real.rpow_nonneg hz.le _) <| by rw [Real.rpow_add hz,Real.rpow_one])
      <| le_trans (Real.rpow_le_rpow_of_exponent_le hz1 hmd) <| Real.rpow_le_rpow hz.le hZzt hd.le
  have hheight : (3+2*Zt)^2≤U^(4/d) := by
    rw [show U^(4/d)=Zt ^ᵣ 4 by
      dsimp [U]
      rw [←Real.rpow_mul hzt.le]
      congr 1
      field_simp,Real.rpow_ofNat]
    have hb : 3+2*Zt≤Zt^2 := by nlinarith
    exact le_of_le_of_eq (pow_le_pow_left₀ (by positivity) hb 2) <| by ring
  have hb := hbound Zt d hzt1 hd.le le_rfl (by linarith : 2≤Zt^d)
    (by simpa using (show (2:ℝ)<Zt by linarith)) χ hn 0 r σ freq hr hr1 hσ hσhi
    (by rw [hPr];exact hlarge) hQ
    (by norm_num only [Nat.mul_zero,Nat.zero_add,Nat.cast_ofNat,Real.rpow_one];linarith)
    <| by simpa using hheight
  change ‖rayPrimePolynomial M H χ W B (U^r) σ freq‖^2≤C*U^(κ*r+2*eps) at hb
  rw [hPr] at hb
  apply hb.trans_eq
  rw [lifted_scale_power Z (3+|freq|) d P κ loss hz hT hd.ne' hU <| zero_lt_one.trans_le hP]
  ring

include hLs in
theorem ray_prime_all_height_squared :
    ∃degree : ℕ,∃C Z₀ : ℝ,0<C ∧ 1<Z₀ ∧ ∀ Z P : ℝ,Z₀≤Z → 1≤P → P≤Z^Lslot →
    ∀χ : Character,(χ.modulus.absNorm:ℝ)≤Z^Lmod →
      (∀θ : RayQuotient.Characters M H,(twistedFamily M H hH χ θ).residue≠1) →
    ∀σ freq : ℝ,lo≤σ → σ≤hi →
      ‖rayPrimePolynomial M H χ W B P σ freq‖^2≤C*(1+|freq|)^degree*Z^loss*P^κ := by
  obtain ⟨Cbig,Z₀,hCbig,hZ₀,hbig⟩ := ray_prime_all_height_large M H hH W A B hA hWs hW
    Lmod Lslot loss lo hi κ hLm hLs hloss hbeta hκ
  let K := 2*(|Real.log A|+|Real.log B|)+1
  obtain ⟨Csmall,hCs,hsmall⟩ := ray_prime_bounded_scale M H W A B lo hi (Real.exp K) hA hWs hW.continuous
    <| Real.one_le_exp <| by dsimp [K];positivity
  let degree := ⌈loss⌉₊
  let C0 := Cbig+Csmall^2
  have hC0 : 0<C0 := by dsimp [C0];positivity
  refine ⟨degree,C0*(3:ℝ)^degree,Z₀,by positivity,hZ₀,?_⟩
  intro Z P hZ hP hPcap χ hχ hn σ freq hσ hσhi
  have hz1 := hZ₀.le.trans hZ
  have hκ0 : 0≤κ := by linarith
  have htbase : 1≤3+|freq| := by linarith [abs_nonneg freq]
  have hbase : ‖rayPrimePolynomial M H χ W B P σ freq‖^2≤C0*P^κ*Z^loss*(3+|freq|)^loss := by
    by_cases hlarge : K≤Real.log P
    · exact hbig Z P hZ hP hPcap χ hχ hn σ freq hσ hσhi hlarge |>.trans
        <| by dsimp [C0];gcongr; nlinarith [sq_nonneg Csmall]
    · have hPD : P≤Real.exp K := by
        simpa only [Real.exp_log <| zero_lt_one.trans_le hP] using (Real.exp_le_exp.mpr <| le_of_not_ge hlarge)
      apply pow_le_pow_left₀ (norm_nonneg _) (hsmall χ P σ freq hP hPD hσ hσhi) 2 |>.trans
      exact le_trans
        (le_trans (by linarith) <| le_mul_of_one_le_right hC0.le <| Real.one_le_rpow hP hκ0)
        <| le_trans (le_mul_of_one_le_right (by positivity) <| Real.one_le_rpow hz1 hloss.le) <| le_mul_of_one_le_right (by positivity) <| Real.one_le_rpow htbase hloss.le
  have hheight : (3+|freq|)^loss≤(3:ℝ)^degree*(1+|freq|)^degree := le_trans
      (le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le htbase <| Nat.le_ceil loss) <| Real.rpow_natCast _ _)
      <| le_of_le_of_eq (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg freq]) _) <| mul_pow _ _ _
  apply hbase.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hheight <| by positivity) <| by ring

end OAI.SevenEighths.CenteredMomentPrimeHeight
