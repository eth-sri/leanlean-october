module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorPlainFiberCount
public import OAI.NumberTheory.DirichletL.Hecke.DetectorCoefficientTransfer
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationRowwise

public section

namespace OAI

open Set Filter

open scoped ContDiff

namespace SevenEighths.HeckeDetectorNoSlotInverseCount

open HeckeFamily HeckeDyadic HeckeDetectorWitnessRows HeckeInverseAmplification HeckeDetectorCoefficientTransfer HeckeDetectorInverseFiberCount

theorem no_slot_inverse_count
    (M : Ideal O) [NeZero M] (H)
    (hH : RayOrthogonality.globalUnits M≤H) (S : Finset (Ideal O))
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ⊆Ioi 0) (hφ0 : ∀ y,0≤φ y) (hφne : φ≠0)
    (a₀ b₀ B₀) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀) (hB₀ : 0<B₀)
    (hφs : Function.support φ⊆Ioo a₀ b₀) (hφB : ∀ y,φ y≤B₀)
    (R εm) (hR : 0≤R) (hεm : 0<εm) :
    ∃ c κ K₀ : ℝ,0<c ∧ c≤1 ∧ 0<κ ∧ 0≤K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ {Label : Type*} (rows : Finset FreeRow) (χ : FreeRow→Label→Character)
        (a ε tstar T allowance : ℝ) (i : ℕ), 1<U → 1/2≤a →
      ∀ (witness : ∀ u,Witness (χ u) U a ε tstar T allowance i)
        (label : Label) (J K : Fin (dyadicLength U)),
      (∀ u∈rows,(witness u).label=label) →
      (∀ u∈rows,(witness u).left=J) → (∀ u∈rows,(witness u).right=K) →
      0≤Real.logb U (2 ^J.val) → Real.logb U (2 ^J.val)≤R →
      ∀ (data : RowData) (reverse : Bool) (C height : ℝ),0≤C → 0≤height →
      2*Real.pi*allowance+(3*i : ℕ)*T≤height →
      (∀ u∈rows, (Ideal.span {u.val}).absNorm ≤U) →
      (∀ u∈rows,∀ I : Ideal O,idealCoeff (χ u label) I=
        if reverse then starRingEnd ℂ (idealCoeff (data.character ⟨u.val,u.property.1⟩) I)
        else idealCoeff (data.character ⟨u.val,u.property.1⟩) I) →
      (∀ n : ℕ,n≤2 → ∀ s∈Icc 0 1,∀ t∈Icc (-height) height,
        let W := twistProfile (logTest
          (orientedProfile reverse (inverseTest U tstar (Real.logb U (2 ^J.val)))) n) s t
        RawMoment data W c κ C ∧ RawMoment data (scaleProfile W) c κ C) →
      rows.card ≤ 12*(1+height)*(C*K₀) *
        U^(sourceExponent (Real.logb U (2 ^J.val))-
          (2*a-1)*Real.logb U (2 ^J.val)+2*ε+εm) := by
  obtain ⟨c,κ,K₀,hc,hc1,hκ,hK,he⟩ := show ∃ c κ K : ℝ, 0<c ∧ c≤1 ∧ 0<κ ∧ 0≤K ∧ ∀ᶠ U : ℝ in atTop, ∀ (r : ℝ) (data : RowData) (rows : Finset FreeRow) (W : ℝ→ℂ) (wa wb C T : ℝ) (σ freq : FreeRow→ℝ), 0≤r → r≤R → 0≤C → 0≤T → 0<wa → 0≤wb → Function.support W⊆Icc wa wb → ContDiff ℝ ∞ W → (∀ u∈rows, ((Ideal.span {u.val}).absNorm : ℝ)≤U) → (∀ u∈rows, σ u∈Icc 0 1) → (∀ u∈rows, freq u∈Icc (-T) T) → (∀ n : ℕ, n≤2 → ∀ s∈Icc (0 : ℝ) 1, ∀ t∈Icc (-T) T, RawMoment data (twistProfile (logTest W n) s t) c κ C ∧ RawMoment data (scaleProfile (twistProfile (logTest W n) s t)) c κ C) → ∑ u∈rows, ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W (U^r) (σ u) (freq u)‖^2 ≤ 12*(1+T)*(C*K*U^(sourceExponent r+εm)) by
      obtain ⟨c,κ,K,hc,hc1,hκ,hK,he⟩ := show ∃ c κ K : ℝ, 0<c ∧ c≤1 ∧ 0<κ ∧ 0≤K ∧ ∀ᶠ U : ℝ in atTop, ∀ (r : ℝ) (data : RowData) (rows : Finset FreeRow) (W : ℝ→ℂ) (wa wb C : ℝ), 0≤r → r≤R → 0≤C → 0<wa → 0≤wb → Function.support W⊆Icc wa wb → ContDiff ℝ ∞ W → (∀ u∈rows, ((Ideal.span {u.val}).absNorm : ℝ)≤U) → RawMoment data W c κ C → RawMoment data (scaleProfile W) c κ C → ∑ u∈rows, ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W (U^r) 0 0‖^2 ≤ C*K*U^(sourceExponent r+εm) by
          obtain ⟨c,κ,hc,hc1,hκ,hbudget⟩ := show ∃ c κ : ℝ, 0<c ∧ c≤1 ∧ 0<κ ∧ ∀ r : ℝ, 0≤r → r≤R → 1+5*amplificationPower c r+κ*(1+6*amplificationPower c r+r)≤ sourceExponent r+εm/2 by
              let c := min 1 (εm/(4*(R+1)))
              let κ := εm/(4*(1+3*R))
              have hc : 0<c := by positivity
              have hc1 : c≤1 := min_le_left _ _
              have hcb : c*(4*(R+1))≤εm := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
              have hκb : κ*(4*(1+3*R))=εm := by grind
              refine ⟨c,κ,hc,hc1,by positivity,?_⟩
              intro r hr hrR
              have hp := amplificationPower_upper c r R hc1 hr hrR
              have he := show 1+5*amplificationPower c r≤sourceExponent r+5*c*R/6 by
                  rw [amplified_exponent]
                  apply max_le
                  · unfold sourceExponent
                    nlinarith [le_max_left 1 ((1+5*r)/6)]
                  · unfold sourceExponent
                    nlinarith [le_max_right 1 ((1+5*r)/6), mul_le_mul_of_nonneg_left hrR hc.le]
              nlinarith
          obtain ⟨d,hd,havg⟩ := eventually_fixed_ray_amplification M H hH S φ hφ hφc hφp
            hφ0 hφne a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB
          obtain ⟨x0,hx0⟩ := eventually_atTop.mp havg
          let A := max 1 (max x0 (1/b₀))
          have hb : 0<b₀ := ha₀.trans_le hab₀
          have hA : 1≤A := le_max_left _ _
          have hbA : 1≤b₀*A := by
            have hh : 1/b₀≤A := (le_max_right _ _).trans (le_max_right _ _)
            nlinarith [(div_le_iff₀ hb).mp hh]
          obtain ⟨Klog,hKlog,hlog⟩ := show ∃ K : ℝ, 0≤K ∧ ∀ᶠ U : ℝ in atTop, ∀ p : ℝ, 0≤p → p≤ R/3 → (1+2*Real.log (b₀*(A*U^p)))*Real.log (A*U^p)≤K*U^(εm/2) by
              have hP : 0≤ R/3 := (by positivity)
              have hη : 0< εm/2 := (by positivity)
              let K := (1+2*Real.log (b₀*A)+2*(R/3))*(Real.log A+ R/3)
              have hLA : 0≤Real.log A := Real.log_nonneg hA
              have hLB : 0≤Real.log (b₀*A) := Real.log_nonneg hbA
              have hK : 0≤K := by positivity
              have hlog := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hη).bound (by norm_num : (0 : ℝ)<1)
              refine ⟨K,hK,?_⟩
              filter_upwards [hlog,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
                eventually_ge_atTop (1 : ℝ)] with U hlog hLU hU
              intro p hp hpP
              have hUp : 0<U := zero_lt_one.trans_le hU
              have hpow : 0<U^p := Real.rpow_pos_of_pos hUp _
              have hx : 1≤A*U^p := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hU hp)
              have hfirst : 1+2*Real.log (b₀*(A*U^p))≤(1+2*Real.log (b₀*A)+2*(R/3))*Real.log U := by
                rw [show Real.log (b₀*(A*U^p))=Real.log (b₀*A)+p*Real.log U by
                    rw [show b₀*(A*U^p)=b₀*A*U^p by ring,
                      Real.log_mul (ne_of_gt (zero_lt_one.trans_le hbA)) hpow.ne',Real.log_rpow hUp]]
                nlinarith
              have hsecond : Real.log (A*U^p)≤(Real.log A+ R/3)*Real.log U := by
                rw [show Real.log (A*U^p)=Real.log A+p*Real.log U by rw [Real.log_mul (ne_of_gt (zero_lt_one.trans_le hA)) hpow.ne',Real.log_rpow hUp]]
                nlinarith
              calc
                _ ≤ _ :=
                  mul_le_mul hfirst hsecond (Real.log_nonneg hx) (by positivity)
                _ = K* Real.log U ^2 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (by
                    simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log U)),
                      abs_of_nonneg (Real.rpow_nonneg hUp.le _),one_mul] using hlog) hK
          let F := (b₀*A)^6*((b₀*A)^6)^κ/A
          let K := 4/d *F*Klog
          have hK : 0≤K := by positivity
          refine ⟨c,κ,K,hc,hc1,hκ,hK,?_⟩
          filter_upwards [hlog,eventually_ge_atTop 1] with U hlog hU
          intro r data rows W wa wb C hr hrR hC hwa hwb hWs hW hrows hraw0 hraw1
          let p := amplificationPower c r
          let x := A*U^p
          let D := U^r
          let V := b₀*x
          let N := U*V^6
          have hUp := zero_lt_one.trans_le hU
          have hp := show 0≤amplificationPower c r from le_max_left _ _
          have hD := Real.one_le_rpow hU hr
          have hN : 1≤N := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ (by
              change 1≤b₀*(A*U^p)
              rw [←mul_assoc]
              exact one_le_mul_of_one_le_of_one_le hbA (Real.one_le_rpow hU hp)))
          have hDN := show (U^r)^(1+c)≤U*(b₀*(A*U^ amplificationPower c r))^6 by
              have hUp : 0<U := zero_lt_one.trans_le hU
              rw [amplified_norm_power U A b₀ _ hUp,←Real.rpow_mul hUp.le]
              have hp := Real.rpow_le_rpow_of_exponent_le hU (show r*(1+c)≤1+6*amplificationPower c r by
                  unfold amplificationPower
                  nlinarith [le_max_right 0 (((1+c)*r-1)/6)])
              exact hp.trans (le_mul_of_one_le_left (Real.rpow_nonneg hUp.le _) (one_le_pow₀ hbA))
          have hxb : x*b₀=V := mul_comm x b₀
          have hav := hx0 x (((le_max_left _ _).trans (le_max_right _ _)).trans (show A≤A*U^p by simpa  using mul_le_mul_of_nonneg_left (Real.one_le_rpow hU hp) ((zero_lt_one.trans_le hA).le))) data rows W wa wb D U
            (C*N*(N*D)^κ) hwa hwb hWs hW (zero_lt_one.trans_le hD) hrows
            (by rw [hxb]; exact hraw0.scaleEnergy hc.le hκ.le hC U D V hD hN hDN)
            (by rw [hxb]; exact hraw1.scaleEnergy hc.le hκ.le hC U D V hD hN hDN)
          have hnorm : N*(N*D)^κ/x=F*U^(1+5*p+κ*(1+6*p+r)) :=
            show U*(b₀*(A*U^p))^6 *(U*(b₀*(A*U^p))^6 *U^r)^κ/(A*U^p)= (b₀*A)^6*((b₀*A)^6)^κ/A *U^(1+5*p+κ*(1+6*p+r)) by
                rw [amplified_norm_power U A b₀ p hUp]
                have hHD : (b₀*A)^6*U^(1+6*p) *U^r=(b₀*A)^6*U^(1+6*p+r) := by
                  rw [mul_assoc,←Real.rpow_add hUp]
                rw [hHD,Real.mul_rpow (by positivity) (Real.rpow_nonneg hUp.le _),
                  ←Real.rpow_mul hUp.le]
                calc
                  _ = (b₀*A)^6*((b₀*A)^6)^κ/A *
                      (U^(1+6*p)*U^((1+6*p+r)*κ) /U^p) := by ring
                  _ = (b₀*A)^6*((b₀*A)^6)^κ/A *U^(1+6*p +(1+6*p+r)*κ-p) := by
                    rw [←Real.rpow_add hUp,←Real.rpow_sub hUp]
                  _ = _ := by ring
          have hexp := hbudget r hr hrR
          calc
            _ ≤ _ := hav
            _ = C*(4/d)*(N*(N*D)^κ/x)*((1+2*Real.log (b₀*x))*Real.log x) := by
              ring
            _ = C*(4/d)*F *((1+2*Real.log (b₀*x))*Real.log x)*
                U^(1+5*p+κ*(1+6*p+r)) := by rw [hnorm]; ring
            _ ≤ C*(4/d)*F *(Klog*U^(εm/2))*U^(1+5*p+κ*(1+6*p+r)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hUp.le _)
              exact mul_le_mul_of_nonneg_left (hlog p hp (amplificationPower_upper c r R hc1 hr hrR)) (by positivity)
            _ = C*K*U^(1+5*p+κ*(1+6*p+r)+εm/2) := by
              rw [Real.rpow_add hUp (1+5*p+κ*(1+6*p+r)) (εm/2)]
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) (mul_nonneg hC hK)
      refine ⟨c,κ,K,hc,hc1,hκ,hK,?_⟩
      filter_upwards [he,eventually_ge_atTop (1 : ℝ)] with U he hU
      intro r data rows W wa wb C T σ freq hr hrR hC hT hwa hwb hWs hW hrows hσ hf hraw
      have hUp : 0<U := zero_lt_one.trans_le hU
      have hD : 0<U^r := Real.rpow_pos_of_pos hUp _
      have henergy (n : ℕ) (hn : n≤2) (s : ℝ) (hs : s∈Icc (0 : ℝ) 1)
          (t : ℝ) (ht : t∈Icc (-T) T) :
          ∑ u∈rows, ‖polynomial (data.character ⟨u.val,u.property.1⟩) true (logTest W n) (U^r) s t‖^2≤
            C*K*U^(sourceExponent r+εm) := by
        have hlW := (logTest_support W n).trans hWs
        have htW := (twistProfile_support (logTest W n) s t).trans hlW
        have hlS := logTest_smooth W n wa wb hwa hWs hW
        have htS := twistProfile_smooth (logTest W n) s t wa wb hwa hlW hlS
        simpa only [polynomial_twistProfile] using he r data rows (twistProfile (logTest W n) s t) wa wb C hr hrR hC
              hwa hwb htW htS hrows (hraw n hn s hs t ht).1 (hraw n hn s hs t ht).2
      let Q := scaleSupport (Real.log (U^r)) wb
      have hh := HeckeDetectorRowwiseMarked.marked_rowwise rows
        (fun u => data.character ⟨u.val,u.property.1⟩) true W (U^r) hD Q (by
            simpa only [Real.exp_log hD] using scaleSupport_cover W wa wb (Real.log (U^r))
              (Real.log (U^r)) hwb hWs (le_refl _))
        (fun _ => 1) 0 1 (-T) T (C*K*U^(sourceExponent r+εm)) (by norm_num) (by linarith)
        σ freq hσ hf
        (by simpa only [mul_one,logTest] using henergy 0 (by omega))
        (by simpa only [mul_one,logTest] using henergy 1 (by omega))
        (by simpa only [mul_one,logTest] using henergy 2 (by omega))
      simp only [mul_one] at hh
      refine hh.trans ?_
      have hE : 0≤C*K*U^(sourceExponent r+εm) := by positivity
      nlinarith
  refine ⟨c,κ,K₀,hc,hc1,hκ,hK,?_⟩
  filter_upwards [he] with U he
  intro Label rows χ a ε tstar T allowance i hU ha witness label J K hlabel hJ hK hr hrR
    data reverse C height hC hheight hfreq hrows hcoeff hraw
  let r := Real.logb U ((2 : ℝ)^J.val)
  let V := orientedProfile reverse (inverseTest U tstar r)
  have hUp := zero_lt_one.trans hU
  have hbase := HeckeDetectorDyadicActual.inverse_profile_support (U^tstar) (U^r)
  have hb := HeckeDetectorDyadicActual.inverse_profile_smooth (U^tstar) (U^r)
  have hsp := HeckeDetectorFiberSpikes.fiber_spikes rows χ U a ε tstar T allowance i hU
    (by linarith) witness label J K hlabel hJ hK
  have hσ (u : FreeRow) (hu : u∈rows) : (witness u).zero.re∈Icc 0 1 := (hsp u hu).1
  have hf (u : FreeRow) (hu : u∈rows) :
      orientedFrequency reverse (witness u).frequency∈Icc (-height) height := by
    apply abs_le.mp
    rw [orientedFrequency_abs]
    exact (hsp u hu).2.1.trans hfreq
  have hen := he r data rows V (1/4) (9/4) C height (fun u => (witness u).zero.re)
    (fun u => orientedFrequency reverse (witness u).frequency)
    hr hrR hC hheight (by norm_num) (by norm_num) (by
        cases reverse
        · exact hbase
        · simpa only [V,orientedProfile,Bool.true_eq,ite_true,conjugate_profile_support,inverseTest] using hbase) (by
        cases reverse
        · exact hb
        · exact conjugate_profile_smooth _ hb) hrows hσ hf hraw
  have hspike (u : FreeRow) (hu : u∈rows) : U^((2*a-1)*r-2*ε)≤
      ‖polynomial (data.character ⟨u.val,u.property.1⟩) true V (U^r) (witness u).zero.re
        (orientedFrequency reverse (witness u).frequency)‖^2 := by
    have hh := (hsp u hu).2.2.1
    rwa [norm_of_oriented_coefficients (χ u label) (data.character ⟨u.val,u.property.1⟩)
      reverse (hcoeff u hu) true _ _ _ _ (Real.rpow_pos_of_pos hUp _)] at hh
  convert HeckeDetectorRowCount.card_of_energy rows _ U ((2*a-1)*r-2*ε)
        (sourceExponent r+εm) (12*(1+height)*(C*K₀)) hUp hspike (by linarith) using 1; congr 2; ring
