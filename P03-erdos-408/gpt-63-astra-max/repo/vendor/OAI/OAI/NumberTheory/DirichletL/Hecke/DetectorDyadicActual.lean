module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorDyadicProfiles
open scoped Classical FourierTransform ContDiff Topology
open MeasureTheory Set CubicReflectionKernel

section
variable (F : ℝ × ℝ → ℝ → ℂ) (hF : ContDiff ℝ ∞ <| Function.uncurry F)
include hF

theorem section_deriv_smooth :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => deriv (F p.1) p.2 := by
  have hFp : ContDiff ℝ ∞
      <| Function.uncurry fun p : (ℝ × ℝ) × ℝ => F p.1 :=
    hF.comp <| contDiff_fst.fst.prodMk contDiff_snd
  have hd := hFp.fderiv contDiff_snd (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  exact hd.clm_apply <| contDiff_const (c := (1 : ℝ))

theorem section_iteratedDeriv_smooth (j : ℕ) :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => iteratedDeriv j (F p.1) p.2 := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using
      section_deriv_smooth (fun σ => iteratedDeriv j <| F σ) ih

variable (K : Set ℝ) (hK : IsCompact K) (hsupp : ∀ σ, Function.support (F σ) ⊆ K)
include hK hsupp

theorem compact_family_deriv_integrable (σ : ℝ × ℝ) (j : ℕ) :
    Integrable <| iteratedDeriv j <| F σ := by
  exact hF.comp (contDiff_const.prodMk contDiff_id) |>.continuous_iteratedDeriv j (by simp) |>.integrable_of_hasCompactSupport <| by
    apply HasCompactSupport.of_support_subset_isCompact hK
    exact subset_tsupport _ |>.trans <| tsupport_iteratedDeriv_subset (F σ) j |>.trans
      <| closure_minimal (hsupp σ) hK.isClosed

variable (J : Set (ℝ × ℝ)) (hJ : IsCompact J) (j : ℕ)
include hJ

theorem compact_family_deriv_L1_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ J, (∫ u : ℝ, ‖iteratedDeriv j (F σ) u‖) ≤ C := by
  obtain ⟨M, hM⟩ := (hJ.prod hK).bddAbove_image (section_iteratedDeriv_smooth F hF j).continuous.norm.continuousOn
  let C := (|M| + 1) * (volume.real K + 1)
  refine ⟨C, by positivity, ?_⟩
  intro σ hσ
  have hbound : ∀ u ∈ K, ‖iteratedDeriv j (F σ) u‖ ≤ |M| + 1 := fun u hu => (hM (Set.mem_image_of_mem _ <| show (σ, u) ∈ J ×ˢ K from ⟨hσ, hu⟩)).trans <| by linarith [le_abs_self M]
  have hzero : ∀ u, u ∉ K → ‖iteratedDeriv j (F σ) u‖ = 0 := by
    intro u hu
    have hz : iteratedDeriv j (F σ) u = 0 := by
      by_contra hn
      exact hu <| ((subset_tsupport _).trans <| (tsupport_iteratedDeriv_subset (F σ) j).trans
          <| closure_minimal (hsupp σ) hK.isClosed) hn
    simp [hz]
  have hi := norm_setIntegral_le_of_norm_le_const («μ» := volume) (f := fun u => ‖iteratedDeriv j (F σ) u‖)
    hK.measure_lt_top (C := |M| + 1) fun u hu => by simpa using hbound u hu
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, Real.norm_of_nonneg <| integral_nonneg fun u => norm_nonneg _] at hi
  grind

theorem compact_family_fourier_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ J, ∀ w : ℝ,
      |w| ^ j * ‖𝓕 (F σ) w‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := compact_family_deriv_L1_bound F hF K hK hsupp J hJ j
  refine ⟨C / (2 * Real.pi) ^ j, by positivity, ?_⟩
  intro σ hσ w
  have hs : ContDiff ℝ ∞ <| F σ := hF.comp <| contDiff_const.prodMk contDiff_id
  have hid : (2 * Real.pi) ^ j * (|w| ^ j * ‖𝓕 (F σ) w‖) =
      ‖𝓕 (iteratedDeriv j <| F σ) w‖ := by
    rw [Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) hs
      (fun k _ => compact_family_deriv_integrable F hF K hK hsupp σ k)
      (by simp : (j : ℕ∞) ≤ ⊤)]
    simp only [norm_smul, norm_pow, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    ring
  have hn : ‖𝓕 (iteratedDeriv j <| F σ) w‖ ≤ C := by
    apply VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) (iteratedDeriv j <| F σ) w |>.trans
    exact hb σ hσ
  apply le_div_iff₀ (by positivity : 0 < (2 * Real.pi) ^ j) |>.mpr
  linarith

theorem compact_family_fourier_weighted_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ J, ∀ w : ℝ,
      (1 + |w|) ^ j * ‖𝓕 (F σ) w‖ ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := compact_family_fourier_power_bound F hF K hK hsupp J hJ 0
  obtain ⟨Cj, hCj, hj⟩ := compact_family_fourier_power_bound F hF K hK hsupp J hJ j
  refine ⟨2 ^ j * (C₀ + Cj), by positivity, ?_⟩
  intro σ hσ w
  have hbase : ‖𝓕 (F σ) w‖ ≤ C₀ := by simpa using h0 σ hσ w
  by_cases hw : |w| ≤ 1
  · bound
  · have hw' := le_of_lt <| lt_of_not_ge hw
    calc
      _ ≤ (2 * |w|) ^ j * ‖𝓕 (F σ) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) <| norm_nonneg _
      _ ≤ 2 ^ j * Cj :=
        le_of_eq_of_le (by rw [mul_pow, mul_assoc]) <| mul_le_mul_of_nonneg_left (hj σ hσ w) <| by positivity
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) <| by positivity

end

section
variable (V W : ℝ→ℂ)

def ratioProfile (R x : ℝ) : ℂ := V (R*x)*W x

def logFamily (p : ℝ×ℝ) (y : ℝ) : ℂ :=
  Real.exp (-p.2*y) • ratioProfile V W p.1 (Real.exp <| -y)

lemma logFamily_smooth (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ <| Function.uncurry <| logFamily V W := by
  have he : ContDiff ℝ ∞ fun p : (ℝ×ℝ)×ℝ => Real.exp <| -p.1.2*p.2 := by fun_prop
  exact he.smul <| hV.comp (by fun_prop) |>.mul <| hW.comp <| by fun_prop

lemma ratioProfile_support (R : ℝ) :
    Function.support (ratioProfile V W R)⊆Function.support W := fun x hx => mul_ne_zero_iff.mp hx |>.2

lemma logFamily_support (a b : ℝ) (ha : 0<a)
    (hW : Function.support W⊆Icc a b) (p : ℝ×ℝ) :
    Function.support (logFamily V W p)⊆Icc (-Real.log b) (-Real.log a) := mellinLogFamily_support (ratioProfile V W p.1) a b ha
    (ratioProfile_support V W p.1 |>.trans hW) p.2

theorem ratioProfile_mellin_bound (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (a b : ℝ) (ha : 0<a) (hWs : Function.support W⊆Icc a b)
    (Rmax lo hi : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ R∈Icc 0 Rmax, ∀ σ∈Icc lo hi, ∀ t : ℝ,
      (1+|t|)^j*‖mellin (ratioProfile V W R) <| (σ : ℂ)+t*Complex.I‖≤C := by
  obtain ⟨C,hC,hb⟩ := compact_family_fourier_weighted_bound
    (logFamily V W) (logFamily_smooth V W hV hW)
    (Icc (-Real.log b) <| -Real.log a) isCompact_Icc
    (logFamily_support V W a b ha hWs)
    (Icc 0 Rmax ×ˢ Icc lo hi) (isCompact_Icc.prod isCompact_Icc) j
  refine ⟨(1+2*Real.pi)^j*C,by positivity,?_⟩
  intro R hR σ hσ t
  rw [mellin_eq_logFamily_fourier]
  have hbase : 1+|t|≤(1+2*Real.pi)*(1+|t/(2*Real.pi)|) := by
    rw [show |t|=2*Real.pi*|t/(2*Real.pi)| by
      rw [abs_div, abs_of_pos (by positivity : 0<2*Real.pi)]
      field_simp]
    nlinarith [Real.pi_pos, abs_nonneg (t/(2*Real.pi))]
  exact le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase j) <| norm_nonneg _)
    <| le_of_eq_of_le
      (by rw [mul_pow, mul_assoc]; rfl)
      <| mul_le_mul_of_nonneg_left (hb (R,σ) ⟨hR,hσ⟩ _) <| by positivity

lemma inverseProfile_eq_ratio (Dstar D : ℝ) :
    HeckeDetectorDyadicBridge.inverseProfile V W Dstar D=ratioProfile V W (D/Dstar) := by
  funext x
  unfold HeckeDetectorDyadicBridge.inverseProfile ratioProfile
  congr 2
  ring

theorem exists_profile_bounds (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (a b : ℝ) (ha : 0<a)
    (hWs : Function.support W⊆Icc a b) (lo hi : ℝ) :
    ∃ C : ℕ→ℝ, (∀ j, 0<C j) ∧
      (∀ j : ℕ, ∀ σ∈Icc lo hi, ∀ t : ℝ,
        (1+|t|)^j*‖mellin W <| (σ : ℂ)+t*Complex.I‖≤C j) ∧
      (∀ j : ℕ, ∀ Dstar D : ℝ, 0<Dstar → 0≤D → D≤4*Dstar →
        ∀ σ∈Icc lo hi, ∀ t : ℝ,
        (1+|t|)^j*‖mellin (HeckeDetectorDyadicBridge.inverseProfile V W Dstar D)
          <| (σ : ℂ)+t*Complex.I‖≤C j) := by
  choose Cp hCp hbP using compact_source_mellin_strip_decay W a b ha hWs hW lo hi
  choose Ci hCi hbI using ratioProfile_mellin_bound V W hV hW a b ha hWs 4 lo hi
  refine ⟨fun j => Cp j+Ci j,fun j => add_pos (hCp j) <| hCi j,?_,?_⟩
  · intro j σ hσ t
    exact hbP j σ hσ t |>.trans <| le_add_of_nonneg_right (hCi j).le
  · intro j Dstar D hDs hD hratio σ hσ t
    rw [inverseProfile_eq_ratio]
    exact hbI j (D/Dstar) ⟨div_nonneg hD hDs.le,div_le_iff₀ hDs |>.mpr hratio⟩ σ hσ t |>.trans
      <| le_add_of_nonneg_left (hCp j).le

end
open HeckeDetectorProfiles

lemma exists_positive_annular : ∃ W : ℝ→ℂ,
    ContDiff ℝ ∞ W ∧ Function.support W⊆Icc (1/4) (9/4) ∧
    ∀ x : ℝ, 0≤x → W x=DyadicTransfer.annularCutoff cutoff x := by
  obtain ⟨g,hgc,hgs,hgone,hgsupp,hgzero⟩ :=
    FourierBridge.exists_complex_smooth_cutoff 3 <| by norm_num
  let W := fun x => g (4*x-5)*DyadicTransfer.annularCutoff cutoff x
  refine ⟨W,hgs.comp (by fun_prop) |>.mul <| cutoff.smooth ⊤ |>.sub <| cutoff.smooth ⊤ |>.comp <| by fun_prop,?_,?_⟩
  · intro x hx
    have hh := hgsupp <| subset_tsupport g (mul_ne_zero_iff.mp hx).1
    grind
  · intro x hx
    by_cases hh : DyadicTransfer.annularCutoff cutoff x=0
    · simp [W,hh]
    have ha := HeckeDetectorPartition.annular_support cutoff cutoff_one cutoff_zero x hx 0
      <| by simpa using hh
    norm_num at ha
    grind

def positiveAnnular : ℝ→ℂ := Classical.choose exists_positive_annular

lemma positiveAnnular_smooth : ContDiff ℝ ∞ positiveAnnular :=
  Classical.choose_spec exists_positive_annular |>.1

lemma positiveAnnular_support : Function.support positiveAnnular⊆Icc (1/4) (9/4) :=
  Classical.choose_spec exists_positive_annular |>.2.1

lemma positiveAnnular_eq (x : ℝ) (hx : 0≤x) :
    positiveAnnular x=DyadicTransfer.annularCutoff cutoff x :=
  Classical.choose_spec exists_positive_annular |>.2.2 x hx

lemma positiveAnnular_zero (x : ℝ) (hx : 2≤x) : positiveAnnular x=0 := by
  rw [positiveAnnular_eq x <| by linarith]
  exact DyadicTransfer.annularCutoff_eq_zero_of_two_le cutoff cutoff_zero hx

theorem actual_profile_bounds :
    ∃ C : ℕ→ℝ, (∀ j, 0<C j) ∧
      (∀ j : ℕ, ∀ σ : ℝ, σ∈Icc (-2) 2 → ∀ t : ℝ,
        (1+|t|)^j*‖mellin positiveAnnular <| (σ : ℂ)+t*Complex.I‖≤C j) ∧
      (∀ j : ℕ, ∀ Dstar D : ℝ, 0<Dstar → 0≤D → D≤4*Dstar →
        ∀ σ : ℝ, σ∈Icc (-2) 2 → ∀ t : ℝ,
        (1+|t|)^j*‖mellin (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar D)
          <| (σ : ℂ)+t*Complex.I‖≤C j) :=
  exists_profile_bounds cutoff positiveAnnular (cutoff.smooth ⊤) positiveAnnular_smooth
    (1/4) (9/4) (by norm_num) positiveAnnular_support (-2) 2

end OAI.SevenEighths.HeckeDetectorDyadicProfiles

namespace OAI.SevenEighths.HeckeDetectorDyadicActual
open scoped Classical ContDiff
open Set HeckeFamily HeckeDyadic HeckeDetectorDyadicProfiles HeckeDetectorProfiles

lemma inverse_profile_smooth (Dstar D : ℝ) :
    ContDiff ℝ ∞ <| HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar D := by
  unfold HeckeDetectorDyadicBridge.inverseProfile
  exact cutoff.smooth ⊤ |>.comp (by fun_prop) |>.mul positiveAnnular_smooth

lemma inverse_profile_support (Dstar D : ℝ) :
    Function.support (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar D)⊆Icc (1/4) (9/4) := fun x hx => positiveAnnular_support ((mul_ne_zero_iff.mp hx).2)

theorem simultaneous_upper (R dmax τ ε e κ η : ℝ)
    (hR : 0≤R) (hdmax : 0≤dmax) (hτ : 0<τ) (hε : 0<ε)
    (he : 0<e) (he' : e<1/1000) (hκ : 0<κ) (hκ' : κ≤1) (hη : 0≤η)
    (hbudget : 12*e*(R+2)+8*κ+2*η≤ε) :
    ∃ C : ℝ, 0<C ∧ ∀ Z d : ℝ, 1≤Z → 0≤d → d≤dmax → 2<Z^τ →
      ∀ {ι : Type*} [Fintype ι] (χ : ι→Character)
        (hχ : ∀ j, (χ j).residue≠1) (a : ℝ) (i : ℕ),
        51/100≤a → a≤1 →
        HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*Z^τ)<a+2*e →
        ∀ j : ι, ∀ Dstar r m σ freq : ℝ,
        (χ j).modulus.absNorm≤Z^d → 0<Dstar →
        0≤r → r≤R → 0≤m → m≤R → (Z^d)^r≤4*Dstar →
        51/100≤σ → σ≤1 → |freq|+Z^τ/2≤(3*i+2 : ℕ)*Z^τ →
        (3+(3*i+2 : ℕ)*Z^τ)^4≤(Z^d)^η →
        ‖polynomial (χ j) true
          (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar <| (Z^d)^r)
          ((Z^d)^r) σ freq‖^2≤C*(Z^d)^((2*a-1)*r+ε) ∧
        ‖polynomial (χ j) false positiveAnnular ((Z^d)^m) σ freq‖^2≤
          C*(Z^d)^((2*a-1)*min m (1-m)+ε) := by
  obtain ⟨Cp,hCp,hplain,hinverse⟩ := actual_profile_bounds
  obtain ⟨n,C,hC,hbound⟩ := source_dyadic_bounds R dmax τ ε e κ η
    hR hdmax hτ hε he he' hκ hκ' hη hbudget Cp fun k => hCp k |>.le
  refine ⟨C,hC,?_⟩
  intro Z d hZ hd hdmax' hT ι _ χ hχ a i ha ha' hmax j Dstar r m σ freq
    hQ hDs hr hrR hm hmR hratio hσ hσ' hfreq hheight
  have hU := Real.one_le_rpow hZ hd
  have hD : 0<(Z^d)^r := Real.rpow_pos_of_pos (by linarith) _
  have hstrip : Icc (1-a-6*e-σ) (2-σ)⊆Icc (-2 : ℝ) 2 := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have hInv := hbound Z d hZ hd hdmax' hT χ hχ a i ha ha' hmax j true
    (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar <| (Z^d)^r)
    (1/4) (9/4) (by norm_num) (inverse_profile_support Dstar <| (Z^d)^r)
    (inverse_profile_smooth Dstar <| (Z^d)^r) r σ freq hQ hr hrR hfreq hheight
    (fun x hx t => hinverse 2 Dstar ((Z^d)^r) hDs hD.le hratio x (hstrip hx) t)
    fun x hx t => hinverse (n+2) Dstar ((Z^d)^r) hDs hD.le hratio x (hstrip hx) t
  exact ⟨hInv.1,hbound Z d hZ hd hdmax' hT χ hχ a i ha ha' hmax j false
    positiveAnnular (1/4) (9/4) (by norm_num) positiveAnnular_support positiveAnnular_smooth
    m σ freq hQ hm hmR hfreq hheight
    (fun x hx t => hplain 2 x (hstrip hx) t)
    (fun x hx t => hplain (n+2) x (hstrip hx) t) |>.2⟩

end OAI.SevenEighths.HeckeDetectorDyadicActual
