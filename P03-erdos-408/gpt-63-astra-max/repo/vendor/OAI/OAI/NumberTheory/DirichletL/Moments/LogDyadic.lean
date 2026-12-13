module

public import OAI.NumberTheory.DirichletL.Moments.SecondSourcePoisson
public import OAI.NumberTheory.DirichletL.Moments.FirstWholeKernel
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstSectorTailAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondWholeKernel
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson CompletedGauss
open CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentScale CenteredMomentSmooth
open CenteredMomentFirstWholeKernel

section
variable (C D : EisIdeal)

def secondEffectiveScale (A : Eis) (K : ℝ) : ℝ :=
  K*‖eisEmbedding A‖^2/(𝒩 C*𝒩 D)

theorem secondEffectiveScale_pos (hC : C≠0) (hD : D≠0)
    (A : Eis) (hA : A≠0) (K : ℝ) (hK : 0<K) : 0<secondEffectiveScale C D A K := by
  apply div_pos <| mul_pos hK <| sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hA
  exact mul_pos (CenteredMomentFirstScale.norm_pos C hC) <| CenteredMomentFirstScale.norm_pos D hD

end

theorem primary_norm_sq (I : EisIdeal) (hI : Supported I) :
    ‖eisEmbedding <| primaryGenerator I‖^2=𝒩 I := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span,primary_span_supported I hI]

theorem second_kernel_argument (C D a b : EisIdeal)
    (hC : Supported C) (hD : Supported D) (ha : Supported a) (hb : Supported b)
    (A h : Eis) (K : ℝ) :
    K*‖eisEmbedding <| A*h‖^2/
      ‖eisEmbedding <| primaryGenerator (C*a)*primaryGenerator (D*b)‖^2=
      secondEffectiveScale C D A K*‖eisEmbedding h‖^2/(𝒩 a*𝒩 b) := by
  simp only [map_mul,norm_mul,mul_pow,primary_norm_sq (C*a) <| supported_mul_iff _ _ |>.mpr ⟨hC,ha⟩,
    primary_norm_sq (D*b) <| supported_mul_iff _ _ |>.mpr ⟨hD,hb⟩,map_mul,Nat.cast_mul,secondEffectiveScale]
  ring

theorem common_normalized_kernel (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (k H a b C D K K₀ H₀ A₀ B₀ : ℝ)
    (hk : 0<k) (hH : 0<H) (ha : 0<a) (hb : 0<b)
    (hC : 0<C) (hD : 0<D) (hK₀ : 0<K₀) (hH₀ : 0<H₀) (hA₀ : 0<A₀) (hB₀ : 0<B₀) :
    (K:ℂ)/((Real.sqrt <| C*a:ℂ)*(Real.sqrt <| D*b:ℂ))*
      windows V k H a b K₀ H₀ A₀ B₀*paperRadialFourier W (k*H/(a*b))=
      (K:ℂ)/((Real.sqrt C:ℂ)*(Real.sqrt D:ℂ)*(Real.sqrt A₀:ℂ)*(Real.sqrt B₀:ℂ))*
        wholeKernel W V (K₀*H₀/(A₀*B₀))
          (Real.log <| k/K₀) (Real.log <| H/H₀) (Real.log <| a/A₀) (Real.log <| b/B₀) := by
  rw [wholeKernel_actual W V k H a b K₀ H₀ A₀ B₀ hk hH ha hb hK₀ hH₀ hA₀ hB₀,
    Real.sqrt_mul hC.le a,Real.sqrt_mul hD.le b]
  simp only [Complex.ofReal_mul,windows]
  have hc := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hC).ne'
  have hd := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'
  have haa := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA₀).ne'
  have hbb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hB₀).ne'
  field_simp

theorem second_frequency_whole_kernel (C D a b : EisIdeal)
    (hC : Supported C) (hD : Supported D) (ha : Supported a) (hb : Supported b)
    (A h : Eis) (hA : A≠0) (hh : h≠0) (K : ℝ) (hK : 0<K)
    (F : ℂ) (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ) (K₀ H₀ A₀ B₀ : ℝ)
    (hK₀ : 0<K₀) (hH₀ : 0<H₀) (hA₀ : 0<A₀) (hB₀ : 0<B₀) :
    let k := secondEffectiveScale C D A K
    (K:ℂ)/((Real.sqrt 𝒩 (C*a):ℂ)*(Real.sqrt 𝒩 (D*b):ℂ))*F*
      windows V k (‖eisEmbedding h‖^2) 𝒩 a 𝒩 b K₀ H₀ A₀ B₀*
      paperRadialFourier W (K*‖eisEmbedding <| A*h‖^2/
        ‖eisEmbedding <| primaryGenerator (C*a)*primaryGenerator (D*b)‖^2)=
      (K:ℂ)/((Real.sqrt 𝒩 C:ℂ)*(Real.sqrt 𝒩 D:ℂ)*
        (Real.sqrt A₀:ℂ)*(Real.sqrt B₀:ℂ))*F*
        wholeKernel W V (K₀*H₀/(A₀*B₀))
          (Real.log <| k/K₀) (Real.log <| ‖eisEmbedding h‖^2/H₀)
          (Real.log <| 𝒩 a/A₀) (Real.log <| 𝒩 b/B₀) := by
  dsimp only
  rw [second_kernel_argument C D a b hC hD ha hb]
  simp only [map_mul,Nat.cast_mul]
  have he := common_normalized_kernel W V (secondEffectiveScale C D A K) (‖eisEmbedding h‖^2)
    𝒩 a 𝒩 b 𝒩 C 𝒩 D
    K K₀ H₀ A₀ B₀ (secondEffectiveScale_pos C D hC.1 hD.1 A hA K hK)
    (sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hh)
    (CenteredMomentFirstScale.norm_pos a ha.1) (CenteredMomentFirstScale.norm_pos b hb.1)
    (CenteredMomentFirstScale.norm_pos C hC.1) (CenteredMomentFirstScale.norm_pos D hD.1)
    hK₀ hH₀ hA₀ hB₀
  convert congrArg (F*·) he using 1 <;> ring

end OAI.SevenEighths.CenteredMomentSecondWholeKernel

namespace OAI.SevenEighths.CenteredMomentLogDyadic
open scoped Classical ContDiff
open CenteredMomentSectorLocalization CenteredMomentFirstWholeKernel

def logAnnulus (x : ℝ) : ℂ := annulus <| Real.exp x

theorem logAnnulus_smooth : ContDiff ℝ ∞ logAnnulus :=
  Complex.ofRealCLM.contDiff.comp <| annulus_smooth.comp Real.contDiff_exp

theorem logAnnulus_support : Function.support logAnnulus ⊆ Set.Icc (-Real.log 4) 0 := by
  intro x hx
  have hn : annulus (Real.exp x)≠0 := by simpa only [Function.mem_support,logAnnulus,ne_eq,Complex.ofReal_eq_zero] using hx
  constructor
  · have hh := Real.strictMonoOn_log (show 1/4∈Set.Ioi (0:ℝ) by norm_num)
      (Real.exp_pos x) <| lt_of_not_ge fun h=>hn <| annulus_zero_low _ h
    rw [Real.log_exp,Real.log_div (by norm_num) <| by norm_num,Real.log_one,zero_sub] at hh
    exact hh.le
  · exact Real.exp_lt_one_iff.mp (lt_of_not_ge fun h=>hn <| annulus_zero_high _ h) |>.le

theorem logAnnulus_compact : HasCompactSupport logAnnulus :=
  HasCompactSupport.intro isCompact_Icc fun x hx=>by
    by_contra hn
    exact hx <| logAnnulus_support hn

theorem logAnnulus_norm (x : ℝ) : ‖logAnnulus x‖≤1 := by
  rw [logAnnulus,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (annulus_bounds _).1]
  exact annulus_bounds _ |>.2

theorem logAnnulus_log (q H : ℝ) (hq : 0<q) (hH : 0<H) :
    logAnnulus (Real.log <| q/H)=(annulus <| q/H:ℂ) := by
  rw [logAnnulus,Real.exp_log <| div_pos hq hH]

theorem actual_dyadic_log_window (n : ℤ) (q : ℝ) (hq : 0<q) :
    (dyadicWeight n q:ℂ)=logAnnulus (Real.log <| q/dyadicScale n) := by
  rw [logAnnulus_log q _ hq <| dyadicScale_pos n];rfl

theorem actual_product_windows (k H a b : ℝ)
    (hk : 0<k) (hH : 0<H) (ha : 0<a) (hb : 0<b) (n : Fin 4→ℤ) :
    ((dyadicWeight (n 0) k*dyadicWeight (n 1) H*
      dyadicWeight (n 2) a*dyadicWeight (n 3) b:ℝ):ℂ)=
      windows (fun _=>logAnnulus) k H a b
        (dyadicScale <| n 0) (dyadicScale <| n 1) (dyadicScale <| n 2) (dyadicScale <| n 3) := by
  simp only [Complex.ofReal_mul,actual_dyadic_log_window (n 0) k hk,
    actual_dyadic_log_window (n 1) H hH,actual_dyadic_log_window (n 2) a ha,
    actual_dyadic_log_window (n 3) b hb,windows]

end OAI.SevenEighths.CenteredMomentLogDyadic
