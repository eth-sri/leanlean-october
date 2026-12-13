module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerWindows

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialEnergyCallerWindowGeometry
open scoped Classical
open InverseInitialArithmetic InverseInitialEnergyCallerModes InverseInitialEnergyCallerSource
open InverseInitialEnergyCallerWindows ConcreteTraceCRT
variable {ι:Type*}[DecidableEq ι](p:ι→Eis)

theorem retained_source_windows
    (S:Finset <| Source (ι:=ι) 0)(ψ:Fin 4→ℝ→ℂ)(lo hi:Fin 4→ℝ)
    (hψ:∀i,Function.support (ψ i)⊆Set.Icc (lo i) (hi i))
    (Z D B v θ H:ℝ)(hZ:0<Z){x:Source (ι:=ι) 0}
    (hx:x∈windowSource p S ψ Z D B v θ H) :
    𝒩 (sourceIdeal p x.common)≤hi 0*Z^B ∧
    lo 1*Z^θ≤𝒩 (sourceIdeal p x.divisor) ∧
    𝒩 (sourceIdeal p x.divisor)≤hi 1*Z^θ ∧
    𝒩 (sourceIdeal p x.overlap)≤hi 2*Z^v ∧
    ‖eisEmbedding x.frequency‖^2≤hi 3*Z^H := by
  have hh (i:Fin 4) := hψ i <| windowSource_four_nonzero p ∅ S ψ Z D B v θ H (by
    apply Finset.mem_biUnion.mpr
    refine ⟨x,hx,?_⟩
    apply Finset.mem_image.mpr
    exact ⟨(∅,∅),by simp,rfl⟩) i
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  change 𝒩 (sourceIdeal p x.common)/Z^B∈Set.Icc (lo 0) (hi 0) at h0
  change 𝒩 (sourceIdeal p x.divisor)/Z^θ∈Set.Icc (lo 1) (hi 1) at h1
  change ‖eisEmbedding x.frequency‖^2/Z^H∈Set.Icc (lo 3) (hi 3) at h3
  exact ⟨div_le_iff₀ (Real.rpow_pos_of_pos hZ _) |>.mp h0.2,
    le_div_iff₀ (Real.rpow_pos_of_pos hZ _) |>.mp h1.1,
    div_le_iff₀ (Real.rpow_pos_of_pos hZ _) |>.mp h1.2,
    div_le_iff₀ (Real.rpow_pos_of_pos hZ _) |>.mp h2.2,
    div_le_iff₀ (Real.rpow_pos_of_pos hZ _) |>.mp h3.2⟩

end OAI.SevenEighths.InverseInitialEnergyCallerWindowGeometry

namespace OAI.SevenEighths.InverseInitialEnergyCallerState
open scoped Classical
open InverseInitialArithmetic InverseInitialEnergyCallerWindows InverseInitialQuotientGeometry
variable {ι:Type*}[DecidableEq ι](p:ι→Eis)

omit [DecidableEq ι] in
theorem windowSource_subset_retained
    (S:Finset <| Source (ι:=ι) 0)(ψ:Fin 4→ℝ→ℂ)(Z D B v θ H:ℝ) :
    windowSource p S ψ Z D B v θ H ⊆ retained p S (fun _=>1) (ψ 0) (ψ 1) Z B θ := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mp hx |>.1,?_⟩
  have hh := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (Finset.mem_filter.mp hx).2).1 |>.1
  change ψ 0 (𝒩 (sourceIdeal p x.common)/Z^B)*
    ψ 1 (𝒩 (sourceIdeal p x.divisor)/Z^θ)≠0 at hh
  simpa only [sourceWeight,one_mul] using hh

theorem window_quotient_subset_retained
    (S:Finset <| Source (ι:=ι) 0)(ψ:Fin 4→ℝ→ℂ)(Z D B v θ H:ℝ) :
    quotientSet p (windowSource p S ψ Z D B v θ H) ⊆
      quotientSet p (retained p S (fun _=>1) (ψ 0) (ψ 1) Z B θ) :=
  Finset.image_subset_image <| windowSource_subset_retained p S ψ Z D B v θ H

end OAI.SevenEighths.InverseInitialEnergyCallerState

namespace OAI.SevenEighths.InverseInitialCanonicalState
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT InverseMoment InverseInitialProfile

section
variable (Z:ℝ) (hZ:1<Z) (t:EisIdeal) (j:Eis)

def fullPunctureWidth :ℝ :=
  Real.logb Z 𝒩 ⟮j*primaryGenerator t⟯

include hZ in
theorem full_puncture_width_exact (hm:j*primaryGenerator t≠0):
    0≤fullPunctureWidth Z t j ∧
      ‖eisEmbedding <| j*primaryGenerator t‖^2=Z^fullPunctureWidth Z t j := by
  have hn:(1:ℝ)≤Ideal.absNorm ⟮j*primaryGenerator t⟯ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hm
  constructor
  · exact div_nonneg (Real.log_nonneg hn) (Real.log_pos hZ).le
  · rw [eisEmbedding_norm_sq_eq_absNorm_span]
    exact Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ)
      (zero_lt_one.trans_le hn) |>.symm

end

theorem full_product_width_bound (Z P G η:ℝ)(hZ:1<Z)(t:EisIdeal)(j:Eis)
    (hm:j*primaryGenerator t≠0)
    (hspan:⟮j*primaryGenerator t⟯=t*⟮j⟯)
    (ht:𝒩 t≤Z^(P+2*η))
    (hj:𝒩 ⟮j⟯≤Z^(G+η)):
    fullPunctureWidth Z t j≤P+G+3*η := by
  have hz:=zero_lt_one.trans hZ
  have hpos:0<𝒩 ⟮j*primaryGenerator t⟯:=by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hm
  have hb:𝒩 ⟮j*primaryGenerator t⟯≤Z^(P+G+3*η):=by
    rw [hspan,map_mul,Nat.cast_mul]
    apply mul_le_mul ht hj (by positivity) (Real.rpow_nonneg hz.le _) |>.trans_eq
    rw [←Real.rpow_add hz]
    congr 1
    ring
  unfold fullPunctureWidth Real.logb
  apply div_le_iff₀ (Real.log_pos hZ) |>.mpr
  simpa only [Real.log_rpow hz] using Real.log_le_log hpos hb

theorem physical_row_width_le (m r z G B θ H η τ:ℝ)
    (hcut:radialCenter m H θ (r+z-2*G) B≤4*η+τ):
    θ+H+2*η≤ initialM m r z G (B-θ) η τ := by
  unfold radialCenter at hcut
  unfold initialM
  linarith

theorem enlarged_initial_margins (m r z G B θ v H η τ Q c₁ c₂:ℝ)
    (h₁:r+2*z≤m-c₁)(h₂:2*r+8*z≤3*m-c₂)
    (hG:0≤G)(hP:-2*η≤B-θ)(hQ:Q≤B-θ+G+3*η)
    (hc:0≤min c₁ c₂)(hη:0≤η)(hηsmall:η≤min c₁ c₂/100)
    (hτ:τ≤min c₁ c₂/100)
    (hcut:radialCenter m H θ (r+z-2*G) B≤4*η+τ):
    CanonicalMargins
      (max 0 (r+z-2*G-B-v)+(θ+v+2*η)) (θ+H+2*η) Q (z-G)
      <| 3*min c₁ c₂/4 := by
  have hh:=initial_margins (delta:=max 0 (r+z-2*G-B-v)-(r+z-2*G-B-v))
    h₁ h₂ hG hP hQ hc (sub_nonneg.mpr <| le_max_right _ _) hηsmall hτ
  have hr:=physical_row_width_le m r z G B θ H η τ hcut
  unfold initialF at hh
  constructor <;> linarith [hh.1,hh.2]

theorem assigned_label_weight_le {σ:Type*}[DecidableEq σ]
    (slots J₁ J₂:Finset σ)(K:ℕ)(hK:slots.card≤K)
    (h₁:J₁⊆slots)(h₂:J₂⊆slots)(f:EisIdeal)(hf:f≠0):
    (IdealMobiusDivisorSum.idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1)≤secondLabelWeight K f := by
  have hn:(1:ℝ)≤(IdealMobiusDivisorSum.idealDivisors f).card:=by
    exact_mod_cast Finset.one_le_card.mpr ⟨1,(IdealMobiusDivisorSum.mem_idealDivisors hf |>.mpr <| one_dvd _)⟩
  have hcard1:=Finset.card_le_card h₁
  have hcard2:=Finset.card_le_card h₂
  exact pow_le_pow_right₀ hn <| by omega

end OAI.SevenEighths.InverseInitialCanonicalState
