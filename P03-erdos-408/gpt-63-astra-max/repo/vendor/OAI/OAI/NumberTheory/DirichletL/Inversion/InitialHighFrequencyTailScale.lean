module

public import OAI.NumberTheory.DirichletL.Inversion.InitialPhysicalMeasure

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialHighFrequencyTail
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson InverseInitialProfile

private theorem finite_sum_le_tsum_subtype (F : Finset Eis) (P : Eis → Prop)
    (hF : ∀ h ∈ F, P h) (b : Eis → ℝ) (hb : ∀ h, 0 ≤ b h)
    (hs : Summable fun h : {h // P h} => b h.val) :
    (∑ h ∈ F, b h) ≤ ∑' h : {h // P h}, b h.val := by
  let f : F → {h // P h} := fun h => ⟨h.val, hF h.val h.property⟩
  have hf : Function.Injective f := fun x y h => Subtype.ext <| congrArg (fun z : {h // P h} => z.val) h
  rw [← Finset.sum_coe_sort F]
  simpa only [tsum_fintype] using
    hasSum_fintype _ |>.summable.tsum_le_tsum_of_inj f hf (fun h _ => hb h.val) (fun _ => le_rfl) hs

theorem finite_radial_tail (A : ℕ) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ), 0<C ∧
    ∀ (Φ : 𝒮ℂ) (K T Γ : ℝ), 0<K → 0≤T → 0≤Γ →
    ∀ (F : Finset Eis) (a : Eis→ℂ),
    (∀h∈F,T≤K*‖eisEmbedding h‖^2) →
    (∀h∈F,‖a h‖≤Γ) →
    ‖∑h∈F,a h*paperRadialFourier Φ (K*‖eisEmbedding h‖^2)‖ ≤
      Γ*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/
        (min 1 K^2*(1+T)^A) := by
  obtain ⟨s,C,hC,hbound⟩ := paperRadialFourier_lattice_tail A
  refine ⟨s,C,hC,?_⟩
  intro Φ K T Γ hK hT hΓ F a hF ha
  have hsum := finite_sum_le_tsum_subtype F
    (T ≤ K * ‖eisEmbedding ·‖^2) hF
    (fun h => ‖paperRadialFourier Φ <| K * ‖eisEmbedding h‖^2‖)
    (fun _ => norm_nonneg _)
    (paperRadialFourier_lattice_summable_norm Φ K hK |>.subtype
      (T ≤ K * ‖eisEmbedding ·‖^2))
  calc
    _ ≤ ∑h∈F,Γ*‖paperRadialFourier Φ <| K*‖eisEmbedding h‖^2‖ :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro h hh
      rw [norm_mul]
      bound
    _ = _ := by rw [Finset.mul_sum]
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_left (hsum.trans <| hbound Φ K T hK hT) hΓ) <| by ring

theorem physicalKernel_frequency (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ)
    (Z D m C d v n₁ n₂ : ℝ) (h : Eis) :
    physicalKernel W₁ W₂ Φ Z D m ![C,d,v,‖eisEmbedding h‖^2,n₁,n₂] =
      ((Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ):ℂ)*
      W₁ (C*v*n₁/Z^D)*W₂ (C*v*n₂/Z^D)*
      paperRadialFourier Φ (Z^m/(d*v^2*n₁*n₂)*‖eisEmbedding h‖^2) := by
  simp [physicalKernel, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem physical_frequency_tail (A : ℕ) :
    ∃ (s : Finset (ℕ×ℕ)) (C₀ : ℝ), 0<C₀ ∧
    ∀ (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ)
      (Z D m C d v n₁ n₂ T Γ : ℝ),
    0<Z → 0<d → 0<v → 0<n₁ → 0<n₂ → 0≤T → 0≤Γ →
    ∀ (F : Finset Eis) (a : Eis→ℂ),
    (∀h∈F,T≤(Z^m/(d*v^2*n₁*n₂))*‖eisEmbedding h‖^2) →
    (∀h∈F,‖a h‖≤Γ) →
    ‖∑h∈F,a h*physicalKernel W₁ W₂ Φ Z D m
      ![C,d,v,‖eisEmbedding h‖^2,n₁,n₂]‖ ≤
      Γ*‖((Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ):ℂ)*
        W₁ (C*v*n₁/Z^D)*W₂ (C*v*n₂/Z^D)‖ *
      (C₀*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/
        ((min 1 <| Z^m/(d*v^2*n₁*n₂))^2*(1+T)^A) := by
  obtain ⟨s,C₀,hC₀,hbound⟩ := finite_radial_tail A
  refine ⟨s,C₀,hC₀,?_⟩
  intro W₁ W₂ Φ Z D m C d v n₁ n₂ T Γ hZ hd hv hn₁ hn₂ hT hΓ F a hF ha
  let b := ((Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ):ℂ)*
        W₁ (C*v*n₁/Z^D)*W₂ (C*v*n₂/Z^D)
  simp_rw [physicalKernel_frequency,←mul_assoc]
  simpa only [b,←mul_assoc] using hbound Φ (Z^m/(d*v^2*n₁*n₂)) T (Γ*‖b‖) (by positivity) hT
    (by positivity) F (a ·*b) hF fun h hh => (norm_mul _ _).trans_le <| mul_le_mul_of_nonneg_right (ha h hh) <| norm_nonneg _

theorem correlated_scale_lower (Y C d v n₁ n₂ L : ℝ)
    (hY : 0<Y) (hC : 0<C) (hd : 0<d) (hv : 0<v)
    (hn₁ : 0<n₁) (hn₂ : 0<n₂) (hL : 0<L)
    (h₁ : C*v*n₁≤L) (h₂ : C*v*n₂≤L) :
    Y*C^2/(d*L^2) ≤ Y/(d*v^2*n₁*n₂) := by
  apply div_le_div_iff₀ (by positivity) (by positivity) |>.mpr
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) hL.le) (show 0≤Y*d by positivity)]

end OAI.SevenEighths.InverseInitialHighFrequencyTail

namespace OAI.SevenEighths.InverseInitialProfileBounds
open scoped Classical
open InverseInitialProfile InverseMoment FourierBridge

variable (W:ℝ→ℂ)

theorem clipped_norm (c θ x:ℝ):‖clippedSource W c θ x‖=‖W <| c*x‖:=by
  simp only [clippedSource,norm_mul,logPhase_norm,one_mul]

theorem clipped_bound (B:ℝ)(hW:∀x,‖W x‖≤B)(c θ x:ℝ):
    ‖clippedSource W c θ x‖≤B:=by rw [clipped_norm];exact hW _

theorem clipped_support (a b c cmax θ:ℝ)(ha:0<a)(hc:1≤c)(hcm:c≤cmax)
    (hW:Function.support W⊆Set.Icc a b):
    Function.support (clippedSource W c θ)⊆Set.Icc (a/cmax) b:=by
  intro x hx
  have hs:=hW (mul_ne_zero_iff.mp hx).2
  have hcp :=zero_lt_one.trans_le hc
  have hxpos :=pos_of_mul_pos_right (ha.trans_le hs.1) hcp.le
  constructor
  · apply div_le_iff₀ (hcp.trans_le hcm) |>.mpr
    exact hs.1.trans <| by nlinarith
  · exact le_mul_of_one_le_left hxpos.le hc |>.trans hs.2

theorem clipped_support_upper (a b c θ:ℝ)(ha:0<a)(hc:1≤c)
    (hW:Function.support W⊆Set.Icc a b):Function.support (clippedSource W c θ)⊆Set.Iic b:=
  fun _ hx=>clipped_support W a b c c θ ha hc le_rfl hW hx |>.2

theorem childLogTest_eq_clipped (θ:ℝ):childLogTest W θ=clippedSource W 1 θ:=by
  funext x
  simp only [childLogTest,clippedSource,mul_comm,mul_one]

end OAI.SevenEighths.InverseInitialProfileBounds

namespace OAI.SevenEighths.InverseInitialRetainedSupport
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcretePrimeRowBridge InverseInitialArithmetic
open InverseInitialPhysicalMeasure InverseInitialProfile SecondPassArithmetic
variable {ι:Type*}[DecidableEq ι](p:ι→Eis)(hp:∀i,p i≠0)
  [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,goodLambda∉⟮p i⟯)

section
variable (hpr:∀i,goodLambda^2∣p i-1) (Ψ:Eis→*ℂ) (j:Eis) (σ:Finset ι→ℂ) (W₁ W₂:ℝ→ℂ) (Φ:𝒮ℂ)
include hpr

theorem live_cutoffs (Z D m:ℝ)(x:Point ι)(hx:Valid x)(ρ:SecondRayIndex)
    (hne:physicalTerm p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m x ρ≠0):
    W₁ (coordinates p x 0*coordinates p x 2*coordinates p x 4/Z^D)≠0 ∧
    W₂ (coordinates p x 0*coordinates p x 2*coordinates p x 5/Z^D)≠0 := by
  rw [physicalTerm_extracted p hp hcop hg hpr Ψ j σ W₁ W₂ Φ Z D m x hx ρ] at hne
  have hk:= mul_ne_zero_iff.mp hne |>.2
  exact ⟨mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).1).1 |>.2,
    mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).1 |>.2⟩

theorem live_whole_columns
    (Z D m b:ℝ)(hZ:0<Z)(hs₁:Function.support W₁⊆Set.Iic b)
    (hs₂:Function.support W₂⊆Set.Iic b)(x:Point ι)(hx:Valid x)(ρ:SecondRayIndex)
    (hne:physicalTerm p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m x ρ≠0):
    coordinates p x 0*coordinates p x 2*coordinates p x 4≤b*Z^D ∧
    coordinates p x 0*coordinates p x 2*coordinates p x 5≤b*Z^D := by
  obtain ⟨h₁,h₂⟩:=live_cutoffs p hp hcop hg hpr Ψ j σ W₁ W₂ Φ Z D m x hx ρ hne
  exact ⟨div_le_iff₀ (Real.rpow_pos_of_pos hZ D) |>.mp <| hs₁ h₁,
    div_le_iff₀ (Real.rpow_pos_of_pos hZ D) |>.mp <| hs₂ h₂⟩

end

include hp in
omit [DecidableEq ι] [MaximalSpans p] in
theorem ideal_coordinates_one (x:Point ι):
    1≤coordinates p x 0 ∧ 1≤coordinates p x 1 ∧ 1≤coordinates p x 2 ∧
    1≤coordinates p x 4 ∧ 1≤coordinates p x 5 := by
  have hi (S:Finset ι):(1:ℝ)≤𝒩 (sourceIdeal p S):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| sourceIdeal_ne_zero p hp S
  exact ⟨hi _,hi _,hi _,hi _,hi _⟩

theorem live_ideal_caps (hpr:∀i,goodLambda^2∣p i-1)
    (Ψ:Eis→*ℂ)(j:Eis)(σ:Finset ι→ℂ)(W₁ W₂:ℝ→ℂ)(Φ:𝒮ℂ)
    (Z D m b:ℝ)(hZ:0<Z)(hs₁:Function.support W₁⊆Set.Iic b)
    (hs₂:Function.support W₂⊆Set.Iic b)(x:Point ι)(hx:Valid x)(ρ:SecondRayIndex)
    (hne:physicalTerm p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m x ρ≠0):
    coordinates p x 0≤b*Z^D ∧ coordinates p x 1≤b*Z^D ∧
    coordinates p x 2≤b*Z^D ∧ coordinates p x 4≤b*Z^D ∧
    coordinates p x 5≤b*Z^D := by
  obtain ⟨h₁,h₂⟩:=live_whole_columns p hp hcop hg hpr Ψ j σ W₁ W₂ Φ
    Z D m b hZ hs₁ hs₂ x hx ρ hne
  obtain ⟨hC,hd,hs,hn₁,hn₂⟩:=ideal_coordinates_one p hp x
  have hpair:1≤coordinates p x 0*coordinates p x 2:=by nlinarith
  have hcp:coordinates p x 0≤coordinates p x 0*coordinates p x 2:=
    le_mul_of_one_le_right (by linarith) hs
  have hbig :=
    le_mul_of_one_le_right (by positivity) hn₁ |>.trans h₁
  have hdiv:coordinates p x 1≤coordinates p x 0:=by
    change 𝒩 (sourceIdeal p x.divisor)≤(sourceIdeal p x.common).absNorm
    exact_mod_cast Nat.le_of_dvd
      (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| sourceIdeal_ne_zero p hp _)
      <| map_dvd Ideal.absNorm <| sourceIdeal_dvd p _ _ hx.divisor_subset
  exact ⟨hcp.trans hbig,hdiv.trans <| hcp.trans hbig,le_mul_of_one_le_left (by linarith) hC |>.trans hbig,
    le_mul_of_one_le_left (by linarith) hpair |>.trans h₁,
    le_mul_of_one_le_left (by linarith) hpair |>.trans h₂⟩

end OAI.SevenEighths.InverseInitialRetainedSupport

namespace OAI.SevenEighths.InverseInitialHighFrequencyTail

section
open InverseInitialProfile

theorem actual_annulus_radial_lower
    (Z D m B θ H b C d v n₁ n₂ hnorm : ℝ)
    (hZ : 0<Z) (hb : 0<b) (hd : 0<d) (hv : 0<v)
    (hn₁ : 0<n₁) (hn₂ : 0<n₂)
    (hC : Z^B/4≤C) (hdiv : d≤Z^θ) (hfreq : Z^H/4≤hnorm)
    (h₁ : C*v*n₁≤b*Z^D) (h₂ : C*v*n₂≤b*Z^D) :
    Z^radialCenter m H θ D B/(64*b^2) ≤
      Z^m/(d*v^2*n₁*n₂)*hnorm := by
  have hc := (show 0<Z^B/4 by positivity).trans_le hC
  have hh := (show 0≤Z^H/4 by positivity).trans hfreq
  have hscale := correlated_scale_lower (Z^m) C d v n₁ n₂ (b*Z^D)
    (by positivity) hc hd hv hn₁ hn₂ (by positivity) h₁ h₂
  have he : Z^m*(Z^B)^2*Z^H/(Z^θ*(Z^D)^2)=Z^radialCenter m H θ D B := by
    simp only [pow_two]
    rw [←Real.rpow_add hZ,←Real.rpow_add hZ,←Real.rpow_add hZ,
      ←Real.rpow_add hZ,←Real.rpow_add hZ,←Real.rpow_sub hZ]
    congr 1
    unfold radialCenter
    ring
  calc
    _ = Z^m*(Z^B/4)^2*(Z^H/4)/(Z^θ*(b*Z^D)^2) := by
      rw [←he]
      ring
    _ ≤ Z^m*C^2*hnorm/(d*(b*Z^D)^2) := by gcongr
    _ ≤ _ := le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_right hscale hh

theorem actual_annulus_high_gate
    (Z D m B θ H η τ b C d v n₁ n₂ hnorm : ℝ)
    (hZ : 1≤Z) (hη : 0≤η) (hb : 0<b) (hd : 0<d) (hv : 0<v)
    (hn₁ : 0<n₁) (hn₂ : 0<n₂)
    (hC : Z^B/4≤C) (hdiv : d≤Z^θ) (hfreq : Z^H/4≤hnorm)
    (h₁ : C*v*n₁≤b*Z^D) (h₂ : C*v*n₂≤b*Z^D)
    (hfixed : 64*b^2≤Z^η) (hhigh : 4*η+τ≤radialCenter m H θ D B) :
    Z^τ≤Z^m/(d*v^2*n₁*n₂)*hnorm := by
  have hz := zero_lt_one.trans_le hZ
  apply le_trans _ <| actual_annulus_radial_lower Z D m B θ H b C d v n₁ n₂ hnorm
    hz hb hd hv hn₁ hn₂ hC hdiv hfreq h₁ h₂
  apply le_div_iff₀ (by positivity) |>.mpr
  exact le_trans (mul_le_mul_of_nonneg_left hfixed <| by positivity) <| le_of_eq_of_le (Real.rpow_add hz τ η).symm <| Real.rpow_le_rpow_of_exponent_le hZ <| by linarith

end
open scoped Classical

theorem norm_tsum_of_finite_bound {α : Type*} (f : α→ℂ) (hf : Summable f) (B : ℝ)
    (hb : ∀F : Finset α,‖∑h∈F,f h‖≤B) : ‖∑'h,f h‖≤B := le_of_tendsto hf.hasSum.norm <| Filter.Eventually.of_forall hb

open scoped SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT InverseInitialProfile

theorem initial_denominator_bound (C d v n₁ n₂ L : ℝ)
    (hC : 1≤C) (_hd : 0≤d) (hv : 0≤v) (hn₁ : 0≤n₁) (hn₂ : 0≤n₂)
    (hL : 0≤L) (hdL : d≤L) (h₁ : C*v*n₁≤L) (h₂ : C*v*n₂≤L) :
    d*v^2*n₁*n₂≤L^3 := by
  have h₁' : v*n₁≤L := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg hv hn₁)]
  have hh := mul_le_mul h₁' (by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg hv hn₂)]) (mul_nonneg hv hn₂) hL
  have he := mul_le_mul hdL hh (by positivity) hL
  nlinarith

theorem initial_scalar_bound (Z D m d v n₁ n₂ : ℝ) (hZ : 0<Z)
    (hd : 1≤d) (hv : 1≤v) (hn₁ : 1≤n₁) (hn₂ : 1≤n₂) :
    ‖((Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ):ℂ)‖≤Z^(m-D) := by
  have hroot : 1≤Real.sqrt (n₁*n₂) := by
    rw [Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le hn₁ hn₂
  have hden :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd hv) hroot
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| by positivity]
  have h := div_le_self (show 0≤Z^(-D)*Z^m by positivity) hden
  apply h.trans_eq
  rw [←Real.rpow_add hZ]
  congr 1
  ring

theorem physical_frequency_tail_uniform (A : ℕ) :
    ∃ (s : Finset (ℕ×ℕ)) (C₀ : ℝ), 0<C₀ ∧
    ∀ (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ)
      (Z D m C d v n₁ n₂ L T Γ B₁ B₂ : ℝ),
    0<Z → 1≤C → 1≤d → 1≤v → 1≤n₁ → 1≤n₂ → 1≤L →
    d≤L → C*v*n₁≤L → C*v*n₂≤L → 0≤T → 0≤Γ → 0≤B₁ → 0≤B₂ →
    ‖W₁ <| C*v*n₁/Z^D‖≤B₁ → ‖W₂ <| C*v*n₂/Z^D‖≤B₂ →
    ∀ (F : Finset Eis) (a : Eis→ℂ),
    (∀h∈F,T≤(Z^m/(d*v^2*n₁*n₂))*‖eisEmbedding h‖^2) →
    (∀h∈F,‖a h‖≤Γ) →
    ‖∑h∈F,a h*physicalKernel W₁ W₂ Φ Z D m
      ![C,d,v,‖eisEmbedding h‖^2,n₁,n₂]‖ ≤
      Γ*Z^(m-D)*B₁*B₂*(C₀*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/
        ((min 1 <| Z^m/L^3)^2*(1+T)^A) := by
  obtain ⟨s,C₀,hC₀,hbound⟩ := physical_frequency_tail A
  refine ⟨s,C₀,hC₀,?_⟩
  intro W₁ W₂ Φ Z D m C d v n₁ n₂ L T Γ B₁ B₂ hZ hC hd hv hn₁ hn₂ hL
    hdL h₁ h₂ hT hΓ hB₁ hB₂ hw₁ hw₂ F a hF ha
  have hd0 := zero_lt_one.trans_le hd
  have hv0 := zero_lt_one.trans_le hv
  have hn₁0 := zero_lt_one.trans_le hn₁
  have hn₂0 := zero_lt_one.trans_le hn₂
  have hden := initial_denominator_bound C d v n₁ n₂ L hC hd0.le hv0.le hn₁0.le hn₂0.le (zero_lt_one.trans_le hL).le hdL h₁ h₂
  have hK :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hscalar := initial_scalar_bound Z D m d v n₁ n₂ hZ hd hv hn₁ hn₂
  apply (hbound W₁ W₂ Φ Z D m C d v n₁ n₂ T Γ hZ hd0 hv0 hn₁0 hn₂0 hT hΓ F a hF ha).trans
  simp only [norm_mul]
  have hnorm : ‖((Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ):ℂ)‖*
      ‖W₁ <| C*v*n₁/Z^D‖*‖W₂ <| C*v*n₂/Z^D‖ ≤ Z^(m-D)*B₁*B₂ := by gcongr
  calc
    _ ≤ Γ*(Z^(m-D)*B₁*B₂)*(C₀*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/
        ((min 1 <| Z^m/L^3)^2*(1+T)^A) := by
      gcongr
    _ = _ := by ring

end OAI.SevenEighths.InverseInitialHighFrequencyTail
