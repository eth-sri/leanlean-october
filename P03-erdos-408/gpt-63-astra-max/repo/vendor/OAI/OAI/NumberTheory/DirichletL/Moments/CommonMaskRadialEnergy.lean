module

public import OAI.NumberTheory.DirichletL.Moments.UniformNaturalRetained
public import OAI.NumberTheory.DirichletL.Moments.UniformOriginalEnergy
public import OAI.NumberTheory.DirichletL.Moments.NaturalRadialCutoff

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentUniformOriginalComparison
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily HeckeDyadic CenteredMomentScaleSupremum
open CenteredMomentUniformNaturalRetained CenteredMomentUniformOriginalEnergy
open CenteredMomentSectorLocalization

theorem actual_original_comparison (epsilon Cscale xi saving L : ℝ)
     (hepsilon : 0<epsilon) (hscale : 0<Cscale) (hxi : 0<xi)
    (B J : ℕ) (hB : 2≤B) :
    ∃H : Finset (ℕ×ℕ),∃C D : ℝ,0<C ∧ 0<D ∧ ∀ᶠ Z : ℝ in atTop,1<Z ∧
      ∀{ι : Type}[Fintype ι],∀(G : ι→𝒮ℂ)(χ : ι→Character)(P : ι→ℂ)(omega : ι→ℝ)
        (Wshort : ℝ→ℂ)(c d M along bshort E S Rcap : ℝ),
      (∀i,(χ i).residue≠1) →
      0≤d → Function.support Wshort⊆Set.Icc c d → ContDiff ℝ ∞ Wshort →
      M≤L+along → (∀i,(χ i |>.modulus.absNorm:ℝ)≤Cscale*Z^M) →
      0≤E → 0<S → (∀i,H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤S) → 1≤Rcap →
      (∀i,(χ i |>.modulus.absNorm:ℝ)≤Rcap) →
      (∀v : ℝ,∀j k : Fin 2,∀x∈Set.Icc 0 <| max 0 (M-along+xi)*Real.log Z,
        (∑i,‖polynomial (χ i) false (scaleTest (fun z : ℝ=>(annulus z:ℂ)) j)
          (Real.exp x) 0 (-2*Real.pi*v)*
          polynomial (χ i) false (scaleTest Wshort k) (Z^bshort) 0 (omega i)*P i‖^2)
          ≤E*(1+‖v‖)^(2*J)) →
      (∑i,‖polynomial (χ i) false (G i) (Z^along) 0 0*
        polynomial (χ i) false Wshort (Z^bshort) 0 (omega i)*P i‖^2)≤
        C*Rcap^epsilon*S^2*(1+2*(max 0 (M-along+xi)*Real.log Z))*E+
        D*Rcap^(2*epsilon)*S^2*Z^(-2*saving)*
          (∑i,‖polynomial (χ i) false Wshort (Z^bshort) 0 (omega i)*P i‖^2) := by
  obtain ⟨H,C,hC,hr⟩ := actual_natural_retained_energy epsilon Cscale xi hepsilon hscale hxi B J hB
  obtain ⟨H',D,hD,ho⟩ := actual_original_energy_to_retained (xi/2) saving L Cscale epsilon
    (by positivity) hscale hepsilon
  refine ⟨H∪H',2*C,D,by positivity,hD,?_⟩
  filter_upwards [hr] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro ι _ G χ P omega Wshort c d M along bshort E S Rcap hχ hd hshort hshortsmooth
    hML hmod hE hS hGS hRcap hcap henergy
  have hz : 0<Z := by linarith [hZ.1]
  have hG1 (i:ι) :=
    Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_left : H⊆H∪H')) (G i) |>.trans <| hGS i
  have hG2 (i:ι) :=
    Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_right : H'⊆H∪H')) (G i) |>.trans <| hGS i
  obtain ⟨ψ,hψ,horiginal⟩ := ho χ hχ
  let Q (i : ι) := polynomial (χ i) false Wshort (Z^bshort) 0 (omega i)*P i
  have hsource (i : ι) : (χ i |>.modulus.absNorm:ℝ)≤Cscale*Z^L*Z^along := by
    have hh := hmod i |>.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ.1.le hML) hscale.le
    rw [Real.rpow_add hz] at hh
    simpa only [mul_assoc] using hh
  have he := horiginal G (fun _=>Z^along) Q S Z Rcap hS hZ.1.le hRcap
    (fun _=>Real.rpow_pos_of_pos hz _) hG2 hcap hsource
  rw [show xi/2/2=xi/4 by ring] at he
  have hretained := hZ.2 G χ ψ P omega Wshort c d M along bshort S E Rcap
    hd hshort hshortsmooth (fun i=>hψ i |>.2.2) hmod hS hE hG1 hRcap hcap henergy
  dsimp only [Q] at he
  simp only [←mul_assoc] at he
  linarith

end OAI.SevenEighths.CenteredMomentUniformOriginalComparison

namespace OAI.SevenEighths.CenteredMomentUniformRadialComparison
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily HeckeDyadic ConcreteTraceCRT CenteredMomentScaleSupremum
open CenteredMomentSectorLocalization CenteredMomentOriginalRadialComparison
open CenteredMomentRadialPolynomialEnergy

theorem actual_original_radial_comparison (epsilon Cscale xi saving L : ℝ)
     (hepsilon : 0<epsilon) (hscale : 0<Cscale) (hxi : 0<xi)
    (B J : ℕ) (hB : 2≤B) :
    ∃H : Finset (ℕ×ℕ),∃C D : ℝ,0<C ∧ 0<D ∧ ∀ᶠ Z : ℝ in atTop,1<Z ∧
      ∀(G:HeckeO→𝒮ℂ)(χ : HeckeO→Character)(P : HeckeO→ℂ)(omega : HeckeO→ℝ)(keep : HeckeO→Prop)
        (Φ : 𝒮ℂ)(K Pbound : ℝ)(Wshort : ℝ→ℂ)(c d M along bshort E Src Rcap : ℝ),
      0<K → (∀z,0≤(Φ <| ‖eisEmbedding z‖^2/K).re) → (∀z,‖P z‖≤Pbound) →
      (∀z,keep z → (χ z).residue≠1) →
      0≤d → Function.support Wshort⊆Set.Icc c d → ContDiff ℝ ∞ Wshort →
      M≤L+along → (∀z,keep z → ((χ z).modulus.absNorm:ℝ)≤Cscale*Z^M) →
      0≤E → 0<Src → (∀z,keep z → H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G z)≤Src) → 1≤Rcap →
      (∀z,keep z → ((χ z).modulus.absNorm:ℝ)≤Rcap) →
      (∀v : ℝ,∀j k : Fin 2,∀x∈Set.Icc 0 <| max 0 (M-along+xi)*Real.log Z,
        radialEnergy (fun z=>polynomial (χ z) false (scaleTest (fun y : ℝ=>(annulus y:ℂ)) j)
          (Real.exp x) 0 (-2*Real.pi*v)*
          polynomial (χ z) false (scaleTest Wshort k) (Z^bshort) 0 (omega z)*P z) keep Φ K
          ≤E*(1+‖v‖)^(2*J)) →
      radialEnergy (fun z=>polynomial (χ z) false (G z) (Z^along) 0 0*
        polynomial (χ z) false Wshort (Z^bshort) 0 (omega z)*P z) keep Φ K≤
        C*Rcap^epsilon*Src^2*(1+2*(max 0 (M-along+xi)*Real.log Z))*E+
        D*Rcap^(2*epsilon)*Src^2*Z^(-2*saving)*
          radialEnergy (fun z=>polynomial (χ z) false Wshort (Z^bshort) 0 (omega z)*P z) keep Φ K := by
  obtain ⟨H,C,D,hC,hD,h⟩:=CenteredMomentUniformOriginalComparison.actual_original_comparison
    epsilon Cscale xi saving L hepsilon hscale hxi B J hB
  refine ⟨H,C,D,hC,hD,?_⟩
  filter_upwards [h] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro G χ P omega keep Φ K Pbound Wshort c d M along bshort E Src Rcap hK hΦ hP hχ
    hd hshort hshortsmooth hML hmod hE hSrc hGS hRcap hcap henergy
  have hz : 0<Z:=by linarith [hZ.1]
  have hshortsum:=single_radial_summable χ P omega Wshort c d (Z^bshort) Pbound hd
    (Real.rpow_pos_of_pos hz _) hshort hP keep Φ K hK
  unfold radialEnergy
  apply Real.tsum_le_of_sum_le fun z=>by split_ifs;exact mul_nonneg (sq_nonneg _) <| hΦ z;exact le_rfl
  intro rows
  let S:=rows.filter keep
  let weightedP (z : ↥S) : ℂ:=P z*(Real.sqrt ((Φ (‖eisEmbedding z‖^2/K)).re):ℂ)
  have hmem (z : ↥S) : keep (z:HeckeO):=(Finset.mem_filter.mp z.property).2
  have hh:=hZ.2 (fun z:↥S=>G z) (fun z:↥S=>χ z) weightedP (fun z=>omega z)
    Wshort c d M along bshort E Src Rcap (fun z=>hχ z <| hmem z) hd hshort hshortsmooth
    hML (fun z=>hmod z <| hmem z) hE hSrc (fun z=>hGS z <| hmem z) hRcap
    (fun z=>hcap z <| hmem z) ?_
  · simp only [weightedP,←mul_assoc] at hh
    rw [finite_weighted rows keep (fun z=>polynomial (χ z) false (G z) (Z^along) 0 0*polynomial (χ z) false Wshort (Z^bshort) 0 (omega z)*P z) Φ K hΦ,
      finite_weighted rows keep (fun z=>polynomial (χ z) false Wshort (Z^bshort) 0 (omega z)*P z) Φ K hΦ] at hh
    apply hh.trans
    apply add_le_add
    · apply le_of_eq;ring
    apply mul_le_mul_of_nonneg_left _ <| by positivity
    exact hshortsum.sum_le_tsum rows fun z _=>by split_ifs;exact mul_nonneg (sq_nonneg _) <| hΦ z;exact le_rfl
  · intro v j k x hx
    have hschild:=pair_radial_summable χ P (fun _=>-2*Real.pi*v) omega
      (scaleTest (fun y:ℝ=>(annulus y:ℂ)) j) (scaleTest Wshort k)
      (1/4) 1 c d (Real.exp x) (Z^bshort) Pbound (by norm_num) hd
      (Real.exp_pos _) (Real.rpow_pos_of_pos hz _)
      (scaleTest_support _ _ _ CenteredMomentOneReflectionScaleEnergy.annulus_complex_support j)
      (scaleTest_support _ _ _ hshort k) hP keep Φ K hK
    simp only [weightedP,←mul_assoc]
    rw [finite_weighted rows keep (fun z=>polynomial (χ z) false (scaleTest (fun y:ℝ=>(annulus y:ℂ)) j) (Real.exp x) 0 (-2*Real.pi*v)*polynomial (χ z) false (scaleTest Wshort k) (Z^bshort) 0 (omega z)*P z) Φ K hΦ]
    exact (hschild.sum_le_tsum rows (fun z _=>by split_ifs;exact mul_nonneg (sq_nonneg _) <| hΦ z;exact le_rfl)).trans
      <| henergy v j k x hx

end OAI.SevenEighths.CenteredMomentUniformRadialComparison

namespace OAI.SevenEighths.CenteredMomentCommonMaskRadialEnergy
open scoped Classical SchwartzMap
open HeckeFamily HeckeDyadic ConcreteTraceCRT CenteredMomentCommonMaskExpansion
open CenteredMomentCommonMaskEnergy CenteredMomentOriginalRadialComparison
open CenteredMomentRadialPolynomialEnergy CenteredMomentUniformReflectionProfile

lemma naturalSlot_bounded (pool : HeckeIdeals) (β : HeckeIdeal→ℂ) (P : ℝ) :
    ∃B : ℝ,0≤B ∧ ∀χ : Character,‖naturalSlot χ pool β P‖≤B := by
  refine ⟨‖(Real.sqrt P:ℂ)⁻¹‖*∑I∈pool,‖β I‖,by positivity,?_⟩
  intro χ
  unfold naturalSlot
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ <| norm_nonneg _
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro I hI
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| idealCoeff_norm_le_one χ I

lemma slots_bounded {α : Type*} (F : Finset α) (pool : α→HeckeIdeals)
    (β : α→HeckeIdeal→ℂ) (P : α→ℝ) :
    ∃B : ℝ,0≤B ∧ ∀χ : Character,‖∏j∈F,naturalSlot χ (pool j) (β j) (P j)‖≤B := by
  choose B hB hb using fun j=>naturalSlot_bounded (pool j) (β j) <| P j
  refine ⟨∏j∈F,B j,Finset.prod_nonneg fun j _=>hB j,?_⟩
  intro χ
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun j _=>norm_nonneg _) fun j _=>hb j χ

theorem actual_radial_shared_energy {α : Type*} [DecidableEq α]
    (F : Finset α) (b M : α→ℝ) (hM : ∀j∈F,0≤M j) (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(R : HeckeIdeals)(hR : ∀I∈R,Prime I)
      (χ : HeckeO→Character)(W₁ W₂ : 𝒮ℂ)(X₁ X₂ a₁ b₁ a₂ b₂ : ℝ)
      (pool : α→HeckeIdeals)(β : α→HeckeIdeal→ℂ)(P : α→ℝ)
      (keep : HeckeO→Prop)(Φ : 𝒮ℂ)(K E : ℝ),
      0<X₁ → 0<X₂ → 0≤b₁ → 0≤b₂ →
      Function.support (W₁:ℝ→ℂ)⊆Set.Icc a₁ b₁ →
      Function.support (W₂:ℝ→ℂ)⊆Set.Icc a₂ b₂ →
      (∀j∈F,∀I∈pool j,Prime I) → (∀j∈F,0<P j) →
      (∀j∈F,∀I∈pool j,‖β j I‖≤M j) →
      (∀j∈F,∀I∈pool j,β j I≠0 → 𝒩 I≤b j*P j) →
      0<K → (∀z,0≤(Φ <| ‖eisEmbedding z‖^2/K).re) → 0≤E →
      (∀D₁∈R.powerset,∀D₂∈R.powerset,∀J∈F.powerset,
        radialEnergy (fun z=>polynomial (χ z) false W₁
          (X₁/𝒩 (∏I∈D₁,I)) 0 0 *
          polynomial (χ z) false W₂ (X₂/𝒩 (∏I∈D₂,I)) 0 0 *
          ∏j∈F\J,naturalSlot (χ z) (pool j) (β j) (P j)) keep Φ K≤E) →
      radialEnergy (fun z=>polynomial ((χ z).excludePrimes R hR) false W₁ X₁ 0 0 *
        polynomial ((χ z).excludePrimes R hR) false W₂ X₂ 0 0 *
        ∏j∈F,naturalSlot ((χ z).excludePrimes R hR) (pool j) (β j) (P j)) keep Φ K≤
        C*𝒩 (∏I∈R,I)^ε*E := by
  obtain ⟨C,hC,he⟩:=actual_shared_energy F b M hM ε hε
  refine ⟨C,hC,?_⟩
  intro R hR χ W₁ W₂ X₁ X₂ a₁ b₁ a₂ b₂ pool β P keep Φ K E
    hX₁ hX₂ hb₁ hb₂ hs₁ hs₂ hp hP hβ hs hK hΦ hE hchild
  unfold radialEnergy
  apply Real.tsum_le_of_sum_le fun z=>by split_ifs;exact mul_nonneg (sq_nonneg _) <| hΦ z;exact le_rfl
  intro rows
  let S:=rows.filter keep
  let q (z : ↥S) : ℂ:=(Real.sqrt ((Φ (‖eisEmbedding z‖^2/K)).re):ℂ)
  have hh:=he R hR (fun z:↥S=>χ z) (fun z=>q z • W₁) (fun _=>W₂)
    (fun _=>X₁) (fun _=>X₂) (fun _=>pool) (fun _=>β) (fun _=>P)
    (fun _=>hX₁) (fun _=>hX₂) (fun _=>hp) (fun _=>hP)
    (fun _=>hβ) (fun _=>hs) E hE ?_
  · have hid (χ₀ : Character) (z : ↥S) (X : ℝ) :
        polynomial χ₀ false (q z • W₁ : 𝒮ℂ) X 0 0=q z*polynomial χ₀ false W₁ X 0 0 := polynomial_const_mul χ₀ W₁ X 0 0 <| q z
    simp_rw [hid] at hh
    have halg (z : ↥S) (u v w : ℂ) : q z*u*v*w=(u*v*w)*q z := by ring
    simp_rw [halg] at hh
    exact (finite_weighted rows keep _ Φ K hΦ).symm.trans_le hh
  · intro D₁ hD₁ D₂ hD₂ J hJ
    have hn (D : HeckeIdeals) (hD : D∈R.powerset) :
        0<𝒩 (∏I∈D,I) := by
      apply Nat.cast_pos.mpr
      exact Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
        <| Finset.prod_ne_zero_iff.mpr fun I hI=>(hR I (Finset.mem_powerset.mp hD hI)).ne_zero
    obtain ⟨PB,hPB,hbound⟩:=slots_bounded (F\J) pool β P
    have hsum:=pair_radial_summable χ
      (fun z=>∏j∈F\J,naturalSlot (χ z) (pool j) (β j) (P j))
      (fun _=>0) (fun _=>0) W₁ W₂ a₁ b₁ a₂ b₂
      (X₁/𝒩 (∏I∈D₁,I)) (X₂/𝒩 (∏I∈D₂,I)) PB
      hb₁ hb₂ (div_pos hX₁ <| hn D₁ hD₁) (div_pos hX₂ <| hn D₂ hD₂) hs₁ hs₂
      (fun z=>hbound <| χ z) keep Φ K hK
    have hid (χ₀ : Character) (z : ↥S) (X : ℝ) :
        polynomial χ₀ false (q z • W₁ : 𝒮ℂ) X 0 0=q z*polynomial χ₀ false W₁ X 0 0 :=
      polynomial_const_mul χ₀ W₁ X 0 0 <| q z
    simp_rw [hid]
    have halg (z : ↥S) (u v w : ℂ) : q z*u*v*w=(u*v*w)*q z := by ring
    simp_rw [halg]
    dsimp only [q]
    rw [finite_weighted rows keep (fun z=>polynomial (χ z) false W₁
      (X₁/𝒩 (∏I∈D₁,I)) 0 0 *
      polynomial (χ z) false W₂ (X₂/𝒩 (∏I∈D₂,I)) 0 0 *
      ∏j∈F\J,naturalSlot (χ z) (pool j) (β j) (P j)) Φ K hΦ]
    exact (hsum.sum_le_tsum rows (fun z _=>by split_ifs;exact mul_nonneg (sq_nonneg _) <| hΦ z;exact le_rfl)).trans
      <| hchild D₁ hD₁ D₂ hD₂ J hJ

end OAI.SevenEighths.CenteredMomentCommonMaskRadialEnergy
