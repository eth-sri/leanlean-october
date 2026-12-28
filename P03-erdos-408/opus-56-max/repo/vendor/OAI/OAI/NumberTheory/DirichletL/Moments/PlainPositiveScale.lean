module

public import OAI.NumberTheory.DirichletL.Moments.PlainGlobalEnergy

public section

namespace OAI.SevenEighths.CenteredMomentPlainPositiveScale

open HeckeFamily HeckeDyadic CenteredMomentPlainGlobalEnergy CenteredMomentHeckeTwist

theorem global_positive_scale (a b)(ha:0<a):
    ∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧
    ∀W:SchwartzMap ℝ ℂ,Function.support W ⊆Set.Icc a b→
    ∀χ:Character,χ.residue≠1→∀D freq:ℝ,0<D→
      ‖polynomial χ false W D 0 freq‖≤
        C* S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W *
          χ.modulus.absNorm *(3+|freq|)^2 :=by
  obtain ⟨S,C,hC,hg⟩:=show ∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀W:SchwartzMap ℝ ℂ,Function.support (W:ℝ→ℂ)⊆Set.Icc a b→ ∀χ:Character,χ.residue≠1→∀D freq:ℝ,1≤D→ ‖polynomial χ false W D 0 freq‖≤ C* S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * (χ.modulus.absNorm:ℝ)*(3+|freq|)^2 by
      obtain ⟨S,Cm,hCm,hm⟩:=CubicReflectionKernel.mellin_strip_source_bound a b ha (1/2) 2 6
      obtain ⟨Cg,hCg,hg⟩:=original_upper_strip (3/10) (by norm_num)
      let E:=HeckeReciprocalBound.bound 2
      have hE:0≤E:=tsum_nonneg (fun _=>norm_nonneg _)
      let C:ℝ:=Cm*(Cg*(Real.pi+3)+E*Real.pi)/(2*Real.pi)
      have hC:0<C:=by positivity
      refine ⟨S,C,hC,?_⟩
      intro W hWs χ hχ D freq hD
      let Q:ℝ:=χ.modulus.absNorm
      let V:ℝ:=3+|freq|
      let B:ℝ:=S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
      have hQ:1≤Q:=by
        dsimp [Q]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot)
      have hV:1≤V:=by grind
      have hQ0 := zero_le_one.trans hQ
      have hrad: (HeckeDeletionBounds.radical χ.modulus).absNorm ≤Q:=radical_norm_le_modulus χ
      have hrad0:0≤((HeckeDeletionBounds.radical χ.modulus).absNorm:ℝ):=Nat.cast_nonneg _
      have hcost:Q^(3/5:ℝ)*((HeckeDeletionBounds.radical χ.modulus).absNorm:ℝ)^(1/10+ 3/10 :ℝ)≤Q:=by
        calc
          _≤Q^(3/5:ℝ)*Q^(1/10+ 3/10 :ℝ):=mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hrad0 hrad (by norm_num)) (Real.rpow_nonneg hQ0 _)
          _=Q:=by rw [←Real.rpow_add (zero_lt_one.trans_le hQ)]; norm_num
      have hgrowth (x:ℝ)(hx:x∈Set.Icc (1/2) 2)(t:ℝ):
          ‖series χ false (x+t*Complex.I+HeckeDyadic.shift 0 freq)‖≤ Cg*Q*V^2 *(1+|t|)^2:=by
        have hh:=hg χ hχ _ (show -(1/10)≤((x:ℂ)+t*Complex.I+HeckeDyadic.shift 0 freq).re by
            simp [HeckeDyadic.shift]
            grind)
        rw [show ((x:ℂ)+t*Complex.I+HeckeDyadic.shift 0 freq).im=t-freq by simp [HeckeDyadic.shift,sub_eq_add_neg]] at hh
        apply hh.trans
        have hc:=mul_le_mul (mul_le_mul_of_nonneg_left hcost hCg.le)
          (pow_le_pow_left₀ (by positivity) (show 3+|t-freq|≤V*(1+|t|) by
              have hab:=abs_sub t freq
              nlinarith [abs_nonneg t]) 2) (by positivity) (mul_nonneg hCg.le hQ0)
        grind
      have he:E≤E*(Q*V^2):=le_mul_of_one_le_right hE (one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ hV))
      apply (OAI.SevenEighths.CenteredMomentPlainGlobalBound.finite_strip_bound χ hχ W a b ha hWs (W.smooth ⊤) D freq (Cm*B) (Cg*Q*V^2)
            hD (mul_nonneg hCm.le (apply_nonneg _ _)) (by positivity) (hm W hWs) hgrowth).trans
      have hCe: Cm*B*E*Real.pi≤Cm*B*(E*(Q*V^2))*Real.pi:=by gcongr
      calc
        _≤_:=
          mul_le_mul_of_nonneg_left (add_le_add_right hCe _) (by positivity)
        _=_:=by ring
  let S':Finset (ℕ×ℕ):=insert (0,0) S
  let C':ℝ:=C+128*max 0 b
  have hC':0<C':=by positivity
  refine ⟨S',C',hC',?_⟩
  intro W hWs χ hχ D freq hD
  have hsup:S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W≤S'.sup (schwartzSeminormFamily ℝ ℝ ℂ) W:=
    Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_insert _ _)) W
  by_cases hD1:1≤D
  · apply (hg W hWs χ hχ D freq hD1).trans
    gcongr
    grind
  · apply (show ‖polynomial χ false W D 0 freq‖≤ 128*max 0 b * SchwartzMap.seminorm ℝ 0 0 W by
      let B:=SchwartzMap.seminorm ℝ 0 0 W
      rw [←plain_height_norm χ W a b ha hWs (W.smooth ⊤) freq D hD,norm_mul,norm_inv,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply (mul_le_mul_of_nonneg_left (twistedIdealSum_absolute χ W a (max 0 b) B ha (le_max_left _ _) (apply_nonneg _ _) (by grind) (W.smooth ⊤)
            (SchwartzMap.norm_le_seminorm ℝ W) freq D hD) (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans
      have hsq: Real.sqrt D ^2=D:=Real.sq_sqrt hD.le
      have hroot:0<Real.sqrt D:=Real.sqrt_pos.mpr hD
      rw [show (Real.sqrt D)⁻¹*(128*max 0 b*B *D)= 128*max 0 b*B *Real.sqrt D by grind]
      exact mul_le_of_le_one_right (by positivity) (by nlinarith)).trans
    calc
      _≤_:=by
        apply mul_le_mul _ (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ ℝ ℂ) (s:=S') (i:=(0,0)) (x:=W) (Finset.mem_insert_self (0,0) S)) (apply_nonneg _ _) hC'.le
        linarith
      _≤_:=
        le_mul_of_one_le_right (mul_nonneg hC'.le (apply_nonneg _ _)) (one_le_mul_of_one_le_of_one_le (show 1≤(χ.modulus.absNorm:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot)) (show 1≤(3+|freq|)^2 from one_le_pow₀ (by grind)))
      _=_:=by ring
