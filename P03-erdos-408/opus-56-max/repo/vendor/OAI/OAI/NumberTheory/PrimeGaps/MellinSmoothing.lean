module

public import OAI.NumberTheory.PrimeGaps.RieszBounds
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace OAI.LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1- t)

lemma hasMellin_rieszKernel {s } (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2, show (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t- (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel by
      ext t
      by_cases ht : t∈Ioc 0 1 <;> simp [rieszKernel,ht]] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  grind

section
variable {x : ℝ} (hx : 0<x)
include hx

lemma rieszKernel_eq_max : rieszKernel x= max (1-x) 0 := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]

lemma rieszKernel_continuousAt : ContinuousAt rieszKernel x := (show ContinuousAt (fun x => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr (show rieszKernel =ᶠ[𝓝 x] fun x => (max (1-x) 0:ℝ) by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact rieszKernel_eq_max hy).symm

end

lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have hai : |s.im|≤‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im|≤‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le (hs.trans (Complex.re_le_norm s)) (by
      have h := Complex.re_le_norm (s+1)
      simp at h
      linarith)
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

lemma rieszDenominator_verticalIntegrable {σ } (hσ : 1≤σ) :
    VerticalIntegrable (fun s => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    grind
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
    Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)

lemma primitive_logRiesz_bound (n) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
          D*(q +2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := show ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 → ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) by
      let ε : ℝ := 1/(4*(n+1:ℕ))
      have hε : 0 < ε := by positivity
      have hε1 : ε ≤ 1 := by
        dsimp [ε]
        apply (div_le_one (by positivity)).mpr
        grind
      obtain ⟨c,hc,hl⟩ := show ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 → c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ by
          obtain ⟨K,hK,hg⟩ := character_line_bounds (by linarith) (by linarith : ε/6≤1/2)
          obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith) (by linarith : ε/3≤1)
          have hK0 : 0<K := by linarith
          refine ⟨c/(4*K^2),by positivity,?_⟩
          intro q _ χ hχp hχ σ t hσ hσ2
          let X : ℝ := ((q:ℝ)+2)*(|t|+2)
          let P : ℝ := X^(ε/3)
          have hX : 1≤X := by dsimp [X]; nlinarith [abs_nonneg t]
          have hX0 : 0<X := by linarith
          have he : 2*(ε/6)=ε/3 := by ring
          have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
            have hh := hl q χ hχp hχ t
            change c*X^(-(ε/3))≤_ at hh
            change c/X^(ε/3)≤_
            simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
          have hb := nonprincipal_strip_lower_aux hχ hc hK (Real.one_le_rpow hX (by positivity)) (δ:=σ-1) (by linarith) (by linarith)
            (fun ψ s hs hn => by grind)
            (fun s hs hn => by grind) hl'
          have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; simp
          rw [hP3, show 1+(σ-1:ℝ)+I*t=σ+I*t by
              push_cast
              ring] at hb
          change c/(4*K^2) *X^(-ε)≤_
          simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb
      obtain ⟨K₀,hK₀,hb⟩ := LFunction_deriv_norm_small_power (by linarith) (by linarith : ε/2 ≤ 1/2)
      let K := K₀*3^ε
      have hK : 0 < K := by positivity
      let d := min (min (1/4) (ε/4)) (c/(2*K))
      have hd : 0 < d := by positivity
      have hd1 : d ≤ 1/4 := by grind
      have hKd : K*d ≤ c/2 := by
        have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
        change d ≤ c/(2*K) at h
        have hh := mul_le_mul_of_nonneg_left h hK.le
        have he : K*(c/(2*K))=c/2 := by field_simp
        grind
      let D := n.factorial*(32*K/c)/d^n
      have hD : 0 < D := by positivity
      refine ⟨D,hD,?_⟩
      intro q _ χ hχp hχ σ t hσ hσ2
      let X : ℝ := ((q:ℝ)+2)*(|t|+2)
      let P : ℝ := X^ε
      have hX : 1 ≤ X := by dsimp [X]; nlinarith [abs_nonneg t]
      have hX0 : 0 < X := by linarith
      have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
      have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
        (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) (by
            intro w hw
            obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 (show d ≤ ε/4 by grind) hw
            have h := hb q χ hχ w (by linarith)
            rw [show 2*(ε/2)=ε by ring] at h
            calc
              _ ≤ _ := h
              _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (show ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X by
                  dsimp [X]
                  nlinarith) hε.le) hK₀.le
              _ = K*1*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; ring) (show c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ by
                  have h := hl q χ hχp hχ σ t hσ hσ2
                  change c*X^(-ε) ≤ _ at h
                  simpa only [mul_one,Real.rpow_neg hX0.le,div_eq_mul_inv] using h)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        zero_mul,one_mul,zero_add] at hh
      change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
      rw [show P^(2*n+2)=X^(1/2:ℝ) by
          dsimp [P]
          rw [←Real.rpow_mul_natCast hX0.le,show ε*(2*n+2:ℕ)=1/2 by
              dsimp [ε]
              push_cast
              field_simp
              ring]] at hh
      apply hh.trans_eq
      dsimp [X]
      rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
      have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
        rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
        norm_num
      field_simp
      omega
  obtain ⟨D₁,hD₁,h₁⟩ := show ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 → ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*(|t|+2)^(-(3/2:ℝ)) by
      let ε : ℝ := 1/(4*(n+1:ℕ))
      have hε : 0 < ε := by positivity
      have hε1 : ε ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        grind
      obtain ⟨c,hc,hl⟩ := show ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 → c*(|t|+2)/ (|t|+2)^ε ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ by
          obtain ⟨c₀,hc₀,hl⟩ := show ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| → c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ by
              obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith) (by linarith : ε/6≤1/2)
              obtain ⟨c,hc,hl⟩ := show ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| → c*(|t|+2)^(-(ε / 3)) ≤ ‖riemannZeta (1+I*t)‖ by
                  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith) (by linarith : ε / 3 /14 ≤ 1/2)
                  have hK0 : 0 < K := by linarith
                  refine ⟨1/(512*K^7),by positivity,?_⟩
                  intro t ht
                  let P : ℝ := (|t|+2)^(ε / 3 /7)
                  have hP : 1 ≤ P := Real.one_le_rpow (by linarith) (by positivity)
                  have he : 2*(ε / 3 /14)= ε / 3 /7 := by ring
                  have hh := show 1/(512*K^7) /P^7 ≤ ‖riemannZeta (1+I*t)‖ by
                      have hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) → ‖characterRegular ψ s‖ ≤ K*P := (fun ψ s hs hn => by grind)
                      have hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P := (fun s hs him hn => by grind)
                      have hK0 : 0 < K := by linarith
                      have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
                      convert show 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ by
                          apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
                          intro δ hδ hδ1
                          have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
                            simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith)
                          have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith)
                          have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
                            have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
                              simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
                            have hreg := hr 1 (1+δ) (by simp; linarith) hn
                            have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
                              (s:=1+δ) (by simp; linarith)
                            have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
                            rw [hden] at hp
                            apply (hp.trans (add_le_add hreg le_rfl)).trans
                            apply (le_div_iff₀ hδ).mpr
                            have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
                            field_simp
                            nlinarith
                          have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+ K*P *δ := by
                            have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
                              apply differentiableAt_riemannZeta
                              intro hs
                              simp [hs] at him
                              grind
                            have hl := horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
                              (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
                            rw [show ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]] at hl
                            have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
                            rw [sub_add_cancel] at hh
                            linarith
                          have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
                            have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
                              (s:=1+δ+2*I*t) (by simp; linarith)
                            rw [DirichletCharacter.LFunction_modOne_eq] at hp
                            have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) (by
                                simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
                                  line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by simp))
                            have hfrac : 1/‖1+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ (by
                                have hb := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
                                simp [abs_mul] at hb
                                linarith) (norm_nonneg _)
                            linarith
                          have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
                          simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
                          have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
                            simpa  using hL0
                          exact hprod.trans (by gcongr) using 1
                      field_simp
                      ring
                  have hP7 : P^7=(|t|+2)^(ε / 3) := by
                    rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ |t|+2)]
                    congr 1
                    norm_num
                  rw [hP7] at hh
                  simpa only [Real.rpow_neg (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh
              have hK0 : 0<K := by linarith
              refine ⟨c/(4*K^2),by positivity,?_⟩
              intro σ t hσ hσ2 ht
              let X : ℝ := (|t|+2)
              let P : ℝ := X^(ε/3)
              have hX0 : 0<X := by linarith
              have he : 2*(ε/6)=ε/3 := by ring
              have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
                have hh := hl t ht
                change c*X^(-(ε/3))≤_ at hh
                change c/X^(ε/3)≤_
                simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
              have hb := zeta_high_strip_lower_aux ht hc hK (Real.one_le_rpow (by linarith) (by positivity)) (δ:=σ-1) (by linarith) (by linarith)
                (fun ψ s hs hn => by grind)
                (fun s hs him hn => by grind) hl'
              have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; simp
              rw [hP3, show 1+(σ-1:ℝ)+I*t=σ+I*t by
                  push_cast
                  ring] at hb
              change c/(4*K^2) *X^(-ε)≤_
              simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb
          let F := poleRemovedL (1:DirichletCharacter ℂ 1)
          let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' Set.Icc 1 2 ×ˢ Set.Icc (-1) 1
          have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
          have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
            constructor
            · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
              simpa [abs_le,and_assoc] using And.intro hu hv
            · rintro ⟨h₁,h₂,h₃⟩
              refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
              simpa only [mul_comm] using Complex.re_add_im z
          obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (show ContinuousOn (fun z => (F z)⁻¹) S by
              intro z hz
              exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
                (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt)
          let D := max M 1
          let c := min (c₀/3) (1/(3*D))
          refine ⟨c,by positivity,?_⟩
          intro σ t hσ hσ2
          let z : ℂ := σ+I*t
          have hz : 1 ≤ z.re := by simpa [z] using hσ
          by_cases ht : 1 ≤ |t|
          · have hlow := hl σ t hσ hσ2 ht
            rw [Real.rpow_neg (by positivity),←div_eq_mul_inv] at hlow
            change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
            rw [show F z=(z-1)*riemannZeta z by
                simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne (show z≠1 by
                    intro hh
                    have hi := congrArg Complex.im hh
                    simp [z] at hi
                    grind),
                  DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq],norm_mul]
            calc
              _ ≤ _ := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
              _ = (|t|+2)/3 *(c₀/(|t|+2)^ε) := by ring
              _ ≤ _ := mul_le_mul (show (|t|+2)/3 ≤ ‖z-1‖ by
                  have hi := Complex.abs_im_le_norm (z-1)
                  simp [z] at hi
                  linarith) hlow (by positivity) (norm_nonneg _)
          · have hb := (hM z ((hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using le_of_not_ge ht⟩)).trans (le_max_left M 1)
            rw [norm_inv,inv_eq_one_div] at hb
            apply le_trans ?_ (show 1/D ≤ ‖F z‖ by
                apply (div_le_iff₀ (by positivity)).mpr
                nlinarith [(div_le_iff₀ (norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz))).mp hb])
            calc
              _ ≤ _ := div_le_self (by positivity) (Real.one_le_rpow (by grind) hε.le)
              _ ≤ 1/(3*D) *3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
              _ = 1/D := by ring
      obtain ⟨K₀,hK₀,hb⟩ := show ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re → ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε by
          obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith) (by linarith : ε/2 ≤ 1/2)
          have hK0 : 0 < K := by linarith
          refine ⟨K,hK0,?_⟩
          intro s hs
          obtain ⟨hl,hd⟩ := hb s (by linarith)
          rw [show 2*(ε/2)=ε by ring] at hl hd
          rw [show deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s by
              have hs : 0 < s.re := (by linarith)
              rw [(show poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] fun z => (z-1)*zetaRegular z+1 by
                  filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
                  simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz).deriv_eq]
              simpa  using ((((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1).deriv]
          have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
          calc
            _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
              apply (norm_add_le _ _).trans_eq
              simp
            _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
            _ = _ := by ring
      let K := 3*K₀*3^ε
      have hK : 0 < K := by positivity
      let d := min (min (1/4) (ε/4)) (c/(2*K))
      have hd : 0 < d := by positivity
      have hd1 : d ≤ 1/4 := by grind
      have hKd : K*d ≤ c/2 := by
        have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
        have hh := mul_le_mul_of_nonneg_left h hK.le
        have he : K*(c/(2*K))=c/2 := by field_simp
        grind
      let D := n.factorial*(32*K/c)/d^n
      have hD : 0 < D := by positivity
      refine ⟨D,hD,?_⟩
      intro σ t hσ hσ2
      let X : ℝ := (|t|+2)
      let P : ℝ := X^ε
      have hX : 1 ≤ X := by linarith [abs_nonneg t]
      have hX0 : 0 < X := by linarith
      have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
      have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by grind
      have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
        (fun w _ => (poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) (by
            intro w hw
            obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 (show d ≤ ε/4 by grind) hw
            calc
              _ ≤ _ := hb w hre
              _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
              _ = K*(|t|+2)*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; ring) hlow
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        zero_mul,one_mul,zero_add] at hh
      change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
      rw [show P^(2*n+2)=X^(1/2:ℝ) by
          dsimp [P]
          rw [←Real.rpow_mul_natCast hX0.le,show ε*(2*n+2:ℕ)=1/2 by
              dsimp [ε]
              push_cast
              field_simp
              ring]] at hh
      apply hh.trans_eq
      dsimp [X]
      rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
      have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
        rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
        norm_num
      field_simp
      omega
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    simpa  using mul_le_mul_of_nonneg_right (by
        calc
          D₁ ≤ _ := le_max_right _ _
          _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) (by linarith)) (by positivity)
  · simp only [poleRemovedL,hχ,ite_false]
    apply (h₀ q χ hχp hχ σ t hσ hσ2).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

lemma logRiesz_poleRemoved_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s } (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := (show AnalyticAt ℂ (primeLogDerivativeRegular χ) s by
        have h := (poleRemovedL_differentiable χ).analyticAt s
        exact h.deriv.neg.div h (poleRemovedL_ne_zero χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero (by
        intro h
        simp [h] at hs
        norm_num at hs) (by
        intro h
        have hh := congrArg Complex.re h
        simp at hh
        linarith))

open scoped FourierTransform

section
variable {f : ℂ → ℂ} {z : ℂ}

lemma analyticAt_iteratedDeriv_local (h : AnalyticAt ℂ f z) (n) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma vertical_iteratedDeriv {a }
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) (n) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n * iteratedDeriv n f (z+a*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t := by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv

end

noncomputable def decayMajorant (t : ℝ)  := (1+|t|)^(-(3/2:ℝ))

lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa  using
    integrable_one_add_norm (E:=ℝ) (by norm_num)

section
variable {g : ℝ → ℂ}

section
variable {M : ℝ} (hg : Continuous g) (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t)
include M hg hb

lemma integrable_of_decay_bound : Integrable g := (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma integral_norm_le_of_decay_bound :
    ∫ t, ‖g t‖ ≤ M* ∫ t, decayMajorant t := by
  rw [←integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb

end

lemma fourierInv_decay (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n, Integrable (iteratedDeriv n g)) (n) {M u }
    (hb : ∫ t, ‖iteratedDeriv n g t‖ ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M/|u|^n := by
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u),norm_smul,norm_pow] at hn'
  simp only [Complex.ofReal_neg] at hn'
  rw [show ‖2*Real.pi*I*(-u)‖=2*Real.pi*|u| by simp] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right (show |u|^n ≤ (2*Real.pi*|u|)^n by
      gcongr
      nlinarith) (norm_nonneg (𝓕 g (-u)))]

end

lemma mellinInv_const_mul (σ) (f) (a : ℂ) (x) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,Complex.real_smul,mul_left_comm,integral_const_mul,mul_assoc]

section
variable {σ y : ℝ}

lemma riesz_inverse_integrand_norm (hy : 0<y) (a) (n) (t : ℝ) :
    ‖ y ^(-(σ +t*I))*(LSeries.term a (σ +t*I) n/((σ +t*I)*(σ +t*I+1)))‖=
      y^(-σ)*‖LSeries.term a σ n‖ *‖1/((σ +t*I)*(σ +t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring

lemma mellinInv_LSeries_riesz (hσ : 1≤σ) (hy : 0<y)
    (a) (ha : LSeriesSummable a σ) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel (n *y) := by
  obtain ⟨hi,hs⟩ := show (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))* (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧ Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))* (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) by
      have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
          (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
        have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
          intro hh; have := congrArg Complex.re hh; simp at this; linarith
        have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
          intro hh; have := congrArg Complex.re hh; simp at this; linarith
        apply ((show Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) by fun_prop).const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
        apply Continuous.div _ (by fun_prop) (fun t => mul_ne_zero (hz t) (hz1 t))
        by_cases hn : n=0
        · simpa [hn] using continuous_const
        · simp only [LSeries.term_of_ne_zero hn]
          apply continuous_const.div
          · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
              (.inl (Nat.cast_ne_zero.mpr hn))
          · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
      have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
          (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
        simp_rw [riesz_inverse_integrand_norm hy]
        exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
      refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
      simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
      exact (ha.norm.mul_left (y^(-σ))).mul_right _
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←integral_tsum_of_summable_integral_norm hi hs,←tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [ite_eq_right hn, ← show mellinInv σ (fun s : ℂ => 1/(s*(s+1))) (↑n * y)=rieszKernel (↑n * y) by
      have hx := (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
      have hσ0 : 0<σ := by linarith
      have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
        (hasMellin_rieszKernel (by simpa using hσ0)).2
      rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 (by
          unfold VerticalIntegrable
          simp_rw [hm]
          exact rieszDenominator_verticalIntegrable hσ)
        (rieszKernel_continuousAt hx)]
      simp only [mellinInv,hm]]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm (a n) (1/(2*π):ℝ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast,Complex.cpow_neg]
  ring

end

noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ)  :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n*(1- n / x)

lemma rieszKernel_tsum_eq {x } (hx : 0<x) (a) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel (n *(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := Finset.mem_Ioc.mp hn
    rw [ite_eq_right (by omega),rieszKernel,
      Set.indicator_of_mem (show n*(1/x)∈Ioc 0 1 from ⟨by positivity,by
          rw [mul_one_div]
          exact (div_le_one hx).mpr ((Nat.le_floor_iff hx.le).mp hnx)⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · grind
    rw [ite_eq_right hn0,rieszKernel,
      Set.indicator_of_notMem (fun h => (show ¬n*(1/x)≤1 by
          rw [mul_one_div]
          exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using (by
have hnot : ¬n≤⌊x⌋₊ := by grind
exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h)))))) h.2),mul_zero]

noncomputable def poleRieszKernel (y)  :=
  1/2 *(y ^(-1:ℂ)*rieszKernel y-rieszKernel y)

lemma hasMellin_poleRieszKernel {s } (hs : 1<s.re) :
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))) := by
  have h₀ := hasMellin_rieszKernel (s:=s) (by linarith)
  have h₁ := hasMellin_rieszKernel (s:=s+ -1) (by simp; linarith)
  have hm := mellin_cpow_smul rieszKernel s (-1)
  have hh := hasMellin_sub (MellinConvergent.cpow_smul.mpr h₁.1) h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)) := by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    grind
  rw [he] at hhalf
  change HasMellin (fun t => 1/2 *(t^(-1)*rieszKernel t-rieszKernel t)) s _
  simpa  using hhalf

variable {σ : ℝ}

lemma poleRiesz_verticalIntegrable (hσ : 1<σ) :
    VerticalIntegrable (fun s => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    by fun_prop
  apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using Complex.re_le_norm ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := by linarith
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := by gcongr
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/((σ+t*I)*(σ+t*I+1))))

variable {y : ℝ} (hy : 0<y) {f : ℂ → ℂ}
include hy

lemma mellinInv_integrable
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => y ^(-(σ +t*I))*f (σ +t*I)) := by
  have hc := (show Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) by fun_prop).const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖y^(-(σ+t*I))*f _‖ ≤ y^(-σ)*‖f _‖
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]

lemma mellinInv_add_of_verticalIntegrable {g }
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]
