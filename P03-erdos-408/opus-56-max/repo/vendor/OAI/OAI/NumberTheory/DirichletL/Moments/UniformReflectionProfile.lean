module

public import OAI.NumberTheory.DirichletL.Moments.OneReflectionEnergy
public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryUniformTests

public section

namespace OAI

open MeasureTheory

open scoped SchwartzMap ComplexConjugate

namespace SevenEighths.CenteredMomentUniformReflectionProfile

open HeckeFamily FourierBridge EisensteinSchwartzPoisson CenteredMomentReflectedProfileMeasure CenteredMomentReflectedPairEnergy CenteredMomentReflectedUniformPair CenteredMomentOneReflectionEnergy

theorem actual_inverse_uniform (V) (M) (hM : 0≤M)
    (hV : ∀y,V y≠0 → |y|≤M) (hreal : ∀y,conj (V y)=V y) (A J) :
    ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀{ι : Type} [Fintype ι],
      ∀(G : ι→𝓢(ℝ,ℂ))(χ : ι→Character)(P : ι→ℂ)(s X : ι→ℝ),
      (∀i,0<s i) → (∀i,0<X i) → ∀D E : ℝ,0<D → 0≤E →
      (∀i,H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤D) →
      (∀v, ∑i,‖HeckeDyadic.polynomial (χ i) false (logWindow V) (X i) 0 (-2*Real.pi*v)*P i‖^2
        ≤E*((1+‖v‖)^J)^2) →
      ∑i,‖HeckeDyadic.polynomial (χ i).inverse false
        (fun x=>logWindow V x* (1+s i)^A *paperRadialFourier (G i) (s i*x))
          (X i) 0 0*P i‖^2 ≤C*D^2*E := by
  obtain ⟨H,C,hC,hbound⟩ := show ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀{ι : Type} [Fintype ι], ∀(G : ι→𝓢(ℝ,ℂ))(χ : ι→Character)(P : ι→ℂ)(s X : ι→ℝ), (∀i,0<s i) → (∀i,0<X i) → ∀D E : ℝ,0<D → 0≤E → (∀i,H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤D) → (∀v, ∑i,‖HeckeDyadic.polynomial (χ i) false (logWindow V) (X i) 0 (2*Real.pi*v)*P i‖^2 ≤E*((1+‖v‖)^J)^2) → ∑i,‖HeckeDyadic.polynomial (χ i) false (fun x=>logWindow V x*((1+s i)^A:ℂ)*paperRadialFourier (G i) (s i*x)) (X i) 0 0*P i‖^2 ≤C*D^2*E by
      obtain ⟨H,K,hK,hb⟩ := show ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀G : 𝓢(ℝ,ℂ),∀D : ℝ,0<D → H.sup (schwartzSeminormFamily ℝ ℝ ℂ) G≤D → ∀s : ℝ,0<s → ∃density : 𝓢(ℝ,ℂ), (∀y : ℝ,V y*paperRadialFourier G (s*Real.exp y)= ∫v : ℝ, V y*logPhase v y *density v) ∧ Integrable (fun v : ℝ=>(1+‖v‖)^(J+2)*‖density v‖) ∧ (1+s)^A* ∫v : ℝ,(1+‖v‖)^(J+2)*‖density v‖ ≤C*D ∧ ∀v : ℝ,(1+s)^A*(1+‖v‖)^(J+2)*‖density v‖≤C*D by
          obtain ⟨C,hC,hsep⟩ := LocalLogFourier.coupled_positive_log_separation_linear_constant
            (fun _ : Unit=>V) (fun _=>1) (fun _=>M) (fun _=>hM) (fun _=>hV) A (J+2)
          obtain ⟨H,K,hK,hEuler⟩ := paperRadialFourier_euler_source_weighted_bound
            A (J+2 +(volume : Measure ℝ).integrablePower)
          refine ⟨H,(C+1)*K,by positivity,?_⟩
          intro G D hD hGD s hs
          obtain ⟨density,hid,hi,hm,hp⟩ := hsep _
            (paperRadialFourier_contDiffOn G) _ (by positivity)
            (fun j hj x hx=>(hEuler G j hj x hx.le).trans
              (mul_le_mul_of_nonneg_left hGD hK.le)) s hs
          have hconst : C*(K*D)≤ (C+1)*K *D := by nlinarith
          exact ⟨density, fun y=>by simpa using hid (fun _ : Unit=>y),hi,
            hm.trans hconst,fun v=>(hp v).trans hconst⟩
      refine ⟨H,(K*Real.pi)^2,by positivity,?_⟩
      intro ι _ G χ P s X hs hX D E hD hE hGD henergy
      choose d hid hi hm hp using fun i=>hb (G i) D hD (hGD i) _ (hs i)
      let e (i : ι) : ℂ := (1+s i)^A
      let F (i : ι) (x : ℝ) := e i*paperRadialFourier (G i) x
      let φ (i : ι) (v : ℝ) := HeckeDyadic.polynomial (χ i) false (logWindow V) (X i) 0 (2*Real.pi*v)*P i
      have hsep (i : ι) (y : ℝ) : V y*F i (s i*Real.exp y)=
          ∫v : ℝ, V y*logPhase v y *(e i • d i) v := by
        simp only [smul_apply,smul_eq_mul]
        rw [show (fun v=> V y*logPhase v y *(e i*d i v))= fun v=>e i*(V y*logPhase v y *d i v) by grind,integral_const_mul,←hid i y]
        ring
      have hsource (i : ι) : HeckeDyadic.polynomial (χ i) false
          (fun x=>logWindow V x* (1+s i)^A *paperRadialFourier (G i) (s i*x))
            (X i) 0 0*P i=∫v : ℝ,(e i • d i) v*φ i v := by
        rw [show (fun x=>logWindow V x* (1+s i)^A *paperRadialFourier (G i) (s i*x))= fun x=>logWindow V x*F i (s i*x) by grind,plain_annular_separation V (F i) M (s i) (X i) (hX i) hV (e i • d i) (hsep i),
          ←integral_mul_const]
        grind
      have hint (i : ι) : Integrable (fun v=>(e i • d i) v*φ i v) := by
        have hh := (plain_density_integrable V M (X i) (hX i) hV (χ i) (e i • d i)).mul_const (P i)
        grind
      have hpoint (i : ι) : ∀v,‖(e i • d i) v‖≤envelope (K*D) J v := by
        have hh := normalized_density_bound A 0 J (s i) 0 (K*D) (hs i) (d i)
          (by grind)
        simpa [heightScale,e] using hh
      have hh := row_density_energy (fun i=>(e i • d i:𝓢(ℝ,ℂ))) φ (envelope (K*D) J)
        (fun v=>(1+‖v‖)^J) (by
            intro v
            unfold envelope
            positivity)
        (by intro v;positivity) hpoint hint (by
            simp_rw [envelope_weight,div_eq_mul_inv]
            exact integrable_inv_one_add_sq.const_mul (K*D)) E hE henergy
      rw [envelope_integral] at hh
      grind
  refine ⟨H,C,hC,?_⟩
  intro ι _ G χ P s X hs hX D E hD hE hGD henergy
  apply hbound G (fun i=>(χ i).inverse) P s X hs hX D E hD hE hGD
  intro v
  have he (i : ι) :
      ‖HeckeDyadic.polynomial (χ i).inverse false (logWindow V) (X i) 0 (2*Real.pi*v)*P i‖=
      ‖HeckeDyadic.polynomial (χ i) false (logWindow V) (X i) 0 (-2*Real.pi*v)*P i‖ := by
    rw [show HeckeDyadic.polynomial (χ i).inverse false (logWindow V) (X i) 0 (2*Real.pi*v)= conj (HeckeDyadic.polynomial (χ i) false (logWindow V) (X i) 0 (-2*Real.pi*v)) by
        have hX := (hX i)
        have hr (x : ℝ) : conj (logWindow V x)=logWindow V x := by
          unfold logWindow
          grind
        rw [CenteredMomentTwistedReflection.polynomial_twisted_source (χ i).inverse _ (X i) v hX,
          polynomial_inverse_plain (χ i) _ (X i) hX,show (fun x=>conj (CompletedHeight.normTwistedSource (logWindow V) v x))= CompletedHeight.normTwistedSource (logWindow V) (-v) by
              funext x
              simp only [CompletedHeight.normTwistedSource,map_mul,hr]
              exact congrArg (fun z=>z*logWindow V x) (SecondPassIntegration.logPhase_conjugate v _),
          ←CenteredMomentTwistedReflection.polynomial_twisted_source (χ i) _ (X i) (-v) hX]
        congr 2
        ring,norm_mul,
      Complex.norm_conj,←norm_mul]
  grind

lemma polynomial_const_mul (χ) (W) (X σ omega) (c) :
    HeckeDyadic.polynomial χ false (fun x=>c*W x) X σ omega=
      c*HeckeDyadic.polynomial χ false W X σ omega := by
  unfold HeckeDyadic.polynomial
  rw [show HeckeDyadic.summand χ false (fun x=>c*W x) X σ omega = fun I=>c*HeckeDyadic.summand χ false W X σ omega I by
      funext I
      unfold HeckeDyadic.summand
      ring,tsum_mul_left]
  ring
