module

public import OAI.NumberTheory.DirichletL.Descent.FirstHeightBudget
public import OAI.NumberTheory.DirichletL.Descent.FirstLabelCellStep
public import OAI.NumberTheory.DirichletL.Descent.FirstLiveCountBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstSecondHeightCost

open InverseMoment InverseAmbientProfileTower JointLogSeparation InverseMomentFirstOriginalProfile

def firstDegree (degree)  := 2*InverseClippingProfiles.momentOrder (2*degree)

def firstHeight (negative : Bool) (z : Frequency×(Fin 9→ℝ))  :=
  profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 (if negative then 7 else 8)

lemma first_weight_one_le (J) (z : Frequency×(Fin 9→ℝ)) :
    1≤tripleHeight J z.1*coordinateHeight J z.2 := by
  simpa only [ambientWeight,tripleHeight,coordinateHeight] using ambientWeight_one_le J z

def stepBudget (C Cbin Czero Ctail A Z F eta tau pi epschild saving : ℝ)  :=
  Czero*Z^(F+17*eta+tau+pi)+
    C*A*(1+Cbin*Real.log Z)^4*Z^(F+48*eta+tau+pi+epschild)+Ctail*Z^(-saving)

theorem first_source_requested_loss (degree) (C Cbin Czero Ctail ε)
    (hC : 0≤C) (hz : 0≤Czero) (ht : 0≤Ctail) (hε : 0<ε) :
    ∃ Ctotal : ℝ,0<Ctotal ∧ ∀ A Z F eta tau pi epschild saving loss : ℝ,
      0≤A→2≤Z→0≤eta→0≤epschild→
      -saving≤F+48*eta+tau+pi+epschild+ε→
      48*eta+tau+pi+epschild+ε≤loss→
      ∀(negative : Bool)(z : Frequency×(Fin 9→ℝ)),
      Czero*Z^(F+17*eta+tau+pi)+
        C*A*(1+‖firstHeight negative z‖)^ firstDegree degree *(1+Cbin*Real.log Z)^4*
          Z^(F+48*eta+tau+pi+epschild)+Ctail*Z^(-saving)≤
      Ctotal*(1+A)*Z^(F+loss) *
        (tripleHeight (firstDegree degree) z.1*coordinateHeight (firstDegree degree) z.2) := by
  obtain ⟨Ct,hCt,hbudget⟩ := show ∃ Ctotal : ℝ,0<Ctotal ∧ ∀ A Z F eta tau pi epschild saving : ℝ, 0≤A→2≤Z→0≤eta→0≤epschild→ -saving≤F+48*eta+tau+pi+epschild+ε→ ∀(negative : Bool)(z : Frequency×(Fin 9→ℝ)), Czero*Z^(F+17*eta+tau+pi)+ C*A*(1+‖firstHeight negative z‖)^ firstDegree degree *(1+Cbin*Real.log Z)^4* Z^(F+48*eta+tau+pi+epschild)+Ctail*Z^(-saving)≤ Ctotal*(1+A)*Z^(F+48*eta+tau+pi+epschild+ε) * (tripleHeight (firstDegree degree) z.1*coordinateHeight (firstDegree degree) z.2) by
      obtain ⟨Ct,hCt,hbudget⟩ := show ∃ Ctotal : ℝ,0<Ctotal ∧ ∀ A Z F eta tau pi epschild saving : ℝ, 0≤A→2≤Z→0≤eta→0≤epschild→ -saving≤F+48*eta+tau+pi+epschild+ε→ stepBudget C Cbin Czero Ctail A Z F eta tau pi epschild saving≤ Ctotal*(1+A)*Z^(F+48*eta+tau+pi+epschild+ε) by
          obtain ⟨Clog,hlog,hlogs⟩ := show ∃ Clog : ℝ,0<Clog ∧ ∀ Z : ℝ,2≤Z→ (1+Cbin*Real.log Z)^4≤Clog*Z^ε by
              obtain ⟨C,hC,he⟩ := log_eighth_small_power ε hε
              let b := 1+|Cbin|
              refine ⟨b^4*C,mul_pos (pow_pos (by positivity) _) hC,?_⟩
              intro Z hZ
              have hZ1 : 1≤Z := by linarith
              have hl : 0≤Real.log Z := Real.log_nonneg hZ1
              calc
                _ = _ := by grind
                _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (show |1+Cbin*Real.log Z|≤b*(1+Real.log Z) by
                    calc
                      _≤1+|Cbin| *Real.log Z := by simpa [abs_mul,abs_of_nonneg hl] using abs_add_le (1:ℝ) (Cbin*Real.log Z)
                      _≤_ := by grind) 4
                _≤_ := by
                  rw [mul_pow]
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
                _≤_ := mul_le_mul_of_nonneg_left (he Z hZ1) (by positivity)
                _=_ := by ring
          refine ⟨1+Czero+C*Clog+Ctail,by positivity,?_⟩
          intro A Z F eta tau pi epschild saving hA hZ heta hepschild hsaving
          have hZ1 : 1≤Z := by linarith
          have hZ0 : 0<Z := by linarith
          have h0 : Z^(F+17*eta+tau+pi)≤Z^(F+48*eta+tau+pi+epschild+ε) :=
            Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
          have h1 : C*A*(1+Cbin*Real.log Z)^4*Z^(F+48*eta+tau+pi+epschild)≤
              C*A*Clog*Z^(F+48*eta+tau+pi+epschild+ε) := by
            calc
              _≤C*A*(Clog*Z^ε)*Z^(F+48*eta+tau+pi+epschild) := by gcongr;exact hlogs Z hZ
              _=_ := by rw [show C*A*(Clog*Z^ε)*Z^(F+48*eta+tau+pi+epschild)=
                  C*A*Clog*(Z^ε*Z^(F+48*eta+tau+pi+epschild)) by ring,←Real.rpow_add hZ0];ring
          have h2 : Z^(-saving)≤Z^(F+48*eta+tau+pi+epschild+ε) :=
            Real.rpow_le_rpow_of_exponent_le hZ1 hsaving
          unfold stepBudget
          apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 hz) h1)
                (mul_le_mul_of_nonneg_left h2 ht)).trans
          have hpow : 0≤Z^(F+48*eta+tau+pi+epschild+ε) := Real.rpow_nonneg hZ0.le _
          convert mul_le_mul_of_nonneg_right (show Czero+C*A*Clog+Ctail≤(1+Czero+C*Clog+Ctail)*(1+A) by
              nlinarith [mul_nonneg hz hA, mul_nonneg ht hA, mul_nonneg hC hlog.le]) hpow using 1
          ring
      refine ⟨Ct,hCt,?_⟩
      intro A Z F eta tau pi epschild saving hA hZ heta heps hsaving negative z
      exact (show Czero*Z^(F+17*eta+tau+pi)+ C*A*(1+‖firstHeight negative z‖)^ firstDegree degree *(1+Cbin*Real.log Z)^4* Z^(F+48*eta+tau+pi+epschild)+Ctail*Z^(-saving)≤ stepBudget C Cbin Czero Ctail A Z F eta tau pi epschild saving* (tripleHeight (firstDegree degree) z.1*coordinateHeight (firstDegree degree) z.2) by
          have hw := first_weight_one_le (firstDegree degree) z
          have hh := show (1+‖firstHeight negative z‖)^ firstDegree degree ≤ tripleHeight (firstDegree degree) z.1*coordinateHeight (firstDegree degree) z.2 by
              cases negative
              · exact show (1+‖profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8‖)^ OAI.SevenEighths.InverseMomentFirstSecondHeightCost.firstDegree degree ≤ tripleHeight (OAI.SevenEighths.InverseMomentFirstSecondHeightCost.firstDegree degree) z.1*coordinateHeight (OAI.SevenEighths.InverseMomentFirstSecondHeightCost.firstDegree degree) z.2 by
                  have h:=pow_le_pow_left₀ (by positivity : 0≤1+‖inheritedRight 8 z‖) (inheritedRight_bound 8 z) (OAI.SevenEighths.InverseMomentFirstSecondHeightCost.firstDegree degree)
                  rw [←ambientWeight_eq_pow] at h
                  simpa only [first_inherited_right_eq,norm_neg,ambientWeight,tripleHeight,coordinateHeight] using h
              · exact show (1+‖profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7‖)^ OAI.SevenEighths.InverseMomentFirstSecondHeightCost.firstDegree degree ≤ tripleHeight (OAI.SevenEighths.InverseMomentFirstSecondHeightCost.firstDegree degree) z.1*coordinateHeight (OAI.SevenEighths.InverseMomentFirstSecondHeightCost.firstDegree degree) z.2 by
                  have h:=pow_le_pow_left₀ (by positivity : 0≤1+‖inheritedLeft 7 z‖) (inheritedLeft_bound 7 z) (OAI.SevenEighths.InverseMomentFirstSecondHeightCost.firstDegree degree)
                  rw [←ambientWeight_eq_pow] at h
                  simpa only [first_inherited_left_eq,ambientWeight,tripleHeight,coordinateHeight] using h
          have hzero : Czero*Z^(F+17*eta+tau+pi)≤
              Czero*Z^(F+17*eta+tau+pi) *(tripleHeight (firstDegree degree) z.1*coordinateHeight (firstDegree degree) z.2) :=
            le_mul_of_one_le_right (by positivity) hw
          have htail : Ctail*Z^(-saving)≤
              Ctail*Z^(-saving) *(tripleHeight (firstDegree degree) z.1*coordinateHeight (firstDegree degree) z.2) :=
            le_mul_of_one_le_right (by positivity) hw
          convert add_le_add (add_le_add hzero (mul_le_mul_of_nonneg_left hh
                (show 0≤C*A*(1+Cbin*Real.log Z)^4*Z^(F+48*eta+tau+pi+epschild) by positivity))) htail using 1 <;> dsimp [stepBudget] <;> ring).trans
        (mul_le_mul_of_nonneg_right (hbudget A Z F eta tau pi epschild saving hA hZ heta heps hsaving)
          (le_trans zero_le_one (first_weight_one_le _ z)))
  refine ⟨Ct,hCt,?_⟩
  intro A Z F eta tau pi epschild saving loss hA hZ heta heps hsaving hloss negative z
  apply (hbudget A Z F eta tau pi epschild saving hA hZ heta heps hsaving negative z).trans
  apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one (first_weight_one_le _ z))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
