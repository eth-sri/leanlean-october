module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedFourCoefficients
public import OAI.NumberTheory.DirichletL.Moments.SecondReferenceNormalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstGaussianCoefficients
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentFiniteProfileExceptional
open CenteredMomentSecondSourceSeededPowerDescent CenteredMomentSecondSourcePowerDescent
open CenteredMomentSecondWindowBudget CenteredMomentFirstAmplifiedFourCoefficients

def fixedFactors (Cm Ce Cd Ct Z epsilon delta theta B cost Ebase t loFloor seed:ℝ)
    (J:ℕ)(Sf:Finset (ℕ×ℕ))(W:𝒮ℂ):Fin 4→ℝ:=
  ![Cm*Z^(2*delta+epsilon)*cost*Ebase*heightEnvelope t^(J+J)*profileMoment J*profileMoment J,
    Ce*Z^(2*epsilon+2*delta+2*(5*B+1)*theta)*loFloor ^ᵣ (-2/3),
    Cd*‖EisensteinSchwartzPoisson.paperRadialFourier W 0‖,
    Ct*Sf.sup (schwartzSeminormFamily ℝ ℝ ℂ) W/seed]

section
variable {a b:ℝ} (N:ℕ) (upper b1 b2 A:ℝ) (Sp:Finset (ℕ×ℕ)) (p:Profiles a b) (J:ℕ) (Q:HeckeIdeal)
  (K t epsilon seed:ℝ) (f g:Fin 4→ℝ)

lemma coefficients_mul :
    ∀j,CenteredMomentSecondChildPowerBudget.coefficients N upper b1 b2 A Sp p J Q K t epsilon seed (fun j=>f j*g j) j=
      CenteredMomentSecondChildPowerBudget.coefficients N upper b1 b2 A Sp p J Q K t epsilon seed f j*g j:=by
  intro j
  fin_cases j <;> simp [CenteredMomentSecondChildPowerBudget.coefficients] <;> ring

lemma coefficients_mono (hu:0≤upper)(hb1:0≤b1)(hb2:0≤b2)(hK:0≤K)(hseed:0≤seed)
    (hfg:∀j,f j≤g j):
    ∀j,CenteredMomentSecondChildPowerBudget.coefficients N upper b1 b2 A Sp p J Q K t epsilon seed f j≤
      CenteredMomentSecondChildPowerBudget.coefficients N upper b1 b2 A Sp p J Q K t epsilon seed g j:=by
  have h0:=hfg 0
  have h1:=hfg 1
  have h2:=hfg 2
  have h3:=hfg 3
  intro j
  fin_cases j <;> simp only [CenteredMomentSecondChildPowerBudget.coefficients, Fin.isValue, Matrix.cons_val,  Fin.reduceFinMk]
  · gcongr
  · have he:0≤CenteredMomentFirstChildProfileControl.exceptionalConstant N upper J Q K:=by
      unfold CenteredMomentFirstChildProfileControl.exceptionalConstant
      positivity
    gcongr
  · gcongr
  · gcongr

end

theorem seeded_factors_main (Cm Ce Cd Ct Z epsilon delta theta B saving radius t q cost Ebase
    ell deficit paid r loProduct wlo loFloor seed:ℝ)(J:ℕ)
    (Sf:Finset (ℕ×ℕ))(W:𝒮ℂ)
    (_hCm:0≤Cm)(hCe:0≤Ce)(hZ:0<Z)(hE:0≤Ebase)(hradius:0≤radius)
    (hlo:0<loFloor)(hloProduct:loFloor≤loProduct*wlo*wlo):
    let E:=Ebase*Z^(ell+deficit/6+paid);
    ∀j,seededFactors Cm Ce Cd Ct Z epsilon delta theta B saving radius t (cost*q)
        E E r loProduct wlo seed J J Sf W j≤
      fixedFactors Cm Ce Cd Ct Z epsilon delta theta B cost Ebase t loFloor seed J Sf W j*
        mainPowers q Z radius ell deficit paid saving r j:=by
  dsimp only
  have hsqrt:Real.sqrt (Ebase*Z^(ell+deficit/6+paid)*(Ebase*Z^(ell+deficit/6+paid)))=
      Ebase*Z^(ell+deficit/6+paid):=by rw [←pow_two,Real.sqrt_sq <| mul_nonneg hE <| Real.rpow_nonneg hZ.le _]
  have hneg:(loProduct*wlo*wlo) ^ᵣ (-2/3)≤loFloor ^ᵣ (-2/3):=
    Real.rpow_le_rpow_of_nonpos hlo hloProduct <| by norm_num
  intro j
  fin_cases j
  · simp only [seededFactors,physicalFactors,fixedFactors,mainPowers,Fin.isValue,Matrix.cons_val,Fin.reduceFinMk,hsqrt]
    exact le_of_eq <| by ring
  · simp only [seededFactors,physicalFactors,fixedFactors,mainPowers,Fin.isValue,Matrix.cons_val,Fin.reduceFinMk]
    rw [Real.rpow_sub hZ]
    have hbase:0≤Ce*Z^(2*epsilon+2*delta+2*(5*B+1)*theta)/Z^(2*max r 0/3)*radius ^ᵣ (5/6):=by positivity
    have hh:=mul_le_mul_of_nonneg_left hneg hbase
    convert hh using 1 <;> (try rw [show Z^(-2*max r 0/3)=(Z^(2*max r 0/3))⁻¹ by
      rw [show -2*max r 0/3=-(2*max r 0/3) by ring,Real.rpow_neg hZ.le]]) <;> ring
  · simp [seededFactors,physicalFactors,fixedFactors,mainPowers,mul_comm,mul_left_comm,mul_assoc]
  · simp only [seededFactors,physicalFactors,fixedFactors,mainPowers,Fin.isValue,Matrix.cons_val,Fin.reduceFinMk]
    exact le_of_eq <| by ring

variable {a b:ℝ} (N:ℕ) (upper b1 b2 A:ℝ) (Sp:Finset (ℕ×ℕ)) (p:Profiles a b)
  (profiles:Profiles a b) (Jprofile:ℕ) (Q:HeckeIdeal)

theorem main_coefficients (Kfix Cm Ce Cd Ct Z epsilon delta theta B saving radius t q cost Ebase
      ell deficit paid r loProduct wlo loFloor seed:ℝ)(J:ℕ)
    (Sf:Finset (ℕ×ℕ))(W:𝒮ℂ)
    (hu:0≤upper)(hb1:0≤b1)(hb2:0≤b2)(hK:0≤Kfix)(hseed:0≤seed)
    (hCm:0≤Cm)(hCe:0≤Ce)(hZ:0<Z)(hE:0≤Ebase)(hradius:0≤radius)
    (hlo:0<loFloor)(hloProduct:loFloor≤loProduct*wlo*wlo):
    let E:=Ebase*Z^(ell+deficit/6+paid);
    let H:=CenteredMomentSecondChildPowerBudget.coefficients N upper b1 b2 A Sp p Jprofile Q Kfix t epsilon seed
      <| fixedFactors Cm Ce Cd Ct Z epsilon delta theta B cost Ebase t loFloor seed J Sf W;
    ∀j,CenteredMomentSecondChildPowerBudget.coefficients N upper b1 b2 A Sp p Jprofile Q Kfix t epsilon seed
      (seededFactors Cm Ce Cd Ct Z epsilon delta theta B saving radius t (cost*q)
        E E r loProduct wlo seed J J Sf W) j≤
      H j*mainPowers q Z radius ell deficit paid saving r j:=by
  dsimp only
  have hh:=coefficients_mono N upper b1 b2 A Sp p Jprofile Q Kfix t epsilon seed _ _
    hu hb1 hb2 hK hseed
    <| seeded_factors_main Cm Ce Cd Ct Z epsilon delta theta B saving radius t q cost Ebase
      ell deficit paid r loProduct wlo loFloor seed J Sf W hCm hCe hZ hE hradius hlo hloProduct
  intro j
  exact hh j |>.trans_eq <| coefficients_mul N upper b1 b2 A Sp p Jprofile Q Kfix t epsilon seed _ _ j

theorem error_coefficients (Kfix:ℝ)(prime:HeckeO)(k:ℕ)
    (Cm Ce Cd Ct Z epsilon delta theta B saving radius t q cost Ebase
      deficit paid r loProduct wlo loFloor seed:ℝ)(J:ℕ)
    (Sf:Finset (ℕ×ℕ))(W:𝒮ℂ)
    (hu:0≤upper)(hb1:0≤b1)(hb2:0≤b2)(hK:0≤Kfix)(hseed:0≤seed)
    (hCm:0≤Cm)(hCe:0≤Ce)(hZ:0<Z)(hE:0≤Ebase)(hradius:0≤radius)
    (hlo:0<loFloor)(hloProduct:loFloor≤loProduct*wlo*wlo):
    let E:=Ebase*Z^(CenteredMomentFirstAmplificationChoice.errorRemoval prime Z k+deficit/6+paid);
    let H:=CenteredMomentSecondChildPowerBudget.coefficients N upper b1 b2 A Sp profiles Jprofile Q Kfix t epsilon seed
      <| fixedFactors Cm Ce Cd Ct Z epsilon delta theta B cost Ebase t loFloor seed J Sf W;
    ∀j,CenteredMomentSecondChildPowerBudget.coefficients N upper b1 b2 A Sp profiles Jprofile Q Kfix t epsilon seed
      (seededFactors Cm Ce Cd Ct Z epsilon delta theta B saving radius t
        (cost*q*Z^CenteredMomentFirstAmplificationChoice.errorMoving prime Z k)
        E E r loProduct wlo seed J J Sf W) j≤
      H j*errorPowers prime k q Z radius deficit paid saving r j:=by
  dsimp only
  have hh:=main_coefficients N upper b1 b2 A Sp profiles Jprofile Q Kfix
    Cm Ce Cd Ct Z epsilon delta theta B saving radius t
    (q*Z^CenteredMomentFirstAmplificationChoice.errorMoving prime Z k) cost Ebase
    (CenteredMomentFirstAmplificationChoice.errorRemoval prime Z k) deficit paid r
    loProduct wlo loFloor seed J Sf W hu hb1 hb2 hK hseed hCm hCe hZ hE hradius hlo hloProduct
  intro j
  have hid:mainPowers (q*Z^CenteredMomentFirstAmplificationChoice.errorMoving prime Z k) Z radius
      (CenteredMomentFirstAmplificationChoice.errorRemoval prime Z k) deficit paid saving r j=
      errorPowers prime k q Z radius deficit paid saving r j:=by
    fin_cases j <;> rfl
  grind

end OAI.SevenEighths.CenteredMomentEnergyFirstGaussianCoefficients

namespace OAI.SevenEighths.CenteredMomentEnergyFirstGaussianProfileWeights
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentFiniteProfileExceptional CenteredMomentSecondChildPowerBudget
open CenteredMomentFirstChildProfileControl CenteredMomentEnergyFirstGaussianCoefficients
open CenteredMomentSecondWindowBudget QuadraticInitialBound

def losses (epsilon delta theta B:ℝ):Fin 4→ℝ:=
  ![2*delta+epsilon,2*epsilon+2*delta+2*(5*B+1)*theta,0,0]

variable {a b:ℝ}

section
variable (p:Profiles a b)

private lemma control_mono {S T:Finset (ℕ×ℕ)}(h:S⊆T):
    p.control S≤p.control T:=by
  exact mul_le_mul (Seminorm.le_def.mp (Finset.sup_mono h) <| p.profile 0)
    (Seminorm.le_def.mp (Finset.sup_mono h) <| p.profile 1)
    (sourceControl_nonneg _ _) <| sourceControl_nonneg _ _

private lemma zero_control_le (U:Finset (ℕ×ℕ))(h:(0,0)∈U):
    SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*
      SchwartzMap.seminorm ℝ 0 0 (p.profile 1)≤p.control U:=by
  unfold Profiles.control
  exact mul_le_mul (Seminorm.le_def.mp (Finset.le_sup (f:=schwartzSeminormFamily ℝ ℝ ℂ) h) <| p.profile 0)
    (Seminorm.le_def.mp (Finset.le_sup (f:=schwartzSeminormFamily ℝ ℝ ℂ) h) <| p.profile 1) (apply_nonneg _ _) <| sourceControl_nonneg _ _

end

theorem actual_weights (N:ℕ)(upper b1 b2 Amax loFloor Cm Ce Cd Ct Cc cost epsilon delta theta B:ℝ)
    (Jprofile Jchild degree:ℕ)(Sp Tchild Sf:Finset (ℕ×ℕ))(W:𝒮ℂ)
    (hu:0≤upper)(hb1:0≤b1)(hb2:0≤b2)(_hAmax:0≤Amax)(hlo:0<loFloor)
    (hCm:0≤Cm)(hCe:0≤Ce)(hCd:0≤Cd)(hCt:0≤Ct)(hCc:0≤Cc)(hcost:0≤cost):
    ∃U:Finset (ℕ×ℕ),∃J:ℕ,∀Q:HeckeIdeal,∀Kfix:ℝ,0≤Kfix→∃C:ℝ,0<C ∧
    ∀p:Profiles a b,∀Z t height A seed C0 C1:ℝ,
      0<Z→0≤height→0≤A→A≤Amax→1≤seed→0≤C0→0≤C1→
    let Ebase:=Cc*(C0+C1)*diagonalControl W*p.control Tchild^2*(1+height)^degree;
    ∀j:Fin 4,
      coefficients N upper b1 b2 A Sp p Jprofile Q Kfix t epsilon seed
        (fixedFactors Cm Ce Cd Ct Z epsilon delta theta B cost Ebase t loFloor seed Jchild Sf W) j≤
      C*(C0+C1+1)*p.control U^2*(1+|t|+height)^J*Z^losses epsilon delta theta B j/seed:=by
  let U:=insert (0,0) <| Sp∪Tchild
  let J:=degree+(Jchild+Jchild)+2*Jprofile
  refine ⟨U,J,?_⟩
  intro Q Kfix hK
  let Hconst :=(1+2*Real.pi)^2
  let D0:=Cm*cost*Cc*diagonalControl W*profileMoment Jchild^2*
    Hconst^(Jchild+Jchild)*(2*(b1*b2)*upper^N*Amax^2)*(upper^N*b1*b2)
  let D1:=Ce*loFloor ^ᵣ (-2/3)*exceptionalConstant N upper Jprofile Q Kfix*Amax^4
  let D2:=Cd*‖EisensteinSchwartzPoisson.paperRadialFourier W 0‖*4*(1+upper^N*b^2)^(1+epsilon)
  let D3:=Ct*Sf.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hd:=diagonalControl_nonneg W
  have hmoment:=profileMoment_nonneg Jchild
  have hSf:0≤Sf.sup (schwartzSeminormFamily ℝ ℝ ℂ) W:=apply_nonneg _ _
  have hExc:0≤exceptionalConstant N upper Jprofile Q Kfix:=by
    unfold exceptionalConstant
    positivity
  have hD0:0≤D0:=by dsimp [D0,Hconst];positivity
  have hD1:0≤D1:=by dsimp [D1];positivity
  have hD2:0≤D2:=by dsimp [D2];positivity
  have hD3 :=mul_nonneg hCt hSf
  let C:=1+D0+D1+D2+D3
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro p Z t height A seed C0 C1 hZ hheight hA hAA hseed hC0 hC1
  dsimp only
  let H:=1+|t|+height
  have hH:1≤H:=by dsimp [H];linarith [abs_nonneg t]
  have hH0 :=zero_le_one.trans hH
  have hseed0 :=zero_le_one.trans hseed
  have hS:Sp⊆U:=by intro x hx;simp [U,hx]
  have hT:Tchild⊆U:=by intro x hx;simp [U,hx]
  have h00:(0,0)∈U:=by simp [U]
  have hp:=p.control_nonneg U
  have hpS:=p.control_nonneg Sp
  have hpT:=p.control_nonneg Tchild
  have hSpc :=
    sq_le_sq₀ hpS hp |>.mpr <| control_mono p hS
  have hTpc :=
    sq_le_sq₀ hpT hp |>.mpr <| control_mono p hT
  have h00c :=
    sq_le_sq₀ (mul_nonneg (apply_nonneg _ _) <| apply_nonneg _ _) hp |>.mpr <| zero_control_le p U h00
  have hAp :=pow_le_pow_left₀ hA hAA 2
  have hA4 :=pow_le_pow_left₀ hA hAA 4
  have hh:1+height≤H:=by dsimp [H];linarith [abs_nonneg t]
  have ht:1+‖t‖≤H:=by dsimp [H];linarith
  have henv0 :=heightEnvelope_pos t |>.le
  have henv:heightEnvelope t≤Hconst*H:=by
    have hx:1+|t|+2*Real.pi≤(1+2*Real.pi)*H:=by
      dsimp [H]
      nlinarith [Real.pi_pos,abs_nonneg t,
        mul_nonneg (le_of_lt Real.pi_pos) (abs_nonneg t)]
    convert (mul_le_mul_of_nonneg_right hx <| show 0≤1+2*Real.pi by positivity) using 1 <;> dsimp [heightEnvelope,Hconst] ; ring
  have henvp:heightEnvelope t^(Jchild+Jchild)≤Hconst^(Jchild+Jchild)*H^(Jchild+Jchild):=by
    simpa only [mul_pow] using pow_le_pow_left₀ (heightEnvelope_pos t).le henv <| Jchild+Jchild
  have hheightp :=pow_le_pow_left₀ (by positivity) hh degree
  have htp:(1+‖t‖)^(2*Jprofile)≤H^J:=
    pow_le_pow_left₀ (by positivity) ht (2*Jprofile) |>.trans
      <| pow_le_pow_right₀ hH <| by omega
  have hjoin:H^degree*H^(Jchild+Jchild)≤H^J:=by
    rw [←pow_add]
    exact pow_le_pow_right₀ hH <| by omega
  have hHone:1≤H^J:=one_le_pow₀ hH
  have hC01 :=add_nonneg hC0 hC1
  have hD (j:Fin 4): ![D0,D1,D2,D3] j≤C:=by
    fin_cases j <;> simp only [Matrix.cons_val,Fin.reduceFinMk] <;> dsimp [C] <;> linarith
  have hbase (d:ℝ)(hd0:0≤d)(hdC:d≤C)(ell:ℝ):
      d*(C0+C1+1)*p.control U^2*H^J*Z^ell/seed≤
      C*(C0+C1+1)*p.control U^2*H^J*Z^ell/seed:=by
    apply div_le_div_of_nonneg_right _ hseed0
    gcongr
  intro j
  fin_cases j
  · apply le_trans _ <| hbase D0 hD0 (hD 0) <| 2*delta+epsilon
    dsimp only [CenteredMomentSecondChildPowerBudget.coefficients,fixedFactors,losses,Fin.isValue,Matrix.cons_val,Fin.reduceFinMk]
    apply div_le_div_of_nonneg_right _ hseed0
    calc
      _≤Cm*Z^(2*delta+epsilon)*cost*
          (Cc*(C0+C1)*diagonalControl W*p.control U^2*H^degree)*
          (Hconst^(Jchild+Jchild)*H^(Jchild+Jchild))*profileMoment Jchild*profileMoment Jchild*
          (2*(b1*b2)*upper^N*Amax^2)*(upper^N*b1*b2):=by gcongr
      _=D0*(C0+C1)*p.control U^2*(H^degree*H^(Jchild+Jchild))*Z^(2*delta+epsilon):=by ring
      _ ≤ _ :=
        le_trans (by gcongr) <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hD0)
            <| sq_nonneg <| p.control U) <| pow_nonneg hH0 J)
        <| Real.rpow_nonneg hZ.le _
  · apply le_trans _ <| hbase D1 hD1 (hD 1) <| 2*epsilon+2*delta+2*(5*B+1)*theta
    dsimp only [CenteredMomentSecondChildPowerBudget.coefficients,fixedFactors,losses,Fin.isValue,Matrix.cons_val,Fin.reduceFinMk]
    apply div_le_div_of_nonneg_right _ hseed0
    calc
      _≤Ce*Z^(2*epsilon+2*delta+2*(5*B+1)*theta)*loFloor ^ᵣ (-2/3)*
          exceptionalConstant N upper Jprofile Q Kfix*p.control U^2*H^J*Amax^4:=by gcongr
      _ ≤ _ :=
        le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right hD1 <| le_add_of_nonneg_left hC01)
            <| sq_nonneg <| p.control U) <| pow_nonneg hH0 J)
        <| Real.rpow_nonneg hZ.le _
  · apply le_trans _ <| hbase D2 hD2 (hD 2) 0
    dsimp only [CenteredMomentSecondChildPowerBudget.coefficients,fixedFactors,losses,Fin.isValue,Matrix.cons_val,Fin.reduceFinMk]
    rw [Real.rpow_zero,mul_one]
    apply div_le_div_of_nonneg_right _ hseed0
    trans D2*p.control U^2
    · convert mul_le_mul_of_nonneg_left h00c hD2 using 1 ; ring
    · calc
          _≤_:=mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right hD2 <| le_add_of_nonneg_left hC01) <| sq_nonneg _
          _≤_:=le_mul_of_one_le_right (by positivity) hHone
  · apply le_trans _ <| hbase D3 hD3 (hD 3) 0
    dsimp only [CenteredMomentSecondChildPowerBudget.coefficients,fixedFactors,losses,Fin.isValue,Matrix.cons_val,Fin.reduceFinMk]
    rw [Real.rpow_zero,mul_one, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hseed0
    exact le_trans (mul_le_mul_of_nonneg_left h00c hD3) <| by
        calc
          _≤_:=mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right hD3 <| le_add_of_nonneg_left hC01) <| sq_nonneg _
          _≤_:=le_mul_of_one_le_right (by positivity) hHone

end OAI.SevenEighths.CenteredMomentEnergyFirstGaussianProfileWeights
