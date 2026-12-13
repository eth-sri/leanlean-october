module

public import OAI.NumberTheory.DirichletL.Detector.HighEulerGeneral

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve ConcretePrimeRowBridge
open CubicEisenstein

section
variable (η : HeckeFamily.Character) (u : Eis)

theorem bareSourceCoefficient_product_row_frequency (I J : EisIdeal)
    (hI : CubicSieve.Admissible I) (hJ : CubicSieve.Admissible J)
    (hIJ : CubicSieve.Admissible <| I*J) (hIJcop : IsCoprime I J)
    (n m s r : Eis)
    (hc : Supported ⟮primaryGenerator I⟯) (hd : Supported ⟮primaryGenerator J⟯)
    (hn : Supported ⟮n⟯) (hm : Supported ⟮m⟯)
    (hs : Supported ⟮s⟯) (hr : Supported ⟮r⟯)
    (hpc : goodLambda^2∣primaryGenerator I-1) (hpd : goodLambda^2∣primaryGenerator J-1)
    (hpn : goodLambda^2∣n-1) (hpm : goodLambda^2∣m-1)
    (hps : goodLambda^2∣s-1) (hpr : goodLambda^2∣r-1)
    (hcop : IsCoprime (primaryGenerator I*n^3*s) <| primaryGenerator J*m^3*r) (a b : Eis)
    (hba : IsCoprime b <| primaryGenerator I*n^3*s)
    (hab : IsCoprime a <| primaryGenerator J*m^3*r) :
    let A := primaryGenerator I*n^3
    let B := primaryGenerator J*m^3
    let hA := supportedElement_ne_zero A <| supported_completed _ _ hc hn
    let hB := supportedElement_ne_zero B <| supported_completed _ _ hd hm
    bareSourceCoefficient η (I*J) hIJ.2 (A*B) (s*r) (mul_ne_zero hA hB) (u*(a*b)^6) =
      bareSourceCoefficient η I hI.2 A s hA (u*a^6) * bareSourceCoefficient η J hJ.2 B r hB (u*b^6) := by
  have he := bareSourceCoefficient_product η I J hI hJ hIJ hIJcop n m s r
    hc hd hn hm hs hr hpc hpd hpn hpm hps hpr hcop <| u*(a*b)^6
  dsimp only at he ⊢
  have hi := bareSourceCoefficient_sixth_frequency η I hI.2 (primaryGenerator I*n^3) s
    (supported_completed _ _ hc hn) hs b (u*a^6) hba
  have hj := bareSourceCoefficient_sixth_frequency η J hJ.2 (primaryGenerator J*m^3) r
    (supported_completed _ _ hd hm) hr a (u*b^6) hab
  rw [show b^6*(u*a^6)=u*(a*b)^6 by ring] at hi
  rw [show a^6*(u*b^6)=u*(a*b)^6 by ring] at hj
  rw [hi,hj] at he
  exact he

variable (x w z : ℂ) (I J K L I' J' K' L' : EisIdeal) (hcop : IsCoprime (I*J*K*L) <| I'*J'*K'*L')
include hcop

theorem bareIdealHighCoefficient_row_mul :
    bareIdealHighCoefficient η u (I*I') (J*J') (K*K') (L*L') =
      bareIdealHighCoefficient η u I J K L * bareIdealHighCoefficient η u I' J' K' L' := by
  have hII := hcop.mono (first_block_dvd I J K L) <| first_block_dvd I' J' K' L'
  by_cases h : highSupport I J K L ∧ highSupport I' J' K' L'
  · have hprod := highSupport_mul I J K L I' J' K' L' hII |>.mpr h
    rcases h with ⟨h,h'⟩
    have hsA := supported_mul_iff (I*J^3) K |>.mpr
      ⟨supported_mul_iff I (J^3) |>.mpr ⟨h.2.1,supported_pow h.2.2.1 3⟩,h.2.2.2.1⟩
    have hsB := supported_mul_iff (I'*J'^3) K' |>.mpr
      ⟨supported_mul_iff I' (J'^3) |>.mpr ⟨h'.2.1,supported_pow h'.2.2.1 3⟩,h'.2.2.2.1⟩
    have hab := primaryGenerator_coprime _ _ hsA hsB
      <| hcop.pow_left.pow_right.mono (completed_block_dvd_cube I J K L) <| completed_block_dvd_cube I' J' K' L'
    have hba := primaryGenerator_coprime _ _ h'.2.2.2.2 hsA
      <| hcop.symm.pow_right.mono (last_block_dvd I' J' K' L') <| completed_block_dvd_cube I J K L
    have hab' := primaryGenerator_coprime _ _ h.2.2.2.2 hsB
      <| hcop.pow_right.mono (last_block_dvd I J K L) <| completed_block_dvd_cube I' J' K' L'
    simp only [primaryGenerator_mul,primaryGenerator_pow] at hab hba hab'
    have he := bareSourceCoefficient_product_row_frequency η u I I'
      ⟨h.1,supported_primaryGenerator_ne_zero I h.2.1⟩
      ⟨h'.1,supported_primaryGenerator_ne_zero I' h'.2.1⟩
      ⟨hprod.1,supported_primaryGenerator_ne_zero (I*I') hprod.2.1⟩ hII
      (primaryGenerator J) (primaryGenerator J') (primaryGenerator K) (primaryGenerator K')
      (supported_span_primaryGenerator_iff I |>.mpr h.2.1)
      (supported_span_primaryGenerator_iff I' |>.mpr h'.2.1)
      (supported_span_primaryGenerator_iff J |>.mpr h.2.2.1)
      (supported_span_primaryGenerator_iff J' |>.mpr h'.2.2.1)
      (supported_span_primaryGenerator_iff K |>.mpr h.2.2.2.1)
      (supported_span_primaryGenerator_iff K' |>.mpr h'.2.2.2.1)
      (primaryGenerator_spec I <| supported_primaryGenerator_ne_zero I h.2.1).2
      (primaryGenerator_spec I' <| supported_primaryGenerator_ne_zero I' h'.2.1).2
      (primaryGenerator_spec J <| supported_primaryGenerator_ne_zero J h.2.2.1).2
      (primaryGenerator_spec J' <| supported_primaryGenerator_ne_zero J' h'.2.2.1).2
      (primaryGenerator_spec K <| supported_primaryGenerator_ne_zero K h.2.2.2.1).2
      (primaryGenerator_spec K' <| supported_primaryGenerator_ne_zero K' h'.2.2.2.1).2
      hab (primaryGenerator L) (primaryGenerator L') hba hab'
    unfold highSupport at hprod h h'
    unfold bareIdealHighCoefficient
    rw [dite_eq_left hprod,dite_eq_left h,dite_eq_left h']
    simp only [primaryGenerator_mul]
    convert he using 1 ; ring_nf
  · have hprod := mt (highSupport_mul I J K L I' J' K' L' hII).mp h
    unfold highSupport at hprod
    unfold bareIdealHighCoefficient
    rw [dite_eq_right hprod]
    by_cases hi : highSupport I J K L
    · have hj := fun hj=>h ⟨hi,hj⟩
      unfold highSupport at hj
      rw [dite_eq_right hj,mul_zero]
    · unfold highSupport at hi
      rw [dite_eq_right hi,zero_mul]

theorem bareIdealHighSummand_row_mul :
    bareIdealHighSummand η u x w z (I*I') (J*J') (K*K') (L*L') =
      bareIdealHighSummand η u x w z I J K L * bareIdealHighSummand η u x w z I' J' K' L' := by
  unfold bareIdealHighSummand
  rw [bareIdealHighCoefficient_row_mul η u I J K L I' J' K' L' hcop,
    fullIdealWeight_mul,fullIdealWeight_mul,fullIdealWeight_mul,fullIdealWeight_mul]
  ring

end
open CanonicalRowCompletion ProbePhase

variable (η : HeckeFamily.Character) (u : Eis)

@[simp] theorem bareIdealHighCoefficient_row_one :
    bareIdealHighCoefficient η u 1 1 1 1=1 := by
  have hs := supported_one_ideal
  unfold bareIdealHighCoefficient
  rw [dite_eq_left ⟨squarefree_one,hs,hs,hs,hs⟩]
  simp only [primaryGenerator_one,one_pow,mul_one]
  unfold bareSourceCoefficient correctedFiniteCoefficient reciprocityCoefficient
  rw [gaussTwo_one,G_one,angularFactor_one]
  rw [reciprocitySign_one_left (1:Eis) <| supported_residue_odd (1:Eis) <| by
    rw [Ideal.span_singleton_one,←Ideal.one_eq_top];exact hs,
    bareCongruenceCoefficient_inner_one 1 one_ne_zero,outerQuotient_mk]
  simp only [map_one,star_one,one_mul,Ideal.span_singleton_one,←Ideal.one_eq_top]

@[simp] theorem bareIdealHighSummand_row_one (x w z : ℂ) :
    bareIdealHighSummand η u x w z 1 1 1 1=1 := by
  have hw (t : ℂ) : fullIdealWeight t (1:EisIdeal)=1 := IdealEuler.normWeight t |>.map_one
  simp only [bareIdealHighSummand,bareIdealHighCoefficient_row_one,hw,one_mul]

end OAI.SevenEighths.ProbePhysical
