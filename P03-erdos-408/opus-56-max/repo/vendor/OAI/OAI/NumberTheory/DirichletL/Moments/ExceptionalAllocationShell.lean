module

public import OAI.NumberTheory.DirichletL.Moments.UniformDivisorShell

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentExceptionalAllocationShell

open CenteredMomentActiveDivisorShell CenteredMomentDivisorAllocation CenteredMomentDivisorRaw CenteredMomentDivisorBoundary

local notation "O" => ActualEisensteinCubic.O

def exceptionalWeight {ι κ } [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (s : Source ι) (v : Source κ) (D)
    (a)
    (b) (Z r)  :=
  Z^(-Real.logb Z (formalReductionFactor D a s.P)-
    Real.logb Z (formalReductionFactor D b v.P)-
    max (r-Real.logb Z (formalReductionFactor D a s.P)) 0)

def ShellBound (ι κ) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C ε : ℝ)  := ∀(s : Source ι) (v : Source κ) (Ds : Finset (Ideal O)),
      (∀D∈Ds,Squarefree D) → ∀T Z r : ℝ,1≤T → 1<Z →
      (∀D∈Ds,T≤ Ideal.absNorm D) → (∀D∈Ds, Ideal.absNorm D <2*T) →
      ∑D∈Ds,∑a∈s.active D,∑b∈v.active D,exceptionalWeight s v D a b Z r ≤
        C*(2*T)^(2*ε)*Z^(v.allowance Z-r)

theorem uniform_subset_shell {ι } [Fintype ι] [DecidableEq ι]
    (ε) (hε : 0<ε) : ∃C : ℝ,0<C ∧ ∀J L : Finset ι,ShellBound J L C ε := by
  have he (p : Finset ι×Finset ι) : ∃C : ℝ,0<C ∧ ShellBound p.1 p.2 C ε :=
    by
        have hι : Fintype.card p.1≤ Fintype.card ι := (by simpa using Finset.card_le_univ p.1)
        have hκ : Fintype.card p.2≤ Fintype.card ι := (by simpa using Finset.card_le_univ p.2)
        obtain ⟨C₁,hC₁,hcard₁⟩ := CenteredMomentDivisorEnergy.allocation_card_small_power
          (ι:=p.1⊕Fin 2) (Fintype.card ι +2) (by omega) ε hε
        obtain ⟨C₂,hC₂,hcard₂⟩ := CenteredMomentDivisorEnergy.allocation_card_small_power
          (ι:=p.2⊕Fin 2) (Fintype.card ι +2) (by omega) ε hε
        refine ⟨256*C₁*C₂,by positivity,?_⟩
        intro s v Ds hD T Z r hT hZ hlo hhi
        have ht : 0<T := zero_lt_one.trans_le hT
        have hz : 0<Z := zero_lt_one.trans hZ
        have hc₁ (D : Ideal O) (hd : D∈Ds) : ((s.active D).card:ℝ)≤C₁*(Ideal.absNorm D:ℝ)^ε := by
          apply (show ((s.active D).card:ℝ)≤Fintype.card (Allocation D Finset.univ) by
            exact_mod_cast Finset.card_le_univ _).trans
          apply hcard₁ D (hD D hd).ne_zero Finset.univ
          simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
          omega
        have hc₂ (D : Ideal O) (hd : D∈Ds) : ((v.active D).card:ℝ)≤C₂*(Ideal.absNorm D:ℝ)^ε := by
          apply (show ((v.active D).card:ℝ)≤Fintype.card (Allocation D Finset.univ) by
            exact_mod_cast Finset.card_le_univ _).trans
          apply hcard₂ D (hD D hd).ne_zero Finset.univ
          simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
          omega
        have hp (D : Ideal O) (hd : D∈Ds) :
            ∑a∈s.active D,∑b∈v.active D,exceptionalWeight s v D a b Z r ≤
              C₁*C₂ *(2*T)^(2*ε)*(Z^(v.allowance Z-r)/T) := by
          have hn : (0:ℝ)<Ideal.absNorm D := by grind
          have he : (Ideal.absNorm D:ℝ)^ε* Ideal.absNorm D ^ε= Ideal.absNorm D ^(2*ε) := by
            rw [←Real.rpow_add hn]; ring
          calc
            _ ≤ _ :=
              Finset.sum_le_sum (fun a ha=>Finset.sum_le_sum (fun b hb=>
                by
                    have hD := (hD D hd)
                    have hz := zero_lt_one.trans hZ
                    have hv := v.active_boundary D hD b hb Z hZ
                    unfold exceptionalWeight
                    apply (Real.rpow_le_rpow_of_exponent_le hZ.le (show -Real.logb Z (formalReductionFactor D a s.P)- Real.logb Z (formalReductionFactor D b v.P)- max (r-Real.logb Z (formalReductionFactor D a s.P)) 0 ≤ v.allowance Z-r-Real.logb Z (Ideal.absNorm D:ℝ) by grind)).trans_eq
                    rw [Real.rpow_sub hz,Real.rpow_logb hz hZ.ne' (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD.ne_zero))]))
            _ = ((s.active D).card:ℝ)*((v.active D).card:ℝ)*(Z^(v.allowance Z-r)/(Ideal.absNorm D:ℝ)) := by simp; ring
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hc₁ D hd) (hc₂ D hd) (by positivity) (by positivity)) (by positivity)
            _ = C₁*C₂ *(Ideal.absNorm D:ℝ)^(2*ε)*(Z^(v.allowance Z-r)/(Ideal.absNorm D:ℝ)) := by grind
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (show (Ideal.absNorm D:ℝ)^(2*ε)≤(2*T)^(2*ε) from Real.rpow_le_rpow hn.le (hhi D hd).le (by positivity)) (by positivity))
              (div_le_div_of_nonneg_left (Real.rpow_nonneg hz.le _) ht (hlo D hd)) (by positivity) (by positivity)
        calc
          _ ≤ _ := Finset.sum_le_sum hp
          _ = Ds.card*(C₁*C₂ *(2*T)^(2*ε)*(Z^(v.allowance Z-r)/T)) := by simp
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right (divisor_dyad_card Ds T hT (fun D hd=>(hD D hd).ne_zero) hhi) (by positivity)
          _ = 256*C₁*C₂ *(2*T)^(2*ε)*Z^(v.allowance Z-r) := by field_simp
  choose C hC hbound using he
  let B : ℝ := 1+∑p : Finset ι×Finset ι,C p
  have hs : 0≤∑p : Finset ι×Finset ι,C p := Finset.sum_nonneg (fun p _=>(hC p).le)
  refine ⟨B,by positivity,?_⟩
  intro J L s v Ds hD T Z r hT hZ hlo hhi
  exact (hbound (J,L) s v Ds hD T Z r hT hZ hlo hhi).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Finset.single_le_sum (fun p _=>(hC p).le) (Finset.mem_univ (J,L))]) (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _))
