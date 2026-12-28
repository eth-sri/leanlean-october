module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationScale

@[expose] public noncomputable section

namespace OAI

open Set

open scoped ContDiff

namespace SevenEighths.HeckeInverseAmplification

open HeckeFamily HeckeDyadic HeckeDetectorRowwise

open ConcretePrimeRowBridge hiding O

def scaleSupport (upper b : ℝ) : Finset (Ideal O) := idealsUpTo ⌈Real.exp upper*b⌉₊

theorem scaleSupport_cover (W : ℝ→ℂ) (a b upper l) (hb : 0≤b)
    (hWs : Function.support W⊆Icc a b) (hl : l≤upper) :
    ∀ J, J≠0 → W ((J.absNorm : ℝ)/Real.exp l)≠0 → J∈scaleSupport upper b := by
  intro J hJ hw
  apply mem_idealsUpTo.mpr
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hJ),?_⟩
  have hh := (div_le_iff₀ (Real.exp_pos l)).mp (hWs hw).2
  have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl) hb
  exact_mod_cast (show (J.absNorm : ℝ)≤Real.exp upper*b by nlinarith).trans (Nat.le_ceil _)

theorem exists_scale_majorant {ι } (rows) (χ : ι→Character)
    (W) (a b) (hb : 0≤b) (hWs : Function.support W⊆Icc a b)
    (hW : ContDiff ℝ ∞ W) (lo hi E) (hlh : lo≤hi)
    (h0 : ∀ t∈Icc lo hi, ∑ i∈rows, ‖polynomial (χ i) true W (Real.exp t) 0 0‖^2≤E)
    (h1 : ∀ t∈Icc lo hi, ∑ i∈rows,
      ‖polynomial (χ i) true (scaleProfile W) (Real.exp t) 0 0‖^2≤E) :
    ∃ B : ι→ℝ, (∀ i, 0≤B i) ∧
      (∀ i, ∀ t∈Icc lo hi, ‖polynomial (χ i) true W (Real.exp t) 0 0‖^2≤B i) ∧
      ∑ i∈rows, B i ≤(1+2*(hi-lo))*E := by
  let S := scaleSupport hi b
  have hm (i : ι) : ∃ t∈Icc lo hi, ∀ u∈Icc lo hi,
      ‖scaleSum (χ i) W S u‖^2≤‖scaleSum (χ i) W S t‖^2 := by
    exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlh)
      ((scaleSum_continuous (χ i) W S hW.continuous).norm.pow 2).continuousOn
  choose t ht hmax using hm
  refine ⟨fun i => ‖polynomial (χ i) true W (Real.exp (t i)) 0 0‖^2,
    fun i => sq_nonneg _,?_, by
        let S := scaleSupport hi b
        have eq0 (i : ι) (t : ℝ) (ht : t∈Icc lo hi) :=
          scaleSum_eq_polynomial (χ i) W S t (scaleSupport_cover W a b hi t hb hWs ht.2)
        have eq1 (i : ι) (t : ℝ) (ht : t∈Icc lo hi) :=
          scaleSum_eq_polynomial (χ i) (scaleProfile W) S t
            (scaleSupport_cover _ a b hi t hb (scaleProfile_support W a b hWs) ht.2)
        convert rowwise_energy rows (fun i => scaleSum (χ i) W S)
              (fun i => scaleSum (χ i) (scaleProfile W) S)
              (fun i hi => scaleSum_continuous (χ i) W S hW.continuous)
              (fun i hi => scaleSum_continuous (χ i) (scaleProfile W) S (scaleProfile_continuous W hW))
              (fun i hi t => by
                  have hd (J : Ideal O) (hJ : J∈S) :
                      HasDerivAt (fun t => coefficient (χ i) true J*W ((J.absNorm : ℝ)*Real.exp (-t)))
                        (coefficient (χ i) true J*(deriv W ((J.absNorm : ℝ)*Real.exp (-t))*
                          -((J.absNorm : ℝ)*Real.exp (-t)))) t := by
                    convert (((hW.differentiable (by simp)) _).hasDerivAt.scomp t (((hasDerivAt_id t).neg.exp).const_mul (J.absNorm : ℝ))).const_mul (coefficient (χ i) true J) using 1
                    · rfl
                    · change coefficient (χ i) true J*(deriv W (J.absNorm*Real.exp (-t))*
                          -(J.absNorm*Real.exp (-t)))=
                        coefficient (χ i) true J* (J.absNorm*(Real.exp (-t)* -1)) •
                          deriv W (J.absNorm*Real.exp (-t))
                      rw [Complex.real_smul]
                      push_cast
                      ring
                  convert (show HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ)/2)) (Complex.exp (-(t : ℂ)/2)*(-(1 : ℂ)/2)) t by
                      convert ((Complex.ofRealCLM.hasDerivAt (x:=t)).neg.div_const (2 : ℂ)).cexp using 1
                      all_goals rfl).mul (HasDerivAt.sum (u:=S) hd) using 1
                  · ext t
                    simp only [scaleSum,Pi.mul_apply,Finset.sum_apply]
                  · dsimp [scaleSum,scaleProfile]
                    simp only [Finset.sum_apply]
                    simp_rw [Finset.mul_sum]
                    rw [←Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl
                    intro J hJ
                    push_cast
                    ring)
              lo hi E hlh t (fun i hi => ht i)
              (fun t ht => by grind)
              (fun t ht => by grind) using 1
        apply Finset.sum_congr rfl
        grind⟩
  · intro i u hu
    have hh := hmax i u hu
    rw [scaleSum_eq_polynomial (χ i) W S u (scaleSupport_cover W a b hi u hb hWs hu.2),
      scaleSum_eq_polynomial (χ i) W S (t i) (scaleSupport_cover W a b hi (t i) hb hWs (ht i).2)] at hh
    exact hh
