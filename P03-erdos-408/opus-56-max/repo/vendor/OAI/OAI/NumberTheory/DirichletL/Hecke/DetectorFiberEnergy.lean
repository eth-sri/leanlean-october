module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFiberSpikes
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationScaleSup
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowwisePlain

public section

namespace OAI

open Set

namespace SevenEighths.HeckeDetectorFiberEnergy

open HeckeFamily HeckeDyadic HeckeDetectorWitnessRows HeckeDetectorRowwisePolynomial

variable {Row Label : Type*} (rows : Finset Row) (χ : Row→Label→Character) (U a ε tstar T allowance : ℝ) (i : ℕ) (ha : 0≤a) (w : ∀ u,Witness (χ u) U a ε tstar T allowance i) (label : Label) (W : ℝ→ℂ) (D wa wb E : ℝ) (P : Row→ℂ) (hD : 0<D) (hwb : 0≤wb) (hs : Function.support W⊆Icc wa wb) (hE : 0≤E) (height : ℝ) (hh : 0≤height) (hfreq : 2*Real.pi*allowance+(3*i : ℕ)*T≤height)
include ha wa wb hD hwb hs hE hh hfreq

theorem inverse_energy
    (hraw : ∀ n,n≤2 → ∀ s∈Icc 0 1,∀ t∈Icc (-height) height,
      ∑ u∈rows,‖polynomial (χ u label) true ((logProfile^[n]) W) D s t*P u‖^2≤E) :
    ∑ u∈rows,‖polynomial (χ u label) true W D (w u).zero.re (w u).frequency*P u‖^2≤
      12*(1+height)*E := by
  let S := HeckeInverseAmplification.scaleSupport (Real.log D) wb
  have hσ (u : Row) (hu : u∈rows) : (w u).zero.re∈Icc 0 1 :=
    ⟨ha.trans (w u).zero_lower,(w u).real_part_upper⟩
  have hf (u : Row) (hu : u∈rows) : (w u).frequency∈Icc (-height) height :=
    abs_le.mp ((w u).frequency_bound.trans hfreq)
  linarith [HeckeDetectorRowwiseMarked.marked_rowwise rows (fun u => χ u label) true W D hD S (by simpa only [Real.exp_log hD] using HeckeInverseAmplification.scaleSupport_cover W wa wb (Real.log D) (Real.log D) hwb hs (le_refl _)) P 0 1 (-height) height E (by norm_num) (by linarith) (fun u => (w u).zero.re) (fun u => (w u).frequency) hσ hf (by simpa using hraw 0 (by omega)) (by simpa using hraw 1 (by omega)) (by simpa using hraw 2 (by omega))]

theorem plain_energy
    (hraw : ∀ j k,j+k≤2 → ∀ s∈Icc 0 1,∀ t∈Icc (-height) height,
      ∑ u∈rows,‖polynomial (χ u label) false ((logProfile^[j]) W) D s t*
        polynomial (χ u label) false ((logProfile^[k]) W) D s t*P u‖^2≤E) :
    ∑ u∈rows,‖polynomial (χ u label) false W D (w u).zero.re (w u).frequency*
      polynomial (χ u label) false W D (w u).zero.re (w u).frequency*P u‖^2≤
      192*(1+height)*E := by
  let S := HeckeInverseAmplification.scaleSupport (Real.log D) wb
  have hσ (u : Row) (hu : u∈rows) : (w u).zero.re∈Icc 0 1 :=
    ⟨ha.trans (w u).zero_lower,(w u).real_part_upper⟩
  have hf (u : Row) (hu : u∈rows) : (w u).frequency∈Icc (-height) height :=
    abs_le.mp ((w u).frequency_bound.trans hfreq)
  linarith [by
      have hc : ∀ J : Ideal O, J≠0 → W ((J.absNorm : ℝ)/D)≠0 → J∈S := (by simpa only [Real.exp_log hD] using HeckeInverseAmplification.scaleSupport_cover W wa wb (Real.log D) (Real.log D) hwb hs (le_refl _))
      let Q (n : ℕ) (i : Row) (x y : ℝ) := polynomial ((fun u => χ u label) i) false ((logProfile^[n]) W) D x y
      let M (n : ℕ) (i : Row) (x y : ℝ) :=
        if n=0 then Q 0 i x y*Q 0 i x y*P i
        else if n=1 then 2*Q 0 i x y*Q 1 i x y*P i
        else 2*(Q 1 i x y*Q 1 i x y+Q 0 i x y*Q 2 i x y)*P i
      have hc1 := logProfile_cover W D S hc
      have hc2 := logProfile_cover (logProfile W) D S hc1
      have cq (n : ℕ) (i : Row) (hn : n≤2) : Continuous (Function.uncurry (Q n i)) := by
        interval_cases n
        · exact polynomial_continuous ((fun u => χ u label) i) false W D hD S hc
        · exact polynomial_continuous ((fun u => χ u label) i) false (logProfile W) D hD S hc1
        · exact polynomial_continuous ((fun u => χ u label) i) false (logProfile (logProfile W)) D hD S hc2
      have qx (n : ℕ) (i : Row) (x y : ℝ) (hn : n≤1) :
          HasDerivAt (fun u => Q n i u y) (-Q (n+1) i x y) x := by
        interval_cases n
        · exact polynomial_sigma_deriv ((fun u => χ u label) i) false W D x y hD S hc
        · exact polynomial_sigma_deriv ((fun u => χ u label) i) false (logProfile W) D x y hD S hc1
      have qy (n : ℕ) (i : Row) (x y : ℝ) (hn : n≤1) :
          HasDerivAt (Q n i x) (Complex.I*Q (n+1) i x y) y := by
        interval_cases n
        · exact polynomial_freq_deriv ((fun u => χ u label) i) false W D x y hD S hc
        · exact polynomial_freq_deriv ((fun u => χ u label) i) false (logProfile W) D x y hD S hc1
      have cm (n : ℕ) (i : Row) (hn : n≤2) : Continuous (Function.uncurry (M n i)) := by
        have c0 := cq 0 i (by norm_num)
        have c1 := cq 1 i (by norm_num)
        have c2 := cq 2 i (by norm_num)
        interval_cases n <;> dsimp [M] <;> fun_prop
      have dx (n : ℕ) (i : Row) (x y : ℝ) (hn : n≤1) :
          HasDerivAt (fun u => M n i u y) (-M (n+1) i x y) x := by
        interval_cases n
        · convert ((qx 0 i x y (by norm_num)).mul (qx 0 i x y (by norm_num))).mul_const (P i) using 1
          · ext u; simp [M]
          grind
        · convert (((qx 0 i x y (by norm_num)).mul (qx 1 i x y (by norm_num))).const_mul 2).mul_const (P i) using 1
          · ext u; dsimp [M]; ring
          grind
      have dy (n : ℕ) (i : Row) (x y : ℝ) (hn : n≤1) :
          HasDerivAt (M n i x) (Complex.I*M (n+1) i x y) y := by
        interval_cases n
        · convert ((qy 0 i x y (by norm_num)).mul (qy 0 i x y (by norm_num))).mul_const (P i) using 1
          · ext u; simp [M]
          grind
        · convert (((qy 0 i x y (by norm_num)).mul (qy 1 i x y (by norm_num))).const_mul 2).mul_const (P i) using 1
          · ext u; dsimp [M]; ring
          grind
      have he (n : ℕ) (hn : n≤2) (x : ℝ) (hx : x∈Icc 0 1) (y : ℝ) (hy : y∈Icc (-height) height) :
          ∑ i∈rows, ‖M n i x y‖^2≤16*E := by
        have e00 := hraw 0 0 (by norm_num) x hx y hy
        have e01 := hraw 0 1 (by norm_num) x hx y hy
        have e11 := hraw 1 1 (by norm_num) x hx y hy
        have e02 := hraw 0 2 (by norm_num) x hx y hy
        interval_cases n
        · grind
        · have heq : ∑ i∈rows, ‖M 1 i x y‖^2 =4*∑ i∈rows, ‖Q 0 i x y*Q 1 i x y*P i‖^2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            have hm : M 1 i x y=2*(Q 0 i x y*Q 1 i x y*P i) := by grind
            rw [hm,norm_mul,mul_pow]
            norm_num
          linarith
        · have hh : ∑ i∈rows, ‖M 2 i x y‖^2 ≤
              8*(∑ i∈rows, ‖Q 1 i x y*Q 1 i x y*P i‖^2 +
              ∑ i∈rows, ‖Q 0 i x y*Q 2 i x y*P i‖^2) := by
            rw [←Finset.sum_add_distrib,Finset.mul_sum]
            apply Finset.sum_le_sum
            intro i hi
            have hm : M 2 i x y=2*(Q 1 i x y*Q 1 i x y*P i+Q 0 i x y*Q 2 i x y*P i) := by grind
            rw [hm,norm_mul,mul_pow]
            norm_num
            have hh := OAI.SevenEighths.HeckeDetectorRowwisePlain.norm_sum_sq_le (Q 1 i x y*Q 1 i x y*P i) (Q 0 i x y*Q 2 i x y*P i)
            simp only [norm_mul] at hh
            nlinarith
          linarith
      simpa only [M,ite_true,Q,Function.iterate_zero,id_eq] using
        OAI.SevenEighths.HeckeDetectorRowwise.chain_rowwise rows M cm dx dy 0 1 (-height) height (16*E) (by norm_num) (by linarith) (fun u => (w u).zero.re) (fun u => (w u).frequency) hσ hf he]
