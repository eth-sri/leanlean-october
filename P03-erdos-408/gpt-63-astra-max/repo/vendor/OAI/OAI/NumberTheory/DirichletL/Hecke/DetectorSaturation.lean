module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorCommonFrequency
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicActual

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorNormalized
open scoped Classical
open HeckeFamily HeckeDyadic HeckeDetectorFourier HeckeDetectorProfiles HeckeDetectorDyadicBridge
open HeckeDetectorDyadicProfiles HeckeDetectorFrequency

section
variable (χ : Character)

lemma plainCoefficient_positive (D : ℝ) (hD : 0<D) (s : ℂ) :
    plainCoefficient χ positiveAnnular D s=
      plainCoefficient χ (DyadicTransfer.annularCutoff cutoff) D s := by
  funext J
  unfold plainCoefficient
  rw [positiveAnnular_eq _ <| div_nonneg (Nat.cast_nonneg _) hD.le]

lemma inverseCoefficient_positive (Dstar D : ℝ) (hD : 0<D) (s : ℂ) :
    inverseCoefficient χ cutoff positiveAnnular Dstar D s=
      inverseCoefficient χ cutoff (DyadicTransfer.annularCutoff cutoff) Dstar D s := by
  funext J
  unfold inverseCoefficient
  rw [positiveAnnular_eq _ <| div_nonneg (Nat.cast_nonneg _) hD.le]

theorem phaseProduct_norm (Dstar U : ℝ) (s : ℂ) (j k : ℕ) (t : ℝ)
    (hprod : (2 : ℝ)^j*(2 : ℝ)^k<8*U^21) :
    ‖phaseProduct χ Dstar U s j k t‖ =
      ((2 : ℝ)^j)^(1/2-s.re)*((2 : ℝ)^k)^(1/2-s.re)*
        (‖polynomial χ true (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar <| (2 : ℝ)^j)
            ((2 : ℝ)^j) s.re <| 2*Real.pi*t-s.im‖ *
         ‖polynomial χ false positiveAnnular ((2 : ℝ)^k) s.re <| 2*Real.pi*t-s.im‖) := by
  obtain ⟨hj,hk⟩ := scales_le_eight_terminal (U^21) j k hprod
  have hDj : 0<(2 : ℝ)^j := by positivity
  have hNk : 0<(2 : ℝ)^k := by positivity
  unfold phaseProduct
  rw [norm_mul, ← inverseCoefficient_positive χ Dstar ((2 : ℝ)^j) hDj s,
    ← plainCoefficient_positive χ ((2 : ℝ)^k) hNk s]
  exact pair_phase_norm χ cutoff positiveAnnular positiveAnnular Dstar ((2 : ℝ)^j) ((2 : ℝ)^k)
    hDj hNk s t (fourierSet <| U^21) (fourierSet <| U^21)
    (fourierSet_nonzero <| U^21) (fourierSet_nonzero <| U^21)
    (inverse_annular_covered (U^21) ((2 : ℝ)^j) Dstar hDj hj cutoff positiveAnnular positiveAnnular_zero)
    <| annular_covered (U^21) ((2 : ℝ)^k) hNk hk positiveAnnular positiveAnnular_zero

end

theorem exists_normalized_product (R θ τ : ℝ) (hR : 0≤R)
    (hθ : 0≤θ) (hθ' : θ<3/4) (hτ : 0<τ) :
    ∃ C U₀ : ℝ, 0<C ∧ ∀ U : ℝ, U₀≤U →
      ∀ χ : Character, χ.residue≠1 → ∀ Dstar : ℝ, 2≤Dstar → Dstar≤U ^ᵣ (3/2) →
      (χ.modulus.absNorm : ℝ)≤R*U → ∀ ρ : ℂ,
      (51/100 : ℝ)≤ρ.re → LFunction χ ρ=0 → |ρ.im|≤U^θ →
      ∃ j∈Finset.range <| HeckeDetectorPartition.length (⌈2*U^21⌉₊ : ℝ)+1,
        ∃ k∈Finset.range <| HeckeDetectorPartition.length (⌈2*U^21⌉₊ : ℝ)+1,
          ∃ t : ℝ, ‖t‖≤U^τ ∧
            1≤C*Real.logb 2 U^2*((2 : ℝ)^j)^(1/2-ρ.re)*((2 : ℝ)^k)^(1/2-ρ.re)*
              (‖polynomial χ true (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar <| (2 : ℝ)^j)
                  ((2 : ℝ)^j) ρ.re <| 2*Real.pi*t-ρ.im‖ *
               ‖polynomial χ false positiveAnnular ((2 : ℝ)^k) ρ.re <| 2*Real.pi*t-ρ.im‖) ∧
            (2 : ℝ)^j<4*Dstar ∧ Dstar/8<(2 : ℝ)^j*(2 : ℝ)^k ∧
            (2 : ℝ)^j*(2 : ℝ)^k<8*U^21 := by
  obtain ⟨C,U₀,hC,hbound⟩ := exists_common_frequency_witness R θ τ hR hθ hθ' hτ
  refine ⟨C,U₀,hC,?_⟩
  intro U hU χ hχ Dstar hD hDU hQ ρ hρ hzero hheight
  obtain ⟨j,hj,k,hk,t,ht,hb,hd,hn,hprod⟩ := hbound U hU χ hχ Dstar hD hDU hQ ρ hρ hzero hheight
  refine ⟨j,hj,k,hk,t,ht,?_,hd,hn,hprod⟩
  rw [phaseProduct_norm χ Dstar U ρ j k t hprod] at hb
  convert hb using 1; ring

end OAI.SevenEighths.HeckeDetectorNormalized

namespace OAI.SevenEighths.HeckeDetectorSaturation
open scoped Classical Topology
open Filter HeckeDetectorFrequency

lemma logarithmic_cost_eventually (C ε : ℝ) (hε : 0<ε) :
    ∀ᶠ U : ℝ in atTop, (C*Real.logb 2 U^2)^2≤U^ε := by
  have ht' := logb_square_div_rpow_tendsto (ε/2) (by linarith) |>.pow 2 |>.const_mul <| C^2
  have hbound : ∀ᶠ U : ℝ in atTop,
      C^2*(Real.logb 2 U^2/U^(ε/2))^2≤1 := by
    exact (tendsto_order.mp <| by simpa using ht').2 1 (by norm_num) |>.mono (fun _ h => h.le)
  filter_upwards [hbound,eventually_gt_atTop (0 : ℝ)] with U hb hU
  rw [div_pow, show (U^(ε/2))^2=U^ε by
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
    congr 1
    norm_num] at hb
  have hh := div_le_iff₀ (Real.rpow_pos_of_pos hU ε) |>.mp
    <| show C^2*(Real.logb 2 U^2)^2/U^ε≤1 by simpa only [mul_div_assoc] using hb
  linarith

lemma normalized_product_lower (U r m σ a ε K A B : ℝ)
    (hU : 1<U) (hr : 0≤r) (hm : 0≤m) (hσ : a≤σ)
    (_hK : 0≤K) (_hA : 0≤A) (_hB : 0≤B)
    (hcost : K^2≤U^ε)
    (hprod : 1≤K*(U^r)^(1/2-σ)*(U^m)^(1/2-σ)*(A*B)) :
    U^((2*a-1)*(r+m)-ε)≤A^2*B^2 := by
  have hUp : 0<U := by linarith
  have hcentral : (U^r)^(1/2-σ)*(U^m)^(1/2-σ)=U^((1/2-σ)*(r+m)) := by
    rw [← Real.rpow_mul hUp.le,← Real.rpow_mul hUp.le,← Real.rpow_add hUp]
    congr 1
    ring
  have hp : 1≤K*U^((1/2-σ)*(r+m))*(A*B) := le_of_le_of_eq hprod <| by rw [←hcentral]; ring
  have hsq : 1≤(K*U^((1/2-σ)*(r+m))*(A*B))^2 := by nlinarith
  rw [mul_pow,mul_pow,show (U^((1/2-σ)*(r+m)))^2=U^((1-2*σ)*(r+m)) by
    rw [←Real.rpow_natCast,←Real.rpow_mul hUp.le]
    congr 1
    ring,mul_pow] at hsq
  let q := (2*a-1)*(r+m)-ε
  let L := K^2*U^((1-2*σ)*(r+m))
  have hLq : L*U^q≤1 := by
    calc
      _ ≤ U^ε*U^((1-2*σ)*(r+m))*U^q := by
        bound
      _ ≤ U^0 :=
        le_of_eq_of_le (by rw [←Real.rpow_add hUp,←Real.rpow_add hUp]) <| Real.rpow_le_rpow_of_exponent_le hU.le <| by
        dsimp [q]
        nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (add_nonneg hr hm)]
      _ = 1 := Real.rpow_zero _
  calc
    _ = _ := by ring
    _ ≤ L*U^q*(A^2*B^2) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left hsq <| Real.rpow_nonneg hUp.le _) <| by ring
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_right hLq <| by positivity) <| by ring

open HeckeFamily HeckeDyadic HeckeDetectorDyadicActual HeckeDetectorDyadicProfiles
open HeckeDetectorProfiles

theorem actual_saturation (R dmax τ ε e κ η Clower : ℝ)
    (hR : 0≤R) (hdmax : 0≤dmax) (hτ : 0<τ) (hε : 0<ε)
    (he : 0<e) (he' : e<1/1000) (hκ : 0<κ) (hκ' : κ≤1) (hη : 0≤η)
    (hbudget : 12*e*(R+2)+8*κ+2*η≤ε/2) (hClower : 0≤Clower) :
    ∃ U₀ : ℝ, ∀ Z d : ℝ, 1≤Z → 0≤d → d≤dmax → 2<Z^τ →
      U₀≤Z^d → 1<Z^d →
      ∀ {ι : Type*} [Fintype ι] (χ : ι→Character)
        (hχ : ∀ j, (χ j).residue≠1) (a : ℝ) (i : ℕ),
        51/100≤a → a≤1 →
        HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*(Z^τ))<a+2*e →
        ∀ j : ι, ∀ Dstar r m σ freq : ℝ,
        (χ j).modulus.absNorm≤Z^d → 0<Dstar →
        0≤r → r≤R → 0≤m → m≤R → (Z^d)^r≤4*Dstar →
        a≤σ → σ≤1 → |freq|+(Z^τ)/2≤(3*i+2 : ℕ)*(Z^τ) →
        (3+(3*i+2 : ℕ)*(Z^τ))^4≤(Z^d)^η →
        let M := polynomial (χ j) true
          (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar <| (Z^d)^r)
          ((Z^d)^r) σ freq
        let S := polynomial (χ j) false positiveAnnular ((Z^d)^m) σ freq
        1≤Clower*(Real.logb 2 <| Z^d)^2*((Z^d)^r)^(1/2-σ)*((Z^d)^m)^(1/2-σ)*(‖M‖*‖S‖) →
        m≤1/2+75*ε ∧ (Z^d)^((2*a-1)*r-2*ε)≤‖M‖^2 ∧
          (Z^d)^((2*a-1)*m-2*ε)≤‖S‖^2 := by
  obtain ⟨Cu,hCu,hupper⟩ := simultaneous_upper R dmax τ (ε/2) e κ η
    hR hdmax hτ (by linarith) he he' hκ hκ' hη hbudget
  obtain ⟨U₀,hU₀⟩ := Filter.eventually_atTop.mp <| (logarithmic_cost_eventually Clower ε hε).and
    <| constant_absorbed_eventually Cu (ε/2) <| by linarith
  refine ⟨U₀,?_⟩
  intro Z d hZ hd hd' hT hlarge hU ι _ χ hχ a i ha ha' hmax j Dstar r m σ freq
    hQ hDs hr hrR hm hmR hratio hσ hσ' hfreq hheight M S hprod
  obtain ⟨hcost,hconst⟩ := hU₀ (Z^d) hlarge
  obtain ⟨hMu,hSu⟩ := hupper Z d hZ hd hd' hT χ hχ a i ha ha' hmax j Dstar r m σ freq
    hQ hDs hr hrR hm hmR hratio (ha.trans hσ) hσ' hfreq hheight
  have hp := normalized_product_lower (Z^d) r m σ a ε
    (Clower*(Real.logb 2 <| Z^d)^2) ‖M‖ ‖S‖ hU hr hm hσ
    (mul_nonneg hClower <| sq_nonneg _) (norm_nonneg _) (norm_nonneg _) hcost hprod
  have hbound (x : ℝ) : Cu*(Z^d)^(x+ε/2)≤(Z^d)^(x+ε) := le_of_le_of_eq (mul_le_mul_of_nonneg_right hconst <| Real.rpow_nonneg (by linarith) _) <| by rw [←Real.rpow_add (by linarith : 0<Z^d)]; congr 1; ring
  exact Detector.simultaneous_saturation hU (by linarith) hε.le (sq_nonneg _) (sq_nonneg _)
    hp (hMu.trans <| hbound _) <| hSu.trans <| hbound _

end OAI.SevenEighths.HeckeDetectorSaturation
