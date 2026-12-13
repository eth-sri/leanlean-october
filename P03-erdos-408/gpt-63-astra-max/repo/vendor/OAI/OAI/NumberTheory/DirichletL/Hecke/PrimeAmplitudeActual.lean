module

public import OAI.NumberTheory.DirichletL.Hecke.PrimeScale
public import OAI.NumberTheory.DirichletL.Hecke.DetectorSlotSelection

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckePrimeAmplitudeBins
open scoped Classical

section
variable (P cap mesh : ℝ) (Q : ℂ)

def amplitude : ℝ :=
  if Q=0 then 0 else min cap <| max 0 <| mesh*(⌊Real.log ‖Q‖/(mesh*Real.log P)⌋ : ℤ)

theorem amplitude_bounds (hcap : 0≤cap) :
    0≤amplitude P cap mesh Q ∧ amplitude P cap mesh Q≤cap := by
  unfold amplitude
  split_ifs
  · exact ⟨le_rfl,hcap⟩
  grind

variable (hP : 1<P) (hm : 0<mesh)
include hP hm

theorem amplitude_upper (hbound : ‖Q‖≤P^(cap+mesh)) :
    ‖Q‖≤P^(amplitude P cap mesh Q+mesh) := by
  by_cases hQ : Q=0
  · subst Q
    simp only [norm_zero,amplitude,ite_true,zero_add]
    positivity
  have hl := Real.log_pos hP
  have hd := mul_pos hm hl
  let n := ⌊Real.log ‖Q‖/(mesh*Real.log P)⌋
  by_cases hc : cap≤max 0 (mesh*(n : ℝ))
  · simpa [amplitude,hQ,n,min_eq_left hc] using hbound
  · rw [show amplitude P cap mesh Q=max 0 (mesh*(n : ℝ)) by
        simp only [amplitude,ite_eq_right hQ]
        exact min_eq_right <| le_of_not_ge hc]
    apply Real.le_rpow_iff_log_le (norm_pos_iff.mpr hQ) (by linarith : 0<P) |>.mpr
    have hn : Real.log ‖Q‖/(mesh*Real.log P)<(n : ℝ)+1 := Int.lt_floor_add_one _
    have hn' := div_lt_iff₀ hd |>.mp hn
    have hg := mul_le_mul_of_nonneg_right (le_max_right 0 <| mesh*(n : ℝ)) hl.le
    nlinarith

theorem amplitude_lower (hg : 0<amplitude P cap mesh Q) :
    P^amplitude P cap mesh Q≤‖Q‖ := by
  have hQ : Q≠0 := by intro h; simp [amplitude,h] at hg
  have hl := Real.log_pos hP
  have hd := mul_pos hm hl
  let n := ⌊Real.log ‖Q‖/(mesh*Real.log P)⌋
  have hpos : 0<mesh*(n : ℝ) := by
    have ht : 0<max 0 (mesh*(n : ℝ)) := hg.trans_le <| by
      simp only [amplitude,ite_eq_right hQ]
      exact min_le_right _ _
    exact lt_max_iff.mp ht |>.resolve_left <| lt_irrefl _
  have he : amplitude P cap mesh Q=min cap (mesh*(n : ℝ)) := by
    simp only [amplitude,ite_eq_right hQ]
    rw [max_eq_right hpos.le]
  have hn : (n : ℝ)≤Real.log ‖Q‖/(mesh*Real.log P) := Int.floor_le _
  have hn' := le_div_iff₀ hd |>.mp hn
  have hb : amplitude P cap mesh Q*Real.log P≤Real.log ‖Q‖ := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_right (min_le_right cap <| mesh*(n : ℝ)) hl.le
    nlinarith
  apply Real.log_le_log_iff (Real.rpow_pos_of_pos (by linarith) _) (norm_pos_iff.mpr hQ) |>.mp
  rw [Real.log_rpow (by linarith : 0<P)]
  exact hb

end

def labels (cap mesh : ℝ) : Finset ℝ :=
  insert 0 <| insert cap <| Finset.Icc (0 : ℤ) ⌈cap/mesh⌉ |>.image fun n : ℤ => mesh*(n : ℝ)

theorem amplitude_mem_labels (P cap mesh : ℝ) (Q : ℂ) (hm : 0<mesh) :
    amplitude P cap mesh Q∈labels cap mesh := by
  by_cases hQ : Q=0
  · simp [amplitude,hQ,labels]
  let n := ⌊Real.log ‖Q‖/(mesh*Real.log P)⌋
  rw [show amplitude P cap mesh Q=min cap (max 0 <| mesh*(n : ℝ)) by
    simp only [amplitude,ite_eq_right hQ]
    rfl]
  by_cases hc : cap≤max 0 (mesh*(n : ℝ))
  · rw [min_eq_left hc]
    simp [labels]
  rw [min_eq_right <| le_of_not_ge hc]
  by_cases hn : mesh*(n : ℝ)≤0
  · rw [max_eq_left hn]
    simp [labels]
  rw [max_eq_right (lt_of_not_ge hn).le]
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  refine ⟨n,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
  · have hh : (0 : ℝ)≤(n : ℝ) := by nlinarith
    exact_mod_cast hh
  · have hh : (n : ℝ)≤cap/mesh := by
      apply le_div_iff₀ hm |>.mpr
      have hlt : max 0 (mesh*(n : ℝ))<cap := lt_of_not_ge hc
      have : mesh*(n : ℝ)≤max 0 (mesh*(n : ℝ)) := le_max_right _ _
      nlinarith
    exact_mod_cast hh.trans <| Int.le_ceil _

theorem squared_spike (U w cap mesh : ℝ) (Q : ℂ) (hU : 1<U) (hw : 0<w)
    (hm : 0<mesh) (hg : 0<amplitude (U^w) cap mesh Q) :
    U^(2*w*amplitude (U^w) cap mesh Q)≤‖Q‖^2 := by
  have hb := amplitude_lower (U^w) cap mesh Q (Real.one_lt_rpow hU hw) hm hg
  convert (sq_le_sq₀ (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _) (norm_nonneg _) |>.mpr hb) using 1
  rw [←Real.rpow_natCast,←Real.rpow_mul <| Real.rpow_nonneg (by linarith : (0 : ℝ)≤U) _,
    ←Real.rpow_mul (by linarith : (0 : ℝ)≤U)]
  congr 1
  ring

theorem common_bin_selection {ι : Type*} (slots : Finset ι) (w g : ι→ℝ)
    (U δ mesh binWidth q z : ℝ) (hU : 1<U) (hδ : 0≤δ) (hmesh : 0≤mesh)
    (hbin : 0<binWidth) (hw : ∀ i∈slots, 0<w i) (hwm : ∀ i∈slots, w i≤mesh)
    (hg : ∀ i∈slots, 0≤g i ∧ g i≤δ/2)
    (hq : 0≤q) (hqδ : q≤δ/2) (hz : 0≤z)
    (hzs : z≤∑ i∈slots,w i) (hmean : q*(∑ i∈slots,w i)≤∑ i∈slots,w i*g i) :
    ∃ T : Finset ι, T⊆slots ∧ (∀ i∈T,0<g i) ∧ (∑ i∈T,w i)≤z ∧
      ∀ Q : ι→ℂ, (∀ i∈slots,amplitude (U^w i) (δ/2) binWidth (Q i)=g i) →
        U^(2*q*z-δ*mesh)≤‖∏ i∈T,Q i‖^2 := by
  obtain ⟨T,hTs,hTp,hTw,hTb⟩ := HeckeDetectorSlotSelection.selected_product_spike
    slots w g U δ mesh q z hU.le hδ hmesh (fun i hi => hw i hi |>.le) hwm
    (fun i hi => hg i hi |>.2) hq hqδ hz hzs <| by
      convert hmean using 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [max_eq_left (hg i hi).1]
  refine ⟨T,hTs,hTp,hTw,?_⟩
  intro Q hQ
  apply hTb Q
  intro i hi hgi
  rw [←hQ i hi] at hgi ⊢
  exact squared_spike U (w i) (δ/2) binWidth (Q i) hU (hw i hi) hbin hgi

open Filter
open scoped Topology

variable (C dmin rmin ε mesh : ℝ) (hd : 0<dmin) (hr : 0<rmin) (hmesh : 0<mesh)
  (hgap : ε<rmin*mesh)
include hd hmesh hgap

theorem upper_allowance_eventually :
    ∀ᶠ Z : ℝ in atTop, ∀ d r cap : ℝ, dmin≤d → rmin≤r →
      C*(Z^d)^(cap*r+ε)≤((Z^d)^r)^(cap+mesh) := by
  filter_upwards [(HeckeDyadic.constant_absorbed_eventually C (dmin*(rmin*mesh-ε))
    <| mul_pos hd <| by linarith),eventually_ge_atTop (1 : ℝ)] with Z hC hZ
  intro d r cap hd' hr'
  have hZp : 0<Z := by linarith
  have hU : 0<Z^d := Real.rpow_pos_of_pos hZp _
  have hgr : rmin*mesh-ε≤r*mesh-ε := by nlinarith
  have hc : C≤(Z^d)^(r*mesh-ε) := by
    apply hC.trans
    rw [←Real.rpow_mul hZp.le]
    exact Real.rpow_le_rpow_of_exponent_le hZ <| mul_le_mul hd' hgr (by linarith) (hd.trans_le hd').le
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hc <| Real.rpow_nonneg hU.le _) <| by
      rw [←Real.rpow_add hU,←Real.rpow_mul hU.le]
      congr 1
      ring

include hr in
theorem actual_bins_eventually :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin≤d → ∀ r cap : ℝ, rmin≤r → 0≤cap →
      ∀ Q : ℂ, ‖Q‖≤C*(Z^d)^(cap*r+ε) →
      0≤amplitude ((Z^d)^r) cap mesh Q ∧
      amplitude ((Z^d)^r) cap mesh Q≤cap ∧
      amplitude ((Z^d)^r) cap mesh Q∈labels cap mesh ∧
      ‖Q‖≤((Z^d)^r)^(amplitude ((Z^d)^r) cap mesh Q+mesh) ∧
      (0<amplitude ((Z^d)^r) cap mesh Q →
        (Z^d)^(2*r*amplitude ((Z^d)^r) cap mesh Q)≤‖Q‖^2) := by
  filter_upwards [upper_allowance_eventually C dmin rmin ε mesh hd hmesh hgap,
    eventually_gt_atTop (1 : ℝ)] with Z hallow hZ
  intro d hd' r cap hr' hcap Q hQ
  have hU := Real.one_lt_rpow hZ <| hd.trans_le hd'
  have hb := amplitude_bounds ((Z^d)^r) cap mesh Q hcap
  exact ⟨hb.1,hb.2,amplitude_mem_labels _ cap mesh Q hmesh,
    amplitude_upper _ cap mesh Q (Real.one_lt_rpow hU <| hr.trans_le hr') hmesh <| hQ.trans <| hallow d r cap hd' hr',
    squared_spike (Z^d) r cap mesh Q hU (hr.trans_le hr') hmesh⟩

end OAI.SevenEighths.HeckePrimeAmplitudeBins

namespace OAI.SevenEighths.HeckePrimeAmplitudeActual
open Filter Set
open scoped Topology ContDiff
open HeckeFamily HeckePrimeRay HeckePrimeAmplitudeBins
variable (M : Ideal O) [NeZero M]

local instance : Finite <| O ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem ray_amplitude_bins (W : ℝ→ℂ) (A B : ℝ) (hA : 0<A)
    (hWs : Function.support W⊆Icc A B) (hW : ContDiff ℝ ∞ W)
    (R dmin dmax rmin τ ε e κ η mesh σmin σmax : ℝ)
    (hR : 0≤R) (hdmin : 0<dmin) (hdmax : 0≤dmax) (hrmin : 0<rmin)
    (hτ : 0<τ) (hε : 0<ε) (he : 0<e) (he' : e<1/1000)
    (hκ : 0<κ) (hη : 0≤η) (hmesh : 0<mesh)
    (hbudget : 8*e*R+κ≤ε) (hgap : ε<rmin*mesh) :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin≤d → d≤dmax → 2≤Z^d → 2<Z^τ →
    ∀ (χ : Character) (hχ : ∀ θ : RayQuotient.Characters M H,
      (twistedFamily M H hH χ θ).residue≠1) (a : ℝ) (i : ℕ),
      51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum (twistedFamily M H hH χ) hχ (3*(i+1 : ℕ)*Z^τ)<a+2*e →
    ∀ r σ freq : ℝ, rmin≤r → r≤R → σmin≤σ → σ≤σmax →
      (∀ θ : RayQuotient.Characters M H,(twistedFamily M H hH χ θ).modulus.absNorm≤Z^d) →
      |freq|+Z^τ/2≤(3*i+2 : ℕ)*Z^τ → (3+(3*i+2 : ℕ)*Z^τ)^2≤(Z^d)^η →
    let Q := rayPrimePolynomial M H χ W B ((Z^d)^r) σ freq
    let g := amplitude ((Z^d)^r) (a-1/2) mesh Q
    0≤g ∧ g≤a-1/2 ∧ g∈labels (a-1/2) mesh ∧
      ‖Q‖≤((Z^d)^r)^(g+mesh) ∧ (0<g → (Z^d)^(2*r*g)≤‖Q‖^2) := by
  obtain ⟨C,hC,hbound⟩ := ray_prime_bin_bound M H hH W A B hA hWs hW
    R dmax τ ε e κ η σmin σmax hR hdmax hτ hε he he' hκ hη hbudget
  have hbins := actual_bins_eventually C dmin rmin ε mesh hdmin hrmin hmesh hgap
  filter_upwards [hbins,(HeckePrimeScale.log_scale_eventually dmin rmin
    (2*(|Real.log A|+|Real.log B|)+1) hdmin hrmin),eventually_ge_atTop (1 : ℝ)] with Z hb hl hZ
  intro d hd hd' hU hT χ hχ a i ha ha' hmax r σ freq hr hr' hσ hσ' hQ hf ht
  exact hb d hd r (a-1/2) hr (by linarith) _ <| hbound Z d hZ (hdmin.trans_le hd).le hd' hU hT χ hχ a i
    ha ha' hmax r σ freq (hrmin.trans_le hr).le hr' hσ hσ' (hl d r hd hr) hQ hf ht

end OAI.SevenEighths.HeckePrimeAmplitudeActual
