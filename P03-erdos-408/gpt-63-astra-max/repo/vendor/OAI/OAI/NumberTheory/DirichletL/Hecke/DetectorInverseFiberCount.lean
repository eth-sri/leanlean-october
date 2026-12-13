module

public import OAI.NumberTheory.DirichletL.Endpoint
public import OAI.NumberTheory.DirichletL.Hecke.DetectorSupportedWitness
public import OAI.NumberTheory.DirichletL.Hecke.PrimeAmplitudeActual
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRelativePrime
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorRowCount

theorem count_bound_of_source_branches (B C U δ x Δ t r m ε ν γ : ℝ)
    (hC : 0≤C) (hU : 1≤U) (hδ : 0≤δ) (hδ' : δ≤5/6)
    (hx : 0≤x) (hx' : x≤1/2) (hΔ : 0≤Δ) (hΔ' : Δ≤1/8)
    (ht : 1≤t) (ht' : t≤3/2) (hν : 0≤ν) (hγ : 0≤γ)
    (hleft : t-r-γ≤m) (hright : r≤t+γ)
    (hI0 : B≤C*U^(max 1 ((1+5*r)/6)-δ*r+ε))
    (hP0 : B≤C*U^(1-2*δ*m+ε))
    (hI : 23/37≤r → r<1 → ν<(1-r)/2 → B≤C*U^(inverseExponent δ x r+ε))
    (hP : r≤crossing x t → m<1/2 → ν<(1-2*m)/(9/2+12*Δ) →
      B≤C*U^(1-2*δ*m-2*(δ*x)*(1-2*m)/(9/2+12*Δ)+ε)) :
    B≤C*U^(max (shortExponent δ x t) (longExponent δ t)+Δ/4+ε+6*ν+5*γ) := by
  let target := max (shortExponent δ x t) (longExponent δ t)+Δ/4+ε+6*ν+5*γ
  have hshort : shortExponent δ x t≤max (shortExponent δ x t) (longExponent δ t) := le_max_left _ _
  have hlong : longExponent δ t≤max (shortExponent δ x t) (longExponent δ t) := le_max_right _ _
  have hbase := short_ge_base hδ hx hx' ht'
  have hcross := crossing_bounds hx hx' ht ht'
  have hchoose := selected_short_bound (t:=t) (r:=r) hδ hx hx'
  have promote (p : ℝ) (hp : B≤C*U^p) (hpt : p≤target) :=
    hp.trans <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU hpt) hC
  by_cases hr1 : 1≤r
  · rw [max_eq_right <| by linarith] at hI0
    apply promote _ hI0
    have hl := long_count_bound hδ' hγ hright
    dsimp [target]
    have hcγ : (5/6-δ)*γ≤γ := by nlinarith [mul_nonneg hδ hγ]
    nlinarith
  have hr1' := lt_of_not_ge hr1
  rw [max_eq_left <| by linarith] at hI0
  by_cases hrc : crossing x t≤r
  · by_cases hcap : (1-r)/2≤ν
    · apply promote _ hI0
      have hz := inverse_zero_capacity hδ hcap
      have hv : 2*δ*ν≤6*ν := by nlinarith [mul_nonneg (sub_nonneg.mpr hδ') hν]
      dsimp [target]
      linarith
    grind
  have hrc' := lt_of_not_ge hrc |>.le
  by_cases hm : 1/2≤m
  · apply promote _ hP0
    have hm' := mul_le_mul_of_nonneg_left hm hδ
    dsimp [target]
    linarith
  have hm' := lt_of_not_ge hm
  by_cases hcap : (1-2*m)/(9/2+12*Δ)≤ν
  · apply promote _ hP0
    have hk0 : 0<3/4+2*Δ := by linarith
    have hz := plain_zero_capacity hδ hk0 (by linarith) hν
      <| show (1-2*m)/(6*(3/4+2*Δ))≤ν by convert hcap using 1; ring
    have hv : 6*δ*ν≤6*ν := by nlinarith [mul_nonneg (sub_nonneg.mpr hδ') hν]
    dsimp [target]
    linarith
  · apply promote _ <| hP hrc' hm' <| lt_of_not_ge hcap
    have hp := plain_capacity_comparison hδ (show δ≤1 by linarith) hx hx' hΔ hΔ'
      (by linarith [hcross.2.2.1]) hm'.le hγ hleft
    have hs := hchoose.1 hrc'
    dsimp [target]
    linarith

end OAI.SevenEighths.HeckeDetectorRowCount

namespace OAI.SevenEighths.HeckeDetectorBranchBudget
open HeckeDetectorRowCount

def commonLoss (ε εm mesh ν : ℝ) : ℝ := 154*ε+εm+mesh+ν

theorem no_slot_inverse_loss (r δ ε εm mesh ν : ℝ)
    (hε : 0≤ε) (hm : 0≤mesh) (hν : 0≤ν) :
    max 1 ((1+5*r)/6)-δ*r+2*ε+εm≤
      max 1 ((1+5*r)/6)-δ*r+commonLoss ε εm mesh ν := by
  unfold commonLoss
  linarith

theorem no_slot_plain_loss (m δ ε εm mesh ν : ℝ)
    (hε : 0≤ε) (hm : m≤1/2+75*ε) (hmesh : 0≤mesh) (hν : 0≤ν) :
    max 1 (2*m)-2*δ*m+4*ε+εm≤1-2*δ*m+commonLoss ε εm mesh ν := by
  have hx : max 1 (2*m)≤1+150*ε := max_le (by linarith) <| by linarith
  unfold commonLoss
  linarith

theorem inverse_marked_loss (r δ x ε εm mesh ν : ℝ)
    (hδ : 0≤δ) (hδ1 : δ≤1) (_hx : 0≤x) (hx1 : x≤1/2)
    (hε : 0≤ε) (hmesh : 0≤mesh) (hν : 0≤ν) :
    1-δ*r-2*(δ*x)*((1-r)/2-ν)+2*ε+δ*mesh+εm≤
      inverseExponent δ x r+commonLoss ε εm mesh ν := by
  have hq : 2*(δ*x)≤1 := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hx1), hδ1]
  have hm := mul_le_mul_of_nonneg_right hδ1 hmesh
  have hn := mul_le_mul_of_nonneg_right hq hν
  unfold inverseExponent commonLoss
  nlinarith

theorem plain_marked_loss (m δ x Δ ε εm mesh ν : ℝ)
    (hδ : 0≤δ) (hδ1 : δ≤1) (_hx : 0≤x) (hx1 : x≤1/2)
    (hε : 0≤ε) (hmesh : 0≤mesh) (hν : 0≤ν) :
    1-2*δ*m-2*(δ*x)*((1-2*m)/(9/2+12*Δ)-ν)+4*ε+δ*mesh+εm≤
      1-2*δ*m-2*(δ*x)*(1-2*m)/(9/2+12*Δ)+commonLoss ε εm mesh ν := by
  have hq : 2*(δ*x)≤1 := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hx1), hδ1]
  have hm := mul_le_mul_of_nonneg_right hδ1 hmesh
  have hn := mul_le_mul_of_nonneg_right hq hν
  unfold commonLoss
  grind

theorem inverse_requested_capacity (r ν : ℝ) (hr : 23/37≤r) (_hr1 : r<1)
    (hν : 0<ν) (hνcap : ν<(1-r)/2) :
    0≤(1-r)/2-ν ∧ (1-r)/2-ν≤7/37 ∧
      r+2*((1-r)/2-ν)<1 ∧ 2*r+8*((1-r)/2-ν)<3 := by
  grind

theorem plain_requested_capacity (Δ x t r m ε ν : ℝ)
    (hΔ : 0≤Δ) (hx : 0≤x) (hx1 : x≤1/2) (ht : 1≤t) (ht1 : t≤3/2)
    (hr : r≤crossing x t) (hleft : t-r-ε≤m) (hε : ε≤1/12)
    (hν : 0≤ν) (hνcap : ν<(1-2*m)/(9/2+12*Δ)) :
    0≤(1-2*m)/(9/2+12*Δ)-ν ∧ (1-2*m)/(9/2+12*Δ)-ν≤7/37 ∧
      2*m+6*(3/4+2*Δ)*((1-2*m)/(9/2+12*Δ)-ν)≤1 := by
  have hcross := crossing_bounds hx hx1 ht ht1
  have hd : 0<9/2+12*Δ := by linarith
  have hc : (1-2*m)/(9/2+12*Δ)≤7/37 := div_le_iff₀ hd |>.mpr <| by nlinarith
  refine ⟨by linarith,by linarith,?_⟩
  rw [show 6*(3/4+2*Δ)=9/2+12*Δ by ring,mul_sub,mul_div_cancel₀ _ hd.ne']
  nlinarith [mul_nonneg hd.le hν]

end OAI.SevenEighths.HeckeDetectorBranchBudget

namespace OAI.SevenEighths.HeckeDetectorRowCount

lemma denominator_endpoint (x : ℝ) : denominator x=Endpoint.denominator (1/2-x) := by
  unfold denominator Endpoint.denominator
  ring

lemma primeWeight_endpoint (x : ℝ) : primeWeight x=Endpoint.primeWeight (1/2-x) := by
  unfold primeWeight Endpoint.primeWeight
  ring

section
variable {δ x : ℝ} (hδ : 0≤δ) (hδ' : δ≤5/6) (hx : 0≤x) (hx' : x≤1/2)
include hδ hδ' hx hx'

theorem balanced_cutoff_bounds :
    1≤Endpoint.balancedCutoff δ (1/2-x) ∧ Endpoint.balancedCutoff δ (1/2-x)≤3/2 := by
  have hy : 0≤1/2-x := by linarith
  have hy' : 1/2-x≤1/2 := by linarith
  have hd := Endpoint.denominator_bounds hy hy'
  have hp := Endpoint.primeWeight_bounds hy hy'
  have hJp : 0<Endpoint.balanceDenominator δ (1/2-x) := by linarith [(Endpoint.balanceDenominator_bounds hδ hδ' hy hy').1]
  unfold Endpoint.balancedCutoff
  constructor
  · exact le_add_of_nonneg_right <| div_nonneg (mul_nonneg hδ <| by linarith [hp.1]) <| by positivity
  · have hnum : δ*Endpoint.primeWeight (1/2-x)≤Endpoint.balanceDenominator δ (1/2-x) := by
      unfold Endpoint.balanceDenominator
      have hh := mul_nonneg (sub_nonneg.mpr hδ') <| show 0≤Endpoint.denominator (1/2-x) by linarith [hd.1]
      linarith
    have hh : δ*Endpoint.primeWeight (1/2-x)/(2*Endpoint.balanceDenominator δ (1/2-x))≤1/2 :=
      div_le_iff₀ (by positivity) |>.mpr <| by linarith
    linarith

theorem balanced_count_identity :
    max (shortExponent δ x <| Endpoint.balancedCutoff δ <| 1/2-x)
        (longExponent δ <| Endpoint.balancedCutoff δ <| 1/2-x) =
      Endpoint.balancedRowCount δ (1/2-x) := by
  have hy : 0≤1/2-x := by linarith
  have hy' : 1/2-x≤1/2 := by linarith
  have hDb : 0<Endpoint.denominator (1/2-x) := by
    linarith [(Endpoint.denominator_bounds hy hy').1]
  have hJb : 0<Endpoint.balanceDenominator δ (1/2-x) := by
    linarith [(Endpoint.balanceDenominator_bounds hδ hδ' hy hy').1]
  have hl : longExponent δ (Endpoint.balancedCutoff δ <| 1/2-x)=
      Endpoint.balancedRowCount δ (1/2-x) := by
    unfold longExponent Endpoint.balancedRowCount
    ring
  have hs : shortExponent δ x (Endpoint.balancedCutoff δ <| 1/2-x)=
      Endpoint.balancedRowCount δ (1/2-x) := by
    unfold shortExponent
    rw [denominator_endpoint,primeWeight_endpoint]
    unfold Endpoint.balancedRowCount Endpoint.balancedCutoff
    generalize hDd : Endpoint.denominator (1/2-x) = D at *
    generalize hPd : Endpoint.primeWeight (1/2-x) = P at *
    generalize hJd : Endpoint.balanceDenominator δ (1/2-x) = J at *
    have hJdef : J=(5/6-δ)*D+δ*P := by
      rw [←hJd, Endpoint.balanceDenominator, hDd, hPd]
    have hD : D ≠ 0 := hDb.ne'
    field_simp [hD,hJb.ne']
    rw [hJdef]
    ring
  rw [hl,hs,max_self]

end

theorem high_bin_count {B C U δ r ε γ : ℝ}
    (hC : 0≤C) (hU : 1≤U) (hδ : 5/6≤δ) (hδ' : δ≤1)
    (hγ : 0≤γ) (hr : 1-γ≤r)
    (hI : B≤C*U^(max 1 ((1+5*r)/6)-δ*r+ε)) :
    B≤C*U^(1-δ+ε+γ) := by
  apply hI.trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_le hU
  by_cases hr1 : 1≤r
  · rw [max_eq_right <| show 1≤(1+5*r)/6 by linarith]
    nlinarith
  · rw [max_eq_left <| show (1+5*r)/6≤1 by linarith]
    nlinarith

end OAI.SevenEighths.HeckeDetectorRowCount

namespace OAI.SevenEighths.HeckeDetectorAdaptiveCutoff
open scoped Classical
open HeckeDetectorRowCount

variable (δ q : ℝ)

def cutoff : ℝ :=
  if δ≤5/6 then Endpoint.balancedCutoff δ <| 1/2-min (1/2) (max 0 <| q/δ) else 3/2

theorem cutoff_bounds (hδ : 0≤δ) : 1≤cutoff δ q ∧ cutoff δ q≤3/2 := by
  unfold cutoff
  split_ifs with hd
  · exact balanced_cutoff_bounds hδ hd (le_min (by norm_num) <| le_max_left _ _) <| min_le_left _ _
  · norm_num

theorem cutoff_eq_balanced (hδ : 0<δ) (hd : δ≤5/6)
    (hq : 0≤q) (hq' : q≤δ/2) :
    cutoff δ q=Endpoint.balancedCutoff δ (1/2-q/δ) := by
  have hx' : q/δ≤1/2 := div_le_iff₀ hδ |>.mpr <| by linarith
  simp only [cutoff,ite_eq_left hd,max_eq_right <| div_nonneg hq hδ.le,min_eq_right hx']

theorem cutoff_eq_high (hδ : 5/6<δ) : cutoff δ q=3/2 := by
  simp only [cutoff,ite_eq_right <| not_le_of_gt hδ]

end OAI.SevenEighths.HeckeDetectorAdaptiveCutoff

namespace OAI.SevenEighths.HeckeDetectorPhysicalSelection
open scoped Classical
open HeckeFamily HeckePrimeAmplitudeBins
variable (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)

def physical {Row Slot : Type*} (row : Row→O) (W : Slot→ℝ→ℂ)
    (b w : Slot→ℝ) (z : Slot→ℂ) (U : ℝ) (u : Row) (s : Slot) : ℂ :=
  HeckePrimeRow.canonicalPrimeAmplitude M H (row u) (W s) (b s) (U^w s) <| z s

section
variable {Slot : Type*} (slots : Finset Slot) (w g : Slot→ℝ)

def weightedMean : ℝ :=
  (∑ s∈slots,w s*g s)/(∑ s∈slots,w s)

theorem weightedMean_bounds
    (δ : ℝ) (hw : ∀ s∈slots,0≤w s) (hL : 0<∑ s∈slots,w s)
    (hg : ∀ s∈slots,0≤g s ∧ g s≤δ/2) :
    0≤weightedMean slots w g ∧ weightedMean slots w g≤δ/2 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun s hs => mul_nonneg (hw s hs) (hg s hs).1) hL.le
  · apply div_le_iff₀ hL |>.mpr
    exact le_of_le_of_eq (Finset.sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_left (hg s hs).2 <| hw s hs) <| by rw [←Finset.sum_mul]; ring

end

omit [NeZero M] in
theorem select_physical_product {Row Slot : Type*} (rows : Finset Row) (hne : rows.Nonempty)
    (slots : Finset Slot) (row : Row→O) (W : Slot→ℝ→ℂ) (b w g : Slot→ℝ)
    (zs : Slot→ℂ) (U δ mesh binWidth z : ℝ)
    (hU : 1<U) (hδ : 0≤δ) (hmesh : 0≤mesh) (hbin : 0<binWidth)
    (hw : ∀ s∈slots,0<w s) (hwm : ∀ s∈slots,w s≤mesh)
    (hL : 0<∑ s∈slots,w s) (hz : 0≤z) (hzL : z≤∑ s∈slots,w s)
    (hbins : ∀ u∈rows,∀ s∈slots,
      amplitude (U^w s) (δ/2) binWidth (physical M H row W b w zs U u s)=g s) :
    ∃ selected : Finset Slot, selected⊆slots ∧ (∀ s∈selected,0<g s) ∧
      (∑ s∈selected,w s)≤z ∧
      ∀ u∈rows, U^(2*weightedMean slots w g*z-δ*mesh)≤
        ‖∏ s∈selected,physical M H row W b w zs U u s‖^2 := by
  obtain ⟨u0,hu0⟩ := hne
  have hg (s : Slot) (hs : s∈slots) : 0≤g s ∧ g s≤δ/2 := by
    rw [←hbins u0 hu0 s hs]
    exact amplitude_bounds _ _ _ _ <| by positivity
  obtain ⟨hq,hqδ⟩ := weightedMean_bounds slots w g δ (fun s hs => hw s hs |>.le) hL hg
  obtain ⟨selected,hsub,hpositive,hlen,hspike⟩ := common_bin_selection slots w g U δ mesh binWidth
    (weightedMean slots w g) z hU hδ hmesh hbin hw hwm hg hq hqδ hz hzL <| by
      unfold weightedMean
      rw [div_mul_cancel₀ _ hL.ne']
  grind

end OAI.SevenEighths.HeckeDetectorPhysicalSelection

namespace OAI.SevenEighths.HeckeDetectorFiberSpikes
open scoped Classical
open Set HeckeFamily HeckeDyadic HeckeDetectorWitnessRows HeckeDetectorProfiles
open HeckeDetectorDyadicProfiles

theorem fiber_spikes {Row Label : Type*} (rows : Finset Row) (χ : Row→Label→Character)
    (U a ε tstar T allowance : ℝ) (i : ℕ) (hU : 1<U) (ha : 0≤a)
    (w : ∀ u, Witness (χ u) U a ε tstar T allowance i)
    (label : Label) (J K : Fin <| dyadicLength U)
    (hlabel : ∀ u∈rows,(w u).label=label)
    (hJ : ∀ u∈rows,(w u).left=J) (hK : ∀ u∈rows,(w u).right=K) :
    let r := Real.logb U <| (2 : ℝ)^J.val
    let m := Real.logb U <| (2 : ℝ)^K.val
    ∀ u∈rows,
      (w u).zero.re∈Icc (0 : ℝ) 1 ∧
      |w u |>.frequency|≤2*Real.pi*allowance+(3*i : ℕ)*T ∧
      U^((2*a-1)*r-2*ε)≤
        ‖polynomial (χ u label) true
          (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular (U^tstar) <| U^r)
          (U^r) (w u).zero.re (w u).frequency‖^2 ∧
      U^((2*a-1)*m-2*ε)≤
        ‖polynomial (χ u label) false positiveAnnular (U^m) (w u).zero.re (w u).frequency‖^2 := by
  dsimp only
  intro u hu
  have hr : (w u).r=Real.logb U ((2 : ℝ)^J.val) := by rw [w u |>.left_exponent hU,hJ u hu]
  have hm : (w u).m=Real.logb U ((2 : ℝ)^K.val) := by rw [w u |>.right_exponent hU,hK u hu]
  refine ⟨⟨ha.trans (w u).zero_lower,w u |>.real_part_upper⟩,w u |>.frequency_bound,?_,?_⟩
  · simpa only [hr,hlabel u hu,Witness.frequency] using w u |>.inverse_spike
  · simpa only [hm,hlabel u hu,Witness.frequency] using w u |>.plain_spike

end OAI.SevenEighths.HeckeDetectorFiberSpikes

namespace OAI.SevenEighths.HeckeDetectorFiberEnergy
open scoped Classical
open Set HeckeFamily HeckeDyadic HeckeDetectorWitnessRows HeckeDetectorRowwisePolynomial

variable {Row Label : Type*} (rows : Finset Row) (χ : Row→Label→Character)
  (U a ε tstar T allowance : ℝ) (i : ℕ) (ha : 0≤a)
  (w : ∀ u,Witness (χ u) U a ε tstar T allowance i) (label : Label) (W : ℝ→ℂ) (D wa wb E : ℝ)
  (P : Row→ℂ) (hD : 0<D) (hwb : 0≤wb) (hs : Function.support W⊆Icc wa wb) (hE : 0≤E) (height : ℝ)
  (hh : 0≤height) (hfreq : 2*Real.pi*allowance+(3*i : ℕ)*T≤height)
include ha hD hwb hs hE hh hfreq

theorem inverse_energy
    (hraw : ∀ n : ℕ,n≤2 → ∀ s∈Icc (0 : ℝ) 1,∀ t∈Icc (-height) height,
      ∑ u∈rows,‖polynomial (χ u label) true ((logProfile^[n]) W) D s t*P u‖^2≤E) :
    ∑ u∈rows,‖polynomial (χ u label) true W D (w u).zero.re (w u).frequency*P u‖^2≤
      12*(1+height)*E := by
  let S := HeckeInverseAmplification.scaleSupport (Real.log D) wb
  have hcover : ∀ J : Ideal O,J≠0 → W (𝒩 J/D)≠0 → J∈S := by
    simpa only [Real.exp_log hD] using HeckeInverseAmplification.scaleSupport_cover
      W wa wb (Real.log D) (Real.log D) hwb hs <| le_refl _
  have hσ (u : Row) (hu : u∈rows) : (w u).zero.re∈Icc (0 : ℝ) 1 :=
    ⟨ha.trans (w u).zero_lower,w u |>.real_part_upper⟩
  have hf (u : Row) (hu : u∈rows) :=
    abs_le.mp <| w u |>.frequency_bound.trans hfreq
  have hb := HeckeDetectorRowwiseMarked.marked_rowwise rows (χ · label) true W D hD S hcover
    P 0 1 (-height) height E (by norm_num) (by linarith) (fun u => w u |>.zero.re)
    (fun u => w u |>.frequency) hσ hf
    (hraw 0 <| by omega) (hraw 1 <| by omega)
    <| hraw 2 <| by omega
  refine hb.trans ?_
  nlinarith

theorem plain_energy
    (hraw : ∀ j k : ℕ,j+k≤2 → ∀ s∈Icc (0 : ℝ) 1,∀ t∈Icc (-height) height,
      ∑ u∈rows,‖polynomial (χ u label) false ((logProfile^[j]) W) D s t*
        polynomial (χ u label) false ((logProfile^[k]) W) D s t*P u‖^2≤E) :
    ∑ u∈rows,‖polynomial (χ u label) false W D (w u).zero.re (w u).frequency*
      polynomial (χ u label) false W D (w u).zero.re (w u).frequency*P u‖^2≤
      192*(1+height)*E := by
  let S := HeckeInverseAmplification.scaleSupport (Real.log D) wb
  have hcover : ∀ J : Ideal O,J≠0 → W (𝒩 J/D)≠0 → J∈S := by
    simpa only [Real.exp_log hD] using HeckeInverseAmplification.scaleSupport_cover
      W wa wb (Real.log D) (Real.log D) hwb hs <| le_refl _
  have hσ (u : Row) (hu : u∈rows) : (w u).zero.re∈Icc (0 : ℝ) 1 :=
    ⟨ha.trans (w u).zero_lower,w u |>.real_part_upper⟩
  have hf (u : Row) (hu : u∈rows) :=
    abs_le.mp <| w u |>.frequency_bound.trans hfreq
  have hb := HeckeDetectorRowwisePlain.plain_squared_rowwise rows (χ · label) W D hD S hcover
    P 0 1 (-height) height E (by norm_num) (by linarith) hE (fun u => w u |>.zero.re)
    (fun u => w u |>.frequency) hσ hf hraw
  refine hb.trans ?_
  nlinarith

end OAI.SevenEighths.HeckeDetectorFiberEnergy

namespace OAI.SevenEighths.HeckeDetectorInverseFiberCount
open scoped Classical
open Set HeckeFamily HeckeDyadic HeckeDetectorWitnessRows HeckeDetectorProfiles
open HeckeDetectorDyadicProfiles HeckeDetectorPhysicalSelection HeckeDetectorRowwisePolynomial

def inverseTest (U tstar r : ℝ) : ℝ→ℂ :=
  HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular (U^tstar) <| U^r

variable (M : Ideal O) (H : Subgroup (O ⧸ M)ˣ)

theorem inverse_fiber_count {Row Label Slot : Type*}
    (rows : Finset Row) (hne : rows.Nonempty) (χ : Row→Label→Character)
    (U a ε tstar T allowance : ℝ) (i : ℕ) (hU : 1<U) (ha : 1/2≤a)
    (witness : ∀ u,Witness (χ u) U a ε tstar T allowance i)
    (label : Label) (J K : Fin <| dyadicLength U)
    (hlabel : ∀ u∈rows,(witness u).label=label)
    (hJ : ∀ u∈rows,(witness u).left=J) (hK : ∀ u∈rows,(witness u).right=K)
    (slots : Finset Slot) (row : Row→O) (W : Slot→ℝ→ℂ) (b widths g : Slot→ℝ) (zs : Slot→ℂ)
    (mesh binWidth z εm C height : ℝ) (hmesh : 0≤mesh) (hbin : 0<binWidth)
    (hw : ∀ s∈slots,0<widths s) (hwm : ∀ s∈slots,widths s≤mesh)
    (hL : 0<∑ s∈slots,widths s) (hz : 0≤z) (hzL : z≤∑ s∈slots,widths s)
    (hbins : ∀ u∈rows,∀ s∈slots,
      HeckePrimeAmplitudeBins.amplitude (U^(widths s)) ((2*a-1)/2) binWidth
        (physical M H row W b widths zs U u s)=g s)
    (hC : 0≤C) (hheight : 0≤height)
    (hfreq : 2*Real.pi*allowance+(3*i : ℕ)*T≤height)
    (hcap1 : Real.logb U ((2 : ℝ)^J.val)+2*z<1)
    (hcap2 : 2*Real.logb U ((2 : ℝ)^J.val)+8*z<3)
    (hraw : ∀ selected : Finset Slot, selected⊆slots →
      Real.logb U ((2 : ℝ)^J.val)+2*(∑ s∈selected,widths s)<1 →
      2*Real.logb U ((2 : ℝ)^J.val)+8*(∑ s∈selected,widths s)<3 →
      ∀ n : ℕ,n≤2 → ∀ σ∈Icc (0 : ℝ) 1,∀ freq∈Icc (-height) height,
        ∑ u∈rows,‖polynomial (χ u label) true
          ((logProfile^[n]) <| inverseTest U tstar <| Real.logb U <| (2 : ℝ)^J.val)
          (U^(Real.logb U <| (2 : ℝ)^J.val)) σ freq*
            (∏ s∈selected,physical M H row W b widths zs U u s)‖^2≤C*U^(1+εm)) :
    (rows.card : ℝ)≤(12*(1+height)*C)*
      U^(1-(2*a-1)*Real.logb U ((2 : ℝ)^J.val)-2*weightedMean slots widths g*z+
        2*ε+(2*a-1)*mesh+εm) := by
  let r := Real.logb U <| (2 : ℝ)^J.val
  obtain ⟨selected,hsub,hpositive,hlen,hspike⟩ := select_physical_product M H rows hne slots
    row W b widths g zs U (2*a-1) mesh binWidth z hU (by linarith) hmesh hbin hw hwm hL hz hzL hbins
  have hsp := HeckeDetectorFiberSpikes.fiber_spikes rows χ U a ε tstar T allowance i hU
    (by linarith) witness label J K hlabel hJ hK
  have hcap1' : r+2*(∑ s∈selected,widths s)<1 := by dsimp [r]; linarith
  have hcap2' : 2*r+8*(∑ s∈selected,widths s)<3 := by dsimp [r]; linarith
  have hUp := zero_lt_one.trans hU
  have he := HeckeDetectorFiberEnergy.inverse_energy rows χ U a ε tstar T allowance i
    (by linarith) witness label (inverseTest U tstar r) (U^r) (1/4) (9/4) (C*U^(1+εm))
    (∏ s∈selected,physical M H row W b widths zs U · s) (Real.rpow_pos_of_pos hUp _) (by norm_num)
    (HeckeDetectorDyadicActual.inverse_profile_support _ _) (mul_nonneg hC <| Real.rpow_nonneg hUp.le _) height hheight hfreq
    <| hraw selected hsub hcap1' hcap2'
  exact HeckeDetectorRowCount.inverse_count rows (χ · label)
    (inverseTest U tstar r) (U^r) (fun u => (witness u).zero.re) (fun u => (witness u).frequency)
    (∏ s∈selected,physical M H row W b widths zs U · s)
    U (2*a-1) r (weightedMean slots widths g) z (2*ε) ((2*a-1)*mesh) εm
    (12*(1+height)*C) hUp (fun u hu => (hsp u hu).2.2.1) hspike <| by
      convert he using 1; ring

end OAI.SevenEighths.HeckeDetectorInverseFiberCount
