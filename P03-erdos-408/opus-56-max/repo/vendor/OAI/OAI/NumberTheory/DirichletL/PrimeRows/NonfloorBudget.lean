module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorCount
public import OAI.NumberTheory.DirichletL.Hecke.PrimeAmplitudeScale

public section

namespace OAI

open Filter

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeDetectorRawFiber HeckeDetectorBatch HeckeDetectorWitnessRows HeckeDetectorClassBudget

lemma eventually_all_rpow_ge {P : ℝ→Prop} (hP : ∀ᶠU in atTop,P U)
    (dmin) (hdmin : 0<dmin) :
    ∀ᶠZ : ℝ in atTop,∀d : ℝ,dmin≤d → P (Z^d) := by
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.1 hP
  filter_upwards [(tendsto_rpow_atTop hdmin).eventually (eventually_ge_atTop A),eventually_ge_atTop 1] with Z hZ hZ1
  intro d hd
  exact hA _ (hZ.trans (Real.rpow_le_rpow_of_exponent_le hZ1 hd))

lemma source_count_frequency_eventually (n) (dmax τ h)
    (hdmax : 0<dmax) (hτ : 0<τ) (hh : τ<h) :
    ∀ᶠZ : ℝ in atTop,∀d : ℝ,d≤dmax → ∀i : ℕ,i≤n →
      2*Real.pi* (Z^d)^(τ/(2*dmax)) +(3*i:ℕ)*Z^τ≤Z^h := by
  have hC := HeckeDyadic.constant_absorbed_eventually
    (2*Real.pi+3*n) (h-τ) (by linarith)
  filter_upwards [hC,eventually_ge_atTop 1] with Z hC hZ
  intro d hd i hi
  have hZp := zero_lt_one.trans_le hZ
  have hexp : d*(τ/(2*dmax))≤τ := by
    have h2 : dmax*(τ/(2*dmax))=τ/2 := by field_simp
    linarith [mul_le_mul_of_nonneg_right hd (show 0≤τ/(2*dmax) by positivity)]
  have hp : (Z^d)^(τ/(2*dmax))≤Z^τ := by
    rw [←Real.rpow_mul hZp.le]
    gcongr
  have hi' : (i:ℝ)≤n := by exact_mod_cast hi
  calc
    _ ≤ _ := by push_cast; nlinarith [Real.pi_pos,Real.rpow_pos_of_pos hZp τ]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hZp.le _)
    _ = _ := by rw [←Real.rpow_add hZp];simp

lemma source_count_prefactor_eventually {Label : Type*} [Fintype Label]
    (N) (dmin dmax logCost heightCost momentCost binWidth K₀ : ℝ)
    (hdmin : 0<dmin) (hdmax : 0<dmax) (hl : 0<logCost)
    (hh : 0≤heightCost) (_hb : 0<binWidth) :
    ∃K : ℝ,0<K ∧ ∀ᶠZ : ℝ in atTop,∀d : ℝ,dmin≤d → d≤dmax →
      ∀(C a ε tstar T allowance : ℝ) (i : ℕ),0≤C → a≤1 →
      ∀{M : Ideal O} {H : Subgroup (O ⧸ M)ˣ} {Slot : Type*}
        (B : Batch M H Label Slot (Z^d) a ε tstar T allowance i),
      B.slots.card≤N → B.binWidth=binWidth →
      Fintype.card Label * dyadicLength (Z^d) ^2*
        fiberConstant (C*Z^momentCost) (Z^heightCost) K₀* Fintype.card B.Bin ≤
      K*C*Z^(logCost+heightCost+momentCost) := by
  obtain ⟨L,hL,hbound⟩ := show ∃K : ℝ,0≤K ∧ ∀ᶠZ : ℝ in atTop,∀d : ℝ,dmin≤d → d≤dmax → (dyadicLength (Z^d):ℝ)^2≤K*Z^logCost by
      obtain ⟨K,hK,hbound⟩ := dyadic_cost_eventually (logCost/dmax) (by positivity)
      refine ⟨K,hK,?_⟩
      filter_upwards [eventually_all_rpow_ge hbound dmin hdmin,eventually_ge_atTop (1:ℝ)] with Z hb hZ
      intro d hd hd'
      apply (hb d hd).trans
      apply mul_le_mul_of_nonneg_left _ hK
      rw [←Real.rpow_mul (zero_lt_one.trans_le hZ).le]
      apply Real.rpow_le_rpow_of_exponent_le hZ
      simpa only [mul_div_cancel₀ _ hdmax.ne'] using mul_le_mul_of_nonneg_right hd' (show 0≤logCost/dmax by positivity)
  let A : ℝ := alphabetBound binWidth ^N
  let K : ℝ := Fintype.card Label *L*(384*max 1 K₀)*A
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1] with Z hbound hZ
  intro d hd hd' C a ε tstar T allowance i hC ha M H Slot B hslots hbin
  have hbin' : Fintype.card B.Bin ≤A := by
    have h1 := bin_card_le B.slots ((2*a-1)/2) B.binWidth (by linarith) B.binWidth_pos
    rw [hbin] at h1
    change Fintype.card (HeckeDetectorFiberPartition.BinLabel B.slots ((2*a-1)/2) B.binWidth) ≤A
    rw [hbin]
    dsimp only [A]
    exact_mod_cast h1.trans (Nat.pow_le_pow_right (by unfold alphabetBound;omega) hslots)
  have hf := show fiberConstant (C*Z^momentCost) (Z^heightCost) K₀ ≤ 384*max 1 K₀ *C*Z^(heightCost+momentCost) by
      have hp := Real.one_le_rpow hZ hh
      unfold fiberConstant
      calc
        _ ≤ 192*(2*Z^heightCost)*(C*Z^momentCost) *max 1 K₀ := by gcongr;linarith
        _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hZ)];ring
  have hf0 : 0≤fiberConstant (C*Z^momentCost) (Z^heightCost) K₀ := by unfold fiberConstant; positivity
  calc
    _ ≤ Fintype.card Label *(L*Z^logCost)*
        (384*max 1 K₀ *C*Z^(heightCost+momentCost))*A := by
      gcongr
      grind
    _ = K*C*Z^(logCost+heightCost+momentCost) := by
      simp only [Real.rpow_add (zero_lt_one.trans_le hZ)]
      ring
    _ ≤ _ := by gcongr;linarith
