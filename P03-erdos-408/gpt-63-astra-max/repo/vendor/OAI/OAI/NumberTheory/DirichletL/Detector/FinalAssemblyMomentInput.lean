module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorClass
public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyData

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeFinalAssembly
open scoped Classical
open HeckeFamily HeckeInverseAmplification HeckeDetectorRawFiber ProbeHighRowFamily

lemma rawMoment_mono_constant {data : RowData} {W : ℝ→ℂ} {c κ C D : ℝ}
    (h : RawMoment data W c κ C) (hCD : C≤D) : RawMoment data W c κ D := by
  intro H X hH hX hsize rows hrows
  apply h H X hH hX hsize rows hrows |>.trans
  gcongr

lemma moments_mono_constant {M : Ideal O} [NeZero M] {H : Subgroup (O ⧸ M)ˣ}
    {Label Slot : Type*} {U a ε tstar T allowance : ℝ} {i : ℕ}
    {F : Fiber M H Label Slot U a ε tstar T allowance i}
    {Δ c κ C D height εm : ℝ} (hU : 0≤U) (h : Moments F Δ c κ C height εm) (hCD : C≤D) :
    Moments F Δ c κ D height εm := by
  constructor
  · intro n hn s hs t ht
    exact ⟨rawMoment_mono_constant (h.inverse_raw n hn s hs t ht).1 hCD,
      rawMoment_mono_constant (h.inverse_raw n hn s hs t ht).2 hCD⟩
  · intro selected hsel hcap1 hcap2 n hn s hs t ht
    exact h.inverse_marked selected hsel hcap1 hcap2 n hn s hs t ht |>.trans
      <| mul_le_mul_of_nonneg_right hCD <| Real.rpow_nonneg hU _
  · intro selected hsel hcap j k hj s hs t ht
    exact h.plain_marked selected hsel hcap j k hj s hs t ht |>.trans
      <| mul_le_mul_of_nonneg_right hCD <| Real.rpow_nonneg hU _
  · intro j k hj s hs t ht
    exact h.plain_unmarked j k hj s hs t ht |>.trans
      <| mul_le_mul_of_nonneg_right hCD <| Real.rpow_nonneg hU _

lemma sourceMomentsAt_mono_constant (M : Ideal O) [NeZero M]
    (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)
    {N : ℕ} (S : Finset <| Ideal O) (hS : ∀P∈S,Prime P)
    (η : Character) (rows : Finset FreeRow) (ell : Fin N→ℝ) (W : Fin N→ℝ→ℂ)
    (Z d a ε τ dmax b slotMesh binWidth : ℝ) (i : ℕ) (z : ℂ)
    (Δ c κ C D height εm : ℝ) (hZ : 0≤Z) (hCD : C≤D)
    (h : SourceMomentsAt M H hH S hS η rows ell W Z d a ε τ dmax b slotMesh binWidth i z Δ c κ C height εm) :
    SourceMomentsAt M H hH S hS η rows ell W Z d a ε τ dmax b slotMesh binWidth i z Δ c κ D height εm := fun q B hrows hdata hrev hslots hwidth hprof hupp hext hmesh hbin hfam bin j J K hne => moments_mono_constant (Real.rpow_nonneg hZ _)
    (h q B hrows hdata hrev hslots hwidth hprof hupp hext hmesh hbin hfam bin j J K hne) hCD

open ProbePhysical Parameters

section
variable {Δ : ℝ} {D : HighData Δ}

def SourceMomentBound (F : SourceData D)
    (counts : CountParameters F.modulus ⊤ D.t) (η : Character)
    (Z τ C height : ℝ) : Prop :=
  ∀rows : Finset FreeRow,∀d a : ℝ, (1/200:ℝ)≤d → d≤7/8 → 51/100<a → a≤1 →
    (∀u∈rows,u.val≠1 ∧ Z ^ᵣ (1/100)≤rowNorm u ∧
      (calibrationForSet F.S F.maximal).residueMonoid u.val≠0 ∧ rowNorm u≤Z^(d-D.t)) →
    ∀i : ℕ,∀z : ℂ,z.re=17/50 → |z.im|≤height →
    SourceMomentsAt F.modulus ⊤ le_top F.S F.exclusions.prime η rows D.ell (fun _ y=>(F.w y:ℂ))
      Z d a D.ε τ (7/8) 2 D.t D.t i z Δ
      (if 2*a-1≤5/6 then counts.cB else counts.cH)
      (if 2*a-1≤5/6 then counts.kB else counts.kH) C height D.t

lemma SourceMomentBound.mono_constant {F : SourceData D}
    {counts : CountParameters F.modulus ⊤ D.t} {η : Character} {Z τ C C' height : ℝ}
    (hZ : 0≤Z) (h : SourceMomentBound F counts η Z τ C height) (hC : C≤C') :
    SourceMomentBound F counts η Z τ C' height := fun rows d a hd hd' ha ha' hrows i z hz hzh => sourceMomentsAt_mono_constant F.modulus ⊤ le_top F.S F.exclusions.prime η rows D.ell
    (fun _ y=>(F.w y:ℂ)) Z d a D.ε τ (7/8) 2 D.t D.t i z Δ _ _ C C' height D.t
    hZ hC <| h rows d a hd hd' ha ha' hrows i z hz hzh

end

lemma polynomial_height_absorption (C Z τ J t : ℝ)
    (hC : 0≤C) (hZ : 1≤Z) (hτ : 0≤τ) (hJ : 0≤J) (hbudget : 2*τ*(1+J)≤t) :
    C*(1+Z^(2*τ))^J≤C*2^J*Z^t := by
  have hZp := zero_lt_one.trans_le hZ
  have hscale : 1≤Z^(2*τ) := Real.one_le_rpow hZ <| by positivity
  calc
    _≤C*(2*Z^(2*τ))^J := by gcongr;linarith
    _=C*2^J*Z^(2*τ*J) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) <| Real.rpow_nonneg hZp.le _,←Real.rpow_mul hZp.le]
      ring
    _≤_ := by
      bound

end OAI.SevenEighths.ProbeFinalAssembly
