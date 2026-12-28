module

public import OAI.NumberTheory.DirichletL.Energy.AmplifiedChildWidth
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceFixedSource
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalDyadicRows
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedRadiusLower
public import OAI.NumberTheory.DirichletL.Moments.FirstSecondCommonGates
public import OAI.NumberTheory.DirichletL.Moments.FirstSourceConductorCaps
public import OAI.NumberTheory.DirichletL.Moments.SecondInputCapacitySource
public import OAI.NumberTheory.DirichletL.Energy.InputParentCapacity

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentEnergyFirstLiveAdmission

open HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge ActualEisensteinCubic CenteredMomentCanonicalFirst CenteredMomentSourceMass CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps CenteredMomentOriginalCommonHarmonic CenteredMomentFirstSecondInputGates CenteredMomentFirstSecondActiveErrorGates CenteredMomentFirstPhysicalSource CenteredMomentFirstPhysicalDyadicRows CenteredMomentFirstAmplifiedRadiusLower CenteredMomentFirstScale CenteredMomentFirstAmplificationChoice CenteredMomentAmplifiedRetainedRadius CenteredMomentFirstAnnularInput CenteredMomentSectorLocalization CenteredMomentSecondInputCapacitySource CenteredMomentFirstSourceConductorCaps CenteredMomentEnergyInputParentCapacity CenteredMomentEnergyBands CenteredMomentSecondHeightFamily CenteredMomentSourceLiveColumn CenteredMomentActiveSource RayFourExpansion CenteredMomentLogDyadic

local notation "O" => HeckeFamily.O

local instance {ι : Type*} : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

theorem first_block_active_rows_nonempty
    (η) (m A : O) (t) (S : Finset (Ideal O)) (c : Ideal O → ℂ)
    (C D : Ideal O) (hC : Supported C) (hD : Supported D)
    (E) (rows : Finset O) (W)
    (K) (n)
    (hne : block η m A t S c C D hC hD E rows W (fun _ => logAnnulus) K
      (dyadicScale (n 0)) (dyadicScale (n 1))
      (dyadicScale (n 2)) (dyadicScale (n 3)) ≠ 0) :
    (activeRows rows n).Nonempty := by
  by_contra h
  apply hne
  rw [block_activeRows, Finset.not_nonempty_iff_eq_empty.mp h]
  simp only [block, Finset.sum_empty, mul_zero]

section
variable (C D : Ideal O)

section
variable (right : Bool)

def columnIdeal  := if right then D else C

def oppositeIdeal  := if right then C else D

end

section
variable (E : Finset (CommonIndex C D)) (K V Z σ δ reserve : ℝ) (right : Bool)

def columnMainRadius  :=
  mainCommonRadius Z (Real.logb Z ((oppositeIdeal C D right).absNorm))
    (Real.logb Z (firstNominalScale C D
      (Ideal.span {primeSubsetGenerator (fun Q => Q.val) E}) K V))
    (Real.logb Z ((columnIdeal C D right).absNorm)) σ δ reserve

def columnErrorRadius (p : O) (k)  :=
  errorCommonRadius Z (Real.logb Z ((oppositeIdeal C D right).absNorm))
    (Real.logb Z (firstNominalScale C D
      (Ideal.span {primeSubsetGenerator (fun Q => Q.val) E}) K V))
    (Real.logb Z ((columnIdeal C D right).absNorm)) σ δ reserve p k

end

end

section
variable (A P : ℝ)

def readyBudget  := 4*A + P + 10

lemma common_exponent_le (ξ) (hA : 0 ≤ A) (hP : 0 ≤ P) (hξ : ξ ≤ 1) :
    commonExponent A 0 P (A+1) (3*A+3) 1 ξ ≤ readyBudget A P := by
  unfold commonExponent readyBudget
  grind

lemma error_exponent_le (σ ξ) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hσ : σ ≤ 1) (hξ : ξ ≤ 1) :
    exponent A 0 P (3*A+3+σ/3) 1 ξ ≤ readyBudget A P := by
  unfold exponent readyBudget
  grind

end

lemma ready_mono {ι } [Fintype ι] [DecidableEq ι] (s : Input ι) (R)
    (K Z ξ B B') (hZ : 1 ≤ Z) (hB : B ≤ B')
    (h : Ready s R K Z ξ B) : Ready s R K Z ξ B' := by
  have hp := Real.rpow_le_rpow_of_exponent_le hZ hB
  exact ⟨h.puncture_ne,h.scale_pos,h.volume_cap.trans hp,h.source_nonneg,
    h.source_cap.trans hp,h.conductor_cap.trans hp,h.puncture_cap.trans hp,
    h.nominal_pos,h.nominal_cap.trans hp,h.frequency_pos,h.frequency_cap.trans hp⟩

lemma lower_profile_zero (W : ℝ → ℂ) (a) (ha : 0 < a)
    (h : ∀ x, W x ≠ 0 → a ≤ x) : W 0 = 0 := by
  grind

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (l a : ℝ) (hl : 0 < l) (ha : 0 < a) (s : Input ι) (hc : Fintype.card ι ≤ N) (hs : l ≤ s.lower) (hW₁ : ∀ x, s.W₁ x ≠ 0 → a ≤ x) (hW₂ : ∀ x, s.W₂ x ≠ 0 → a ≤ x) (C R seed : Ideal O) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ)
include hl ha hc hs hW₁ hW₂

theorem main_lower_support :
    ∀ I : Ideal O, coefficient (child s C R B τ t) (R*C) seed I ≠ 0 →
      lowerFactor N l a * volume (child s C R B τ t) ≤ I.absNorm := actual_lower_support N l a hl ha (child s C R B τ t)
    ((live_card_le B.val).trans hc) hs hW₁ hW₂ (R*C) seed

theorem error_lower_support
    (Q) (k)
    (Bp)
    (υ) (v) :
    ∀ I : Ideal O, coefficient (errorInput s C R B τ t Q k Bp υ v) (R*C * Q^k) seed I ≠ 0 →
      lowerFactor N l a * volume (errorInput s C R B τ t Q k Bp υ v) ≤ I.absNorm := actual_lower_support N l a hl ha (errorInput s C R B τ t Q k Bp υ v)
    ((live_card_le Bp.val).trans ((live_card_le B.val).trans hc))
    hs hW₁ hW₂ (R*C * Q^k) seed

end

theorem eventual_parent_radius (N) (b b₁ b₂)
    (hb : 1 ≤ b) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    ∀ᶠ Z : ℝ in atTop, 1 < Z ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι],
      ∀ s : Input ι, Fintype.card ι ≤ N → Endpoints b b₁ b₂ s →
      ∀ A : ℝ, volume s ≤ Z^A → sourceRadius s ≤ Z^(A+1) := by
  let G := b^N*b₁*b₂
  filter_upwards [eventual_geometry G 1 (by
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hb₁) hb₂) (by norm_num)] with Z hZ
  refine ⟨hZ.1, ?_⟩
  intro ι _ _ s hc he A hV
  apply ((radius_bound N b b₁ b₂ hb hb₁ hb₂ s hc he).2).trans
  calc
    _ ≤ _ := mul_le_mul (by simpa  using hZ.2.1) hV (volume_pos s).le (zero_lt_one.trans hZ.1).le
    _ = _ := by rw [Real.rpow_add_one (zero_lt_one.trans hZ.1).ne']; ring

theorem eventually_main_packet (N) (b b₁ b₂ l a A P)
    (hb : 1 ≤ b) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hl : 0 < l) (ha : 0 < a) (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∀ᶠ Z : ℝ in atTop, 1 < Z ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι],
      ∀ s : Input ι, Fintype.card ι ≤ N → Endpoints b b₁ b₂ s → l ≤ s.lower →
      (∀ x, s.W₁ x ≠ 0 → a ≤ x) → (∀ x, s.W₂ x ≠ 0 → a ≤ x) →
      ∀ κ : ℝ, 1/6 ≤ κ → (∀ i, 1 ≤ s.P i) →
      length Z s.X₁ + length Z s.X₂ + 6*κ* ∑ i, Real.logb Z (s.P i) ≤ A →
      s.η.modulus.absNorm ≤ Z^A →
      ∀ R seed : Ideal O, R ≠ 0 → R.absNorm ≤ Z^P → Squarefree seed →
      ∀ C D : Ideal O, ∀ hC : Supported C, ∀ hD : Supported D,
      (C,D) ∈ CenteredMomentFirstSectors.commonLabels
        (CenteredMomentSourceRow.supportedColumns (activeSource
          (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed)))
        (CenteredMomentSourceRow.supportedColumns (activeSource
          (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed))) →
      ∀ E : Finset (CommonIndex C D), ∀ ξ₁ ξ₂ : RayCharacter,
      ∀ F : FixedPair s.η C D hC E ξ₁ ξ₂, ∀ τ : Character, τ = F.left ∨ τ = F.right →
      ∀ K Csec Tsec σ ξ reserve : ℝ, 0 < K → 0 < Csec → 0 ≤ σ → 0 ≤ ξ → ξ ≤ 1 →
      0 ≤ reserve →
      Tsec ≤ Csec * firstNominalScale C D
        (Ideal.span {primeSubsetGenerator (fun Q : CommonIndex C D => Q.val) E}) K (volume s) →
      ∀ rows : Finset O, ∀ W : 𝓢(ℝ,ℂ), ∀ n : Fin 4 → ℤ,
      Retained (frequencyRadius Tsec Z ξ) (n 1) →
      block s.η (fixedBadMask*idealGenerator R) 1 s.t
        (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed)
        C D hC hD E rows W (fun _ => logAnnulus) K
        (dyadicScale (n 0)) (dyadicScale (n 1))
        (dyadicScale (n 2)) (dyadicScale (n 3)) ≠ 0 →
      ∀ side : Bool, ∀ B : actualAllocations s.pools (columnIdeal C D side), ∀ t : ℝ,
      frozenCoefficient B.val (columnIdeal C D side) R s.ν s.W s.P ≠ 0 →
      let Km := columnMainRadius C D E K (volume s) Z σ (frequencyLoss Z (32*Csec) ξ) reserve side
      Ready (child s (columnIdeal C D side) R B τ t) (R*columnIdeal C D side) Km Z ξ (readyBudget A P) ∧
      ∀ I : Ideal O, coefficient (child s (columnIdeal C D side) R B τ t) (R*columnIdeal C D side) seed I ≠ 0 →
        lowerFactor N l a * volume (child s (columnIdeal C D side) R B τ t) ≤ I.absNorm := by
  filter_upwards [eventually_common_ready N b b₁ b₂ 1 hb hb₁ hb₂ (by norm_num),
    eventual_parent_radius N b b₁ b₂ hb hb₁ hb₂,
    eventually_caps 1 (by norm_num)] with Z hready hradius hchars
  refine ⟨hready.1, ?_⟩
  intro ι _ _ s hc he hs hW₁ hW₂ κ hκ hPs hcapacity hη R seed hR hRN hseed
    C D hC hD hlabel E ξ₁ ξ₂ F τ hτ K Csec Tsec σ ξ reserve hK hCsec hσ hξ hξ1
    hreserve hsec rows W n hn hblock side B t hB
  dsimp only
  have hz := hready.1
  have hV := original_volume_cap s Z κ A hz hκ hPs hcapacity
  have hH := hradius.2 s hc he A hV
  have hz₁ := lower_profile_zero s.W₁ a ha hW₁
  have hz₂ := lower_profile_zero s.W₂ a ha hW₂
  have hcdata := actual_common_gates s R seed hseed hz₁ hz₂ C D hlabel
  have hCN := hcdata.2.2.2.2.2.1.trans hH
  have ht := hchars.2 s.η C D hC E ξ₁ ξ₂ F A (A+1) hη hCN
  have hne := first_block_active_rows_nonempty s.η _ 1 s.t
    _ _ C D hC hD E rows W K n hblock
  exact ⟨ready_mono _ _ _ Z ξ _ _ hz.le (common_exponent_le A P ξ hA hP hξ1) (hready.2 s hc he (columnIdeal C D side) R B τ t hR hB _ A 0 P (A+1) (3*A+3) ξ
        (show 0 < columnMainRadius C D E K (volume s) Z σ (frequencyLoss Z (32*Csec) ξ) reserve side by
            unfold columnMainRadius mainCommonRadius
            positivity) hξ hV (by simpa only [columnMainRadius,nominalLog,Real.rpow_zero] using (active_row_reciprocals C D _ (by exact Ideal.span_singleton_eq_bot.not.mpr (primeSubsetGenerator_ne_zero _ _)) K (volume s) Z Csec Tsec ξ
                  (Real.logb Z ((oppositeIdeal C D side).absNorm))
                  (Real.logb Z ((columnIdeal C D side).absNorm)) σ reserve
                  hK (volume_pos s) hz hCsec hσ hreserve hsec rows n hn hne 1 1).1) hRN (by
                cases side
                · exact hCN
                · exact hcdata.2.2.2.2.2.2.trans hH) (by
                simpa only [show A+2*(A+1)+1 = 3*A+3 by ring] using show (τ.modulus.absNorm : ℝ) ≤ Z^(A+2*(A+1)+1) by
                    rcases hτ with rfl | rfl
                    · exact ht.1
                    · exact ht.2.1)),
    main_lower_support N l a hl ha s hc hs hW₁ hW₂ _ R seed B τ t⟩
