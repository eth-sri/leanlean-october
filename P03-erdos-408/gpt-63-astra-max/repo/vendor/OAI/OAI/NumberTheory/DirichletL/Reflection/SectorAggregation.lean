module

public import OAI.NumberTheory.DirichletL.Reflection.OriginalDictionary

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment

section
variable {ι : Type*} [Fintype ι] {p q : ι→Eis} {N a c : Eis} {mode : Bool}

def castControlled (h : p=q) (D : ControlledStratumArithmetic p N a c mode) :
    ControlledStratumArithmetic q N a c mode := h ▸ D

lemma mixedReflectedValue_cast
    [MaximalSpans p] [MaximalSpans q]
    (h : p=q) (D : ControlledStratumArithmetic p N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (hp : ∀ i, p i≠0) (hq : ∀ i, q i≠0) (hc : c≠0)
    (hgp : ∀ i, λ₀∉⟮p i⟯) (hgq : ∀ i, λ₀∉⟮q i⟯)
    (j : ι→ℕ) (S : Finset ι) (W : ℝ→ℂ) (X : ℝ) :
    mixedReflectedValue (castControlled h D) s hq hc hgq j S W X=
      mixedReflectedValue D s hp hc hgp j S W X := by
  subst q
  rfl

end
variable {σ : Type*} [Fintype σ] {m f z : Eis} (D : GoodMaskRowData m f z)
variable (R I F Q₀ : EisIdeal) (hR : R≠0) (hI : I≠0) (hF : Squarefree F)
    (hm : m≠0) (hf : ⟮f⟯=F) (hz : ⟮z⟯=I)
    (hbad : ∀ P∈fixedBadPrimes, P∣⟮m⟯*F)
    (hcop : IsCoprime Q₀ <| rowResidualPart I <| ⟮m⟯*F)
    (hpow : rowPowerfulPart R=rowPowerfulPart I)
    (hmask : rowMaskPart R (⟮m⟯*F)=rowMaskPart I (⟮m⟯*F))
variable (S : PrimeFamily σ) (B : Finset <| FreeReflection.pool R (⟮m⟯*F) Q₀) (T : Finset σ)
local notation "E" => D.primeFiberEquiv R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask
local notation "K" => rowResidualPart I (Ideal.span (Set.singleton m)*F)
local notation "hK" => rowResidualPart_admissible I (Ideal.span (Set.singleton m)*F) hbad
local notation "PS" => PrimeFamily.restrict (PrimeFamily.sum (freePrimeFamily D.movingIdeal Q₀ D.movingSupported) S) (markedActiveSet E B T)
local notation "PF" => PrimeFamily.reflected (PrimeFamily.restrict (poolPrimeFamily R (Ideal.span (Set.singleton m)*F) Q₀) B) K hK (S.restrict T)
local notation "EA" => markedActiveEquiv E B T

lemma original_active_marks_eq_slots :
    reindexMarks EA (activeMarks (markedActiveSet E B T) markedSumSlots)=slotIndices B (PrimeIndex K) T := by
  rw [original_active_marks D R I F Q₀ hR hI hF hm hf hz hbad hcop hpow hmask B T]
  ext x
  cases x with
  | inl b => simp [slotIndices]
  | inr x => cases x with
    | inl a => simp [slotIndices]
    | inr t => simp [slotIndices]

end
open scoped Classical
open CompletedGauss

theorem original_pool_choice_count (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (R Q Q₀ : EisIdeal), R≠0 → Q≠0 →
      (Fintype.card (FreeReflection.pool R Q Q₀→Fin 6):ℝ)^2≤C*𝒩 (R*Q)^ε := by
  obtain ⟨C,hC,hbound⟩ := completed_branch_count_small_power ε hε
  refine ⟨C,hC,?_⟩
  intro R Q Q₀ hR hQ
  let (P : FreeReflection.pool R Q Q₀) : P.val.IsMaximal := FreeReflection.pool_maximal R Q Q₀ P
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,
    Nat.mul_comm (Fintype.card <| FreeReflection.pool R Q Q₀) 2] using (hbound (R*Q) (mul_ne_zero hR hQ) (fun P : FreeReflection.pool R Q Q₀ => P.val)
      Subtype.val_injective <| FreeReflection.pool_divides R Q Q₀ hR hQ)

section
variable {ι κ : Type*} (L : Finset ι) (rows : Finset κ) (w : ι→ℂ) (f : ι→κ→ℂ)

lemma weighted_finite_row_energy :
    (∑ k∈rows, ‖∑ i∈L, w i*f i k‖^2)≤
      (∑ i∈L, ‖w i‖)*∑ i∈L, ‖w i‖*(∑ k∈rows, ‖f i k‖^2) := by
  calc
    _ ≤ ∑ k∈rows, (∑ i∈L, ‖w i‖*‖f i k‖^2)*(∑ i∈L, ‖w i‖) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa using DescentWeightedCauchy.weighted_cauchy_sq L w (fun i => f i k) fun _ => 1
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_comm]
      simp only [← Finset.mul_sum]
      ring

lemma weighted_finite_row_energy_uniform (B : ℝ)
    (hf : ∀ i∈L, (∑ k∈rows, ‖f i k‖^2)≤B) :
    (∑ k∈rows, ‖∑ i∈L, w i*f i k‖^2)≤(∑ i∈L, ‖w i‖)^2*B := by
  apply weighted_finite_row_energy L rows w f |>.trans
  calc
    _ ≤ (∑ i∈L, ‖w i‖)*∑ i∈L, ‖w i‖*B := by
      apply mul_le_mul_of_nonneg_left _ <| Finset.sum_nonneg fun i hi => norm_nonneg _
      bound
    _ = _ := by rw [← Finset.sum_mul]; ring

end

def fullRaySector (N : Eis) (rows : EisIdeals) (r : Eis⧸⟮N^2⟯) : EisIdeals :=
  rows.filter fun K => Ideal.Quotient.mk ⟮N^2⟯ (primaryGenerator K)=r

lemma sum_fullRaySectors {M : Type*} [AddCommMonoid M] (N : Eis)
    [Fintype <| Eis⧸⟮N^2⟯] (rows : EisIdeals) (f : EisIdeal→M) :
    (∑ r : Eis⧸⟮N^2⟯, ∑ K∈fullRaySector N rows r,f K)=∑ K∈rows,f K :=
  Finset.sum_fiberwise rows (fun K => Ideal.Quotient.mk ⟮N^2⟯ <| primaryGenerator K) f

theorem full_ray_sector_energy (N : Eis) [Fintype <| Eis⧸⟮N^2⟯]
    (rows Pset : EisIdeals) (f : EisIdeal→EisIdeal→ℂ) (E : ℝ)
    (hE : ∀ r p : Eis⧸⟮N^2⟯,
      (∑ K∈fullRaySector N rows r, ‖∑ P∈fullRaySector N Pset p,f K P‖^2)≤E) :
    (∑ K∈rows,‖∑ P∈Pset,f K P‖^2)≤(Fintype.card <| Eis⧸⟮N^2⟯:ℝ)^3*E := by
  rw [←sum_fullRaySectors N rows (‖∑ P∈Pset,f · P‖^2)]
  calc
    _ ≤ ∑ r : Eis⧸⟮N^2⟯, (Fintype.card <| Eis⧸⟮N^2⟯:ℝ)^2*E := by
      apply Finset.sum_le_sum
      intro r hr
      have hh := weighted_finite_row_energy_uniform (Finset.univ : Finset (Eis⧸⟮N^2⟯))
        (fullRaySector N rows r) (fun _ => (1:ℂ))
        (fun p K => ∑ P∈fullRaySector N Pset p,f K P) E fun p _ => hE r p
      simp only [one_mul,norm_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
      have he : (∑ K∈fullRaySector N rows r, ‖∑ P∈Pset,f K P‖^2)=
          ∑ K∈fullRaySector N rows r, ‖∑ p : Eis⧸⟮N^2⟯,∑ P∈fullRaySector N Pset p,f K P‖^2 := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [sum_fullRaySectors]
      rw [he]
      exact hh
    _ = _ := by simp <;> ring

end OAI.SevenEighths.InverseReflectedPhase
