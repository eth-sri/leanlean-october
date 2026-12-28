module

public import OAI.NumberTheory.DirichletL.CubicSieve.ConjugateProfiles

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

namespace CubicEisenstein

open CubicJacobiGlobal

section
variable {R S : Type*}

private def predicateFiberEquiv (f : R → S) (P : S → Prop) :
    {x : R // P (f x)} ≃ Σ y : {y : S // P y}, {x : R // f x=y.1} where
  toFun x := ⟨⟨f x.1,x.2⟩,⟨x.1,rfl⟩⟩
  invFun y := ⟨y.2.1,by grind⟩
  left_inv x := rfl
  right_inv y := by
    grind

private def predicateKernelEquiv [AddGroup R] [AddGroup S]
    (f : R →+ S) (hf : Function.Surjective f) (P : S → Prop) :
    {x : R // P (f x)} ≃ {y : S // P y} × f.ker :=
  (predicateFiberEquiv f P).trans
    ((Equiv.sigmaCongrRight (fun y : {y : S // P y} =>
      AddMonoidHom.fiberEquivKerOfSurjective hf y.1)).trans (Equiv.sigmaEquivProd _ _))

lemma card_ring_eq_card_mul_kernel [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) :
    Nat.card R=Nat.card S*Nat.card f.toAddMonoidHom.ker := by
  simpa  using Nat.card_congr (predicateKernelEquiv f.toAddMonoidHom hf (fun _ => True))

lemma card_units_mul_card_target [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hunit : ∀x, IsUnit (f x) ↔ IsUnit x) :
    Nat.card S*Nat.card Rˣ=Nat.card R*Nat.card Sˣ := by
  rw [show Nat.card Rˣ=Nat.card Sˣ*Nat.card f.toAddMonoidHom.ker by
      let e : Rˣ ≃ {x : R // IsUnit (f x)} :=
        (unitsSubtypeEquiv R).trans (Equiv.subtypeEquivRight (fun x => (hunit x).symm))
      calc
        _ = _ :=
          Nat.card_congr (e.trans (predicateKernelEquiv f.toAddMonoidHom hf IsUnit))
        _ = _ := Nat.card_prod _ _
        _ = _ := by rw [← Nat.card_congr (unitsSubtypeEquiv S)],card_ring_eq_card_mul_kernel f hf]
  ring

end

theorem idealTotient_cube (I) (hI : I ≠ 0) :
    idealTotient (I^3)=Ideal.absNorm I^2*idealTotient I :=
  by
      let f : O ⧸ I^(2+1) →+* O ⧸ I :=
        Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero 2))
      have hu (x : O ⧸ I^(2+1)) : IsUnit (f x) ↔ IsUnit x := by
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
        exact (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I (Nat.succ_ne_zero 2)).symm
      have h := card_units_mul_card_target f (Ideal.Quotient.factor_surjective _) hu
      change Ideal.absNorm I*idealTotient (I^(2+1))=
        Ideal.absNorm (I^(2+1))*idealTotient I at h
      rw [map_pow] at h
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI))
      grind

theorem card_admissible_cube_product (n) (a) (ha : a ≠ 0)
    (hcop : IsCoprime a 3) :
    Nat.card (AdmissibleResidue (lambda^(3*n)*a^3)) =
      3^(3*n)*Ideal.absNorm (Ideal.span {a})^2*idealTotient (Ideal.span {a}) := by
  rw [card_admissible_lambda_pow_mul (3*n) (a^3) hcop.pow_left,
    ← Ideal.span_singleton_pow,idealTotient_cube _ (Ideal.span_singleton_eq_bot.not.mpr ha)]
  ring

lemma isUnit_quotient_iff_sup (I : Ideal O) (x : O) :
    IsUnit (Ideal.Quotient.mk I x) ↔ I ⊔ Ideal.span {x}=⊤ := by
  constructor
  · intro hx
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    have hI : x*b-1 ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_sub,map_mul,map_one,sub_eq_zero] using hb
    apply (Ideal.eq_top_iff_one _).mpr
    convert (I ⊔ Ideal.span {x}).sub_mem (show x*b ∈ I ⊔ Ideal.span {x} from (le_sup_right : Ideal.span {x} ≤ I ⊔ Ideal.span {x})
          ((Ideal.span {x}).mul_mem_right b (Ideal.subset_span (by simp)))) ((le_sup_left : I ≤ I ⊔ Ideal.span {x}) hI) using 1 ; ring
  · intro h
    have h1 : 1 ∈ I ⊔ Ideal.span {x} := by rw [h]; trivial
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp h1
    obtain ⟨k,rfl⟩ := Ideal.mem_span_singleton.mp hb
    apply isUnit_iff_exists_inv.mpr
    refine ⟨Ideal.Quotient.mk I k, ?_⟩
    have hh := congrArg (Ideal.Quotient.mk I) hab
    simpa only [map_add,map_mul,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add] using hh

lemma sum_indicator_const {R } [Fintype R] (P : R → Prop) (z) :
    (∑ r : R, if P r then z else 0)=(Nat.card {r : R // P r}:ℂ)*z := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]

section

open CompletedGauss

open PrimaryIdealUnitReindex (GoodIdeal)

section
variable (s : ℂ)

def unramifiedNormWeight : Ideal O →*₀ ℂ where
  toFun I := if primaryGenerator I=0 then 0 else (Ideal.absNorm I:ℂ)^(-s)
  map_zero' := by simp
  map_one' := by
    rw [primaryGenerator_one,ite_eq_right one_ne_zero,map_one,Nat.cast_one,Complex.one_cpow]
  map_mul' I J := by
    by_cases hI : primaryGenerator I=0
    · simp [primaryGenerator_mul,hI]
    by_cases hJ : primaryGenerator J=0
    · simp [primaryGenerator_mul,hJ]
    simp only [primaryGenerator_mul,mul_eq_zero,hI,hJ,false_or,ite_false,map_mul,Nat.cast_mul]
    exact Complex.natCast_mul_natCast_cpow _ _ _

section
variable (I : Ideal O)

lemma unramifiedNormWeight_of_good (hI : primaryGenerator I ≠ 0) :
    unramifiedNormWeight s I= Ideal.absNorm I ^(-s) := ite_eq_right hI

lemma unramifiedNormWeight_of_bad (hI : primaryGenerator I=0) :
    unramifiedNormWeight s I=0 := ite_eq_left hI

end

end

lemma primaryGenerator_injective_good :
    Function.Injective (fun I : GoodIdeal => primaryGenerator I.1) := by
  intro I J h
  dsimp only at h
  apply Subtype.ext
  rw [← (primaryGenerator_spec I.1 I.2).1,← (primaryGenerator_spec J.1 J.2).1,h]

section
variable (s : ℂ)

lemma norm_unramifiedNormWeight (I : GoodIdeal) :
    ‖unramifiedNormWeight s I.1‖=‖eisEmbedding (primaryGenerator I.1)‖^(-2*s.re) := by
  rw [unramifiedNormWeight_of_good s I.1 I.2]
  have hnorm : ‖eisEmbedding (primaryGenerator I.1)‖^2= Ideal.absNorm I.1 := by
    rw [eisEmbedding_norm_sq_eq_absNorm_span,(primaryGenerator_spec I.1 I.2).1]
  have hn := norm_pos_iff.mpr (eisEmbedding_ne_zero I.2)
  rw [show (Ideal.absNorm I.1:ℂ)=(‖eisEmbedding (primaryGenerator I.1)‖^2:ℝ) by exact_mod_cast hnorm.symm,Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos hn), ← Real.rpow_natCast_mul hn.le 2]
  simp

theorem unramifiedNormWeight_summable_norm (hs : 1<s.re) :
    Summable (fun I => ‖unramifiedNormWeight s I‖) := by
  have hlat := (summable_embedding_rpow (-2*s.re) (by linarith)).comp_injective
    primaryGenerator_injective_good
  have hind := (summable_subtype_iff_indicator (s := {I : Ideal O | primaryGenerator I ≠ 0})
    (f := fun I => ‖unramifiedNormWeight s I‖)).mp (show Summable (fun I : GoodIdeal => ‖unramifiedNormWeight s I.1‖) by simpa only [Function.comp_def, norm_unramifiedNormWeight] using hlat)
  apply hind.congr
  intro I
  by_cases hI : primaryGenerator I=0
  · simp [Set.indicator,hI,unramifiedNormWeight_of_bad s I hI]
  · simp [Set.indicator,hI]

end

lemma norm_ideal_moebius_le_one (I : Ideal O) : ‖(moebius I:ℂ)‖≤1 := by
  by_cases hI : Squarefree I
  · simp [hI.moebius_eq]
  · simp [moebius_of_not_squarefree hI]

variable (s : ℂ)

lemma moebius_unramifiedNormWeight_summable_norm (hs : 1<s.re) :
    Summable (fun I => ‖ moebius I *unramifiedNormWeight s I‖) := by
  apply (unramifiedNormWeight_summable_norm s hs).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro I
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_ideal_moebius_le_one I)

def unramifiedIdealZeta  := ∑' I : Ideal O, unramifiedNormWeight s I

def unramifiedMobiusSeries  :=
  ∑' I : Ideal O, moebius I *unramifiedNormWeight s I

end

open CompletedGauss

open IdealMobiusDivisorSum (idealDivisors)

variable (s : ℂ)

section
variable (hs : 1<s.re)
include hs

theorem unramifiedMobiusSeries_mul_zeta :
    unramifiedMobiusSeries s*unramifiedIdealZeta s=1 := by
  let F : Ideal O × Ideal O → ℂ := fun p =>
    (moebius p.1:ℂ)*unramifiedNormWeight s (p.1*p.2)
  have hfiber (B : Ideal O) : ∑' p : MulFiber B,F p.1 =if B=1 then 1 else 0 := by
    by_cases hB : B=0
    · subst B
      have hz (p : MulFiber 0) : F p.1=0 := by grind
      simp only [hz,tsum_zero,zero_ne_one,ite_false]
    · calc
        _ = (∑' p : MulFiber B,(moebius p.1.1:ℂ))*unramifiedNormWeight s B := by
          rw [← tsum_mul_right]
          grind
        _ = _ := by
          rw [mulFiber_moebius_sum B hB]
          grind
  have hsum := (show Summable F by
      apply ((moebius_unramifiedNormWeight_summable_norm s hs).mul_norm
            (unramifiedNormWeight_summable_norm s hs)).of_norm.congr
      grind).hasSum.tsum_fiberwise (fun p => p.1*p.2)
  change HasSum (fun B => ∑' p : MulFiber B,F p.1) (∑' p,F p) at hsum
  simp_rw [hfiber] at hsum
  calc
    _ = _ :=
      tsum_mul_tsum_of_summable_norm (moebius_unramifiedNormWeight_summable_norm s hs)
        (unramifiedNormWeight_summable_norm s hs)
    _ = ∑' p,F p := by
      apply tsum_congr
      grind
    _ = 1 := by simpa using hsum.tsum_eq.symm

theorem unramifiedIdealZeta_ne_zero : unramifiedIdealZeta s ≠ 0 := by
  intro hz
  have h := unramifiedMobiusSeries_mul_zeta s hs
  grind

theorem unramifiedMobiusSeries_eq_inv :
    unramifiedMobiusSeries s=(unramifiedIdealZeta s)⁻¹ := by
  grind [unramifiedMobiusSeries_mul_zeta]

end

lemma unramifiedNormWeight_shift (I) :
    unramifiedNormWeight (s-1) I= Ideal.absNorm I *unramifiedNormWeight s I := by
  by_cases hg : primaryGenerator I=0
  · grind [unramifiedNormWeight_of_bad]
  · rw [unramifiedNormWeight_of_good _ I hg,unramifiedNormWeight_of_good _ I hg, show -(s-1)=1+ -s by ring,Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr
          (Ideal.absNorm_eq_zero_iff.not.mpr (primaryGenerator_ne_zero_ideal I hg))),Complex.cpow_one]

def unramifiedTotientSeries  :=
  ∑' I : Ideal O, idealTotient I *unramifiedNormWeight s I

variable (hs : 2<s.re)
include hs

theorem unramifiedTotientSeries_product :
    unramifiedTotientSeries s=unramifiedMobiusSeries s*unramifiedIdealZeta (s-1) := by
  have hs1 : 1<s.re := by linarith
  have hs2 : 1<(s-1).re := by simp only [Complex.sub_re,Complex.one_re]; linarith
  let F : Ideal O × Ideal O → ℂ := fun p =>
    moebius p.1 * Ideal.absNorm p.2 *unramifiedNormWeight s (p.1*p.2)
  have heq (p : Ideal O × Ideal O) :
      moebius p.1 *unramifiedNormWeight s p.1 *unramifiedNormWeight (s-1) p.2=F p := by
    simp only [F,unramifiedNormWeight_shift,map_mul]
    ring
  have hfiber (B : Ideal O) : ∑' p : MulFiber B,F p.1 =
      idealTotient B *unramifiedNormWeight s B := by
    by_cases hB : B=0
    · subst B
      have hz (p : MulFiber 0) : F p.1=0 := by grind
      simp only [hz,tsum_zero,map_zero,mul_zero]
    · calc
        _ = (∑' p : MulFiber B, moebius p.1.1 *(Ideal.absNorm p.1.2:ℂ))*
            unramifiedNormWeight s B := by
          rw [← tsum_mul_right]
          grind
        _ = _ := by rw [show ∑' p : MulFiber B,(moebius p.1.1:ℂ)*(Ideal.absNorm p.1.2:ℂ) =(idealTotient B:ℂ) by
            let e := mulFiberDivisorEquiv B hB
            have hp (p : MulFiber B) :
                (moebius p.1.1:ℂ)*(Ideal.absNorm p.1.2:ℂ)=
                  (Ideal.absNorm B:ℂ)*((moebius p.1.1:ℂ)/(Ideal.absNorm p.1.1:ℂ)) := by
              have hI : p.1.1 ≠ 0 := by
                grind
              have hn : (Ideal.absNorm p.1.1:ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
              have heq : (Ideal.absNorm B:ℂ)=(Ideal.absNorm p.1.1:ℂ)*(Ideal.absNorm p.1.2:ℂ) := by
                calc
                  _ = (Ideal.absNorm (p.1.1*p.1.2):ℂ) := congrArg (fun I => (Ideal.absNorm I:ℂ)) p.2.symm
                  _ = _ := by simp
              grind
            calc
              _ = ∑' p : MulFiber B,(Ideal.absNorm B:ℂ)*
                  ((moebius p.1.1:ℂ)/(Ideal.absNorm p.1.1:ℂ)) := tsum_congr hp
              _ = (Ideal.absNorm B:ℂ)*
                  ∑' D : {D : Ideal O // D ∈ idealDivisors B},
                    (moebius D.1:ℂ)/(Ideal.absNorm D.1:ℂ) := by
                rw [← tsum_mul_left]
                exact e.tsum_eq (fun D => (Ideal.absNorm B:ℂ)*((moebius D.1:ℂ)/(Ideal.absNorm D.1:ℂ)))
              _ = _ := by
                rw [tsum_fintype]
                apply congrArg (fun z : ℂ => (Ideal.absNorm B:ℂ)*z)
                exact (Finset.sum_subtype (idealDivisors B) (fun _ => Iff.rfl)
                  (fun D => (moebius D:ℂ)/ Ideal.absNorm D)).symm
              _ = _ := (show (idealTotient B:ℂ)=(Ideal.absNorm B:ℂ)* ∑ J ∈ idealDivisors B, (moebius J:ℂ)/(Ideal.absNorm J:ℂ) by
                  let : Finite (O ⧸ B) := B.finiteQuotientOfFreeOfNeBot hB
                  let : Fintype (O ⧸ B) := Fintype.ofFinite _
                  classical
                  rw [show idealTotient B =∑ r : O ⧸ B, @ite ℂ (IsUnit r) (Classical.propDecidable _) 1 0 by
                      have h := sum_indicator_const (R := O ⧸ B) IsUnit 1
                      rw [mul_one] at h
                      calc
                        _ = _ := by
                          exact_mod_cast Nat.card_congr (unitsSubtypeEquiv (O ⧸ B))
                        _ = _ := h.symm]
                  have hs : ∑ r : O ⧸ B, @ite ℂ (IsUnit r) (Classical.propDecidable _) 1 0 =
                      ∑ r : O ⧸ B, ∑ J ∈ idealDivisors B,
                        if Quotient.out r ∈ J then (moebius J:ℂ) else 0 := by
                    apply Finset.sum_congr rfl
                    intro r hr
                    let G : Ideal O := B ⊔ Ideal.span {Quotient.out r}
                    have hG : G ≠ 0 := by
                      intro hG
                      apply hB
                      apply le_antisymm _ bot_le
                      calc
                        B ≤ G := le_sup_left
                        _ = ⊥ := hG
                    rw [← Finset.sum_filter,show (idealDivisors B).filter (fun J => Quotient.out r ∈ J)=idealDivisors G by
                        ext J
                        simp only [Finset.mem_filter,OAI.IdealMobiusDivisorSum.mem_idealDivisors hB,OAI.IdealMobiusDivisorSum.mem_idealDivisors hG,
                          Ideal.dvd_iff_le,G,sup_le_iff,Ideal.span_le,Set.singleton_subset_iff,SetLike.mem_coe],OAI.IdealMobiusDivisorSum.sum_moebius_divisors G hG]
                    have hu : IsUnit r ↔ G=⊤ := by
                      rw [← Ideal.Quotient.mk_out r]
                      exact isUnit_quotient_iff_sup B _
                    grind
                  rw [hs]
                  rw [Finset.sum_comm]
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro J hJ
                  rw [sum_indicator_const, show (Nat.card {r : O ⧸ B // Quotient.out r ∈ J}:ℂ)= (Ideal.absNorm B:ℂ)/(Ideal.absNorm J:ℂ) by
                      have hIJ := (Ideal.dvd_iff_le.mp ((OAI.IdealMobiusDivisorSum.mem_idealDivisors hB).mp hJ))
                      let f : O ⧸ B →+* O ⧸ J := Ideal.Quotient.factor hIJ
                      have hpred (r : O ⧸ B) : Quotient.out r ∈ J ↔ f r=0 := by
                        rw [← Ideal.Quotient.eq_zero_iff_mem,show f r=Ideal.Quotient.mk J (Quotient.out r) by
                            calc
                              _ = _ :=
                                congrArg f (Ideal.Quotient.mk_out r).symm
                              _ = _ := Ideal.Quotient.factor_mk hIJ _]
                      let e : {r : O ⧸ B // Quotient.out r ∈ J} ≃ f.toAddMonoidHom.ker :=
                        Equiv.subtypeEquivRight hpred
                      have hcard := card_ring_eq_card_mul_kernel f (Ideal.Quotient.factor_surjective hIJ)
                      rw [Nat.card_congr e]
                      apply (eq_div_iff (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (show J ≠ 0 from fun h => hB (le_antisymm (h ▸ hIJ) bot_le))))).mpr
                      exact_mod_cast (Nat.mul_comm _ _).trans hcard.symm]
                  ring).symm]
  have hsum := (((moebius_unramifiedNormWeight_summable_norm s hs1).mul_norm
        (unramifiedNormWeight_summable_norm _ hs2)).of_norm.congr heq).hasSum.tsum_fiberwise (fun p => p.1*p.2)
  change HasSum (fun B => ∑' p : MulFiber B,F p.1) (∑' p,F p) at hsum
  simp_rw [hfiber] at hsum
  calc
    _ = _ := hsum.tsum_eq
    _ = _ := by
      rw [unramifiedMobiusSeries,unramifiedIdealZeta,
        tsum_mul_tsum_of_summable_norm (moebius_unramifiedNormWeight_summable_norm s hs1)
          (unramifiedNormWeight_summable_norm _ hs2)]
      exact tsum_congr (fun p => (heq p).symm)

theorem unramifiedTotientSeries_quotient :
    unramifiedTotientSeries s=unramifiedIdealZeta (s-1)/unramifiedIdealZeta s := by
  grind [unramifiedTotientSeries_product, unramifiedMobiusSeries_eq_inv]

theorem unramifiedTotientSeries_summable_norm :
    Summable (fun I => ‖ idealTotient I *unramifiedNormWeight s I‖) := by
  apply (unramifiedNormWeight_summable_norm _ (show 1<(s-1).re by
      simp only [Complex.sub_re,Complex.one_re]
      linarith)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro I
  by_cases hI : I=0
  · grind
  · rw [norm_mul,Complex.norm_natCast,unramifiedNormWeight_shift,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by
        let : Finite (O ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
        change Nat.card (O ⧸ I)ˣ ≤ Nat.card (O ⧸ I)
        exact Nat.card_le_card_of_injective Units.val Units.val_injective)) (norm_nonneg _)

end CubicEisenstein

namespace CanonicalQuadraticSieve

section

open CompletedGauss QuadraticSquarefreeKernel

theorem originalPairLow_squarefree_tsum
    (I J) (hI : Admissible I) (hJ : Admissible J)
    (W : SchwartzMap ℝ ℂ) (M K) (hM : 0 < M) :
    ∑' lengthScale : Ideal O, originalPairLow I J W M K lengthScale =
      ∑' B : {B : Ideal O // Admissible B},
        if Ideal.absNorm B.val ≤ K then
          quadraticRow I (primaryGenerator B.val) * quadraticRow J (primaryGenerator B.val) *
            ∑' A : {A : Ideal O // Supported A},
              idealZeroMask I (primaryGenerator A.val) * idealZeroMask J (primaryGenerator A.val) *
                W (Ideal.absNorm A.val ^ 2 * Ideal.absNorm B.val / M)
        else 0 := by
  let F : {A : Ideal O // Supported A} × {B : Ideal O // Admissible B} → ℂ := fun p =>
    if (Ideal.absNorm p.2.val : ℝ) ≤ K then
      idealZeroMask I (primaryGenerator p.1.val) * idealZeroMask J (primaryGenerator p.1.val) *
      (quadraticRow I (primaryGenerator p.2.val) * quadraticRow J (primaryGenerator p.2.val)) *
      W ((Ideal.absNorm p.1.val : ℝ) ^ 2 * (Ideal.absNorm p.2.val : ℝ) / M) else 0
  have hterm (p : {A : Ideal O // Supported A} × {B : Ideal O // Admissible B}) :
      originalPairLow I J W M K (p.1.val ^ 2 * p.2.val) = F p := by
    have hs : Supported (p.1.val ^ 2 * p.2.val) :=
      (supported_mul_iff _ _).mpr ⟨(supported_sq_iff _).mpr p.1.property, admissible_supported p.2.property⟩
    unfold originalPairLow
    rw [(squarePart_mul_squarefree p.1.property.1 p.2.property.2.1).2]
    by_cases hk : (Ideal.absNorm p.2.val : ℝ) ≤ K
    · rw [ite_eq_left hk]
      unfold originalPairSource
      rw [ite_eq_left hs, canonical_quadraticRow_star I hI,
        canonical_quadraticRow_primary_squarefree I hI, canonical_quadraticRow_primary_squarefree J hJ]
      simp only [F, ite_eq_left hk, map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
      ring
    grind
  have hsub : Summable (fun lengthScale : {lengthScale : Ideal O // Supported lengthScale} => originalPairLow I J W M K lengthScale.val) :=
    (originalPairLow_summable I J W M K hM).subtype _
  have hp0 : Summable (fun p : {A : Ideal O // Supported A} × {B : Ideal O // Admissible B} =>
      originalPairLow I J W M K (p.1.val ^ 2 * p.2.val)) :=
    supportedSquarefreeEquiv.symm.summable_iff.mpr hsub
  have hp : Summable F := hp0.congr hterm
  have he : ∑' lengthScale : {lengthScale : Ideal O // Supported lengthScale}, originalPairLow I J W M K lengthScale.val =
      ∑' lengthScale : Ideal O, originalPairLow I J W M K lengthScale := by
    apply tsum_subtype_eq_of_support_subset
    intro lengthScale hL
    by_contra hs
    change ¬Supported lengthScale at hs
    exact hL (by simp [originalPairLow, originalPairSource, hs])
  calc
    _ = ∑' lengthScale : {lengthScale : Ideal O // Supported lengthScale}, originalPairLow I J W M K lengthScale.val := he.symm
    _ = ∑' p : {A : Ideal O // Supported A} × {B : Ideal O // Admissible B},
        originalPairLow I J W M K (p.1.val ^ 2 * p.2.val) :=
      (supportedSquarefreeEquiv.symm.tsum_eq (fun lengthScale => originalPairLow I J W M K lengthScale.val)).symm
    _ = ∑' p, F p := tsum_congr hterm
    _ = ∑' p : {B : Ideal O // Admissible B} × {A : Ideal O // Supported A}, F (p.2, p.1) :=
      (Equiv.prodComm _ _).tsum_eq (fun p => F (p.2, p.1))
    _ = ∑' B : {B : Ideal O // Admissible B}, ∑' A : {A : Ideal O // Supported A}, F (A, B) :=
      hp.prod_symm.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro B
      by_cases hk : (Ideal.absNorm B.val : ℝ) ≤ K
      · rw [ite_eq_left hk, ← tsum_mul_left]
        grind
      · simp only [F, ite_eq_right hk, tsum_zero]

end

open ConcretePrimeRowBridge CompletedGauss

theorem idealZeroMask_span_eq (D) (x y) (hxy : Ideal.span {x} = Ideal.span {y}) :
    idealZeroMask D x = idealZeroMask D y := by
  have hm (P : Ideal O) : x ∈ P ↔ y ∈ P := by
    constructor
    · intro h
      exact (Ideal.span_singleton_le_iff_mem P).mp (hxy ▸ (Ideal.span_singleton_le_iff_mem P).mpr h)
    · intro h
      exact (Ideal.span_singleton_le_iff_mem P).mp (hxy.symm ▸ (Ideal.span_singleton_le_iff_mem P).mpr h)
  unfold idealZeroMask
  simp_rw [hm]

variable (I J : Ideal O)

theorem idealZeroMask_mul (hI : I ≠ 0) (hJ : J ≠ 0) (z) :
    idealZeroMask (I * J) z = idealZeroMask I z * idealZeroMask J z := by
  unfold idealZeroMask
  simp only [show (∃ P ∈ UniqueFactorizationMonoid.normalizedFactors (I * J), z ∈ P) ↔ (∃ P ∈ UniqueFactorizationMonoid.normalizedFactors I, z ∈ P) ∨ ∃ P ∈ UniqueFactorizationMonoid.normalizedFactors J, z ∈ P by
      simp only [UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.mem_add,
        or_and_right, exists_or]]
  by_cases h₁ : ∃ P ∈ UniqueFactorizationMonoid.normalizedFactors I, z ∈ P <;>
    by_cases h₂ : ∃ P ∈ UniqueFactorizationMonoid.normalizedFactors J, z ∈ P <;> simp [h₁, h₂]

theorem jointMask_generator (hI : Admissible I) (hJ : Admissible J) (lengthScale : Ideal O) :
    rowCoprimeMask (fun P : gcdMaskPrimes (I * J) => P.val) Finset.univ (idealGenerator lengthScale) =
      if Supported lengthScale then idealZeroMask I (primaryGenerator lengthScale) * idealZeroMask J (primaryGenerator lengthScale) else 0 := by
  rw [gcdMaskPrimes_mask, idealZeroMask_mul I J hI.1 hJ.1, badPrime_mask, span_idealGenerator]
  by_cases hL : Supported lengthScale
  · rw [ite_eq_left hL, ite_eq_left hL, one_mul]
    have hs : Ideal.span {idealGenerator lengthScale} = Ideal.span {primaryGenerator lengthScale} :=
      (span_idealGenerator lengthScale).trans (primaryGenerator_spec lengthScale (supported_primaryGenerator_ne_zero lengthScale hL)).1.symm
    grind [idealZeroMask_span_eq]
  grind

theorem jointMask_zero :
    rowCoprimeMask (fun P : gcdMaskPrimes (I * J) => P.val) Finset.univ 0 = 0 := by
  rw [gcdMaskPrimes_mask, badPrime_mask]
  have h : ¬Supported (Ideal.span {0}) := by
    intro h
    exact h.1 (by simp)
  grind
