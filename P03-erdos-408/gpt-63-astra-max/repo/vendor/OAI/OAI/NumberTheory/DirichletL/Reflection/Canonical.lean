module

public import OAI.NumberTheory.DirichletL.Reflection.Transport
public import OAI.NumberTheory.DirichletL.Reflection.Family

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open CubicEisenstein

section
variable {κ : Type*} [Fintype κ] {p q : κ → Eis} [MaximalSpans p]
  [MaximalSpans q] {a c : Eis} {mode : Bool}
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hp : ∀ i, p i ≠ 0)
  (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (hq : ∀ i, q i ≠ 0) (hqg : ∀ i, λ₀ ∉ ⟮q i⟯)
  (j j' : κ → ℕ)

lemma sourceRowPhase_congr_functions (R F : Finset κ) (u : Eisˣ) (m : ℕ) (he : p=q) (hj : j=j') :
    sourceRowPhase s hp hg j R F u m = sourceRowPhase s hq hqg j' R F u m := by
  subst q
  subst j'
  rfl

lemma sourceSlotPhase_congr_functions (S F : Finset κ) (u : Eisˣ) (m : ℕ) (he : p=q) (hj : j=j') :
    sourceSlotPhase s hp hg j S F u m = sourceSlotPhase s hq hqg j' S F u m := by
  subst q
  subst j'
  rfl

end

theorem frozenCore_transport {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → Eis} [MaximalSpans p]
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (c : Eis) (j : ι → ℕ)
    (f : κ → ι) (hf : Function.Injective f) (F : Finset κ) :
    frozenCore (fun i => hp <| f i) (fun i => hg <| f i) c (fun i => j <| f i) F =
      frozenCore hp hg c j (F.image f) := by
  unfold frozenCore
  rw [Finset.prod_image hf.injOn]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.image_erase hf F i,Finset.prod_image hf.injOn]

open CompletedGauss CanonicalQuadraticSieve

structure PrimeFamily (ι : Type*) where
  ideal : ι → EisIdeal
  maximal : ∀ i, ideal i |>.IsMaximal
  good : ∀ i, λ₀ ∉ ideal i

namespace PrimeFamily
variable {ι : Type*} (G : PrimeFamily ι)

instance idealMaximal (i : ι) : G.ideal i |>.IsMaximal := G.maximal i

section
variable (i : ι)

def generator : Eis := primaryPrime <| G.ideal i
lemma generator_ne_zero : G.generator i ≠ 0 := primaryPrime_ne_zero _ <| G.good i

lemma generator_span : ⟮G.generator i⟯ = G.ideal i :=
  primaryPrime_spec _ (G.generator_ne_zero i) |>.2.2.1

lemma generator_primary : λ₀^2 ∣ G.generator i-1 :=
  primaryPrime_spec _ (G.generator_ne_zero i) |>.2.2.2

end

instance generatorMaximal (i : ι) : ⟮G.generator i⟯.IsMaximal :=
  G.generator_span i ▸ G.maximal i

lemma generator_good (i : ι) : λ₀ ∉ ⟮G.generator i⟯ := by
  rw [G.generator_span]
  exact G.good i

lemma generator_product [Fintype ι] :
    (∏ i, G.generator i) = primaryGenerator (∏ i, G.ideal i) := by
  change _ = primaryGeneratorHom (∏ i, G.ideal i)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  apply primaryPrime_eq_primaryGenerator

lemma generator_product_primary [Fintype ι] : λ₀^2 ∣ (∏ i, G.generator i)-1 :=
  primary_finset_product Finset.univ G.generator fun i _ => G.generator_primary i

lemma generator_coprime_period (N : Eis)
    (hN : ∀ i, IsCoprime ⟮N⟯ <| G.ideal i) (i : ι) :
    IsCoprime N <| G.generator i := by
  apply Ideal.isCoprime_span_singleton_iff _ _ |>.mp
  rw [G.generator_span]
  exact hN i

lemma generator_product_coprime_period [Fintype ι] (N c : Eis) (hc : c ∣ N)
    (hN : ∀ i, IsCoprime ⟮N⟯ <| G.ideal i) :
    IsCoprime (∏ i, G.generator i) <| N*c := by
  have hh : IsCoprime N <| ∏ i, G.generator i :=
    IsCoprime.prod_right fun i _ => G.generator_coprime_period N hN i
  exact hh.symm.mul_right <| hh.symm.of_isCoprime_of_dvd_right hc

theorem exists_controlled [Fintype ι] (N a c : Eis) (mode : Bool)
    (hc : c ≠ 0) (hN : (9:Eis)*c ∣ N)
    (hbase : if mode then λ₀^2 ∣ a-1 else λ₀^2 ∣ c-1) (hac : IsCoprime a c)
    (hcop : Pairwise <| Function.onFun IsCoprime G.ideal)
    (hNp : ∀ i, IsCoprime ⟮N⟯ <| G.ideal i) :
    Nonempty <| ControlledStratumArithmetic G.generator N a c mode := by
  apply exists_controlledStratumArithmetic G.generator G.generator_ne_zero
  · intro i k hik
    simpa only [Function.onFun, spans, G.generator_span] using hcop hik
  · exact G.generator_primary
  · exact hc
  · exact hN
  · exact hbase
  · exact hac
  · exact G.generator_coprime_period N hNp

end PrimeFamily

end OAI.SevenEighths.InverseReflectedPhase
