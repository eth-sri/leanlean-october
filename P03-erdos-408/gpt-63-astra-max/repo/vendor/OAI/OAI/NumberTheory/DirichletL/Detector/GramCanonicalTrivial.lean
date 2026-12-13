module

public import OAI.NumberTheory.DirichletL.Detector.GramCanonicalSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon
open scoped Classical
open RayFourExpansion ConcreteTraceCRT

theorem canonical_trivial_block (a b B : ℝ) (ha : 0<a) (hb : 0≤b) (hB : 0≤B) (A : ℕ) :
    ∃s : Finset (ℕ×ℕ),∃K : ℝ,0<K ∧
      ∀(W : ℝ→ℂ)(_hcompact : HasCompactSupport W),
      (Function.support W⊆Set.Icc a b)→(∀x,‖W x‖≤B)→
      ∀(U : 𝒮ℂ)(S : EisIdeals)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing)
      (C : SupportedIdeal)(k : GramFrequency)(d : Eis)(N T v : ℝ),0<N→0≤T→
      (1+T)^A*‖canonicalLatticeBlock S hS σ C k d W U v T N‖≤
        K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*𝒩 C.val*N^2 := by
  obtain ⟨s,K,hK,hprofile⟩ := shellProfile_weighted_bound a b B ha hB A
  refine ⟨s,(1+128*b)^2*K,by positivity,?_⟩
  intro W hcompact hs hW U S hS σ C k d N T v hN hT
  let F:=shellLatticeColumns W hcompact N hN
  let G:=F
  have hF0 := shellLatticeColumns_nonzero W hcompact N hN a b ha hs
  have hFN := shellLatticeColumns_norm W hcompact N hN a b hs
  unfold canonicalLatticeBlock
  rw [shell_lattice_tsum W hcompact N hN U v T fun n m=>canonicalJoint S hS σ C k (d*n) <| d*m]
  have hcoef (n m : Eis) : ‖canonicalJoint S hS σ C k (d*n) <| d*m‖≤𝒩 C.val :=
    canonicalJoint_norm S hS σ C k _ _
  have hpoint (n m : Eis) : (1+T)^A*‖canonicalJoint S hS σ C k (d*n) (d*m)*
      shellProfile W v U T (‖eisEmbedding n‖^2/N) (‖eisEmbedding m‖^2/N)‖≤
      𝒩 C.val*(K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U) := by
    rw [norm_mul]
    exact le_of_eq_of_le (by ring)
      <| mul_le_mul (hcoef n m) (hprofile W hs hW U v T _ _ hT) (by positivity) <| by positivity
  have hcount := annular_pair_count F G b N hb hN.le hF0 hF0 hFN hFN
  calc
    _ ≤ (1+T)^A*(∑n∈F,∑m∈G,‖canonicalJoint S hS σ C k (d*n) (d*m)*
        shellProfile W v U T (‖eisEmbedding n‖^2/N) (‖eisEmbedding m‖^2/N)‖) := by
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      exact norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun n _=>norm_sum_le _ _
    _ ≤ (F.card:ℝ)*G.card*(𝒩 C.val*(K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U)) := by
      simp_rw [Finset.mul_sum]
      exact le_of_le_of_eq (Finset.sum_le_sum fun n _=>Finset.sum_le_sum fun m _=>hpoint n m) <| by simp;ring
    _ ≤ (128*b)^2*N^2*(𝒩 C.val*(K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U)) := by
      apply mul_le_mul_of_nonneg_right _ <| by positivity
      simpa using hcount
    _ ≤ _ := by
      have hb' : (128*b)^2≤(1+128*b)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hb' (show 0≤N^2*(𝒩 C.val*
        (K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U)) by positivity)]

end OAI.SevenEighths.ProbeGramCommon
