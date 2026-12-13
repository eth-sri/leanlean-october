module

public import OAI.NumberTheory.DirichletL.Descent.GlobalRetainedGatesRadius

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentGlobalRetainedGates
open scoped Classical
open InverseMoment InverseFirstPriorityParents InverseInitialArithmetic ActualEisensteinCubic
open FirstPassCubeLabels SecondPassArithmetic InverseSecondSourceBlocks
open ConcreteTraceCRT (eisEmbedding)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {Jo : ℕ}
variable (p : ι→Eis) [MaximalSpans p]

lemma supported_original_property
    (extra : CubeCoordinates ι→Finset ι) (original : Finset <| Source ι Jo)
    (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι)
    (cutoff : Finset ι→Finset ι→ℝ) (b X : ℝ)
    (F : CubeCoordinates ι→Finset ι→Finset ι→EisIdeal→Prop)
    (hF : ∀y∈original,F y.cube y.firstCommon y.firstDivisor (sourceIdeal p y.quotientSupport)) :
    ∀x∈supportedRetainedSource p extra original negative J lists pool cutoff b X,
      F x.cube x.firstCommon x.firstDivisor x.quotient := by
  intro x hx
  obtain ⟨y,hy,hb,hc,hd,hq,ho⟩ := original_coordinates p extra original negative J lists pool cutoff x
    <| supported_subset p extra original negative J lists pool cutoff b X hx
  rw [hb,hc,hd,hq]
  exact hF y hy

variable (hp : ∀i,p i≠0)
include hp

section
variable (hpr : ∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
  (extra : CubeCoordinates ι→Finset ι) (original : Finset <| Source ι Jo)
  (hvalid : ∀x∈original,SourceValid p x) (hextra : ∀x∈original,extra x.cube⊆x.cube.support)
  (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι)
  (cutoff : Finset ι→Finset ι→ℝ)

theorem supported_label_gates (b X Z B j eta : ℝ) (hZ : 1<Z) (hbin : 2≤Z^eta)
    (hC : ∀y∈original,primeProductNorm p y.firstCommon≤Z^(B+eta))
    (hJ : ∀y∈original,‖eisEmbedding <| jLabel p y.cube.support
      (fun i=>y.cube.leftExponent i+y.cube.rightExponent i) y.cube.leftBit y.cube.rightBit‖^2≤Z^(j+eta)) :
    let source := supportedRetainedSource p extra original negative J lists pool cutoff b X
    (∀d,∀x∈cell p source d,(actualSecondChild p 1 1 x).2.1∈actualCellLabels p source d) ∧
    (∀d,∀I∈actualCellLabels p source d |>.filter Squarefree,
      Squarefree I ∧ I≠0 ∧ 𝒩 I≤Z^actualCellLabelExponent Z B j eta d) := by
  intro source
  have hc := supported_original_property p extra original negative J lists pool cutoff b X
    (fun _ C _ _=>primeProductNorm p C≤Z^(B+eta)) hC
  have hj := supported_original_property p extra original negative J lists pool cutoff b X
    (fun q _ _ _=>‖eisEmbedding <| jLabel p q.support
      (fun i=>q.leftExponent i+q.rightExponent i) q.leftBit q.rightBit‖^2≤Z^(j+eta)) hJ
  exact ⟨actual_cell_labels_cover p source,
    fun d=>actual_cell_squarefree_labels p hp source
      (supported_frequency_ne_zero p extra original negative J lists pool cutoff b X) d Z B j eta hZ hbin hc hj⟩

include hpr hvalid hextra in
theorem supported_child_margins (b : ℝ) (m : Eis) (hm : m≠0)
    (Z r ell V M Q z c A B t j eta : ℝ) (hZ : 1<Z)
    (hparent : CanonicalMargins (r+3*ell+V) M Q z c)
    (hA : 0≤A) (ht : 0≤t) (hV : 0≤V) (hj : 0≤j) (heta : 0≤eta) (hbin : 2≤Z^eta)
    (hQ : 𝒩 (⟮m⟯:EisIdeal).radical≤Z^Q)
    (h1 : ∀y∈original,‖eisEmbedding <| primeProduct p y.cube.support y.cube.leftExponent‖^2≤Z^(ell+eta))
    (h2 : ∀y∈original,‖eisEmbedding <| primeProduct p y.cube.support y.cube.rightExponent‖^2≤Z^(ell+eta))
    (hT : ∀y∈original,primeProductNorm p y.quotientSupport≤Z^(t+eta)) :
    let source := supportedRetainedSource p extra original negative J lists pool cutoff b <| Z^(r-A-B-t)
    ∀d,∀γ∈actualSecondTriples p 1 1 <| cell p source d,
      actualSecondInheritedRadicalPuncture m γ≠0 ∧ 0≤actualSecondPunctureWidth Z m γ ∧
      ‖eisEmbedding <| actualSecondInheritedRadicalPuncture m γ‖^2=Z^actualSecondPunctureWidth Z m γ ∧
      CanonicalMargins (actualCellTotalExponent Z (Z^(r-A-B-t)) B j eta d)
        (childM M ell A t (secondCellExponent Z d 0) (secondCellExponent Z d 1) V j eta)
        (actualSecondPunctureWidth Z m γ) z (c-7*eta) := by
  intro source d γ hγ
  have hs := supported_conditions p hp extra original hvalid hextra negative J lists pool cutoff b <| Z^(r-A-B-t)
  have hk := supported_frequency_ne_zero p extra original negative J lists pool cutoff b <| Z^(r-A-B-t)
  have hb₁ := supported_original_property p extra original negative J lists pool cutoff b (Z^(r-A-B-t))
    (fun q _ _ _=>‖eisEmbedding <| primeProduct p q.support q.leftExponent‖^2≤Z^(ell+eta)) h1
  have hb₂ := supported_original_property p extra original negative J lists pool cutoff b (Z^(r-A-B-t))
    (fun q _ _ _=>‖eisEmbedding <| primeProduct p q.support q.rightExponent‖^2≤Z^(ell+eta)) h2
  exact actual_cell_triple_margins p hp hpr source hs hk d m hm
    Z r ell V M Q z c A B t j eta hZ hparent hA ht hV hj heta hbin hQ hb₁ hb₂ (supported_original_property p extra original negative J lists pool cutoff b (Z^(r-A-B-t))
      (fun _ _ _ I=>𝒩 I≤Z^(t+eta)) <| by
        intro y hy
        simpa only [sourceIdeal,←eisEmbedding_norm_sq_eq_absNorm_span,primeProductNorm] using hT y hy) γ hγ

end

theorem supported_row_rank_decrease
    (extra : CubeCoordinates ι→Finset ι) (original : Finset <| Source ι Jo)
    (hvalid : ∀x∈original,SourceValid p x) (hextra : ∀x∈original,extra x.cube⊆x.cube.support)
    (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι)
    (cutoff : Finset ι→Finset ι→ℝ) (b X Z M ell A t V j eta shortCutoff : ℝ)
    (hZ : 1<Z) (hA : 0≤A) (ht : 0≤t) (heta : 0≤eta) (hbin : 2≤Z^eta)
    (hterminal : shortCutoff≤ell+V) (hsmall : eta≤shortCutoff/16)
    (h1 : ∀y∈original,‖eisEmbedding <| primeProduct p y.cube.support y.cube.leftExponent‖^2≤Z^(ell+eta))
    (h2 : ∀y∈original,‖eisEmbedding <| primeProduct p y.cube.support y.cube.rightExponent‖^2≤Z^(ell+eta))
    (hJ : ∀y∈original,Z^(j-eta)≤‖eisEmbedding <| jLabel p y.cube.support
      (fun i=>y.cube.leftExponent i+y.cube.rightExponent i) y.cube.leftBit y.cube.rightBit‖^2) :
    let source := supportedRetainedSource p extra original negative J lists pool cutoff b X
    ∀d∈keys p source,actualCellRowExponent Z M ell A t V j eta d+3*shortCutoff/2≤M := by
  intro source d hd
  obtain ⟨x,hx⟩ := mem_keys_iff p source d |>.mp hd
  have hxs := cell_subset p source d hx
  have hs := supported_conditions p hp extra original hvalid hextra negative J lists pool cutoff b X
  have hk := supported_frequency_ne_zero p extra original negative J lists pool cutoff b X
  have hb₁ := supported_original_property p extra original negative J lists pool cutoff b X
    (fun q _ _ _=>‖eisEmbedding <| primeProduct p q.support q.leftExponent‖^2≤Z^(ell+eta)) h1
  have hb₂ := supported_original_property p extra original negative J lists pool cutoff b X
    (fun q _ _ _=>‖eisEmbedding <| primeProduct p q.support q.rightExponent‖^2≤Z^(ell+eta)) h2
  exact actual_cell_row_decrease p hp source hs hk d x hx Z M ell A t V j eta shortCutoff
    hZ hA ht heta hbin hterminal hsmall (hb₁ x hxs) (hb₂ x hxs) <| supported_original_property p extra original negative J lists pool cutoff b X
      (fun q _ _ _=>Z^(j-eta)≤‖eisEmbedding <| jLabel p q.support
        (fun i=>q.leftExponent i+q.rightExponent i) q.leftBit q.rightBit‖^2) hJ x hxs

end OAI.SevenEighths.InverseMomentGlobalRetainedGates
