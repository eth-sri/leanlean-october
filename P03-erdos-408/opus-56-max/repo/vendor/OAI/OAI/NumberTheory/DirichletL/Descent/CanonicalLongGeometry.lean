module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalLongCoefficient

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open CanonicalRowCompletion ConcretePrimeRowBridge CanonicalQuadraticSieve FirstPassCubeLabels SecondPassArithmetic

local notation "O"=>ActualEisensteinCubic.O

def actualCubeLength (Z)(j) :=Real.logb Z (normLogScale j)

theorem actual_long_bin_geometry
    (S:Finset (Ideal O))(D)(hbad:fixedBadPrimes⊆S)
    (b Z N V cutoff eta L)(j)(hZ:1<Z)(hL:1≤L)(heta:eta≤1)
    (hV:0≤V)(hparent:N+V≤L)(hb:b≤Z^eta)(hlog:1≤eta*Real.log Z)
    (hne:(progressingCubes S D (Z^(cutoff-V)) (activeCubeLogBin S D b (Z^N) j)).Nonempty) :
    let ell:=actualCubeLength Z j;
    let r:=N-3*ell;
    let F:=InitialMeanSquare.outsideSquarefreeIdeals S D;
    let Q:=progressingCubes S D (Z^(cutoff-V)) (activeCubeLogBin S D b (Z^N) j);
    0≤ell ∧ -eta≤r ∧ r≤L ∧ ell≤L ∧ r+3*ell+V≤L ∧ cutoff-eta≤ell+V ∧
      ∀v∈Q,Z^ell≤‖ConcreteTraceCRT.eisEmbedding (primeProduct (poolPrimary F) v.support v)‖^2 ∧
        ‖ConcreteTraceCRT.eisEmbedding (primeProduct (poolPrimary F) v.support v)‖^2≤Real.exp 1*Z^ell := by
  dsimp only
  have hz := zero_lt_one.trans hZ
  have hel:0≤actualCubeLength Z j:=Real.logb_nonneg hZ (normLogScale_ge_one j)
  have hnorm (v:primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ)
      (hv:v∈activeCubeLogBin S D b (Z^N) j) :
      Z^ actualCubeLength Z j ≤ Ideal.absNorm (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) ∧
      Ideal.absNorm (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) ≤Real.exp 1*Z^ actualCubeLength Z j := by
    rw [show Z^ actualCubeLength Z j =normLogScale j from Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ) (normLogScale_pos j)]
    exact activeCubeLogBin_norms S D b (Z^N) j v hv
  obtain ⟨v,hv⟩:=hne
  have hvbin := (Finset.mem_filter.mp hv).1
  have hsc:(Z^ actualCubeLength Z j)^3≤Z^(N+eta) := by
    calc
      _≤_ :=
        pow_le_pow_left₀ (Real.rpow_nonneg hz.le _) (hnorm v hvbin).1 3
      _≤_:= (Finset.mem_filter.mp ((Finset.mem_filter.mp hvbin).1)).2
      _≤_:=mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hz.le _)
      _=_:=by rw [Real.rpow_add hz];ring
  rw [←Real.rpow_mul_natCast hz.le] at hsc
  have hscale:actualCubeLength Z j*3≤N+eta := (Real.rpow_le_rpow_left_iff hZ).mp hsc
  refine ⟨hel,by linarith,by linarith,by linarith,by linarith,long_cube_progress_with_slack S D (activeCubeLogBin S D b (Z^N) j)
        Z cutoff V (actualCubeLength Z j) eta hZ hlog ⟨v,hv⟩ (fun v hv=>(hnorm v hv).2),?_⟩
  intro u hu
  rw [cubeIdeal_primeProduct_norm _ (InitialMeanSquare.outsideSquarefree_admissible S D hbad)]
  exact hnorm u (Finset.mem_filter.mp hu).1
