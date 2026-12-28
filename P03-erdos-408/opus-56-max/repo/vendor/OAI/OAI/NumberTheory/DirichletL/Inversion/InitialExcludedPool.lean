module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCompletePool
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedPolynomial

@[expose] public noncomputable section

namespace OAI

open CanonicalQuadraticSieve ConcretePrimeRowBridge

open scoped Classical

namespace SevenEighths.InverseInitialExcludedPool

open InverseInitialOverlap InverseInitialCommonTuples InverseInitialPoissonBridge

local notation "O"=>ActualEisensteinCubic.O

def outside (E:Finset (Ideal O))(I) :=∀P∈E,¬P∣I

section
variable (A E : Finset (Ideal O))

def originalOutside :=A.filter (outside E)

theorem column_outside{P j c:Ideal O}
    (hE:∀Q∈E,Prime Q)(hj:j∣P)(hP:outside E P)
    (hA:∀n∈A,outside E n)(hc:c∈columns A P j):outside E c := by
  obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hc
  obtain ⟨hnA,hns,hg⟩:=mem_original.mp hn
  intro Q hQ hd
  rcases (hE Q hQ).dvd_mul.mp hd with hn|hpr
  · exact hA n hnA Q hQ (hn.trans (idealQuotient_dvd (hg ▸ GCDMonoid.gcd_dvd_left n P)))
  · exact hP Q hQ (hpr.trans (idealQuotient_dvd hj))

end

theorem admissible_mem_excluded_complete (E){I:Ideal O}
    (hI:Admissible I)(hout:outside E I)(D)(hD:I.absNorm≤D):
    I∈InitialMeanSquare.outsideSquarefreeIdeals E D := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_outsideIdealsUpTo.mpr ⟨?_,hD,hout⟩,hI.2.1⟩
  exact Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI.1)

theorem exists_excluded_complete_pool {κ:Type*}(A E:Finset (Ideal O))(T:Finset κ)
    (P:κ→Ideal O)(j:Ideal O)(hE:∀Q∈E,Prime Q)
    (hP:∀k∈T,Admissible (P k))(hj:∀k∈T,j∣P k)
    (hPE:∀k∈T,outside E (P k))
    (hA:∀n∈A,Squarefree n→Supported n)(bmax Xmax:ℝ)(hb:0≤bmax)(_hX:0≤Xmax):
    ∃D:ℕ,tupleColumns (originalOutside A E) T P j⊆
      InitialMeanSquare.outsideSquarefreeIdeals E D ∧
      ∀b X:ℝ,0≤b→b≤bmax→0≤X→X≤Xmax→b*X≤(D:ℝ) := by
  let D:=max (A.sup Ideal.absNorm*T.sup (fun k=>(P k).absNorm)) ⌈bmax*Xmax⌉₊
  refine ⟨D,?_,?_⟩
  · intro c hc
    obtain ⟨k,hk,hc⟩:=Finset.mem_biUnion.mp hc
    have hcA:c∈columns A (P k) j:=by
      obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hc
      refine Finset.mem_image.mpr ⟨n,?_,he⟩
      obtain ⟨hnA,hns,hg⟩:=mem_original.mp hn
      exact mem_original.mpr ⟨(Finset.mem_filter.mp hnA).1,hns,hg⟩
    apply admissible_mem_excluded_complete E
      (columns_admissible A (hP k hk) (hj k hk) hA hcA)
      (column_outside _ E hE (hj k hk) (hPE k hk)
        (fun n hn=>(Finset.mem_filter.mp hn).2) hc)
    exact (show c.absNorm≤A.sup Ideal.absNorm*(P k).absNorm by
        have hP := (hP k hk)
        have hj := (hj k hk)
        obtain ⟨hcs,hcj,hres,hnS⟩ := (mem_columns hP.2.1 hj).mp hcA
        have hn := norm_reconstruct hres
        have hj0 := (admissible_of_dvd hP hj).1
        have hjpos : 1≤j.absNorm := Nat.one_le_iff_ne_zero.mpr
          (fun h=>hj0 (Ideal.absNorm_eq_zero_iff.mp h))
        have hnn : (reconstruct (P k) j c).absNorm≤A.sup Ideal.absNorm := Finset.le_sup hnS
        have hPN : (residual (P k) j).absNorm≤(P k).absNorm := Nat.le_of_dvd
          (Nat.pos_of_ne_zero (fun h=>hP.1 (Ideal.absNorm_eq_zero_iff.mp h)))
          (map_dvd Ideal.absNorm (idealQuotient_dvd hj))
        nlinarith).trans
      ((Nat.mul_le_mul_left (A.sup Ideal.absNorm)
        (Finset.le_sup (f:=fun k=>(P k).absNorm) hk)).trans (le_max_left _ _))
  · intro b X hb0 hbb hX0 hXX
    apply (mul_le_mul hbb hXX hX0 hb).trans
    exact (Nat.le_ceil (bmax*Xmax)).trans (by exact_mod_cast (le_max_right
      (A.sup Ideal.absNorm*T.sup (fun k=>(P k).absNorm)) ⌈bmax*Xmax⌉₊))
