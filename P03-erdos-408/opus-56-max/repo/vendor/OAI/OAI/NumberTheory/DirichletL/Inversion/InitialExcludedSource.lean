module

public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlap

@[expose] public noncomputable section

namespace OAI

open CanonicalQuadraticSieve IdealMobiusDivisorSum UniqueFactorizationMonoid

open scoped Classical

namespace SevenEighths.InverseInitialExcludedSource

open InverseInitialOverlap

local notation "O"=>ActualEisensteinCubic.O

def columns (S:Finset (Ideal O))(P j:Ideal O):Finset (Ideal O):=
  (original S P j).image (idealQuotient j)

theorem quotient_properties {P j n:Ideal O}(hn:Squarefree n)(hg:gcd n P=j):
    Squarefree (idealQuotient j n) ∧ IsCoprime (idealQuotient j n) P ∧
      j*idealQuotient j n=n := by
  have hjn := hg ▸ GCDMonoid.gcd_dvd_left n P
  exact ⟨hn.squarefree_of_dvd (idealQuotient_dvd hjn),by
    rw [←hg];exact squarefree_quotient_gcd_coprime n P hn,idealQuotient_mul hjn⟩

theorem mem_columns {S }{P j c }
    (hP:Squarefree P)(hj:j∣P):
    c∈columns S P j ↔ Squarefree c ∧ IsCoprime c P ∧ j*c∈S := by
  constructor
  · intro hc
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hc
    obtain ⟨hnS,hns,hng⟩:=mem_original.mp hn
    grind [quotient_properties]
  · rintro ⟨hcs,hcp,hnS⟩
    obtain ⟨hns,hng⟩:=show Squarefree (j*c) ∧ gcd (j*c) P=j from ⟨squarefree_mul_iff.mpr ⟨(hcp.mono (dvd_refl _) hj).symm.isRelPrime,
        hP.squarefree_of_dvd hj,hcs⟩,gcd_mul_of_coprime_divisor j c P hj hcp⟩
    refine Finset.mem_image.mpr ⟨j*c,mem_original.mpr ⟨hnS,hns,hng⟩,?_⟩
    exact quotient_mul_cancel (ne_zero_of_dvd_ne_zero hP.ne_zero hj)

theorem sum_reconstruct (S:Finset (Ideal O)){P j:Ideal O}
    (_hP:Squarefree P)(_hj:j∣P)(f:Ideal O→ℂ):
    ∑n∈original S P j,f n =∑c∈columns S P j,f (j*c) := by
  rw [columns,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [(quotient_properties (mem_original.mp hn).2.1 (mem_original.mp hn).2.2).2.2]
  · intro n hn n' hn' he
    have h1:=(quotient_properties (mem_original.mp hn).2.1 (mem_original.mp hn).2.2).2.2
    have h2:=(quotient_properties (mem_original.mp hn').2.1 (mem_original.mp hn').2.2).2.2
    grind

theorem cutoff_argument (j c:Ideal O)(X):
    ((j*c).absNorm:ℝ)/X=(c.absNorm:ℝ)/(X/(j.absNorm:ℝ)) := by
  rw [map_mul,Nat.cast_mul,div_div_eq_mul_div]
  ring

theorem polynomial_decomposition (S){P:Ideal O}(hP:Squarefree P)
    (ψ:Ideal O→*ℂ)(a:Ideal O→ℂ)(W:ℝ→ℂ)(X):
    ∑n∈S,(moebius n:ℂ)*ψ n*a n*W ((n.absNorm:ℝ)/X) =
    ∑j∈idealDivisors P, (moebius j:ℂ)*ψ j *
      ∑c∈columns S P j,(moebius c:ℂ)*ψ c*a (j*c)*
        W ((c.absNorm:ℝ)/(X/(j.absNorm:ℝ))) := by
  rw [show ∑n∈S,(moebius n:ℂ)*ψ n*a n*W _ = ∑n∈S.filter Squarefree, moebius n *ψ n*a n*W (n.absNorm/X) by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hs:Squarefree n
      · grind
      · simp only [ite_eq_right hs,moebius_of_not_squarefree hs,Int.cast_zero,zero_mul],sum_original_partition S hP]
  apply Finset.sum_congr rfl
  intro j hj
  have hj := ((mem_idealDivisors hP.ne_zero).mp hj)
  rw [sum_reconstruct S hP hj,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [show (moebius (j*c):ℂ)*ψ (j*c)=(moebius j:ℂ)*ψ j*((moebius c:ℂ)*ψ c) by
      rw [(((((mem_columns hP hj).mp hc).2.1).mono (dvd_refl _) hj).symm.isRelPrime).moebius_mul,Int.cast_mul,map_mul]
      ring,cutoff_argument]
  ring
