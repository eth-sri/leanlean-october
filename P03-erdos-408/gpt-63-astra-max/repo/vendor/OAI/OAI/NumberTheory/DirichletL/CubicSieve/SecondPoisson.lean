module

public import OAI.NumberTheory.DirichletL.CubicSieve.RayCoefficients

@[expose] public noncomputable section

namespace OAI.SecondPassArithmetic
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

section

section
open EisensteinSchwartzPoisson (paperRadialFourier)
open FirstCauchyArithmetic (activeGaussRowFactor)

theorem masked_pair_second_poisson {ι : Type*} [DecidableEq ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
    (hinj : Function.Injective <| spans p)
    (hg : ∀ i, lambda ∉ ⟮p i⟯)
    (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (M S T : Finset ι) (hd : Disjoint S T)
    (W : 𝒮ℂ) (Y : ℝ) (hY : 0 < Y) :
    let n := ∏ i : activeSupport T S, p i.val
    (∑' z : O, rowCoprimeMask (spans p) M z *
      (star (finiteSquarefreeRow (spans p) hg T z) *
        finiteSquarefreeRow (spans p) hg S z) *
      W (‖eisEmbedding z‖ ^ 2 / Y)) =
    (Y : ℂ) / (‖eisEmbedding n‖ : ℂ) *
      ∑ E ∈ M.powerset,
        let e := primeSubsetGenerator (spans p) E
        (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, ⟮p i⟯ : ℂ) /
          (‖eisEmbedding e‖ ^ 2 : ℝ) *
          ∑' k : O, paperRadialFourier W
            (Y * ‖eisEmbedding k‖ ^ 2 / (‖eisEmbedding e‖ ^ 2 * ‖eisEmbedding n‖ ^ 2)) *
              activeGaussRowFactor p hp hinj hg T S e k := by
  dsimp only
  let P := spans p
  let Q := activePrimes P T S
  let q : activeSupport T S → O := fun i => p i.val
  let hQ := activePrimes_pairwise_isCoprime P hinj T S
  let j := activeExponent T S
  let row := finiteSexticRow Q (fun i => hg i.val) j
  let n := ∏ i, q i
  have hr (z : O) : star (finiteSquarefreeRow P hg T z) * finiteSquarefreeRow P hg S z = row z := by
    rw [finiteSquarefreeRow_pair_activeSupport]
    simp [Finset.disjoint_iff_inter_eq_empty.mp hd.symm, rowCoprimeMask, row, Q, j]
  have h := canonical_masked_radial_poisson_collected P hinj M Q hQ
    (fun i => hg i.val) (fun i => hc i.val) j
    (activeExponent_ne_zero T S) (activeExponent_lt_six T S) W Y hY
  dsimp only at h
  rw [GaussGeneratorTransport.finitePrimeModulus_norm_eq_product q] at h
  have ht := GaussGeneratorTransport.gauss_weighted_finite_radial_sum_transport
    q (fun i => hp i.val) hQ (fun i => hg i.val) j M.powerset
    (fun E => let e := primeSubsetGenerator P E
      (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, P i : ℂ) * row e /
        (‖eisEmbedding e‖ ^ 2 : ℝ))
    fun E t => let e := primeSubsetGenerator P E
      paperRadialFourier W (Y * t / (‖eisEmbedding e‖ ^ 2 * ‖eisEmbedding n‖ ^ 2))
  calc
    _ = ∑' z : O, rowCoprimeMask P M z * row z * W (‖eisEmbedding z‖ ^ 2 / Y) := by
      apply tsum_congr
      intro z
      rw [hr]
    _ = (Y : ℂ) / (‖eisEmbedding n‖ : ℂ) *
        (canonicalNormalizedGauss Q hQ (fun i => hg i.val) j *
          ∑ E ∈ M.powerset,
            (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, P i : ℂ) * row (primeSubsetGenerator P E) /
              (‖eisEmbedding <| primeSubsetGenerator P E‖ ^ 2 : ℝ) *
            ∑' k : O, star (row k) * paperRadialFourier W
              (Y * ‖eisEmbedding k‖ ^ 2 /
                (‖eisEmbedding <| primeSubsetGenerator P E‖ ^ 2 * ‖eisEmbedding n‖ ^ 2))) := by
      rw [h]
      ring
    _ = _ := by
      rw [ht]
      simp only [Finset.mul_sum, ← tsum_mul_left]
      apply Finset.sum_congr rfl
      intro E hE
      apply tsum_congr
      intro k
      dsimp only [activeGaussRowFactor]
      ring

end
open EisensteinSchwartzPoisson (paperRadialFourier)
open FirstCauchyArithmetic (supportMobius activeGaussRowFactor)
open FirstPassCubeLabels (columnLog primeProductNorm)
open FourierBridge (logPhase)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

def secondGaussTerm (hinj : Function.Injective <| spans p)
    (Ψ₁ Ψ₂ : O →* ℂ) (m r c d e k : O) (H₁ H₂ : Finset ι → ℂ)
    (S T : Finset ι) : ℂ :=
  star (supportMobius (spans p) S *
    secondInputCoefficient p hg Ψ₁ (m * (e * r)) c d H₁ S) *
  (supportMobius (spans p) T *
    secondInputCoefficient p hg Ψ₂ (m * (e * r)) c d H₂ T) *
    activeGaussRowFactor p hp hinj hg T S e k

end
open ConcretePrimeRowBridge (idealGenerator span_idealGenerator)

theorem exists_label_unit (f : O) (I : Ideal O) (hf : ⟮f⟯ = I) :
    ∃ u : Oˣ, f = (u : O) * idealGenerator I := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp <| span_idealGenerator I |>.trans hf.symm
  exact ⟨u, by simpa only [mul_comm] using hu.symm⟩

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

def fixedChildRow (F : Finset ι) (Ψ : O →* ℂ) (m : O)
    (H : Finset ι → ℂ) (f y : O) : ℂ :=
  ∑ N ∈ F.powerset, secondChildColumn p hp hcop hg Ψ m f y H N

end OAI.SecondPassArithmetic
