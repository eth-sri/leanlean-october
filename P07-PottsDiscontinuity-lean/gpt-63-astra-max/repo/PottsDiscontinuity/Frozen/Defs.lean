module

public import Mathlib

@[expose] public section

noncomputable section

namespace PottsDiscontinuity

open MeasureTheory Filter Topology Real
open scoped ENNReal Classical

/-- `xₙ`: the site of `ℤ²` with both coordinates equal to `⌊n/2⌋`. -/
def diagonalSite (n : ℕ) : ℤ × ℤ :=
  (((n / 2 : ℕ) : ℤ), ((n / 2 : ℕ) : ℤ))

/-- `μ` is invariant under every translation of `ℤ²`, and every measurable event invariant under
all translations of `ℤ²` is null or conull (ergodicity with respect to the translations of `ℤ²`). -/
def IsTranslationErgodic {S : Type*} [MeasurableSpace S] (μ : Measure (ℤ × ℤ → S)) : Prop :=
  (∀ a : ℤ × ℤ, μ.map (fun σ x => σ (x + a)) = μ) ∧
    ∀ s : Set (ℤ × ℤ → S), MeasurableSet s →
      (∀ a : ℤ × ℤ, (fun σ x => σ (x + a)) ⁻¹' s = s) → μ s = 0 ∨ μ sᶜ = 0

/-- `p_c(q) = √q / (1 + √q)` for `q ≥ 1`, as an element of `[0, 1]`: the value of the critical
parameter stated on p. 4 (identified in [3]); criticality itself is not asserted here. -/
def rcCriticalParameter (q : Set.Ici (1 : ℝ)) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt q / (1 + Real.sqrt q),
    div_nonneg (Real.sqrt_nonneg _) (by positivity),
    (div_le_one (by positivity)).2 (by linarith)⟩

/-- `β_c(q) = log(1 + √q)`: the value of the critical inverse temperature stated on p. 2
(identified in [3]); criticality itself is not asserted here. -/
def pottsCriticalBeta (q : ℕ) : ℝ :=
  Real.log (1 + Real.sqrt q)

/-- The square lattice `ℤ²`: vertices `x = (x₁, x₂)`, edges between nearest neighbours. -/
def squareLattice : SimpleGraph (ℤ × ℤ) where
  Adj x y := |x.1 - y.1| + |x.2 - y.2| = 1
  symm := ⟨fun x y h => by rwa [abs_sub_comm y.1, abs_sub_comm y.2]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The open subgraph of `ℤ²` of an infinite-volume configuration `ω ∈ {0,1}^{E(ℤ²)}`. -/
def rcInfiniteOpenGraph (ω : squareLattice.edgeSet → Bool) : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ squareLattice.edgeSet, ω ⟨e, h⟩ = true}

/-- `∂V`: the vertices of `V` having at least one neighbour in `ℤ²` outside of `V`. -/
def vertexBoundary (V : Finset (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {x | x ∈ V ∧ ∃ y, squareLattice.Adj x y ∧ y ∉ V}

/-- The open subgraph of a percolation configuration `ω ∈ {0,1}^E` on the finite subgraph
`G = (V, E)` of `ℤ²` induced by `V` (vertex set `V`, open edges `{e ∈ E : ω(e) = 1}`). -/
def rcOpenGraph (V : Finset (ℤ × ℤ))
    (ω : (squareLattice.induce (V : Set (ℤ × ℤ))).edgeSet → Bool) :
    SimpleGraph (V : Set (ℤ × ℤ)) :=
  SimpleGraph.fromEdgeSet
    {e | ∃ h : e ∈ (squareLattice.induce (V : Set (ℤ × ℤ))).edgeSet, ω ⟨e, h⟩ = true}

/-- `k₀(ω)`: the number of clusters (connected components, isolated vertices included). -/
def rcFreeClusterCount (V : Finset (ℤ × ℤ))
    (ω : (squareLattice.induce (V : Set (ℤ × ℤ))).edgeSet → Bool) : ℕ :=
  Nat.card (rcOpenGraph V ω).ConnectedComponent

/-- `k₁(ω)`: the number of clusters when all clusters intersecting `∂V` count as one. -/
def rcWiredClusterCount (V : Finset (ℤ × ℤ))
    (ω : (squareLattice.induce (V : Set (ℤ × ℤ))).edgeSet → Bool) : ℕ :=
  Nat.card {c : (rcOpenGraph V ω).ConnectedComponent //
      ∀ x : (V : Set (ℤ × ℤ)), (rcOpenGraph V ω).connectedComponentMk x = c →
        x.1 ∉ vertexBoundary V} +
    if ∃ c : (rcOpenGraph V ω).ConnectedComponent,
        ∃ x : (V : Set (ℤ × ℤ)), (rcOpenGraph V ω).connectedComponentMk x = c ∧
          x.1 ∈ vertexBoundary V then 1 else 0

/-- The unnormalized weight `p^{o(ω)} (1-p)^{c(ω)} q^{kᵢ(ω)}`, `i ∈ {0, 1}`. -/
def rcWeight (V : Finset (ℤ × ℤ)) (p q : ℝ) (i : Fin 2)
    (ω : (squareLattice.induce (V : Set (ℤ × ℤ))).edgeSet → Bool) : ℝ :=
  p ^ Nat.card {e // ω e = true} * (1 - p) ^ Nat.card {e // ω e = false} *
    q ^ (if i = 0 then rcFreeClusterCount V ω else rcWiredClusterCount V ω)

/-- The finite-volume random-cluster measure `φⁱ_{G,p,q}(ω) = weight / Zⁱ(G,p,q)`, for the
source parameter range `p ∈ [0, 1]`, `q > 0`. -/
def rcProb (V : Finset (ℤ × ℤ)) (p : Set.Icc (0 : ℝ) 1) (q : Set.Ioi (0 : ℝ))
    (i : Fin 2) (ω : (squareLattice.induce (V : Set (ℤ × ℤ))).edgeSet → Bool) : ℝ :=
  rcWeight V p q i ω / ∑ ω', rcWeight V p q i ω'

/-- The box `Λₙ = [-n, n]² ∩ ℤ²`. -/
def box (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

/-- `μ` is the infinite-volume random-cluster measure with boundary condition `i`: the
probability measure on `{0,1}^{E(ℤ²)}` to which `φⁱ_{Λₙ,p,q}` converge weakly, tested on all
finite-dimensional cylinder events. The finite volumes are the boxes `Λₙ` (author ruling R1). -/
def IsRCInfiniteVolumeLimit (p : Set.Icc (0 : ℝ) 1) (q : Set.Ioi (0 : ℝ)) (i : Fin 2)
    (μ : Measure (squareLattice.edgeSet → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (A : Finset squareLattice.edgeSet) (ξ : squareLattice.edgeSet → Bool),
      Tendsto
        (fun n : ℕ =>
          ∑ ω : (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet → Bool,
            if ∀ e ∈ A, ∃ f : (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet,
                Sym2.map Subtype.val f.1 = e.1 ∧ ω f = ξ e
            then rcProb (box n) p q i ω else 0)
        atTop (𝓝 (μ.real {ω | ∀ e ∈ A, ω e = ξ e}))

/-- The Potts Hamiltonian `Hⁱ_G(σ) = -∑_{{x,y} ∈ E} 1[σₓ = σ_y] - ∑_{x ∈ ∂V} 1[σₓ = i]`
on the subgraph induced by `V`, spins in `{1, …, q}`, boundary condition `i ∈ {0, …, q}`. -/
def pottsHamiltonian (q : ℕ) (V : Finset (ℤ × ℤ)) (i : Fin (q + 1))
    (σ : ↥(V : Set (ℤ × ℤ)) → Set.Icc 1 q) : ℝ :=
  -(∑ e : (squareLattice.induce (V : Set (ℤ × ℤ))).edgeSet,
      if ∀ x ∈ e.1, ∀ y ∈ e.1, σ x = σ y then (1 : ℝ) else 0) -
    ∑ x : ↥(V : Set (ℤ × ℤ)),
      if x.1 ∈ vertexBoundary V ∧ (σ x : ℕ) = (i : ℕ) then (1 : ℝ) else 0

/-- The finite-volume Potts measure `μⁱ_{G,β}[σ] = exp(-β Hⁱ_G(σ)) / ∑_{σ'} exp(-β Hⁱ_G(σ'))`. -/
def pottsProb (q : ℕ) (V : Finset (ℤ × ℤ)) (β : ℝ) (i : Fin (q + 1))
    (σ : ↥(V : Set (ℤ × ℤ)) → Set.Icc 1 q) : ℝ :=
  Real.exp (-β * pottsHamiltonian q V i σ) /
    ∑ σ' : ↥(V : Set (ℤ × ℤ)) → Set.Icc 1 q, Real.exp (-β * pottsHamiltonian q V i σ')

/-- `μ` is the infinite-volume Potts Gibbs measure `μⁱ_β`: the probability measure on
`{1,…,q}^{ℤ²}` to which `μⁱ_{Λₙ,β}` converge, tested on all finite-dimensional cylinder events.
The finite volumes are the boxes `Λₙ` (author ruling R1); the Hamiltonian is the paper's literal
one, with one boundary term per vertex of `∂Λₙ`. -/
def IsPottsInfiniteVolumeLimit (q : ℕ) (β : ℝ) (i : Fin (q + 1))
    (μ : Measure (ℤ × ℤ → Set.Icc 1 q)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (A : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → Set.Icc 1 q),
      Tendsto
        (fun n : ℕ =>
          ∑ σ : ↥(box n : Set (ℤ × ℤ)) → Set.Icc 1 q,
            if ∀ x ∈ A, ∃ h : x ∈ box n, σ ⟨x, h⟩ = ξ x
            then pottsProb q (box n) β i σ else 0)
        atTop (𝓝 (μ.real {σ | ∀ x ∈ A, σ x = ξ x}))

end PottsDiscontinuity
