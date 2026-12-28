module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace Erdos821.S34.Core

def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

structure PrimeGroups where
  size : ℕ
  primes : Fin size → Finset ℕ
  small : Finset (Fin size)
  prime : ∀ g p, p ∈ primes g → p.Prime
  disjoint : ∀ g h, g ≠ h → Disjoint (primes g) (primes h)

section
variable (G : PrimeGroups) (g : Fin G.size)

def mass  := ∑ p ∈ G.primes g, 1 / (p : ℝ)

def mu (p : ℕ)  := 1 / (mass G g * p)

end

def Label (G : PrimeGroups) (g) := {p : ℕ // p ∈ G.primes g}

def Tuple (G : PrimeGroups) (k : Fin G.size → ℕ) := ∀ g, Fin (k g) → Label G g

instance (G : PrimeGroups) (g : Fin G.size) : Fintype (Label G g) :=
  inferInstanceAs (Fintype ↥(G.primes g))

instance (G : PrimeGroups) (k : Fin G.size → ℕ) : Fintype (Tuple G k) :=
  inferInstanceAs (Fintype (∀ g, Fin (k g) → Label G g))

variable (G : PrimeGroups) (k : Fin G.size → ℕ)

section
variable (z : Tuple G k)

def product  :=
  ∏ g, ∏ j, (z g j).val

def tupleWeight  :=
  ∏ g, ∏ j, mu G g (z g j).val

end

def rho (n)  :=
  ∑ z, if product G k z = n then tupleWeight G k z else 0
