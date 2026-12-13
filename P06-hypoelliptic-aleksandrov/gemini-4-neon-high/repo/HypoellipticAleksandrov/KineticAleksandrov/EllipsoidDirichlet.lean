module

public import PDEFoundation.Ambient.EuclideanNorm

@[expose] public section

open scoped Matrix

/-!
# Ellipsoidal Dirichlet domains

This module records the literal open ellipsoid used as the smooth bounded
spatial base for the classical Dirichlet theorem.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE

/-- The open ellipsoid associated with a real square matrix. -/
def openEllipsoid {N : ℕ} (Q : Mat N) : Set (Vec N) :=
  {x | vecDot x (Q *ᵥ x) < 1}

end HypoellipticAleksandrov.KineticAleksandrov
