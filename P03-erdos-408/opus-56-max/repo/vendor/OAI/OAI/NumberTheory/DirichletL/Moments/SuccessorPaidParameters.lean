module

public import OAI.NumberTheory.DirichletL.Moments.FirstSecondLossParameters
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedMainError

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSuccessorPaidParameters

def edge (epsChild epsRemove delta epsilon delta1 delta2 theta kappa mesh : ℝ)  :=
  epsChild+epsRemove+2*delta+epsilon+delta2+delta1/6+kappa*mesh+7*theta/3

def exceptional (sigma deltafr epsilon delta B theta : ℝ)  :=
  3*sigma+5*deltafr/6+2*epsilon+2*delta+2*(5*B+1)*theta

def diagonal (sigma delta reserve epsilon A : ℝ)  :=
  2*sigma+delta+reserve+epsilon*A
