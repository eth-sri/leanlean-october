module

public import OAI.NumberTheory.DirichletL.Energy.WidthSchedule
public import OAI.NumberTheory.DirichletL.Energy.Profiles
public import OAI.NumberTheory.DirichletL.Moments.FirstSecondInputGates

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyWidthRanges

open CenteredMomentEnergyWidthSchedule

def step (M B L:ℝ) :=4*(L+M+B+4)

def range (M B L:ℝ):ℕ→ℝ
  | 0=>max 1 L
  | n+1=>step M B (range M B L n)

variable (M B L : ℝ)

def sourceCap(n) :=10*(range M B L n+M+B+1)

def finalSourceCap (ε) :=sourceCap M B L (count M ε)

def fineMesh (κ ε) :=mesh M (finalSourceCap M B L ε) κ ε

variable (hM : 0≤M) (hB : 0≤B)
include hM hB

lemma range_nonneg(n):0≤range M B L n :=by
  induction n with
  | zero=>exact zero_le_one.trans (le_max_left _ _)
  | succ n ih=>simp only [range,step];positivity

lemma range_mono:Monotone (range M B L):=by
  apply monotone_nat_of_le_succ
  intro n
  simp only [range,step]
  linarith [range_nonneg M B L hM hB n]

lemma sourceCap_nonneg(n):0≤sourceCap M B L n :=by
  have hr:=range_nonneg M B L hM hB n
  unfold sourceCap
  positivity
