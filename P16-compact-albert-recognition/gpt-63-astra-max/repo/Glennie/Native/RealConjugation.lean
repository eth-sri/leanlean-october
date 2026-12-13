/- Reflections on a real coordinate plane, and transpositions. -/
module
public import Glennie.Compactness

@[expose] public section
noncomputable section
namespace Glennie
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def swap01 (x : Albert) : Albert := ⟨x.d1,x.d0,x.d2,octConj x.o01,x.o12,x.o02⟩
def swap02 (x : Albert) : Albert := ⟨x.d2,x.d1,x.d0,octConj x.o12,octConj x.o02,octConj x.o01⟩

def rotate12 (c s : ℝ) (x : Albert) : Albert :=
  ⟨x.d0,c^2*x.d1+s^2*x.d2+2*c*s*octRe x.o12,s^2*x.d1+c^2*x.d2-2*c*s*octRe x.o12,
    c • x.o01+s • x.o02, s • x.o01-c • x.o02,
    (⟨c*s*(x.d1-x.d2),0,0,0⟩,0) + s^2 • octConj x.o12 - c^2 • x.o12⟩

set_option linter.unusedSimpArgs false
local macro "autos" : tactic => `(tactic| (
  all_goals intros
  all_goals try ext
  all_goals simp (config := { failIfUnchanged := false }) [swap01,swap02,rotate12,trace,octRe,
    jordan_coord,oct_coord,smul_eq_mul]
  all_goals grind only))

def realSwap01Automorphism : CompactAutomorphism := by
  refine mkAuto swap01 ?_ ?_ ?_ ?_
  autos

def realSwap02Automorphism : CompactAutomorphism := by
  refine mkAuto swap02 ?_ ?_ ?_ ?_
  autos

def realRotation12Automorphism (c s : ℝ) (h : c^2+s^2=1) : CompactAutomorphism := by
  refine mkAuto (rotate12 c s) ?_ ?_ ?_ ?_
  autos
end Glennie
