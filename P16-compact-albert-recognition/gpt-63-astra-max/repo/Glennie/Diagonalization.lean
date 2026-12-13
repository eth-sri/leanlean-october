/- Native compact diagonalization from actual automorphisms and a maximum.
No compact spectral theorem is an assumption of this proof. -/
module
public import Glennie.Compactness
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Glennie.Native.Triality
public import Glennie.Native.RealConjugation

@[expose] public section
namespace Glennie
noncomputable section

def diagonalAlbert (a b c : ℝ) : Albert := ⟨a,b,c,0,0,0⟩

theorem diagonalAlbert_eq (x : Albert) (hx : IsDiagonal x) :
    diagonalAlbert x.d0 x.d1 x.d2 = x := by
  apply Albert.ext <;> simp [diagonalAlbert, hx.1, hx.2.1, hx.2.2]

theorem exists_rotation_improving_energy (a b n : ℝ) (hn : 0 < n) :
    ∃ c s : ℝ, c^2+s^2=1 ∧
      a^2+b^2 < (c^2*a+s^2*b+2*c*s*n)^2 + (s^2*a+c^2*b-2*c*s*n)^2 := by
  let t := if a=b then 1 else a-b
  let r := Real.sqrt (t^2+n^2)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = t^2+n^2 := Real.sq_sqrt (by positivity)
  refine ⟨t/r,n/r,by rw [div_pow,div_pow,← add_div,← hr2,div_self (by positivity)],?_⟩
  field_simp
  rw [show r^4 = (t^2+n^2)^2 by rw [← hr2]; ring]
  rw [← sub_pos, show _ - _ = 2*n^2*(t*(2*t-(a-b)))*(2*n^2+t*(a-b)) by ring]
  dsimp [t]; split
  · subst b; simp; positivity
  · rw [show 2*(a-b)-(a-b) = a-b by ring,← sq]; positivity

private theorem slot_zero (x : Albert)
    (h : ∀ g : CompactAutomorphism, diagonalEnergy (g.equiv x) ≤ diagonalEnergy x) : x.o12 = 0 := by
  by_contra ne
  obtain ⟨a,n,hn,ha,e⟩ := octUnit_decomposition x.o12 ne
  let g := mid (octConj a) (by simpa using ha)
  obtain ⟨c,s,k,he⟩ := exists_rotation_improving_energy x.d1 x.d2 n hn
  have m := h ((realRotation12Automorphism c s k).comp g)
  have u : (g.equiv x).o12 = octScalar n := by
    change octMul x.o12 (octConj a) = _
    rw [e,octMul_smul_left,octMul_self_conj,ha,octScalar_smul,mul_one]
  change diagonalEnergy (rotate12 c s (g.equiv x)) ≤ _ at m
  simp only [diagonalEnergy,rotate12,u,octRe_scalar,show (g.equiv x).d0 = x.d0 from rfl,
    show (g.equiv x).d1 = x.d1 from rfl, show (g.equiv x).d2 = x.d2 from rfl] at m
  linarith

theorem native_diagonalization (x : Albert) : ∃ g : CompactAutomorphism, IsDiagonal (g.equiv x) := by
  obtain ⟨g,h⟩ := exists_diagonalEnergy_maximum x
  let y := g.equiv x
  have z (k : CompactAutomorphism) (e : diagonalEnergy (k.equiv y) = diagonalEnergy y) :=
    slot_zero (k.equiv y) (fun f => (h (f.comp (k.comp g))).trans_eq e.symm)
  have t : octConj y.o01 = 0 := z realSwap02Automorphism (by
    change diagonalEnergy (swap02 y) = _; simp [diagonalEnergy,swap02]; ring)
  refine ⟨g,?_,z realSwap01Automorphism ?_,z .refl rfl⟩
  · rw [← octConj_conj y.o01,t]; simp [octConj]
  · change diagonalEnergy (swap01 y) = _; simp [diagonalEnergy,swap01]; ring
end
end Glennie
