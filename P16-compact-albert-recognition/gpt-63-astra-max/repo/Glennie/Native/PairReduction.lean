/- Normalize the second element using triality, fixing the diagonal pointwise.
The choice of a *nonnegative* imaginary part removes residual conjugation. -/
module
public import Glennie.Diagonalization
public import Glennie.Native.PairNormalization
public import Glennie.SectorFactor

@[expose] public section
namespace Glennie
noncomputable section
set_option maxHeartbeats 500000

structure Normal where
  d : ℝ
  e : ℝ
  f : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hv : 0 ≤ v

def Normal.y (n : Normal) : Albert :=
  ⟨n.d,n.e,n.f,octScalar n.a,(⟨n.u,n.v,0,0⟩,0),octScalar n.b⟩

theorem Normal.sector (n : Normal) : InComplexSector n.y := by
  simp [InComplexSector,OctInComplex,y,octScalar]

theorem normalize_second (y : Albert) :
    ∃ (g : CompactAutomorphism) (n : Normal), (∀ x, IsDiagonal x → g.equiv x = x) ∧
      g.equiv y = n.y := by
  obtain ⟨p,a,n,ha,h,_⟩ := Spin.scale y.o01
  let m := mid (octConj p) (by simpa using n)
  let x := m.equiv y
  have i : x.o01 = octScalar a := by
    change octMul (octConj p) y.o01 = _
    rw [h,octMul_smul_right,octMul_conj_self,n,octScalar_smul,mul_one]
  obtain ⟨s,b,hb,j⟩ := Spin.real x.o12
  obtain ⟨t,u,v,hv,l,k⟩ := Spin.complex (s.F x.o02)
  refine ⟨(t.comp s).g.comp m,⟨x.d0,x.d1,x.d2,a,b,u,v,ha,hb,hv⟩,?_,?_⟩
  · intro w d
    have e : m.equiv w = w := by
      change middle _ w = _
      ext <;> simp [middle,d.1,d.2.1,d.2.2,octMul]
    rw [CompactAutomorphism.comp_apply,e,(t.comp s).fix _ d]
  · have e : x = ⟨x.d0,x.d1,x.d2,octScalar a,x.o02,x.o12⟩ := by rw [← i]
    change t.g.equiv (s.g.equiv x) = _
    conv_lhs => rw [e,s.act,j]
    rw [t.act,k,l]; rfl

theorem normal_pair (x y : Albert) : ∃ (g : CompactAutomorphism) (n : Normal),
    IsDiagonal (g.equiv x) ∧ g.equiv y = n.y := by
  obtain ⟨d,h⟩ := native_diagonalization x
  obtain ⟨g,n,e,k⟩ := normalize_second (d.equiv y)
  exact ⟨g.comp d,n,by rw [CompactAutomorphism.comp_apply,e _ h]; exact h,k⟩

set_option maxHeartbeats 1000000

def SameDiag (x y : Albert) := x.d0 = y.d0 ∧ x.d1 = y.d1 ∧ x.d2 = y.d2

namespace Normal

def Regular (n : Normal) := n.a ≠ 0 ∧ n.b ≠ 0 ∧ n.v ≠ 0

theorem response (n : Normal) (x z) (hx : IsDiagonal x) :
    phi x n.y z = -2 * (x.d0-x.d1) * (x.d1-x.d2) * (x.d2-x.d0) * n.a * n.b * n.v *
      (hiddenMatrix z).det.im := by
  rw [phi_of_diagonal_complex x _ z hx n.sector]
  simp [y,complexPart,octScalar,Complex.mul_im,Complex.mul_re]; left; ring

theorem unique (n m : Normal) (h : n.Regular) (h1 : SameDiag n.y m.y)
    (h2 : SameDiag (jordan n.y n.y) (jordan m.y m.y))
    (hc : inner n.y (jordan n.y n.y) = inner m.y (jordan m.y m.y)) : n.y = m.y := by
  have ha := sq_eq_sq₀ n.ha m.ha
  have hb := sq_eq_sq₀ n.hb m.hb
  have hv := sq_eq_sq₀ n.hv m.hv
  unfold Regular at h
  simp [SameDiag,y,octScalar,inner,trace,jordan_coord,oct_coord] at h1 h2 hc
  simp [y]
  grind

/-- Testing the diagonal against 1, y, y² detects the entire complex sector. -/
theorem detects (n : Normal) (h : n.Regular) (x : Albert) (h0 : SameDiag x 0)
    (h1 : SameDiag (jordan n.y x) 0) (h2 : SameDiag (jordan (jordan n.y n.y) x) 0) :
    sectorComplexMatrix x = 0 := by
  simp [SameDiag,y,octScalar,jordan_coord,oct_coord] at h0 h1 h2
  unfold Regular at h
  apply Matrix.ext
  simp [sectorComplexMatrix,complexPart,h0,Complex.ext_iff,Fin.forall_fin_succ]
  grind

end Normal
end
end Glennie
