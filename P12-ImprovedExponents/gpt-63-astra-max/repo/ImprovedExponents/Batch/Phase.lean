module
public import ImprovedExponents.Batch.Pass

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec3 AllEdges Finset

namespace Phase
numbered_from 0 N Ab Bc Ac Fr K Tag W S H Dim Stride Pm Count X0 Y0 Base Free Tmp

def args : List Expr := [N,Ab,Bc,Ac,Fr,K,Tag,W,S,H,Dim,Stride]

def body :=
  X0 ≔ Fr +' N *' N ;;
  Y0 ≔ X0 +' N *' N ;;
  Base ≔ Y0 +' N *' N ;;
  Free ≔ Base +' (N +' 1) *' N *' Stride ;;
  .call Sub.build [N, Dim, S, Ac, Bc, W, Pm, Free, X0, Y0, K, Tag, Base, Stride, H] Tmp ;;
  .call Sub.pass [N,Ab,Bc,Ac,K,Tag,W,S,Base,Stride,H,Pm,Free,Count,0,0,0,Fr] 0
end Phase

structure Driver (P : Program) : Prop where
  builder : Grid.Builder P
  reader : Grid.Reader P
  edge : P[Sub.edge]? = some Grid.Edge.body
  pass : P[Sub.pass]? = some Grid.Edge.passBody
  phase : P[Sub.phase]? = some Phase.body

def params (x : TriInst) (fr : ℕ) (z : Design) : List ℤ :=
  [x.n,x.ab,x.bc,x.ac,fr,z.k,bit z.mode,z.W,z.S,z.H x.n,z.dim,stride x.n]

def Design.extra (z : Design) (n U : ℕ) (count : Bool) :=
  if count then 0 else 2*n^3*bits n U/z.S+n*n

def Design.phaseTime (z : Design) (n U : ℕ) (count : Bool) :=
  z.H n*z.S * (n*(z.dim * (100*bits n U+200)+40)+z.build n+154)
  + n*n * (50*bits n U + z.H n*(z.probe n+200)+120) + 24*z.W*z.extra n U count + 300

def returns (x : TriInst) (fr : ℕ) (v : ℤ) (ν : Memory) :=
  (v ≠ 0 ↔ (triOf x.n x.AB x.BC x.AC).HasZeroTriangle) ∧ Seg ν fr (aeFlags x.n x.AB x.BC x.AC)

namespace Grid
theorem total_ne (a : Grid) : a.total false (a.x.n*a.x.n) ≠ 0 ↔
    (triOf a.x.n a.x.AB a.x.BC a.x.AC).HasZeroTriangle := by
  simp [total, ans, acc, pref_end, test, weight, TriangleInstance.HasZeroTriangle,
    TriangleInstance.IsZeroTriangle, TriangleInstance.S, triOf, Fin.exists_iff]
  constructor
  · rintro ⟨q,hq,w⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Nat.exists_eq_mul_add_of_lt_mul hq
    exact ⟨_,ha,_,hb,by simpa [Nat.mul_add_div_of_lt hb,Nat.mod_eq_of_lt hb] using w⟩
  · rintro ⟨i,hi,j,hj,w⟩
    exact ⟨_,Nat.mul_add_lt_mul hi hj,by simpa [Nat.mul_add_div_of_lt hj,Nat.mod_eq_of_lt hj]⟩

variable {a : Grid} {lim : Limits} {P : Program} {μ : Memory} {d fr : ℕ}

theorem phase_meets (w : Driver P) (C : a.Safe fr lim) (hd : d+2*a.z.k+9 ≤ lim.depth)
    (hp : a.x.Pre μ fr) (count : Bool) (h : count = false → best a.x a.z.S a.p) :
    Meets lim P Sub.phase d (params a.x fr a.z ++ [(a.p:ℤ),bit count]) μ
      (a.z.phaseTime a.x.n a.x.U count) fun v ν => Kept μ ν fr ∧
        (count = true → v = tally a.x (test a.p)) ∧ (count = false → returns a.x fr v ν) := by
  have hb : a.charge count ≤ a.z.extra a.x.n a.x.U count := by
    cases count
    · refine Nat.add_le_add_right ((Nat.le_div_iff_mul_le a.z.s_pos).mpr ?_) _
      rw [Design.S,modulus,Power.S,← pow_mul,← pow_mul] at h ⊢
      exact (h rfl).bound hp
    · exact le_rfl
  have ht : a.buildTime + a.passTime count + 200 ≤ a.z.phaseTime a.x.n a.x.U count := by
    unfold Design.phaseTime buildTime indexTime matsTime rowTime passTime duration
    linarith only [Nat.mul_le_mul_left (24*a.z.W) hb]
  have hw := C.space_le
  have hf := C.full
  unfold budget at hf
  have he : (((a.x.n:ℤ)+1)*a.x.n)*stride a.x.n = ↑((a.x.n+1)*a.x.n*stride a.x.n) := by push_cast; rfl
  have : ((a.x.n:ℤ)+1)*a.x.n = ↑((a.x.n+1)*a.x.n) := by push_cast; rfl
  have := Nat.le_mul_of_pos_right ((a.x.n+1)*a.x.n) (stride_pos a.x.n)
  rw [Nat.mul_succ (a.x.n+1),add_mul] at hf
  refine Meets.mono_time (.of_body w.phase ?_) ht
  unfold params
  light_set (a.x0 fr) using x0
  light_set (a.y0 fr) using y0,x0
  light_set (a.base fr) using base,y0,x0
  light_set (a.work fr) using work,slot,base,y0,x0
  light_call (build_meets w.builder C hp (by omega)) using setup with _ ν ⟨hk,idx⟩
  light_call (pass_meets w.reader w.edge w.pass C (by omega) (hp.keep hk) idx count)
    using passArgs,fixed with _ ν' ⟨rfl,out⟩
  refine ⟨hk.trans out.kept, ?_, ?_⟩
  · rintro rfl; exact congrArg Nat.cast a.total_true
  rintro rfl
  refine ⟨by simpa using a.total_ne, fun i hi => ?_⟩
  have hi' := hi
  rw [length_aeFlags] at hi'
  refine (out.values i hi').trans ?_
  rw [a.ans_false hi', List.getD_eq_getElem _ _ hi]
end Grid
end ImprovedExponents.Batch
