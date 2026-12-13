/- Global comparison on the regular locus. The first two frames fix the
complex sector. The third is determined there by the observed triples. -/
module
public import Glennie.Native.PairReduction
public import Glennie.Theorems.ProjectorFrame
public import Glennie.Native.HiddenOrbit
public import Glennie.Compact.NativeQFamilyLedger

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR03
open Compact.Affine20 (Triple Ledger54)
set_option maxHeartbeats 900000

theorem by_encoder {p} (h : Frame p) : p = projectorFrame (encoder p) := by
  unfold projectorFrame
  rw [h.square,← h.sum_unit]
  unfold encoder
  funext i; fin_cases i <;> norm_num <;> module

theorem frames_ext {p q} (h : Frame p) (k : Frame q) (e : encoder p = encoder q) : p = q :=
  (by_encoder h).trans ((congrArg projectorFrame e).trans (by_encoder k).symm)

theorem gauge (T : Triple) (h : ∀ i, Frame (T i)) :
    ∃ (g : CompactAutomorphism) (n : Normal), mapAtoms g T f0 = Slice.P ∧
      encoder (mapAtoms g T f1) = n.y := by
  obtain ⟨d,e⟩ := order _ (h f0).encoder_trace (h f0).encoder_norm (h f0).cubic
  obtain ⟨k,n,hk,hn⟩ := normalize_second (d.equiv (encoder (T f1)))
  refine ⟨k.comp d,n,?_,?_⟩
  · unfold mapAtoms; rw [by_encoder ((k.comp d).map_frame _ (h f0)),CompactAutomorphism.encoder_map,
      CompactAutomorphism.comp_apply,e,hk _ (by exact ⟨rfl,rfl,rfl⟩)]
    rfl
  · exact ((k.comp d).encoder_map _).trans hn

@[simp] theorem full_map (g : CompactAutomorphism) (T : Triple) :
    fullLedger (mapAtoms g T) = fullLedger T := by
  unfold mapAtoms; simp [fullLedger,ledger,funext_iff,← g.map_jordan,g.map_trace,g.inner_map]

@[simp] theorem phi_map (g : CompactAutomorphism) (T : Triple) :
    phiOf (mapAtoms g T) = phiOf T := by
  unfold mapAtoms; simp only [phiOf,g.encoder_map,g.phi_map]

theorem orbit_phi {S T : Triple} (h : T ∈ autOrbit S) : phiOf T = phiOf S := by
  obtain ⟨g,rfl⟩ := h; exact phi_map g _

private theorem visible (T S : Triple) (hT : ∀ i, Frame (T i)) (hS : ∀ i, Frame (S i))
    (e : fullLedger T = fullLedger S) (p : T f0 = Slice.P) (p' : S f0 = Slice.P) :
    ∀ j k, SameDiag (jordan (probes (T f1) j) (probes (T f2) k))
      (jordan (probes (S f1) j) (probes (S f2) k)) := by
  have h : same (T f0) (S f0) (T f1) (S f1) (T f2) (S f2) :=
    fun i j k => congrArg (fun l : Ledger54 => l.1 i j k) e
  rw [cyclic,change_slot (hT _) (hS _),change_slot (hT _) (hS _),p,p'] at h
  simp only [same,inner_jordan_associative,Slice.diagonal] at h
  exact fun j k => ⟨h 2 j k,h 1 j k,h 0 j k⟩

private theorem recover {n : Normal} (h : n.Regular) {p q}
    (ep : encoder p = n.y) (eq : encoder q = n.y) {u v}
    (test : ∀ j, SameDiag (jordan (probes p j) u) (jordan (probes q j) v)) :
    sectorComplexMatrix u = sectorComplexMatrix v := by
  simp [Option.forall,Fin.forall_fin_succ,probes,framePower,b0,ep,eq,SameDiag] at test
  rw [← sub_eq_zero,← map_sub]
  apply n.detects h <;> simp [SameDiag,jordan_sub_right,sub_eq_zero] <;> grind

private theorem compare_gauge {T S : Triple} (hT : ∀ i, Frame (T i)) (hS : ∀ i, Frame (S i))
    (e : fullLedger T = fullLedger S) (hn : phiOf T ≠ 0)
    (p : T f0 = Slice.P) (p' : S f0 = Slice.P) {n m : Normal}
    (q : encoder (T f1) = n.y) (q' : encoder (S f1) = m.y) :
    |phiOf T| = |phiOf S| ∧ (phiOf T = phiOf S → S ∈ autOrbit T) := by
  have v := visible _ _ hT hS e p p'
  have x : encoder Slice.P = flatXN := projectorFrame_encoder _
  have val (z) : phi flatXN n.y z = 4*n.a*n.b*n.v*(hiddenMatrix z).det.im := by
    rw [n.response _ _ ⟨rfl,rfl,rfl⟩]; unfold flatXN; dsimp; ring
  rw [phiOf,p,q,x,val] at hn
  have reg : n.Regular := by simpa [Normal.Regular,and_assoc] using left_ne_zero_of_mul hn
  have y : n.y = m.y := by
    apply n.unique m reg
    · rw [← q,← q']; simpa [probes,framePower] using v (some b0) none
    · rw [← q,← q']; simpa [probes,framePower,b0,b1] using v (some b1) none
    · rw [← q,← q', (hT _).cubic,(hS _).cubic]
  rw [← y] at q'
  have h := fun k => recover reg q q' (fun j => v j k)
  obtain ⟨a,b⟩ := hidden_orbit ((hT f2).cubic.trans (hS f2).cubic.symm) (h (some b0)) (h (some b1))
  rw [phiOf,phiOf,p,p',x,q,q',val,val]
  refine ⟨?_,fun he => ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with t|t <;> simp [t]
  obtain ⟨g,hg,hz⟩ := b (right_ne_zero_of_mul hn) (mul_left_cancel₀ (left_ne_zero_of_mul hn) he)
  refine ⟨g,?_⟩
  funext i
  apply frames_ext (g.map_frame _ (hT _)) (hS _)
  rw [g.encoder_map]
  fin_cases i
  · change g.equiv (encoder (T f0)) = encoder (S f0)
    rw [p,p',x]; exact hg _ (diagonal_inComplex _ ⟨rfl,rfl,rfl⟩)
  · change g.equiv (encoder (T f1)) = encoder (S f1)
    rw [q,q',hg _ n.sector]
  · exact hz

theorem rigid {T S : Triple} (hT : ∀ i, Frame (T i)) (hS : ∀ i, Frame (S i))
    (e : fullLedger T = fullLedger S) (hn : phiOf T ≠ 0) :
    |phiOf T| = |phiOf S| ∧ (phiOf T = phiOf S → S ∈ autOrbit T) := by
  obtain ⟨g,n,p,q⟩ := gauge T hT
  obtain ⟨k,m,p',q'⟩ := gauge S hS
  have c := compare_gauge (T := mapAtoms g T) (S := mapAtoms k S)
    (fun i => g.map_frame _ (hT i)) (fun i => k.map_frame _ (hS i))
    (by simpa) (by simpa) p p' q q'
  rw [phi_map,phi_map] at c
  refine ⟨c.1,fun h => ?_⟩
  obtain ⟨f,hf⟩ := c.2 h
  refine ⟨k.symm.comp (f.comp g),?_⟩
  change mapAtoms k.symm (mapAtoms f (mapAtoms g T)) = S
  rw [hf]; funext i j; simp [mapAtoms]
end Glennie.SubmissionR03
