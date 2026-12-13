module
public import ImprovedExponents.Power.Scalars
public import ImprovedExponents.Power.Tree
public import ImprovedExponents.Power.Forms

/-! Encode one band. At each internal node the head array is already present;
tabulate the child forms one rectangular array at a time. -/
@[expose] public section
namespace ImprovedExponents.Power
open Light ThreeSumApsp Batch Finset

namespace Enc
numbered_from 0 Side K P A D W Temp

def body (s : Code) (c o : ℕ) := Stmt.ite (v K =' 0) .skip (
  .call Sub.power [.const s.a,K -' 1] A ;;
  .call Sub.power [.const s.d,K -' 1] D ;;
  .call Sub.power [.const c,K] W ;;
  Temp ≔ 0 ;;
  each (fun l =>
    let dst := P +' Expr.const (l+1) *' W
    .call (o+1) [dst,A,D,.const l,Side,P,A,D,Expr.const s.d *' D] Temp ;;
    .call (o+2) [Side,K -' 1,dst] Temp) s.r)
end Enc

def encT (s : Code) : ℕ → ℕ
  | 0 => 10
  | k+1 => 200*(k+1)+s.r*(tabTime (s.a^k) (s.d^k) (linTime s)+encT s k+100)

variable {s : Code} {c o p l k U d : ℕ} {lim : Limits} {P : Program}
  {X : Data} {b : Bool} {μ : Memory}

structure Encoder (P : Program) (s : Code) (c o : ℕ) : Prop where
  power : P[Sub.power]? = some powerBody
  cell : P[o]? = some (LinCell.body s)
  tab : P[o+1]? = some (Tab.body o)
  enc : P[o+2]? = some (Enc.body s c o)

theorem Big.child_width (h : Big s c) (k : ℕ) :
    s.a^(k+1) ≤ V c k ∧ s.d^(k+1) ≤ V c k ∧ s.a^k ≤ V c k ∧ s.d^k ≤ V c k := by
  have := h.powers (k+1)
  have := h.fit k
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.pow_pos h.dpos)).trans (h.powers (k+1)).2,
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos h.apos)).trans (h.powers (k+1)).2,
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos h.dpos)).trans this.2.1,this.2.2.1⟩

theorem Big.nextSize (h : Big s c) (r : Space lim c (k+1) U)
    (hp : p+V c (k+1) ≤ lim.space) (hl : l < s.r) :
    ptr c p k l+V c k ≤ lim.space ∧
    (↑(l+1 : ℕ):ℤ)*c^(k+1) = ↑((l+1)*V c k:ℕ) ∧
    ↑(l+1:ℕ) ≤ lim.word ∧ |↑(l+1:ℕ)* (c:ℤ)^(k+1)| ≤ lim.word ∧
    |(p:ℤ)+↑(l+1:ℕ)* (c:ℤ)^(k+1)| ≤ lim.word := by
  have he := (h.child_end hl p k).trans hp
  have := h.base
  have := (h.fit (k+1)).2.2.2.2
  have := r.sp
  have := (h.region r).1
  have e : (↑(l+1 : ℕ):ℤ)*c^(k+1) = ↑((l+1)*V c k:ℕ) := by simp [V]
  refine ⟨he,e,?_⟩;rw [e];unfold ptr at he;simp only [abs_le];omega

set_option maxHeartbeats 800000 in
theorem encode (code : Encoder P s c o) (h : Big s c) (r : Space lim c k U)
    (hd : d+k+2 ≤ lim.depth) (hp : p+V c k ≤ lim.space)
    (hx : Bounded s k U X) (ha : ArrayAt X μ p (s.a^k) (s.d^k)) (b : Bool) :
    Meets lim P (o+2) d [if b then 1 else 0,k,p] μ (encT s k) fun _ ν =>
      Packed s c b k X p ν ∧ SameOutside μ ν p (V c k) := by
  induction k generalizing p μ X U d with
  | zero =>
    refine .of_body code.enc ?_
    unfold Enc.body
    rw [encT]
    have := h.region r
    light_if he he : (0:ℕ) = 0
    · light_skip
      exact ⟨by simpa [Packed] using ha 0 (by simp) 0 (by simp),SameOn.refl⟩
    · contradiction
  | succ k ih =>
    have hw := r.sp
    have hc := h.base
    have hv := h.fit k
    have hw' := h.child_width k
    have hs : p+V c k ≤ lim.space := by rw [V_step] at hp;have := Nat.le_mul_of_pos_left (V c k) (show 0<c by omega);omega
    have hwid := h.powers (k+1)
    change _ ∧ _ ≤ V c k at hwid
    have hd' : (s.d:ℤ)^(k+1) = ↑(s.d^(k+1):ℕ) := by simp [pow_succ']
    have hk : (k:ℤ) ≤ lim.word := by omega
    refine .of_body code.enc ?_
    unfold Enc.body
    rw [encT]
    refine Ends.iteLast (fun e => by simp at e;omega) (fun _ => ?_)
    light_call (power_meets code.power h.apos hk (by omega)) with _ _ ⟨rfl,rfl⟩
    light_call (power_meets code.power h.dpos hk (by omega)) with _ _ ⟨rfl,rfl⟩
    light_call (power_meets code.power (b := c) (k := k+1) (by omega) (by omega) (by change (V c k:ℤ) ≤ _;omega)) with _ _ ⟨rfl,rfl⟩
    light_set 0
    rename_i μ _
    refine run_each (fun j σ => ∃ z ν, σ = ⟨frame [if b then 1 else 0,k+1,p,(s.a^k:ℕ),
      (s.d^k:ℕ),(c^(k+1):ℕ),z],ν⟩ ∧ Row (p+V c k) (V c k)
        (fun l => Packed s c b k (s.child b k l X) (ptr c p k l)) μ j ν)
      (fun _ => tabTime (s.a^k) (s.d^k) (linTime s)+encT s k+100)
      ?_ ?_ ?_ ?_
    · exact ⟨0,μ,by simp,Row.start⟩
    · rintro l hl - ⟨z,ν,rfl,hr⟩
      obtain ⟨hc',_,ht⟩ := h.nextSize r hp hl
      have hm := (h.fit k).2.1
      have he := ptr_eq c p k l
      have ht' := ht; simp only [abs_le] at ht'
      push_cast at ht'
      have htab := tab_meets (μ := ν) (X := s.child b k l X) (r := linArgs s b l k p) code.tab
        (d := d+1) (by omega) hw (u := ptr c p k l) (by omega) (Nat.pow_pos (n := k) h.apos)
        (Nat.pow_pos (n := k) h.dpos) (fun _ hn _ hi _ hj =>
          lin_cell code.cell h r (p := p) (by omega) (ha.keep fun i _ _ =>
            (hn i (by omega)).trans (hr.same i (by omega))) hx hl hi hj)
      light_call htab using Args.tab,linArgs,ptr,V,← pow_succ' with _ ν' ⟨htab,hν⟩
      light_call (ih (r.down (by omega)) (by omega) hc' (h.childBound b hl hx) htab)
        using ptr,V with v ν'' ⟨hg,hν'⟩
      refine ⟨v,ν'',by simp,hr.push ?_ hg fun i _ hq e => h.keepPacked hq (by rw [ptr_eq];exact e)⟩
      intro i hi; exact (hν' i (by omega)).trans (hν i (by omega))
    · rintro _ ⟨_,_,rfl,hrow⟩
      exact ⟨hrow.done,hrow.nest h⟩
    · light_time [sum_const]
end ImprovedExponents.Power
