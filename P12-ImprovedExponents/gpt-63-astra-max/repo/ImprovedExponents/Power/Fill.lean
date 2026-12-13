module
public import ImprovedExponents.Power.Read

/-! Cache the tiles whose accumulated degree reaches the threshold. Branches
whose remaining height is too small can be abandoned immediately. -/
@[expose] public section
namespace ImprovedExponents.Power
open ThreeSumApsp Light Finset Batch

namespace Fill
numbered_from 0 K Z P Q R W Temp

def step (s : Code) (o l : ℕ) :=
  let b := Expr.const (l+1) *' W
  Stmt.call (o+6) [K -' 1,Z -' Expr.const (s.deg l),P +' b,Q +' b,R +' b] Temp

def last (s : Code) (o : ℕ) := Stmt.ite (v Z <' 1) (
  .call Sub.power [.const s.a,K] W ;;
  .call (o+5) [R,W,W,K,Z,P,Q,R,W] Temp) .skip

def body (s : Code) (c o : ℕ) := Stmt.ite (v K =' 0) .skip (
  .ite (Expr.const s.m *' K <' Z) .skip (
    .call Sub.power [.const c,K] W ;; Temp ≔ 0 ;;
    each (step s o) s.r ;; last s o))
end Fill

def fillT (s : Code) (k r : ℕ) := 100*(k+1) +
  if r = 0 then tabTime (s.a^(k+1)) (s.a^(k+1)) (calcT s k 0) else 0

def dpT (s : Code) : ℕ → ℕ → ℕ
  | 0,_ => 40
  | k+1,r => if s.m*(k+1) < r then 40 else
    100*(k+1)+(∑ l ∈ range s.r, (100+dpT s k (r-s.deg l))) + fillT s k r

structure Cache (P : Program) (s : Code) (c o : ℕ) : Prop extends Reader P s c o where
  tab : P[o+5]? = some (Tab.body (o+4))
  dp : P[o+6]? = some (Fill.body s c o)

variable {lim : Limits} {P : Program} {s : Code} {o c k U p q w d : ℕ}
  {z y : ℤ} {X Y : Data} {μ ν : Memory}

theorem finish_tile (code : Cache P s c o) (h : View lim s c (k+1) U p q w z X Y μ)
    (hd : d+2*k+3 ≤ lim.depth) (hk : Kids s c k w z.toNat X Y μ) :
    Ends lim P d (Fill.last s o) ⟨frame [k+1,z,p,q,w,(c^(k+1):ℕ),y],μ⟩ (fillT s k z.toNat)
      fun σ => Ready s c (k+1) z.toNat X Y w σ.mem ∧ SameOutside μ σ.mem w (V c (k+1)) := by
  have hb := h.big
  have hw := h.size.sp
  have := hb.base
  have := hb.fit k
  have := hb.child_width k
  have := (hb.region (h.size.down (by omega))).1
  have hx := (hb.fit (k+1)).1.trans (show V c (k+1) ≤ lim.space by have := h.room;omega)
  have hz' := h.room
  have ht : s.a^(k+1)*s.a^(k+1) ≤ V c k := (hb.powers (k+1)).1
  have he : V c k ≤ V c (k+1) := by rw [V_step];exact Nat.le_mul_of_pos_left _ (by omega)
  unfold Fill.last fillT
  light_if e e : z < 1
  · have hz : z.toNat = 0 := by omega
    rw [if_pos hz]
    light_call (power_meets code.power hb.apos (k := k+1) (by omega) (by omega)) with _ μ ⟨rfl,rfl⟩
    have hu (ν) (hν : SameOutside μ ν w (s.a^(k+1)*s.a^(k+1))) : Kids s c k w z.toNat X Y ν := by
      exact fun l hl => hb.keepReady (hk l hl) fun i hi _ => hν i (by rw [ptr_eq] at hi;omega)
    have t := tab_meets (X := dot (s.d^(k+1)) X Y) (r := query s (k+1) p q w z) code.tab
      (d := d+1) (by omega) hw (u := w) (by omega) (Nat.pow_pos (n := k+1) hb.apos)
      (Nat.pow_pos (n := k+1) hb.apos) (fun ν hν _ hi _ hj => calculate code.toReader
        (lookup_correct code.toReader _) (h.keep (fun i _ => hν i (by omega))) (hu _ hν) (by omega) hi hj)
    light_call t using hz,query,Args.tab with _ ν ⟨ha,hs⟩
    rw [Ready]
    exact ⟨⟨fun _ => ha,hu _ hs⟩,fun i hi => hs i (by omega)⟩
  · light_skip
    rw [Ready]
    exact ⟨⟨by omega,hk⟩,SameOn.refl⟩

set_option maxHeartbeats 800000 in
theorem cache (code : Cache P s c o) (h : View lim s c k U p q w z X Y μ)
    (hd : d+2*k+1 ≤ lim.depth) :
    Meets lim P (o+6) d [k,z,p,q,w] μ (dpT s k z.toNat) fun _ ν =>
      Ready s c k z.toNat X Y w ν ∧ SameOutside μ ν w (V c k) := by
  induction k generalizing μ d X Y U p q w z with
  | zero =>
    refine .of_body code.dp ?_
    have := h.size.sp
    unfold Fill.body
    rw [dpT]
    light_if e e : (0:ℕ) = 0
    · light_skip
      exact ⟨trivial,SameOn.refl⟩
    · contradiction
  | succ k ih =>
    have hb := h.big
    have := hb.base
    have := hb.fit k
    have := (hb.region (h.size.down (by omega))).1
    have he := h.res
    rw [Nat.cast_add,Nat.cast_one] at he
    have := abs_nonneg z
    have ht : 0 ≤ (s.m:ℤ)*((k:ℤ)+1) := by positivity
    have hw : ↑s.m*((k:ℤ)+1) = ↑(s.m*(k+1):ℕ) := by simp
    refine .of_body code.dp ?_
    unfold Fill.body
    rw [dpT]
    have H : 40 ≤ if s.m*(k+1) < z.toNat then 40 else
        100*(k+1)+(∑ l ∈ range s.r, (100+dpT s k (z.toNat-s.deg l))) + fillT s k z.toNat := by split <;> omega
    refine Ends.iteLast (fun e => by simp at e;omega) (fun _ => ?_)
    refine Ends.iteLast ?_ ?_
    · intro e
      simp at e
      exact .skip ⟨hb.empty (by omega),SameOn.refl⟩
    intro e
    simp at e
    rw [if_neg (by omega : ¬ s.m*(k+1) < z.toNat)]
    light_call (power_meets code.power (b := c) (k := k+1) (by omega) (by omega)
      (by change (V c k:ℤ) ≤ _;omega)) with _ _ ⟨rfl,rfl⟩
    light_set 0
    rename_i μ _
    refine Ends.seq (∑ l ∈ range s.r, (100+dpT s k (z.toNat-s.deg l))) (fillT s k z.toNat)
      ?_ (by light_time)
    refine run_each (fun j σ => ∃ y ν, σ = ⟨frame [k+1,z,p,q,w,(c^(k+1):ℕ),y],ν⟩ ∧
      Row (w+V c k) (V c k) (fun l => Ready s c k (z.toNat-s.deg l) (s.child false k l X)
        (s.child true k l Y) (ptr c w k l)) μ j ν)
      (fun l => 100+dpT s k (z.toNat-s.deg l)) ?_ ?_ ?_ le_rfl
    · exact ⟨0,_,by simp,Row.start⟩
    · rintro l hl - ⟨y,ν,rfl,hr⟩
      have := h.jumps hl
      have := hb.bounded l hl
      have r := h.keep (fun i _ => hr.same i (by omega))
      have t := ih (d := d+1) (r.sub hl) (by omega)
      rw [cut_down] at t
      unfold Fill.step
      light_call t using ptr,V with y' ν' ⟨hg,hν⟩
      refine ⟨y',ν',by simp,hr.push ?_ hg fun i _ hr e => hb.keepReady hr (by rw [ptr_eq];exact e)⟩
      rwa [ptr_eq] at hν
    · rintro _ ⟨y,ν,rfl,hr⟩
      have t := finish_tile code (h.keep fun i _ => hr.same i (by omega)) (d := d) (y := y) (by omega) hr.done
      exact t.mono le_rfl (fun _ r => ⟨r.1,fun i hi => (r.2 i hi).trans (hr.nest hb i hi)⟩)
end ImprovedExponents.Power
