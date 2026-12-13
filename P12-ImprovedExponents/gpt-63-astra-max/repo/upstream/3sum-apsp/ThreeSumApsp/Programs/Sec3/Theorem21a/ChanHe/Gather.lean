module
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Colors

@[expose] public section
namespace Light.Sec3.ChanHe
open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-! A direct-address sparse set. Initializing the marks only for keys that actually
occur takes linear time, even when the entire key space is much larger. -/

namespace Gather
numbered_from 0 Len N Src V Out Step R I

def body : Stmt :=
  let key u := Out +' N +' V +' M (Src +' u)
  let j := I *' Step +' R
  .for I N (.store (key I) 0) ;;
  .for I N (.ite (j <' N)
    (.ite (M (key j) =' 0)
      (.store (key j) 1 ;; .store (Out +' Len) (M (Src +' j)) ;; Len ≔ Len +' 1) .skip) .skip)
end Gather

def GatherSpec lim P q :=
  ∀ (d n x V out p a : ℕ) X μ, X.length = n → AbsLe X V →
    Seg μ x X → x + n ≤ out → out + n + 2*V + 1 ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    a < p → p < colors n → ((n * colors n + colors n : ℕ) : ℤ) ≤ lim.word →
    Meets lim P q d [0,n,x,V,out,p,a] μ (150*n+50) fun res ν =>
      res = #(bucket X n p a n) ∧ SetAt ν out #(bucket X n p a n) (bucket X n p a n) ∧ Kept μ ν out

set_option maxHeartbeats 1500000 in
theorem gather_spec {lim} {P} {q} (h : P[q]? = some Gather.body) :
    GatherSpec lim P q := by
  intro d n x V out p a X μ hl hb hs hx he hw ha hp hmul
  refine Meets.of_body h ?_
  let key z := ((out : ℤ) + n + V + z).toNat
  have read (i) (hi : i < n) (ν) (hk : Kept μ ν out) :
      ν (x+i) = X.getD i 0 ∧ X.getD i 0 ∈ X ∧ -(V : ℤ) ≤ X.getD i 0 ∧ X.getD i 0 ≤ V := by
    rw [List.getD_eq_getElem _ _ (by omega : i < X.length)]
    exact ⟨(hk _ (by omega)).trans (hs i _), List.getElem_mem .., abs_le.mp (hb.getElem _)⟩
  refine Ends.next _ (Ends.forFrame (fun i ν => Kept μ ν out ∧
    ∀ j < i, ν (key (X.getD j 0)) = 0) n ⟨.refl, by simp⟩ ?clear ?gather (hT := le_rfl))
  case clear =>
    rintro i ν hi ⟨hk,hz⟩
    obtain ⟨e,-,lo,up⟩ := read i hi ν hk
    have hv := And.intro lo up
    simp at hv
    light_store (key (X.getD i 0)) 0 using e, key
    refine ⟨rfl, hk.write (by unfold key; omega) _, fun j hj => ?_⟩
    grind
  case gather =>
    rintro ν ⟨hν,hz⟩
    refine Ends.for (fun i σ => ∃ (L : List ℤ) (ρ : Memory),
      σ = ⟨frame [L.length,n,x,V,out,p,a,i],ρ⟩ ∧ Kept μ ρ out ∧ Seg ρ out L ∧ L.Nodup ∧
      L.toFinset = bucket X n p a i ∧ ∀ z ∈ X, ρ (key z) = 0 ↔ z ∉ L) n 100 ?start ?round ?done
        (by aesop)
    case start =>
      refine ⟨[],ν,by simp [update_frame_setLocal],hν,.nil,.nil,by simp [bucket],fun z hz' => ?_⟩
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hz'
      grind
    case done =>
      rintro σ _ ⟨L,ρ,rfl,hk,s,nd,e,-⟩
      rw [← e, List.toFinset_card_of_nodup nd]
      exact ⟨rfl,⟨L,rfl,s,nd,rfl⟩,hk⟩
    case round =>
      rintro i σ hi _ ⟨L,ρ,rfl,hk,s,nd,eq,marks⟩
      have hsize := bucket_card X n p a i
      rw [← eq, List.toFinset_card_of_nodup nd] at hsize
      have := Nat.mul_le_mul hi.le hp.le
      rw [bucket_succ, ← eq]
      light_if h1 h1 : i*p+a < n
      · obtain ⟨e,mem,lo,up⟩ := read _ h1 ρ hk
        let z := X.getD (i*p+a) 0
        rw [if_pos h1]
        have ea : ((x:ℤ)+((i:ℤ)*p+a)).toNat = x+(i*p+a) := by omega
        have hv := And.intro lo up
        simp at hv
        light_if h0 h0 : ρ (key z) = 0 using ea, e, key, z
        · light_store (key z) 1 using ea, e, key, z
          have e' : Function.update ρ (key z) 1 (x+(i*p+a)) = z := by grind
          light_store (out+L.length) z using ea, e'
          light_set (L.length+1)
          have lb : out + n ≤ key z := by unfold key z; omega
          refine ⟨rfl,L ++ [z],_, by simp [update_frame_setLocal],
            (hk.write (b := key z) (by omega) 1).write (by omega) _, (s.update_out (by omega) _).snoc _,
            by grind, by simp [z], fun w hm => ?_⟩
          have := abs_le.mp (hb _ hm)
          grind
        · light_skip
          have hmem := not_not.mp (mt (marks _ mem).mpr h0)
          rw [insert_eq_of_mem (List.mem_toFinset.mpr hmem)]
          exact ⟨rfl,L,ρ,by simp [update_frame_setLocal],hk,s,nd,rfl,marks⟩
      · light_skip
        exact ⟨rfl,L,ρ,by simp [update_frame_setLocal],hk,s,nd,by grind,marks⟩

end Light.Sec3.ChanHe
