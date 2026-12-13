module

public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Spec.Sec3.Theorem17.Hashing
public import Mathlib.Data.Nat.Size

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def bitLenBody : Stmt :=
  .set 1 (k 0) ;; .set 2 (k 1) ;;
  .while (v 2 ≤' v 0) (.set 2 (v 2 +' v 2) ;; .set 1 (v 1 +' k 1)) ;; .set 0 (v 1)

def tBitLen (U : ℕ) : ℕ := 14 * bitLen U + 12

theorem bitLen_spec {μ : ℕ → ℤ} {U : ℕ} (hU : ((2 * U + 2 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d bitLenBody ⟨frame [U], μ⟩ (tBitLen U) fun σ' =>
      σ'.loc 0 = (bitLen U : ℕ) ∧ σ'.mem = μ := by
  have hlow : ∀ j < bitLen U, 2 ^ j ≤ U := fun _ h => Nat.lt_size.1 h
  have hup : U < 2 ^ bitLen U := Nat.lt_size_self U
  push_cast at hU; unfold bitLenBody tBitLen
  generalize bitLen U = n at hlow hup
  light_set (0 : ℕ); light_set (1 : ℕ)
  refine Ends.next _ (Ends.whileBlock (fun j σ => σ = ⟨frame [U, j, (2 ^ j : ℕ)], μ⟩) n (by simp)
    (fun j _ hj hσ => by
      subst hσ; have hpow := hlow j hj; have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
      rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring]; generalize 2 ^ j = q at hpow hjlt
      exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩)
    (fun _ hσ => by subst hσ; have : (U : ℤ) < 2 ^ n := (by exact_mod_cast hup); exact ⟨by light_side, by light_side, Ends.setTo n (by simp)⟩) le_rfl)

@[simp] theorem length_dblList (p len : ℕ) : (dblList p len).length = len + 1 := by simp [dblList]

def dblTableBody : Stmt :=
  .set 3 (k 0) ;; .set 4 (v 1) ;; .store (v 0) (v 4) ;;
  .while (v 3 <' v 2) (.set 4 (v 4 +' v 4) ;; .set 3 (v 3 +' k 1) ;; .store (v 0 +' v 3) (v 4))

def tDblTable (len : ℕ) : ℕ := 17 * len + 11

theorem dblTable_spec {μ : ℕ → ℤ} {dst p len : ℕ} (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst + (len + 1) ≤ lim.space) (hp : ((p * 2 ^ len : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d dblTableBody ⟨frame [dst, p, len], μ⟩ (tDblTable len) fun σ' =>
      Seg σ'.mem dst (dblList p len) ∧ SameOutside μ σ'.mem dst (len + 1) := by
  have hfits : ∀ j ≤ len, ((p * 2 ^ j : ℕ) : ℤ) ≤ lim.word := fun _ hj =>
    le_trans (by exact_mod_cast Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by norm_num) hj)) hp
  unfold dblTableBody tDblTable
  light_set (0 : ℕ); light_set p; light_store dst p
  refine Ends.whileBlock (fun j σ => ∃ μ', σ = ⟨frame [dst, p, len, j, (p * 2 ^ j : ℕ)], μ'⟩ ∧
      Seg μ' dst (dblList p j) ∧ SameOutside μ μ' dst (len + 1)) len
    ⟨Function.update μ dst p, by simp, by simpa [dblList] using (Seg.nil (μ := μ) (a := dst)).snoc p,
      SameOutside.refl.update ⟨by omega, by omega⟩ _⟩
    (fun j _ hj ⟨μ', hσ, seg, rest⟩ => by
      subst hσ; have hnext := hfits (j + 1) hj
      have hdbl : p * 2 ^ (j + 1) = p * 2 ^ j + p * 2 ^ j := by ring
      have haddr : ((dst : ℤ) + ((j : ℤ) + 1)).toNat = dst + (dblList p j).length := by rw [length_dblList]; omega
      refine ⟨by light_side, by light_side, ?_, Function.update μ' (dst + (dblList p j).length) ((p * 2 ^ (j + 1) : ℕ) : ℤ),
        by rw [hdbl]; simp [update_frame_setLocal, haddr],
        (show dblList p (j + 1) = dblList p j ++ [((p * 2 ^ (j + 1) : ℕ) : ℤ)] by simp [dblList, List.range_succ]) ▸ seg.snoc _,
        rest.update ⟨by omega, by rw [length_dblList]; omega⟩ _⟩
      rw [hdbl] at hnext; generalize p * 2 ^ j = q at hnext; light_side)
    (fun _ ⟨_, hσ, seg, rest⟩ => hσ ▸ ⟨by light_side, by light_side, seg, rest⟩)

private def greedyAt (p len : ℕ) (w : ℤ) : ℕ → ℤ
  | 0 => w + ((p * 2 ^ len : ℕ) : ℤ)
  | i + 1 => if ((p * 2 ^ (len - i) : ℕ) : ℤ) ≤ greedyAt p len w i then greedyAt p len w i - ((p * 2 ^ (len - i) : ℕ) : ℤ) else greedyAt p len w i

def residBody : Stmt :=
  .set 4 (v 0 +' M (v 1 +' v 2)) ;; .set 3 (v 2 +' k 1) ;;
  .while (k 0 <' v 3) (.set 3 (v 3 -' k 1) ;; .ite (M (v 1 +' v 3) ≤' v 4) (.set 4 (v 4 -' M (v 1 +' v 3))) .skip) ;;
  .set 0 (v 4)

def tResid (len : ℕ) : ℕ := 24 * len + 41

theorem resid_meets {μ : ℕ → ℤ} {pResid dbl p len : ℕ} {w : ℤ} (hP : P[pResid]? = some residBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 1 ≤ p) (hseg : Seg μ dbl (dblList p len))
    (hlt : |w| < 2 ^ len) (hdbl : dbl + (len + 1) ≤ lim.space)
    (hword : ((p * 2 ^ (len + 1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pResid d [w, dbl, len] μ (tResid len) fun r μ' => r = (resid p w : ℕ) ∧ μ' = μ := by
  refine .of_body hP ?_
  have hmod0 : ∀ j, ((p * 2 ^ j : ℕ) : ℤ) ≡ 0 [ZMOD (p : ℤ)] := fun _ => by rw [Int.modEq_zero_iff_dvd, Nat.cast_mul]; exact Dvd.intro _ rfl
  have h2 : ∀ j, ((p * 2 ^ (j + 1) : ℕ) : ℤ) = 2 * ((p * 2 ^ j : ℕ) : ℤ) := fun _ => by rw [pow_succ]; push_cast; ring
  have hinv : ∀ i ≤ len + 1, 0 ≤ greedyAt p len w i ∧ greedyAt p len w i < ((p * 2 ^ (len + 1 - i) : ℕ) : ℤ) ∧
      greedyAt p len w i ≡ w [ZMOD (p : ℤ)] := by
    intro i; induction i with
    | zero =>
      intro _; obtain ⟨h1, h2'⟩ := abs_lt.1 hlt
      have hle : (2 : ℤ) ^ len ≤ ((p * 2 ^ len : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left (2 ^ len) hp
      rw [greedyAt, Nat.sub_zero, h2]
      exact ⟨by linarith, by linarith, by simpa only [add_zero] using (Int.ModEq.refl w).add (hmod0 len)⟩
    | succ i ih =>
      intro hi; obtain ⟨h1, h3, hm⟩ := ih (by omega)
      rw [show len + 1 - i = (len - i) + 1 by omega, h2] at h3
      rw [show len + 1 - (i + 1) = len - i by omega, greedyAt]
      split_ifs with h
      · exact ⟨by linarith, by linarith, by simpa only [sub_zero] using hm.sub (hmod0 (len - i))⟩
      · exact ⟨h1, by linarith, hm⟩
  have hhigh : ∀ i ≤ len + 1, greedyAt p len w i < ((p * 2 ^ (len + 1) : ℕ) : ℤ) := fun i hi =>
    (hinv i hi).2.1.trans_le (by exact_mod_cast Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hread : ∀ j ≤ len, μ (dbl + j) = ((p * 2 ^ j : ℕ) : ℤ) := fun j hj => by rw [hseg j (by simp; omega)]; simp [dblList]
  have hlow0 := (hinv 0 (by omega)).1; have hhigh0 := hhigh 0 (by omega)
  have hfirst : w + μ (dbl + len) = greedyAt p len w 0 := by rw [hread len le_rfl, greedyAt]
  unfold residBody tResid
  light_set (greedyAt p len w 0) using hfirst; light_set (len + 1 : ℕ)
  refine Ends.next _ (Ends.whileBlock
    (fun i σ => σ = ⟨frame [w, dbl, len, (len + 1 - i : ℕ), greedyAt p len w i], μ⟩) (len + 1) (by simp)
    (fun i _ hi hσ => by
      subst hσ
      have hlowi := (hinv i hi.le).1; have hhighi := hhigh i hi.le
      have hr := hread (len - i) (by omega)
      have hexp : ((len + 1 - i : ℕ) : ℤ) - 1 = (len - i : ℕ) := by omega
      have hpos : (0 : ℤ) ≤ ((p * 2 ^ (len - i) : ℕ) : ℤ) := Int.natCast_nonneg _
      rw [show len + 1 - (i + 1) = len - i by omega, greedyAt]
      generalize greedyAt p len w i = g at hlowi hhighi
      generalize ((p * 2 ^ (len - i) : ℕ) : ℤ) = q at hr hpos
      refine ⟨by light_side, by light_side, by simp [Limits.Addr, abs_le, hexp, hr]; omega,
        by by_cases hle : q ≤ g <;> simp [update_frame_setLocal, hexp, hr, hle]⟩)
    (fun _ hσ => by
      subst hσ
      obtain ⟨h1, h3, hm⟩ := hinv (len + 1) le_rfl
      have := hhigh (len + 1) le_rfl
      rw [Nat.sub_self, pow_zero, mul_one] at h3
      refine ⟨by light_side, by light_side, Ends.setTo (greedyAt p len w (len + 1)) ⟨?_, rfl⟩ (hT := by simp; omega)⟩
      rw [resid_cast (by omega), ← Int.emod_eq_of_lt h1 h3]; exact hm) le_rfl) (by simp; omega)

def residuesBody (pResid : ℕ) : Stmt :=
  .for 5 (v 2) (.call pResid [M (v 0 +' v 5), v 3, v 4] 6 ;; .store (v 1 +' v 5) (v 6))

def tResidues (m len : ℕ) : ℕ := m * (tResid len + 21) + 6

structure ResiduesPre (lim : Limits) (μ : ℕ → ℤ) (src dst m dbl p len U : ℕ) (l : List ℤ) : Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  prime : 1 ≤ p
  segDbl : Seg μ dbl (dblList p len)
  segSrc : Seg μ src l
  length : l.length = m
  le : AbsLe l U
  lt : U < 2 ^ len
  spaceDbl : dbl + (len + 1) ≤ lim.space
  spaceSrc : src + m ≤ lim.space
  spaceDst : dst + m ≤ lim.space
  count : m < lim.space
  apartSrc : Apart dst m src m
  apartDbl : Apart dst m dbl (len + 1)
  word : ((p * 2 ^ (len + 1) : ℕ) : ℤ) ≤ lim.word

theorem residues_spec {μ : ℕ → ℤ} {pResid src dst m dbl p len U : ℕ} {l : List ℤ}
    (hP : P[pResid]? = some residBody) (hd : d < lim.depth) (pre : ResiduesPre lim μ src dst m dbl p len U l) :
    Ends lim P d (residuesBody pResid) ⟨frame [src, dst, m, dbl, len], μ⟩ (tResidues m len)
      fun σ' => SegN σ'.mem dst (residList p l) ∧ SameOutside μ σ'.mem dst m := by
  obtain ⟨hw, hp, segDbl, segSrc, rfl, hle, hlt, spaceDbl, spaceSrc, spaceDst, hm, apartSrc, apartDbl, hword⟩ := pre
  have hltZ : (U : ℤ) < 2 ^ len := by exact_mod_cast hlt
  unfold residuesBody tResidues
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [src, dst, l.length, dbl, len, i, r], μ'⟩ ∧
      SegN μ' dst (residList p (l.take i)) ∧ SameOutside μ μ' dst l.length) l.length (tResid len + 13)
    ⟨0, μ, congrArg (fun l => State.mk l μ) ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm), Seg.nil, .refl⟩
    (fun i _ hi _ ⟨_, μ', hσ, seg, rest⟩ => by
      subst hσ
      have hread : μ' (src + i) = l[i] := (rest _ (by omega)).trans (segSrc.get hi)
      have hlen : (residList p (l.take i)).length = i := by simp [residList]; omega
      have hrl : resid p l[i] < p := resid_lt (by omega) _
      have hpl : p ≤ p * 2 ^ (len + 1) := Nat.le_mul_of_pos_right _ (by positivity)
      light_call (resid_meets (w := l[i]) hP hw hp (segDbl.keep (by light_keep [length_dblList]))
        ((hle.getElem hi).trans_lt hltZ) spaceDbl hword) using hread with _ μ₁ ⟨rfl, rfl⟩
      exact Ends.storeTo (dst + i) ((resid p l[i] : ℕ) : ℤ)
        ⟨by simp, resid p l[i], Function.update μ₁ (dst + i) ((resid p l[i] : ℕ) : ℤ),
          by simp [update_frame_setLocal],
          by have hsnoc := seg.snoc (resid p l[i]); rw [hlen] at hsnoc
             rwa [show residList p (l.take (i + 1)) = residList p (l.take i) ++ [resid p l[i]] by
               rw [residList, residList, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append]; rfl],
          rest.update ⟨by omega, by omega⟩ _⟩)
    (fun _ _ ⟨_, _, hσ, seg, rest⟩ => hσ ▸ ⟨by simpa using seg, rest⟩)
    (fun _ _ _ _ ⟨_, _, hσ, _⟩ => by subst hσ; simp)

end Light.Sec3
