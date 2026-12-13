/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.LibraryContracts
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Modulus
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.NodeArray
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Core
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.TimeBound

/-! # The 3SUM reduction. Partition indices by residue, deduplicate each class
by direct addressing, then apply the Chan–He recursion on three sets. -/

@[expose] public section
namespace Light.Sec3.ChanHe
open ThreeSumApsp

namespace Proc
numbered_from 0 emod log2 clog2 sqrt sieve fill resid tally coll heavy search modulus
  nodeArray nodes params gather ask walkA walkB walkC walkP store core
end Proc

open Proc in
def chBodies (pC3 o : ℕ) : Program :=
  [emodBody, log2Body, clog2Body, sqrtBody, sieveBody, fillBody,
    residBody (o + emod),
    tallyBody,
    collBody (o + resid) (o + tally),
    heavyBody (o + resid) (o + tally),
    searchBody (o + coll),
    modulusBody (o + search) (o + coll),
    nodeArrayBody (o + resid) (o + tally),
    nodesBody (o + nodes) (o + modulus) (o + nodeArray) pC3 (o + heavy),
    paramsBody (o + log2) (o + clog2) (o + sqrt), Gather.body,
    Walk.dispatch (o + gather) (o + nodes),
    Walk.body (o + ask), Walk.body (o + walkA), Walk.body (o + walkB), Walk.body (o + walkC), save,
    Start.body (o + params) (o + sieve) (o + fill) (o + store) (o + walkP)]

theorem isHost_s3 : IsHost c3Task s3Task coreTime coreNeed := by
  let o (P : Program) := P.length
  refine ⟨fun P₀ pC3 T r hsol => ⟨chBodies pC3 P₀.length, P₀.length + Proc.core,
    Start.body (o P₀ + Proc.params) (o P₀ + Proc.sieve) (o P₀ + Proc.fill) (o P₀ + Proc.store)
      (o P₀ + Proc.walkP), ?_, fun R lim d x μ fr hpre hok => ?_⟩, polyNeed_coreNeed⟩
  · have := getElem?_append_append (P₀ := P₀) (B := chBodies pC3 P₀.length) [] (i := Proc.core)
      rfl
    assumption
  rw [List.append_assoc]
  have L : ∀ {i} {body}, (chBodies pC3 P₀.length)[i]? = some body →
      (P₀ ++ (chBodies pC3 P₀.length ++ R))[P₀.length + i]? = some body :=
    getElem?_append_append R
  have hEmod : EmodSpec lim (P₀ ++ (chBodies pC3 P₀.length ++ R)) P₀.length :=
    emodSpec_of (L (i := Proc.emod) rfl)
  have hLog2 := log2Spec_of (lim := lim) (L (i := Proc.log2) rfl)
  have hClog2 := clog2Spec_of (lim := lim) (L (i := Proc.clog2) rfl)
  have hPrimes := primesSpec_of (lim := lim) (L (i := Proc.sieve) rfl)
  have hResid := resid_spec (L (i := Proc.resid) rfl) hEmod
  have hTally := tally_spec (lim := lim) (L (i := Proc.tally) rfl)
  have hColl := coll_spec (L (i := Proc.coll) rfl) hResid hTally
  have hHeavy := heavy_spec (L (i := Proc.heavy) rfl) hResid hTally
  have hModulus := modulusSpec_of (L (i := Proc.modulus) rfl) (L (i := Proc.search) rfl) hColl
  have hArray := nodeArray_spec (L (i := Proc.nodeArray) rfl) hResid hTally
  have hNodes := nodes_spec ⟨hsol, L (i := Proc.nodes) rfl, hModulus, hArray, hHeavy⟩
  have hParams := params_spec (L (i := Proc.params) rfl) hLog2 hClog2 (L (i := Proc.sqrt) rfl)
  exact core_spec hParams hPrimes (L (i := Proc.fill) rfl) (L (i := Proc.store) rfl)
    (L (i := Proc.walkP) rfl) (L (i := Proc.walkC) rfl) (L (i := Proc.walkB) rfl)
    (L (i := Proc.walkA) rfl) (L (i := Proc.ask) rfl) (gather_spec (L (i := Proc.gather) rfl))
    hNodes hpre.N_pos hpre.U_pos hpre.len hpre.le hpre.seg hpre.below hok

end Light.Sec3.ChanHe
