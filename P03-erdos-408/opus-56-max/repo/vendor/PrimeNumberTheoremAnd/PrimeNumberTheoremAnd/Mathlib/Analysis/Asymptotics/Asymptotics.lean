module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Order.Filter.AtTopBot.Archimedean

public section

open Filter

namespace Asymptotics

variable {E'' : Type*} {F'' : Type*}

variable [NormedAddCommGroup E''] [NormedAddCommGroup F'']

theorem isLittleO_const_id_cocompact [ProperSpace F'']
    (c : E'') : (fun _x : F'' => c) =o[cocompact F''] id :=
  isLittleO_const_left.2 <| Or.inr tendsto_norm_cocompact_atTop
