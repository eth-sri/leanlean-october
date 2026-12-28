module

public import Chazelle.Core.RestoreDescGeo

/-!
# WP-E, the search: the side of a node chord in a stretch

Offsets `0 < v < L` of a stretch (keys of `Cα`'s model rotated to the stretch start).  The node
chord has its ends at offsets `da`, `βb`.  An end in the open stretch is tested; the test leaves
the offsets `v` with `sideInArc d α' v ↔ s` (`EndInfo`), where an arrival `α'` in the open
stretch is at the other end (M2').  `stretch_side`: all offsets left by both tests are on the same
side of the node chord (`witness_side` when an end is in the open stretch, `side_const` when none
is).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Chazelle.Chain (sideInArc)
