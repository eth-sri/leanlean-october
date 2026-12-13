module
import GradedNear.Statement
import GradedNear.Cert

/-!
# The graded near lemma and the leaf-certificate checker

The results compared with `Challenge.lean` are in namespace `GradedNear`:

* `Statement`: `graded_near_lemma`, `graded_near_threshold`, `single_zero_threshold`,
  `builder_threshold` and `pairExcess_eq_zero`.
* `BurgessReduction`: `burgessBound_of_primitive`.
* `Response`: `response_lemma`, `zmult_conj`, `zeroTerm_conj`, `keptBound_single`, `keptBound_pair`, `keptBound_double`,
  `keptBound_pair_neg` and `keptBound_pair_neg_real`.
* `Cert`: `Cert.near_row_of_bins`, `Cert.checkLeaf_sound`,
  `Cert.checkLeaf_lt` and `Cert.certified`.

The analytic results use the four published estimates stated in `Defs` as hypotheses.
These results and the LP checker do not by themselves prove the bound on Linnik's constant.
-/
