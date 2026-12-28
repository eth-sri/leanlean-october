module

public import OAI.NumberTheory.DirichletL.Descent.FirstLabelCellStepChildren
public import OAI.NumberTheory.DirichletL.Descent.ActualDepthBudget

public section

namespace OAI.SevenEighths.InverseMomentFirstLabelCell

open InverseMoment FirstPassCubeLabels InverseMomentFirstChildWindows InverseSecondSourceBlocks

open ConcreteTraceCRT (eisEmbedding)

local notation "O" => ActualEisensteinCubic.O

variable {ι σ:Type*}[DecidableEq ι][DecidableEq σ]

variable (p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]

include hp in
theorem source_total_cap (pool:Finset ι)(Q:Finset (ι→₀ℕ))(k:SourceIndex)(l j:ℕ)
    (negative:Bool)(J:Finset σ)(lists)(Z M r ell V eta tau window b:ℝ)
    (hZ:1<Z)(heta:0≤eta)(hbin:2≤Z^eta)(hell:0≤ell)(hV:0≤V)
    (hb:1≤b)(hbt:b≤Z^(6*eta))
    (hQ:∀v∈Q,‖eisEmbedding (primeProduct p v.support v)‖^2≤Z^(ell+eta)):
    let S:=source p pool Q k l j negative J lists Z M r ell V eta tau window b;
    ∀d∈keys p S,actualCellTotalExponent Z (columnScale Z r k l negative)
      (exponent Z (k 2)) (exponent Z j) eta d≤r+3*ell+V+15*eta :=by
  intro S d hd
  obtain ⟨x,hx⟩:=(mem_keys_iff p S d).mp hd
  have hn:=retained_label_numeric p hp pool Q k l j Z ell eta hZ heta hbin hQ negative J lists
    (secondCutoff p Z M r ell V eta tau window k l j negative) b (columnScale Z r k l negative)
    x (cell_subset p S d hx)
  exact actual_cell_child_total_upper p hp S
        (source_valid p hp pool Q k l j negative J lists Z M r ell V eta tau window b)
        (source_frequency_ne_zero p pool Q k l j negative J lists Z M r ell V eta tau window b)
        d x hx Z r ell V (columnA Z k negative) (exponent Z (k 2)) (exponent Z l) (exponent Z j) eta b hZ
        (dyadic_exponent_nonneg Z hZ _) (dyadic_exponent_nonneg Z hZ _) hell hV heta hbin hb hbt
        (source_geometry p pool Q k l j negative J lists Z M r ell V eta tau window b)
        hn.1 hn.2.1 hn.2.2.2.2.2.1
