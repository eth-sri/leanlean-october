module

public import OAI.NumberTheory.DirichletL.Inversion.InitialPhysicalMeasure

public section

namespace OAI.SevenEighths.InverseInitialProfileBounds

open InverseInitialProfile InverseMoment FourierBridge

variable (W : ℝ→ℂ)

theorem clipped_norm(c θ x):‖clippedSource W c θ x‖=‖W (c*x)‖ :=by
  simp only [clippedSource,norm_mul,logPhase_norm,one_mul]

theorem clipped_bound(B)(hW:∀x,‖W x‖≤B)(c θ x):
    ‖clippedSource W c θ x‖≤B :=by rw [clipped_norm];exact hW _

theorem clipped_support(a b c cmax θ)(ha:0<a)(hc:1≤c)(hcm:c≤cmax)
    (hW:Function.support W⊆Set.Icc a b):
    Function.support (clippedSource W c θ)⊆Set.Icc (a/cmax) b :=by
  intro x hx
  have hs:=hW ((mul_ne_zero_iff.mp hx).2)
  have hcp := zero_lt_one.trans_le hc
  have hxpos:0<x:=pos_of_mul_pos_right (ha.trans_le hs.1) hcp.le
  constructor
  · apply (div_le_iff₀ (hcp.trans_le hcm)).mpr
    exact hs.1.trans (by nlinarith)
  · exact (le_mul_of_one_le_left hxpos.le hc).trans hs.2

theorem clipped_support_upper(a b c θ)(ha:0<a)(hc:1≤c)
    (hW:Function.support W⊆Set.Icc a b):Function.support (clippedSource W c θ)⊆Set.Iic b :=
  fun _ hx=>(clipped_support W a b c c θ ha hc le_rfl hW hx).2

theorem childLogTest_eq_clipped(θ):childLogTest W θ=clippedSource W 1 θ :=by
  funext x
  simp only [childLogTest,clippedSource,mul_comm,mul_one]
