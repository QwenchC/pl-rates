import Papers.TwinExchange
import Papers.TwinReverse
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

namespace Couple
variable (K : Couple N k)
def mat (t : ℝ) := matrix (K.block t)
def scheme (t : ℝ) := table (K.block t)
def rates (t : ℝ) := weightsAt (K.mat t)
def slope := deriv K.mat 0
def rowDot := deriv K.scheme 0

@[simp] lemma matrix0 : K.mat 0=seed N := by rw [mat,K.initial_eq,matrix_initial]
@[simp] lemma table0 : K.scheme 0=base N := by rw [scheme,K.initial_eq,table_initial]
include K in
lemma npos : 0<N := by have := K.hn;omega
include K in
lemma hw : 0<weight N := wt_pos K.npos

@[simp] lemma weights0 : K.rates 0=share N := by rw [rates,K.matrix0,weights_seed K.npos]

lemma mat_cda : ContDiffAt ℝ ω K.mat 0 :=
  matrix_cda K.analytic (by rw [K.initial_eq];exact K.data.near.pos)

lemma d_cda : ContDiffAt ℝ ω K.scheme 0 := table_cda K.analytic
lemma mat_d : HasDerivAt K.mat K.slope 0 := (K.mat_cda.differentiableAt (by simp)).hasDerivAt
lemma d_d : HasDerivAt K.scheme K.rowDot 0 := (K.d_cda.differentiableAt (by simp)).hasDerivAt
lemma w_d : HasDerivAt K.rates (revise K.slope) 0 := weights_d K.npos K.matrix0 K.mat_d
lemma mu_d : HasDerivAt (fun t => Saddle.mass (K.mat t)) (-drift K.slope) 0 :=
  mass_d K.npos K.matrix0 K.mat_d
lemma slope_symm : symm K.slope := by
  intro i j
  have e : (fun t => K.mat t i j)=(fun t => K.mat t j i) :=
    funext fun _ => matrix_symm _ _ _ _
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp K.mat_d i) j
  rw [e] at h
  exact h.unique (hasDerivAt_pi.mp (hasDerivAt_pi.mp K.mat_d j) i)

lemma len0 : (K.row 0).len=√2*widthB N k := by
  have he := (cap_strict K.hn K.test).cont.tendsto.comp (issue_limit K)
  have hg := K.varies.len.continuousAt.tendsto
  have hf : (fun δ => (K.row δ).len) =ᶠ[𝓝[>] (0:ℝ)]
      (fun δ => cap K.test (δ,issue k (K.block δ))) :=
    K.fits.mono fun _ h => (congrArg Jet.len h).symm
  have h := tendsto_nhds_unique_of_eventuallyEq (hg.mono_left nhdsWithin_le_nhds)
    (he.mono_left nhdsWithin_le_nhds) hf
  exact h.trans (device_zero K.hn K.hk K.test)

lemma theta0 : theta (K.row 0)=share N := by
  have h := K.data
  funext i
  have hv : 0<Saddle.speed (matrix (initial N)) :=
    one_div_pos.mpr (sqrt_pos.mpr h.near.mp)
  rw [theta,h.flat.2.1,h.flat.1,launch,matrix_initial]
  have he : 0<Saddle.speed (seed N) := by rwa [matrix_initial] at hv
  change 1/Saddle.speed (seed N)*(Saddle.speed (seed N)*weightsAt (seed N) i)=_
  rw [weights_seed K.npos]
  field_simp

lemma first0 : Saddle.total (K.row 0).first=√2*widthB N k/2 := by
  rw [K.data.flat.sum,K.len0,matrix_initial,mass_seed K.npos]
  ring
lemma time0 : (K.row 0).t=√2 := by rw [K.data.start,matrix_initial,seed_time K.npos]
end Couple

end PL01.Family.Coin.Fixed.Core.Star
