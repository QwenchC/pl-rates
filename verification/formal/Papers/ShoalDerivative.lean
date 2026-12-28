import Papers.ShoalSupport
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}
variable {Q : ℝ → Mat N} {P : ℝ → Row N}

def weightsAt (M : Mat N) := Saddle.coef M Finset.univ
def revise (M : Mat N) : Row N := fun i => -share N i*act M (share N) i
def drift (M : Mat N) := form M (share N) (share N)
def curve (M : Mat N) := ∑ i, share N i*(act M (share N) i)^2

lemma act_deriv (h : HasDerivAt Q M a) (g : HasDerivAt P U a) (i : Ix N) :
    HasDerivAt (fun t => act (Q t) (P t) i) (act M (P a) i+act (Q a) U i) a := by
  have e := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j).mul (hasDerivAt_pi.mp g j)
  simp only [sum_add_distrib] at e
  exact e

lemma weights_seed (hn : 0<N) : weightsAt (seed N)=share N := by
  simp [weightsAt,seed,coef_diag (share_pos hn)]

lemma mass_seed (hn : 0<N) : Saddle.mass (seed N)=1/2 := by
  rw [Saddle.mass,weightI,←weightsAt,weights_seed hn,total_share hn]

lemma weights_near (hn : 0<N) : ContDiffAt ℝ ω weightsAt (seed N) :=
  coef_cda (Q:=id) contDiffAt_id (regular_diag (share_pos hn) _)

lemma weights_d (hn : 0<N) (he : Q 0=seed N) (h : HasDerivAt Q M 0) :
    HasDerivAt (fun t => weightsAt (Q t)) (revise M) 0 := by
  have hr : Saddle.regular (Q 0) Finset.univ := he ▸ regular_diag (share_pos hn) _
  have hd := (show ContDiffAt ℝ ω weightsAt (Q 0) by rw [he];exact weights_near hn)
    |>.differentiableAt (by simp)
  have hp := hd.comp 0 h.differentiableAt
  let D := deriv (weightsAt ∘ Q) 0
  have e : D=revise M := by
    funext i
    have hc := act_deriv h hp.hasDerivAt i
    have hx : (fun t => act (Q t) ((weightsAt ∘ Q) t) i) =ᶠ[𝓝 0] (fun _ => 1) := by
      have hb := (det_cda (x₀:=Q 0) (M:=fun x => Saddle.part x Finset.univ)
        (part_cda (r:=ω) contDiffAt_id _)).continuousAt
      filter_upwards [h.continuousAt.eventually (hb.eventually_ne hr)] with t ht
      exact Saddle.regular.active ht (mem_univ _)
    have hu := hc.unique ((hasDerivAt_const 0 1).congr_of_eventuallyEq hx)
    change act M (weightsAt (Q 0)) i+act (Q 0) D i=0 at hu
    rw [he,weights_seed hn,seed,act_diag] at hu
    have hs := share_pos hn i
    rw [revise]
    field_simp at hu
    linarith only [hu]
  rw [←e]
  exact hp.hasDerivAt

lemma revise_sum (M : Mat N) : Saddle.total (revise M) = -drift M := by
  simp [Saddle.total,revise,drift,form,sum_neg_distrib]

lemma mass_d (hn : 0<N) (he : Q 0=seed N) (h : HasDerivAt Q M 0) :
    HasDerivAt (fun t => Saddle.mass (Q t)) (-drift M) 0 := by
  rw [←revise_sum]
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => hasDerivAt_pi.mp (weights_d hn he h) i

end PL01.Family.Coin.Fixed.Core.Star
