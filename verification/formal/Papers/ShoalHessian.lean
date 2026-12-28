import Papers.ShoalDerivative
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}
variable {Q : ℝ → Mat N} {P : ℝ → Row N}

lemma form_d (M : Mat N) (h : HasDerivAt P U a) :
    HasDerivAt (fun t => form M (P t) (P t)) (form M U (P a)+form M (P a) U) a := by
  have hc (i : Ix N) : HasDerivAt (fun t => act M (P t) i) (act M U i) a :=
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => (hasDerivAt_pi.mp h j).const_mul (M i j)
  have e := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => (hasDerivAt_pi.mp h i).mul (hc i)
  simp only [sum_add_distrib] at e
  exact e

lemma revise_pair (M : Mat N) : form M (revise M) (share N)= -curve M := by
  rw [form,curve,←sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [revise];ring

lemma flat_d (h : HasDerivAt Q M 0) (hm : Q 0=seed N) (hn : 0<N)
    (hs : Saddle.symm M) :
    HasDerivAt (fun t => form M (weightsAt (Q t)) (weightsAt (Q t))/(2*Saddle.mass (Q t)^2))
      (-4*curve M+8*drift M^2) 0 := by
  have hd := form_d M (weights_d hn hm h)
  have ht := ((mass_d hn hm h).pow 2).const_mul 2
  have hne : 2*Saddle.mass (Q 0)^2≠0 := by rw [hm,mass_seed hn];norm_num
  convert! hd.div ht hne using 1
  simp only [Pi.pow_apply,hm,weights_seed hn,mass_seed hn,hs.flip (share N) (revise M),revise_pair]
  unfold drift
  norm_num
  ring

lemma zero_mass (hn : 2≤N) (R : Device N k) : 0<cap R (atZero N k) := by
  unfold cap Solver.row
  change 0<(matched _ _ (R.ask (refPt (share N) (origin N k)))).len
  rw [R.start]
  exact (patch_cold R.center (exists_free hn k) (sorted (free N k) (origin N k))).2.2

lemma price_flat (R : Device N k) (P : Panel N)
    (h : Route P.1 0 (Finset.univ \ free N k) (R.row (arrange (0,P)))) (hp : 0<cap R (0,P)) :
    quoteAt R (0,P)=linearCash N (bill0 P.1) := by
  have hh := h.cold_price
  have hc := h.cold
  change linearCash N (frozen 0 _)=_
  rw [quote_flat ⟨hc.2.1,hc.2.2,hh.2⟩ h.mass_pos hc.1 hp]

end PL01.Family.Coin.Fixed.Core.Star
