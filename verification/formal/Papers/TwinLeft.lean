import Papers.TwinDirection
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

namespace EvenPair
variable (D₀ : EvenPair p i)
include D₀

lemma before_lift (h₁ : j≤ i) (h₂ : l≤ i) :
    lift (exchange p) j l=(-1)*Core.ref N j l := by
  have hn := D₀.prev
  have hk := D₀.pred
  have hj : j<p.val := by omega
  have hl : l<p.val := by omega
  rw [lift_coe _ (by omega) (by omega),exchange_early (q:=⟨j,by omega⟩) (show j<p.val from hj)]
  simp only [coeff,Core.ref,Fin.ext_iff,ite_eq_right hl.ne]
  by_cases e : j=l
  · subst j;simp
  simp [e,Ne.symm e]

lemma left_gap (h : q<p) :
    gap p.val (base N) (exchange p) q= -(off i q.val:ℝ) := by
  have hj : q.val≤ i := by have := D₀.pred;have hv : q.val<p.val := h;omega
  have h₀ : ∀ j≤ i,∀ l<j,lift (base N) j l=paired (wt N) j l :=
    fun _ e _ h => base_coe (e.trans D₀.prev.le) ((h.le.trans e).trans D₀.prev.le)
  have he := res_scale h₀ (fun _ hx _ hy => D₀.before_lift hx hy) le_rfl hj
  rw [←level,level_eq D₀.prev (hj.trans D₀.prev.le)] at he
  rw [gap,D₀.pred,delta_res,←D₀.pred,he,dot_before h D₀.top,dot_middle _ D₀.top]
  ring
end EvenPair

end PL01.Family.Coin.Fixed.Core.Star
