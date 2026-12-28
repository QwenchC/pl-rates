import Papers.LoomCompact
import Papers.LoomPrice
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def basisCost (p : Ix N) (η : ℝ) (Z : Mat N) :=
  -drag p Z+4*weight N^2*curve (basic (wind p η Z))

lemma earn_ref (hn : 0<N) : earn (initial N)=2*weight N^2 := by
  change (2*weight N)^2*(2*Saddle.total (share N)^2)=_
  rw [total_share hn]
  ring

lemma debt_ref (hn : 0<N) (p : Ix N) (he : 0<η) (Z : Mat N) (A : Jet (Ix N)) (k : ℕ) :
    debtQ k 0 (initial N) A (adjust p η Z) (wind p η Z) 0 0=basisCost p η Z := by
  rw [debtQ,strain_initial,earn_ref hn,zero_mul,add_zero,basisCost]
  have hx : lowerProd (adjust p η Z) (column k 0 (initial N) A (basic (wind p η Z))) =
      lowerProd (adjust p η Z) (wind p η Z) := by
    unfold lowerProd
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    next h => simp only [column,taxD_zero,mul_zero,sub_zero,basic,strain_entry h]
    rfl
  rw [hx,debit_wind p he]
  ring

section
variable {E : Type*} [TopologicalSpace E] {f g : E → ℝ} (p : Prop) [Decidable p]
@[fun_prop] lemma branch_cont (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => if p then f x else g x) := by split <;> assumption
@[fun_prop] lemma branch_at {x : E} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => if p then f y else g y) x := by split <;> assumption
end

@[fun_prop] lemma branch_cda {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (p : Prop) [Decidable p] {r : ℕ∞ω}
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x) :
    ContDiffAt ℝ r (fun y => if p then f y else g y) x := by split <;> assumption

set_option maxHeartbeats 1400000
lemma basis_cont (p : Ix N) :
    Continuous (fun x : ℝ × Mat N => basisCost p x.1 x.2) := by
  unfold basisCost drag other units curve basic act strain firstSum offMat wind
  fun_prop (disch:=positivity)

lemma units_cont (p : Ix N) : Continuous (fun Z => units Z p) := by
  unfold units firstSum
  fun_prop (disch:=positivity)

lemma efficiency (hn : 0<N) (hp : 0<p.val) (hc : coeff N p=1) (hb : b< slopeK p/2) :
    ∃ η>0,∀ Z∈globe N,basisCost p η Z< -b*units Z p := by
  have H : ∀ᶠ t in 𝓝 (0:ℝ),∀ Z∈globe N,basisCost p t Z< -b*units Z p := by
    apply uniform (compact_globe _)
    intro Z hZ
    have hz : Z≠0 := by intro e;have := hZ.2;rw [e,norm_zero] at this;norm_num at this
    exact (basis_cont p).continuousAt.eventually_lt
      (continuousAt_const.mul ((units_cont p).comp continuous_snd).continuousAt)
      (strict_drag hn hp hc hb hZ.1 hz)
  exact ((Eventually.filter_mono nhdsWithin_le_nhds H).and
    (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))).exists.imp fun _ h => h.symm

end PL01.Family.Coin.Fixed.Core.Star
