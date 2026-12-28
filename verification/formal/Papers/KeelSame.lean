import Papers.KeelRows
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

def Same (Z Z' : Mat N) (n : ℕ) := ∀ p : Ix N,p.val≤ n → Z' p=Z p

namespace Same
variable (h : Same Z Z' n)
include h

lemma row (R : Schedule N) (hp : p.val≤ n) : R.plan Z' p=R.plan Z p := by
  funext q
  simp only [Schedule.plan,trial_eq,h p hp]

lemma sub (R : Schedule N) (hp : p.val≤ n) (hq : q.val≤ n) :
    R.mat Z' p q=R.mat Z p q := by
  have e (i : Ix N) (hi : i.val≤ n) : wind (mid N) R.η Z' i=wind (mid N) R.η Z i := by
    funext j
    rw [wind_eq,wind_eq,h i hi]
  have f : adjust (mid N) R.η Z' p=adjust (mid N) R.η Z p := by
    funext j
    rw [adjust_div,adjust_div,h p hp]
  unfold Schedule.mat build answer
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,strain,offMat,firstSum,
    perturb_entry,e p hp,e q hq,f]

lemma lower (R : Schedule N) (hi : i≤ n) (hn : n≤N) (j : ℕ) :
    lift (R.plan Z') i j=lift (R.plan Z) i j := by
  have e : (Fin.ofNat (N+1) i).val≤ n := by
    simp [Fin.ofNat,Nat.mod_eq_of_lt (show i<N+1 by omega),hi]
  rw [lift,lift,h.row R e]

omit [FiniteDimensional ℝ E] in
lemma models (hn : n≤N) (hg : Models (R.mat Z) G n) : Models (R.mat Z') G n := by
  intro i hi j hj
  rw [←hg _ hi _ hj,lift_coe _ (hi.trans hn) (hj.trans hn),lift_coe _ (hi.trans hn) (hj.trans hn)]
  exact h.sub _ hi hj

omit [FiniteDimensional ℝ E] in
lemma tip (R : Schedule N) (hn : n≤N) (hg : ∀ i≤ n,spread H i=spread G i) (hi : i≤ n) :
    tipAt (R.plan Z') H i=tipAt (R.plan Z) G i := by
  induction i with
  | zero => rw [tip_zero,tip_zero,hg _ hi]
  | succ i ih =>
    rw [tip_step,tip_step,ih (by omega),hg _ hi]
    have e : place (lift (R.plan Z')) (spread H) (i+1)=place (lift (R.plan Z)) (spread G) (i+1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h.lower R hi hn,hg j (by have := Finset.mem_range.mp hj;omega)]
    rw [e]

omit [FiniteDimensional ℝ E] in
lemma wall (R : Schedule N) (hn : n≤N) (hg : ∀ i≤ n,spread H i=spread G i) (hi : i≤ n) :
    plane R Z' H i=plane R Z G i := by
  rw [plane,plane,hg i hi,h.tip R hn hg hi]
end Same

end PL01.Family.Coin.Fixed.Core.Star.Play
