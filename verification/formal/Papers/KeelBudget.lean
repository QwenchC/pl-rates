import Papers.KeelReserve
import Papers.KeelAttach
import Papers.KeelLog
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

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

def part (M : Mat N) (n : ℕ) : Row N :=
  fun i => if i.val≤ n then weightsAt M i else 0

lemma partial_sum (h : SilentAfter (R.mat Z) n) (hz : R.safe Z) :
    Saddle.total (part (R.mat Z) n)+reserveCost R n=Saddle.mass (R.mat Z) := by
  rw [Saddle.total,reserveCost,Saddle.mass,weightI,Saddle.total,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [part]
  rcases le_or_gt i.val n with e|e
  · rw [ite_eq_left e,ite_eq_right (not_lt.mpr e),add_zero]
    rfl
  rw [ite_eq_right e.not_ge,ite_eq_left e,zero_add]
  exact (h.inverse hz e).symm

lemma partial_pair (h : SilentAfter (R.mat Z) n) (hz : R.safe Z) (hp : p.val≤ n) :
    act (R.mat Z) (part (R.mat Z) n) p=1 := by
  have e := (regular_of_positive (R.pos hz)).active (Finset.mem_univ p)
  rw [←e,act,act]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [part]
  split
  · rfl
  next hj =>
    rw [R.sym Z,h j p (lt_of_not_ge hj) (show p.val<j.val by omega),zero_mul,zero_mul]

omit [FiniteDimensional ℝ E] in
lemma part_dual (h : SilentAfter (R.mat Z) n) (hz : R.safe Z)
    (hh : Gram (R.mat Z) G) (hn : n≤N) :
    Dual (entered G n) (covers R Z G n) (evalVec G (part (R.mat Z) n)) := by
  constructor
  · apply Submodule.sum_mem
    intro i _
    rw [part]
    split
    next hi => exact Submodule.smul_mem _ _ (index _ hi)
    rw [zero_smul];exact zero_mem _
  rintro _ ⟨i,hi,rfl⟩
  let p : Ix N := ⟨i,by omega⟩
  change ⟪spread G p.val,_⟫=1
  rw [spread_eq,hh.apply_vec]
  exact partial_pair h hz hi

omit [FiniteDimensional ℝ E] in
lemma partial_bill (h : SilentAfter (R.mat Z) n) (hz : R.safe Z) (hh : Gram (R.mat Z) G) :
    ‖evalVec G (part (R.mat Z) n)‖^2=Saddle.total (part (R.mat Z) n) := by
  rw [←real_inner_self_eq_norm_sq,hh.product,form,Saddle.total]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val≤ n
  · rw [partial_pair h hz hi,mul_one]
  rw [part,ite_eq_right hi,zero_mul]

lemma prepaid (h : SilentAfter (R.mat Z) n) (hz : R.safe Z) (hr : ‖Z‖=R.rad)
    (hg : Models (R.mat Z) G n) (hn : n≤N) (hE : N+1≤finrank ℝ E) :
    ∃ z, Dual (entered G n) (covers R Z G n) z ∧ ‖z‖^2+reserveCost R n≤1/2 := by
  obtain ⟨H,hh,hg'⟩ := complete (R.pos hz) hE hg
  have he : covers R Z H n=covers R Z G n := by
    have hs : Same Z Z n := fun _ _ => rfl
    ext w
    constructor <;> rintro ⟨i,hi,rfl⟩ <;> exact ⟨i,hi,by rw [hs.wall R hn hg' hi,hg' _ hi]⟩
  have hd := part_dual h hz hh hn
  rw [fix_prefix hg',he] at hd
  refine ⟨_,hd,?_⟩
  rw [partial_bill h hz hh,partial_sum h hz]
  exact R.good.small _ hz.1 hr

end PL01.Family.Coin.Fixed.Core.Star.Play
