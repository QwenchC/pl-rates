import Papers.TwinEntries
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def rowCost (p : Ix N) (D M : Mat N) := dot (lift D) (lift M) p.val p.val
def edgeRate (N k : ℕ) := 4*weight N^2/widthB N k

namespace Couple
lemma slope_lower (p : Ix N) (K : Couple N p.val) (q : Ix N) (e : q<p) :
    K.slope p q=edgeRate N p.val := K.earlier e le_rfl
lemma slope_above (p : Ix N) (K : Couple N p.val) (q : Ix N) (e : p<q) :
    K.slope p q=0 := by rw [K.slope_symm];exact K.future e e

lemma speed_row (p : Ix N) (K : Couple N p.val) (hc : coeff N p=1) :
    act K.slope (coeff N) p=K.slope p p+edgeRate N p.val*widthL p := by
  rw [act,←add_sum_erase _ _ (mem_univ p),hc,mul_one,widthL,firstSum,mul_sum]
  congr 1
  rw [←sum_erase_add _ _ (mem_univ p)]
  simp only [lt_self_iff_false,ite_false,mul_zero,add_zero]
  refine sum_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with e|e
  · rw [K.slope_lower p j e,ite_eq_left e]
  rw [K.slope_above p j e,ite_eq_right (not_lt_of_ge e.le),zero_mul,mul_zero]

lemma rate_row (p : Ix N) (K : Couple N p.val) (hc : coeff N p=1) :
    4*weight N^2*revise K.slope p= -(K.slope p p+edgeRate N p.val*widthL p) := by
  have hw := K.hw
  rw [revise,act_share,K.speed_row p hc,share,hc]
  field_simp
  ring

lemma cost_origin (p : Ix N) (hc : coeff N p=1) :
    rowCost p (base N) (seed N)=2*weight N := by
  rw [rowCost,dot_fin,firstSum,sum_eq_zero,add_zero]
  · rw [seed,Saddle.diag,ite_eq_left rfl,share,hc,one_div,inv_inv]
  intro j _
  split
  next e => simp [seed,Saddle.diag,e.ne']
  rfl

lemma cost_deriv (p : Ix N) (K : Couple N p.val) (hc : coeff N p=1) :
    HasDerivAt (fun t => rowCost p (K.scheme t) (K.mat t))
      (K.slope p p+2*edgeRate N p.val*widthL p) 0 := by
  have he (q : Ix N) : HasDerivAt
      (fun t => if q<p then K.scheme t p q*K.mat t p q else 0)
      (2*edgeRate N p.val*(if q<p then coeff N q else 0)) 0 := by
    by_cases h : q<p
    · simp only [ite_eq_left h]
      convert! (hasDerivAt_pi.mp (hasDerivAt_pi.mp K.d_d p) q).mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp K.mat_d p) q) using 1
      rw [K.table0,K.matrix0,seed,Saddle.diag,ite_eq_right h.ne',K.slope_lower p q h,base,hc]
      ring
    simp only [ite_eq_right h,mul_zero]
    exact hasDerivAt_const _ _
  simp only [rowCost,dot_fin,firstSum,widthL,mul_sum]
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp K.mat_d p) p).add
    (HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => he j)
end Couple

end PL01.Family.Coin.Fixed.Core.Star
