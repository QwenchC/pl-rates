import Papers.CedarMerge
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
variable {D E : Patch A} {F : System} {P : List Rule} {x y b : ℝ}

namespace Patch
def meetAt (D E : Patch A) (a b : ℤ) (n : ℕ) :=
  (List.range A.n).all (fun i =>
    let u := A.readAt (D.pred i) a n
    let v := A.readAt (E.pred i) b n
    decide (D.delta*n^(2*A.d)+8*(u-v).natAbs<8*E.delta*n^(2*A.d)))
lemma Tested.matchAt (H : D.Tested F) (K : E.Tested F)
    {a b : ℤ} (hn : 0< n) (hx : D.coord x=(a:ℝ)/n) (hy : E.coord x=(b:ℝ)/n)
    (ht : D.meetAt E a b n=true) :
    ∀ i,D.r/8+|D.centerline x i-E.centerline x i|<E.r := by
  intro i
  have h := List.all_eq_true.mp ht _ (List.mem_range.mpr i.isLt)
  dsimp only at h
  have hh : (D.delta:ℝ)*n^(2*A.d)+8*|(A.readAt (D.pred i.val) a n:ℝ)-
      A.readAt (E.pred i.val) b n| < 8*(E.delta:ℝ)*n^(2*A.d) := by
    rw [← Int.cast_sub,← abs_nat_abs]
    exact_mod_cast of_decide_eq_true h
  have hd : (A.readAt (D.pred i.val) a n:ℝ)=D.centerline x i*((A.unit:ℝ)*n^(2*A.d)) := by
    rw [H.size.read _ _ hn,centerline,hx];rfl
  have he : (A.readAt (E.pred i.val) b n:ℝ)=E.centerline x i*((A.unit:ℝ)*n^(2*A.d)) := by
    rw [K.size.read _ _ hn,centerline,hy];rfl
  have hp := A.up_real
  rw [hd,he,← sub_mul,abs_mul,abs_of_pos (by positivity : 0<(A.unit:ℝ)*n^(2*A.d))] at hh
  have hg : (0:ℝ)<(n:ℝ)^(2*A.d) := by positivity
  rw [r,r,Grid.real,Grid.real]
  field_simp
  apply lt_of_mul_lt_mul_right _ hg.le
  linarith

def joint (D E : Patch A) := D.meetAt E 1 (-1) 2
lemma Tested.join (H : D.Tested F) (K : E.Tested F)
    (hx : D.coord x=1/2) (hy : E.coord x= -(1/2)) (ht : D.joint E=true) :
    D.branch F =ᶠ[𝓝 x] E.branch F := by
  apply H.merge K
  · rw [interior,hx];norm_num
  · rw [interior,hy];norm_num
  exact H.matchAt K (by decide : 0<2) (a:=1) (b:=-1) (by simpa using hx)
    (by simpa [neg_div] using hy) ht
end Patch

end PL01.Family.TwoQuery.Slate
