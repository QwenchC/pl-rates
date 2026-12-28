import Papers.TrailArcProducts
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc
open Seeds
variable {q : Data} {s u y i j b x k : ℝ}
variable {Z : Set E}

def aff (p : E × ℝ) (Y : E) := p.2-⟪p.1,Y⟫
def comb (i : ℝ) (p z : E × ℝ) := (i • p.1+(1-i) • z.1,i*p.2+(1-i)*z.2)

omit [CompleteSpace E] in
lemma combine (i : ℝ) (p z : E × ℝ) (Y : E) :
    aff (comb i p z) Y=i*aff p Y+(1-i)*aff z Y := by
  simp only [aff,comb,inner_add_left,real_inner_smul_left];ring

namespace Frame
variable (f : Frame Z q)
def node (i r : ℝ) := comb i (origin f.A) (f.line r)
def slope (r : ℝ) (Y : E) := ⟪f.n,Y-f.center⟫+2*r*⟪f.w,Y-f.center⟫
def revenue (l i r : ℝ) := aff (f.node i r) (f.atY l i r)
def gap (l r : ℝ) := aff (origin f.A) (f.atY l 0 r)-aff (f.line r) (f.atY l 0 r)
def weight (l r : ℝ) := max 0 (min 1 (f.gap l r/‖f.A-f.T r‖^2))

structure Contact (l i r : ℝ) : Prop where
  unit : i ∈ Icc (0:ℝ) 1
  where_r : r ∈ Icc (0:ℝ) q.R
  left : aff (origin f.A) (f.atY l i r) ≤ f.revenue l i r
  right : ∀ s ∈ Icc (0:ℝ) q.R, aff (f.line s) (f.atY l i r) ≤ f.revenue l i r
  safe : i < 1 → r < q.R → 0 ≤ f.slope r (f.atY l i r)

lemma left_eq (Y : E) : aff (origin f.A) Y= -q.x/2+q.x-⟪f.A,Y⟫ := by
  rw [aff,origin,EA];dsimp only;rw [f.axes.aa]
lemma right_eq (r : ℝ) (Y : E) : aff (f.line r) Y=q.base-⟪f.T r,Y-f.center⟫ := by
  simp only [aff,line,inner_sub_right];ring
lemma gap_eq (l i r : ℝ) :
    aff (origin f.A) (f.atY l i r)-aff (f.line r) (f.atY l i r)=
      f.gap l r-i*‖f.A-f.T r‖^2 := by
  rw [gap,←real_inner_self_eq_norm_sq]
  simp only [aff,origin,line,atY,mix,inner_add_right,real_inner_smul_right,
    inner_sub_right,inner_sub_left]
  ring
lemma weight_mem (l r : ℝ) : f.weight l r ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_weight (l : ℝ) : ContinuousOn (f.weight l) (Icc 0 q.R) := by
  have ht : Continuous (f.T) := by unfold T;fun_prop
  have hg : Continuous (fun r => f.gap l r) := by
    simp only [gap,f.left_eq,f.right_eq,atY,mix]
    fun_prop
  have hu : ContinuousOn (fun r => f.gap l r/‖f.A-f.T r‖^2) (Icc 0 q.R) :=
    hg.continuousOn.div (by fun_prop)
      (fun _ hr => pow_ne_zero _ (norm_ne_zero_iff.mpr (f.nonzero hr)))
  exact continuousOn_const.sup (continuousOn_const.inf hu)
end Frame

end Arc

end Coin.Trails
end PL01.Family
