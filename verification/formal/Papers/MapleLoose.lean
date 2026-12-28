import Papers.MapleStationary
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

def Node.comparison (P : Node) (X : Chart) (s : ℝ) :=
  P.free X-f₀ P.x (X.α+cornerLength P.k s-X.k) X.α/X.a

lemma Seed.vacant (H : X.Root) (hg : X.g=0) : X.F₀=0 := by
  have ht := (H.first.resolve_right (show ¬ X.g=X.y/X.k from by
    rw [hg];exact (div_pos H.side H.steep).ne)).2
  rw [Chart.F₀,ht,fee_empty]

namespace Along
variable {F : ℝ → Node}
variable (H : X.Root) (N : Along X F)
include H N

variable {s : ℝ → ℝ}
lemma compare_init (hg : X.g=0) (h₀ : s 0=0) : (F 0).comparison X (s 0)=0 := by
  rw [Node.comparison,N.free_init H hg,h₀,N.root,Seed.k H,cornerLength_zero H.steep.le,
    add_sub_cancel_right,fee_empty,zero_div,sub_self]
lemma compare_deriv (hj : X.j=0) (hg : X.g=0) (h₀ : s 0=0) (hs : DifferentiableAt ℝ s 0) :
    HasDerivAt (fun t => (F t).comparison X (s t)) 0 0 := by
  let U := fun t => X.α+cornerLength (F t).k (s t)-X.k
  have hU : U 0=X.α := by simp only [U,N.root,Seed.k H,h₀,cornerLength_zero H.steep.le,add_sub_cancel_right]
  have hq : DifferentiableAt ℝ U 0 := by
    have hh := cornerLength_rate (M:=fun t => (F t).k) (N.good H).k (N.dk H) hs.hasDerivAt
    exact (hh.differentiableAt.const_add _).sub_const _
  have hm := (gap_rate one_pos (hU.symm ▸ H.alpha : 0<U 0) X.α).comp 0 hq.hasDerivAt
  have he := (N.free_deriv H hj hg).sub (((N.dx.const_sub 1).mul hm).div_const X.a)
  have hv : m₀ 1 X.α X.α=0 := by simp [m₀,Pattern.angle]
  simpa only [hU,Function.comp_apply,hv,zero_div,zero_mul,mul_zero,gap_same,add_zero,sub_zero] using! he

lemma init (h₀ : s 0=X.s) : (F 0).margin X (s 0)=0 := by
  rw [Node.margin,N.root,Seed.free H,Seed.x,Seed.k H,h₀,Seed.start H,sub_self]
lemma start (h₀ : s 0=X.s) : 0≤(F 0).balance X (s 0) := by
  rw [Node.balance,N.root,Seed.k H,h₀,Seed.west H]
  exact H.match₂
end Along

end PL01.Family.TwoQuery.Slate.Motion
