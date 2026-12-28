import Papers.MaplePivot
import Papers.MapleBalance
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
namespace Along
variable {F : ℝ → Node}
variable (H : X.Root) (N : Along X F)
include H N

lemma vanish (hj : X.j=0) (hg : X.g=0) : netRate X F=0 := by
  rw [N.price_rate H hj,Chart.yy₀,Lyy,Lyx,hg,ite_eq_left rfl]
  ring
lemma free_deriv (hj : X.j=0) (hg : X.g=0) :
    HasDerivAt (fun t => (F t).free X) 0 0 := by
  have hh := (N.dNet H).div_const X.a
  rw [N.vanish H hj hg,zero_div] at hh
  simp only [Node.net,mul_div_cancel_left₀ _ H.pos.ne'] at hh
  exact hh
lemma free_init (hg : X.g=0) : (F 0).free X=0 := by
  have ht := (H.first.resolve_right (show ¬ X.g=X.y/X.k from by
    rw [hg]; exact (div_pos H.side H.steep).ne)).2
  rw [N.root,Seed.free H,Chart.F₀,ht,fee_empty,zero_div]
variable {s : ℝ → ℝ} {s' : ℝ}

lemma active_rate (hj : X.j=0) (hg : X.g≠0) (s' : ℝ) :
    netRate X F-costVelocity X.x X.α X.k X.s (rate F Node.x) (rate F Node.k) s'=
      X.y*X.s*velocity X.z X.α X.k X.s (rate F Node.k) s' := by
  rw [N.price_rate H hj,Chart.yy₀]
  exact pivot H.side H.steep H.cent (H.first.resolve_left (fun he => hg he.1))
    (N.k_line H) (Seed.width H) (Seed.diag H) _ _

lemma point (h₀ : s 0=X.s) (hs : HasDerivAt s s' 0) :
    HasDerivAt (fun t => pointFee (F t).x X.α (F t).k (s t))
      (costVelocity X.x X.α X.k X.s (rate F Node.x) (rate F Node.k) s') 0 := by
  have hp := point_rate (M:=fun t => (F t).k) (N.good H).k N.dx (N.dk H) hs X.α
  rwa [N.root,Seed.x,Seed.k H,h₀] at hp

lemma balance (h₀ : s 0=X.s) (hs : HasDerivAt s s' 0) :
    HasDerivAt (fun t => (F t).balance X (s t))
      (-(X.z*X.k*velocity X.z X.α X.k X.s (rate F Node.k) s')) 0 := by
  have hp := west_rate (M:=fun t => (F t).k) H.height (N.good H).k (N.dk H) hs X.α
  rw [N.root,Seed.k H,h₀] at hp
  exact hp.const_sub (X.R2/2-X.q)

lemma stationary (hj : X.j=0) (hg : X.g≠0) (h₀ : s 0=X.s)
    (hs : DifferentiableAt ℝ s 0)
    (hb : X.s=0 ∨ HasDerivAt (fun t => (F t).balance X (s t)) 0 0) :
    HasDerivAt (fun t => (F t).margin X (s t)) 0 0 := by
  have hh := ((N.dNet H).sub (N.point H h₀ hs.hasDerivAt)).div_const X.a
  have hv := N.active_rate H hj hg (deriv s 0)
  have hd : X.y*X.s*velocity X.z X.α X.k X.s (rate F Node.k) (deriv s 0)=0 := by
    rcases hb with he|he
    · rw [he,mul_zero,zero_mul]
    have hm := (N.balance H h₀ hs.hasDerivAt).unique he
    have hw := (mul_eq_zero.mp (neg_eq_zero.mp hm)).resolve_left (mul_pos H.height H.steep).ne'
    rw [hw,mul_zero]
  rw [hv,hd,zero_div] at hh
  simpa only [Pi.sub_apply,Node.net,sub_div,mul_div_cancel_left₀ _ H.pos.ne'] using! hh
end Along

end PL01.Family.TwoQuery.Slate.Motion
