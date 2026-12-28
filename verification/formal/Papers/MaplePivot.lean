import Papers.MapleLinear
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Q : ℝ → ℝ} {x' y' s' k' : ℝ} {F : ℝ → Node}
def costVelocity (x α k s x' k' s' : ℝ) :=
  let L := cornerLength k s
  (-x')*Pattern.gap 1 L α+(1-x)*(m₀ 1 L α/L^2*((k*k'+s*s')/L))
lemma point_rate {M N : ℝ → ℝ} (hk : 0<M t) (hd : HasDerivAt Q x' t)
    (hm : HasDerivAt M k' t) (hn : HasDerivAt N s' t) (α : ℝ) :
    HasDerivAt (fun u => pointFee (Q u) α (M u) (N u))
      (costVelocity (Q t) α (M t) (N t) x' k' s') t := by
  have hL := cornerLength_rate hk hm hn
  have hp := (gap_rate one_pos (cornerLength_pos hk (N t)) α).comp t hL
  exact (hd.const_sub 1).mul hp

lemma pivot (hy : 0<y) (hk : 0<k) (hc : x+y*k=1)
    (hg : g=y/k) (he : x'+y'*k+y*k'=0) (hw : Pattern.width k=W)
    (hd : cornerLength k s=L) (z α : ℝ) :
    -y'/y*Lyy g k s L W α z - Lyx g s L W α z*x'-
      costVelocity x α k s x' k' s'=y*s*velocity z α k s k' s' := by
  have hl : 0<L := hd ▸ cornerLength_pos hk _
  have hp : g≠0 := hg.symm ▸ (div_pos hy hk).ne'
  rw [Lyy,Lyx,ite_eq_right hp,costVelocity,velocity,hw,hd]
  rw [show Pattern.gap 1 L α=m₁ 1 L α + -m₀ 1 L α/L by
    linarith [gap_identity (v:=1) (k:=α) hl]]
  rw [hg,show 1-x=y*k by linarith]
  have hr : L^2=k^2+s^2 := hd ▸ cornerLength_sq k s
  rw [show x'= -y'*k-y*k' by linarith]
  field_simp
  ring_nf
  all_goals try simp only [show L^3=L*(k^2+s^2) by rw [← hr];ring,hr]
  all_goals ring

end PL01.Family.TwoQuery.Slate.Motion
