import Papers.SpruceGlobal
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}
variable {A : Grid} {K : System} {P : List Rule} {v : ℝ → Point A}

lemma Follows.local_unique {r : ℝ → ℝ} {L : ℝ → Point A}
    (H : Follows A K P v (r t)) (hr : ContinuousAt r t)
    (hv : ∀ i,ContinuousAt (fun u => L u i) t) (he : L t=v (r t)) :
    ∀ᶠ u in 𝓝 t, K.real A.n (r u) (L u)=0 → L u=v (r u) := by
  obtain ⟨D,hD,ht,ha⟩ := H
  have hp : ∀ᶠ u in 𝓝 t,D.FitsAt (r u) (L u) := by
    apply eventually_all.mpr
    intro i
    have hc := ((hv i).sub ((D.center_cont i _).comp hr)).abs
    have h₁ : |L t i-D.centerline (r t) i|<D.r := by
      rw [he,ha.eq_of_nhds]
      exact (hD.error ht.nh i).trans_lt (by linarith [hD.radius_pos])
    exact (hc.eventually_lt continuousAt_const h₁).mono (fun _ hu => hu.le)
  filter_upwards [hp,hr.eventually ht.nh.near,hr.eventually ha] with u hu hi h₂
  intro hh
  exact (hD.identify hi hu hh).trans h₂.symm

namespace JoinHalf
def repack (Q : Chart) : Point Alpha.cfg := ![Q.x,Q.B,Q.C,Q.S,Q.β,Q.s]
def around (p : ℝ) : Alpha.Data := ⟨coordinate p,repack (Upper.shape (1-p))⟩
lemma half_coord : coordinate (1/2)=1 := by norm_num [coordinate]
lemma core : around (1/2)=image := by
  have he : repack data.row=image.v := by
    funext i
    change Fin 6 at i
    fin_cases i
    · exact transfer_x.symm
    · exact transfer_B.symm
    · exact transfer_C.symm
    · exact transfer_S.symm
    · exact transfer_beta.symm
    exact transfer_s.symm
  rw [around,half_coord,show (1:ℝ)-1/2=1/2 by norm_num,Upper.shape]
  change Alpha.Data.mk 1 (repack data.row)=_
  rw [he];rfl

lemma reverse {p : ℝ} (hp : p∈Ico (1/2:ℝ) 1) :
    (around p).row false=Upper.shape (1-p) ∧
    Alpha.system.real Alpha.cfg.n (coordinate p) (around p).v=0 := by
  have h₀ : 0<p := by linarith [hp.1]
  have hu := Upper.good (x:=1-p) ⟨by linarith [hp.2],by linarith [hp.1]⟩
  have he : Echo (Upper.shape (1-p)) (around p) := by
    refine ⟨hu.root,coordinate_pos h₀ hp.2,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    change coordinate p^2=(1-(1-p))/(1-p)
    rw [coordinate_sq h₀.le hp.2,sub_sub_cancel]
  have hg := he.established hu.loss_pos hu.head_open.le hu.leave.top
  have hr := he.long rfl hu.g_pos.ne'
  exact ⟨hr,hg.full_system (hr.symm ▸ hu.root) hu.head_open⟩
end JoinHalf

end PL01.Family.TwoQuery.Slate
