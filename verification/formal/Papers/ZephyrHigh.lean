import Papers.ZephyrCeiling
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

namespace Limit
def firstU (w : ℝ) := arctan 1+(w*1*(w*1*(w*1)))*(1/3)
def bump (w u : ℝ) := arctan 1+1/3*(w*u*(w*u*(w*u)))

lemma one_eq (t : ℝ) : firstU t=update t 1 := by rw [firstU,update,arctan_one,Profile.c₀];ring
lemma bump_eq (t v : ℝ) : bump t v=update t v := by rw [bump,update,arctan_one,Profile.c₀];ring
lemma decoded (Y : Upper.Data) : Y.limit=Y.score-high Y.e^4*(24/25) := by
  let h := bump Y.e (bump Y.e (firstU Y.e))
  change Y.score-(h*h*(h*h))*(24/25)=_
  have hh : h=high Y.e := by dsimp only [h];rw [bump_eq,bump_eq,one_eq];rfl
  rw [hh];ring

lemma cutoff (h : t∈Ioc (0:ℝ) (1/2)) : (24/25)*Profile.zed t^4<(Upper.shape t).Q := by
  have hp := (mul_pos Profile.cp h.1).le.trans (Profile.fixed h).2.1
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (cap h) 4)
    (show (0:ℝ)≤24/25 by norm_num)
  have hr : 0<(Upper.atE Upper.path t).limit :=
    (Upper.regular (s:=t) ⟨by linarith [h.1],by linarith [h.2]⟩).limit_pos
  rw [decoded] at hr
  have hd : high t^4*(24/25)<(Upper.atE Upper.path t).score := sub_pos.mp hr
  rw [Upper.recovery h]
  rw [mul_pow] at hl
  linarith [mul_lt_mul_of_pos_left hd (pow_pos h.1 4)]
end Limit

theorem high_bound {p : ℝ} (h : p∈Ico (1/2:ℝ) 1) : gain p<1/25 := by
  have hp : p∈partI (1/2) 1 := ⟨⟨h.1,h.2.le⟩,by linarith [h.1],h.2⟩
  have hh := Limit.cutoff (uBound hp)
  rw [Profile.zed,sub_sub_cancel,← lastMatch hp] at hh
  have hz := Profile.pos (Ioo_subset_Ico_self hp.2)
  rw [gain,Profile.gain,sub_lt_comm,lt_div_iff₀ (pow_pos hz 4),objective]
  linarith

end PL01.Family.TwoQuery.Slate.Profit
