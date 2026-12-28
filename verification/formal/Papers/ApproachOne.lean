import Papers.ArcSample
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

open ScalePath
variable {p ℓ : ℝ}

namespace Sample
variable (T : Sample e)

lemma lam_bound : 0≤lam T.κ' ∧ lam T.κ'≤1-T.p := by
  refine ⟨T.arc.pos.le,?_⟩
  rw [T.O.lam_eq,lam,div_le_iff₀ (param T.H).Apos,Param.A,mul_add]
  have hp := sub_pos.mpr T.H.hp'
  rw [show (1-T.p)*(param T.H).a=T.p by
    change (1-T.p)*(T.p/(1-T.p))=T.p;exact mul_div_cancel₀ _ hp.ne']
  linarith only [mul_le_of_le_one_right T.H.hp.le ((param T.H).hm.trans (by norm_num))]
lemma bottom (hl : T.ℓ= -1) : T.O.c^2≤T.O.Xi := by
  have hm : (param T.H).m=1/2 := by
    change -T.ℓ/(1-T.ℓ)=_
    rw [hl];norm_num
  rw [T.O.Xi_split,Param.n,hm]
  linarith only [mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤1/2) T.O.cost_pos.le)
    (sq_nonneg (T.O.c-T.O.C.z))]
end Sample

def pn (n : ℕ) : ℝ := 1-1/((n:ℝ)+2)
lemma pn_valid (n : ℕ) : Interior (pn n) (-1) := by
  have h : (1:ℝ)<(n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0<pn n := sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
  exact ⟨hp,sub_lt_self _ (by positivity),le_rfl,by linarith only [hp]⟩

lemma approximants (he : 0≤e) (he' : e<1) :
    ∃ ts : ℕ → Sample e,(∀ n,(ts n).ℓ= -1) ∧ Tendsto (fun n => 1-(ts n).p) atTop (𝓝 0) := by
  have h (n : ℕ) : ∃ T : Sample e, T.p=pn n ∧ T.ℓ= -1 := by
    obtain ⟨h,B⟩ := best_exists (pn_valid n).valid he he'
    obtain ⟨T,h1,h2,_⟩ := sample_for (pn_valid n) (by norm_num) he he' B
    exact ⟨T,h1,h2⟩
  choose ts hs using h
  refine ⟨ts,fun n => (hs n).2,?_⟩
  have hd : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  exact hd.congr (fun n => by rw [(hs n).1,pn,sub_sub_cancel])

end PL01.Family.Relative.Threshold
