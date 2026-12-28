import Papers.OpalPlace2
import Papers.ElmGammaFit
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

namespace Alpha.Data
variable {Y : Data}
lemma border (hs : Y.s=0) (hl : Y.alpha=Y.L) :
    Y.term204=0 ∧ Y.term209=0 ∧ Y.term251=0 := by
  simp [Data.term204,Data.term209,Data.term251,Data.wide,hs,hl]

lemma switch_loss (_hs : Y.s=0) (hl : Y.alpha=Y.L) : Y.res0=Y.G.res0 := by
  rw [Data.res0,wide,hl,sub_self]
  simp only [mul_zero,zero_div,Real.arctan_zero,sub_zero]
  rfl
lemma switch_q (hs : Y.s=0) (hl : Y.alpha=Y.L) (hy : 0<Y.y) (hk : 0<Y.k) :
    Y.res2=Y.G.res2 := by
  have he : Y.L=Y.k := by simp [L,hs,← sq,Real.sqrt_sq hk.le]
  have hc : Y.alpha*(Y.L*(Y.y/Y.k))=1-Y.x := by
    rw [hl,he,mul_div_cancel₀ _ hk.ne',Data.k,div_mul_cancel₀ _ hy.ne']
  rw [res2,hc,hs,zero_mul,zero_div,zero_add]
  rfl
lemma switch_mats (hs : Y.s=0) (hl : Y.alpha=Y.L) :
    Y.res3=Y.G.res3 ∧ Y.res4=Y.G.res4 ∧ Y.res5=Y.G.res5 := by
  obtain ⟨h,i,j⟩ := border hs hl
  refine ⟨?_,?_,?_⟩
  · rw [res3,h,mul_zero];rfl
  · rw [res4,i,mul_zero,hs,zero_mul,zero_div,zero_add (Y.x*Y.o/Y.t/Y.C)];rfl
  rw [res5,j];rfl
end Alpha.Data

namespace JoinTwo
lemma at_mark : Gamma.Runs Gamma.path Gamma.mark := Gamma.regular Gamma.atMark.inside
def data := Gamma.Runs.common Gamma.path Gamma.mark
lemma edge : data.alpha=data.L := sub_eq_zero.mp Gamma.vanishes
lemma edge_s : data.s=0 := at_mark.eq1
lemma x_pos : 0<data.x := at_mark.x_pos
lemma xb : data.x<data.B := sub_pos.mp (show 0<(Gamma.atE Gamma.path Gamma.mark).notX
  from at_mark.notX_pos)
lemma xu : data.x<1 :=
  xb.trans (sub_pos.mp (show 0<(Gamma.atE Gamma.path Gamma.mark).oneB from at_mark.oneB_pos))
lemma hy : 0<data.y :=
  Real.sqrt_pos.mpr (sub_pos.mpr ((mul_lt_of_lt_one_right x_pos xu).trans xb))
lemma hk : 0<data.k := div_pos (sub_pos.mpr xu) hy
lemma mapped : Beta.system.real Beta.cfg.n Gamma.mark (Gamma.path Gamma.mark)=0 := by
  obtain ⟨h,i,j⟩ := Alpha.Data.switch_mats edge_s edge
  funext v
  change Fin 6 at v
  change Expr.eval exactR _ (Beta.system v.val)=0
  rw [← numeric_eq]
  fin_cases v
  · exact (Alpha.Data.switch_loss edge_s edge).trans at_mark.eq0
  · exact edge_s
  · exact (Alpha.Data.switch_q edge_s edge hy hk).trans at_mark.eq2
  · exact h.trans at_mark.eq3
  · exact i.trans at_mark.eq4
  exact j.trans at_mark.eq5
theorem same : Gamma.path Gamma.mark=Beta.path Gamma.mark := identify mapped
lemma vanished : Beta.readwide Gamma.mark=0 := by
  rw [Beta.readwide,Beta.atE,← same]
  exact sub_eq_zero.mpr edge.symm
theorem crosses : Switch Beta.readwide (3694/16384) (6390/16384) Gamma.mark :=
  Beta.wide_oneWay.switch (by
    have h := in_right
    norm_num [mem_Icc,Pin.val,secondL,secondR] at *
    constructor <;> linarith) vanished
end JoinTwo

end PL01.Family.TwoQuery.Slate
