import Papers.StepValues
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

structure Adds (C D : Sheet E δ) (e U : E) (r : ℝ) : Prop where
  axis : e ∈ C.Pᗮ
  dir : ‖e‖=1
  big : D.P=C.P ⊔ ℝ ∙ e
  walls : D.H=insert (U,r) C.H

namespace Adds
variable {C D : Sheet E δ}
variable (D₀ : Adds C D e U r)
include D₀

omit [FiniteDimensional ℝ E] in
lemma widen : C.P ≤ D.P := by rw [D₀.big];exact le_sup_left

omit [FiniteDimensional ℝ E] in
lemma holds {p : E × ℝ} (hp : p ∈ C.points)
    (hU : Wall δ (U,r) p.1 ≤ p.2) : p ∈ D.points := by
  refine ⟨D₀.widen hp.1,hp.2.1,?_⟩
  rw [D₀.walls]
  rintro z (rfl|h)
  · exact hU
  exact hp.2.2 _ h

omit [FiniteDimensional ℝ E] in
lemma remove {p : E × ℝ} (hp : p ∈ D.points) :
    ∃ v ∈ C.points, v.2=p.2 ∧ ∃ s : ℝ, p.1=v.1+s • e := by
  have ha := hp.1
  rw [D₀.big] at ha
  obtain ⟨z,hz,w,hw,hzw⟩ := Submodule.mem_sup.mp ha
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp hw
  refine ⟨(z,p.2),⟨hz,hp.2.1,?_⟩,rfl,s,hzw.symm⟩
  intro u hu
  have hv := hp.2.2 u (by rw [D₀.walls];exact mem_insert_of_mem _ hu)
  simpa only [Wall,←hzw,inner_add_right,real_inner_smul_right,
    Oracle.Ill.Roof.polar (C.axes _ hu) D₀.axis,mul_zero,add_zero] using hv

lemma keep (hx : ⟪x,e⟫=0) (hU : Wall δ (U,r) (C.opt x).1 ≤ (C.opt x).2) :
    D.opt x=C.opt x ∧ response D.fn x=response C.fn x := by
  have ht : Touch D.points (C.opt x) (x-(C.opt x).1) := by
    apply touch_iff.mpr
    intro p hp
    obtain ⟨v,hv,he,s,hs⟩ := D₀.remove hp
    have h := touch_iff.mp (C.support x) _ hv
    rw [C.grad] at h
    rw [hs,←he,add_sub_right_comm,inner_add_right,real_inner_smul_right,
      inner_sub_left _ _ e,hx,Oracle.Ill.Roof.polar (C.mem x).1 D₀.axis]
    simpa using h
  have he := (D.touched (D₀.holds (C.mem x) hU) ht).1
  exact ⟨he,by simp only [response,D.grad,C.grad,D.val,C.val,he]⟩
end Adds

end PL01.Family.Coin.Fixed.Core.Steps
