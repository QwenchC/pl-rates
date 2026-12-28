import Papers.StepRegion
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

namespace Sheet
variable (C : Sheet E δ)

lemma touched {v : E × ℝ} (hv : v ∈ C.points) (ht : Touch C.points v (x-v.1)) :
    C.opt x=v ∧ C.fn.f x=v.2+‖x-v.1‖^2/2 := by
  have h := C.model.hit x hv (touch_support.mp ht)
  have hf : C.fn.f x=v.2+‖x-v.1‖^2/2 := by
    change C.model.value x=_
    rw [h.2,show C.model.m=0 by rfl]
    simp [PL01.cost,energy]
  refine ⟨?_,hf⟩
  have he : (C.opt x).1=v.1 := sub_right_inj.mp (show x-(C.opt x).1=x-v.1 from h.1)
  rw [C.val,he] at hf
  exact Prod.ext he (add_right_cancel hf)

lemma guard (hw : (U,r) ∈ C.H) (x : E) :
    1+δ^2*r-δ^2*‖U‖^2/2-δ*⟪U,x⟫ ≤ C.fn.f x := by
  have hh := (C.mem x).2.2 _ hw
  have ht := sq_nonneg ‖δ • U+(x-(C.opt x).1)‖
  rw [norm_add_sq_real,real_inner_smul_left,inner_sub_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs] at ht
  rw [C.val]
  unfold Wall at hh
  dsimp at hh
  linarith only [ht,hh]

lemma hit {h : ℝ} (hy : (δ • Y,h) ∈ C.points) (hw : (U,r) ∈ C.H)
    (he : h=1+δ^2*r-δ^2*⟪U,Y⟫) (hp : x-δ • (Y-U) ∈ C.Pᗮ) :
    C.opt x=(δ • Y,h) := by
  apply (C.touched hy _).1
  apply touch_iff.mpr
  intro u hu
  have hh := hu.2.2 _ hw
  have hv := (C.P.mem_orthogonal' _).mp hp (u.1-δ • Y) (C.P.sub_mem hu.1 hy.1)
  simp only [Wall] at hh
  rw [smul_sub,inner_sub_left,inner_sub_left,real_inner_smul_left U] at hv
  dsimp
  rw [inner_sub_left]
  rw [inner_sub_right U,real_inner_smul_right] at hv
  linarith only [hv,he,hh]

end Sheet

end PL01.Family.Coin.Fixed.Core.Steps
