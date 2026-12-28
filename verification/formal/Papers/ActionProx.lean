import Papers.ActionSub
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

namespace Model
variable (B : Model E p ℓ β)

structure Back (l u h : ℝ) (x z g : E) : Prop where
  dom : z∈B.D
  graph : B.sub z g
  rel : x-z=h • (l • g+u • z)

lemma go_back (hx : x∈B.D) (hl : 0<l) (hu : 0≤u) (hh : 0<h) (hs : h*l≤1/2) :
    ∃ z g,B.Back l u h x z g := by
  let r := (1+h*u)/(h*l)
  have h1 : 1≤1+h*u := le_add_of_nonneg_right (by positivity)
  have h2 := zero_lt_one.trans_le h1
  have h3 : 1<r := (lt_div_iff₀ (by positivity : 0<h*l)).mpr (by linarith)
  have hr : 0≤r := zero_le_one.trans h3.le
  have hb := B.segment hx (show (1+h*u)⁻¹∈Icc (0:ℝ) 1 from
    ⟨(inv_pos.mpr h2).le,(inv_le_one₀ h2).mpr h1⟩)
  obtain ⟨w,hw,he⟩ := B.data.minimizer hr (by linarith [B.low] : 0<ℓ+r)
    (show B.orig+(1+h*u)⁻¹ • x ∈ B.obj.D from hb)
  let g := r • (B.orig+(1+h*u)⁻¹ • x-w)
  have h0 : B.orig+(w-B.orig)=w := add_sub_cancel _ _
  refine ⟨w-B.orig,g,⟨?_,?_,?_⟩⟩
  · rw [D,mem_ofPred_eq,h0];exact hw
  · rw [sub,h0]
    exact B.data.sub_min hw hr he
  have hre : h*l*r=1+h*u := mul_div_cancel₀ _ (by positivity)
  rw [show g=r • ((1+h*u)⁻¹ • x-(w-B.orig)) by unfold g;congr 1;abel,
    smul_add,← mul_smul,← mul_smul,hre,smul_sub,smul_inv_smul₀ h2.ne']
  module

namespace Back
variable {B}
variable (T : B.Back l u h x z g)
include T

lemma radius (hl : 0<l) (hh : 0<h) :
    (1+h*(u+ℓ*l))*‖z‖ ≤ ‖x‖+h*l*‖B.g0‖ := by
  rcases (norm_nonneg z).eq_or_lt with e|e
  · rw [← e,mul_zero]
    positivity
  have h1 := B.mono T.graph T.dom
  have h2 := real_inner_le_norm x z
  have h3 := real_inner_le_norm (-B.g0) z
  rw [inner_neg_left,norm_neg] at h3
  have h4 := congrArg (fun v : E => ⟪v,z⟫) T.rel
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h4
  apply le_of_mul_le_mul_right _ e
  linarith only [h2,h4,mul_le_mul_of_nonneg_left (by linarith only [h1,h3] :
    ℓ*‖z‖^2-‖B.g0‖*‖z‖≤⟪g,z⟫) (mul_pos hh hl).le]

lemma displacement : ‖x-z‖^2=h*(l*⟪g,x-z⟫+u*⟪z,x-z⟫) := by
  have h := congrArg (fun v : E => ⟪v,x-z⟫) T.rel
  simpa only [real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq] using h
end Back
end Model
end PL01.Family.PG.Action
