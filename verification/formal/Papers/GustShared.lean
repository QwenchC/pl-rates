import Papers.GustBalance
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

/-- Only the distinguished second position and a countable dense family of
perturbations are needed for the estimates. No continuity of errors. -/
def Offered (D : Ref E) (x : E) :=
  ∃ f, ‖f‖≤D.r^2*‖negGrad D.F x‖ ∧
    ∀ y∈Submodule.span ℝ ({D.gen,negGrad D.F x+f} : Set E),D.h≤D.F.f y

structure Shared (D : Ref E) : Prop extends Base D where
  anchor : Offered D D.y
  dense : ∀ j : ℚ, (j:ℝ)∈Ioo W (W+2) → Offered D ((j:ℝ) • D.gen)

def grad (D : Ref E) := negGrad D.F D.y-D.B
def U₀ : ℝ := |constant 20000000|
lemma up : 0≤U₀ := abs_nonneg _

namespace Shared
variable (H : Shared D)
include H

lemma query : ∃ t f, D.coarse ≤ t ∧ t≤2*D.coarse ∧ Perturbed D t f := by
  obtain ⟨x,h₁,h₂⟩ := exists_rat_btwn (show W+D.coarse<W+2*D.coarse by
    linarith only [H.cp])
  obtain ⟨f,hf,hs⟩ := H.dense x ⟨by linarith only [h₁,H.cp],by linarith only [h₂,H.cu]⟩
  let t := (x:ℝ)-W
  have ht : D.coarse≤ t := by unfold t;linarith only [h₁]
  have hu : t≤2*D.coarse := by unfold t;linarith only [h₂]
  have hx : D.row t=(x:ℝ) • D.gen := by rw [Ref.row,show W+t=x by unfold t;ring]
  refine ⟨t,f,ht,hu,H.cp.le.trans ht,by linarith only [hu,H.cu],?_,?_⟩
  · rw [Ref.slopeB,hx]
    exact hf
  rw [Ref.exit,Ref.slopeB,hx]
  apply hs
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma gram : ⟪D.B,D.gen⟫≤26000000*D.coarse := by
  obtain ⟨_,_,hl,hu,F⟩ := H.query
  exact F.gram H.toBase hu hl

lemma at_anchor : ‖grad D‖≤U₀*D.coarse := by
  obtain ⟨f,hf,hs⟩ := H.anchor
  have H' := H.coarse_control
  obtain ⟨R,hR⟩ := supporting (D:=D.resize D.coarse) (t:=1) (j:=0) (f:=f) H'
    (by simpa only [outputs,reply,add_zero,one_smul,Ref.resize] using! hs)
  have hp : Position (D.resize D.coarse) 20000000 1 0 :=
    .inl ⟨0,by norm_num,by norm_num,rfl⟩
  have he : ‖f‖≤D.r^2*‖negGrad (D.resize D.coarse).F
      ((1:ℝ) • ((D.resize D.coarse).y+0))‖ := by
    rw [add_zero,one_smul];exact hf
  have e := (size H' (H.first.trans (by norm_num)) hp H.rsq he hR).rP
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self (constant 20000000)) H.cp.le)
  simpa only [perturb,Ref.resize,inv_one,one_smul,add_zero,sub_self,zero_smul,sub_zero,grad] using! e

omit H in
lemma ystep (D : Ref E) : tip D.F D.y-tip D.F 0=D.mid+((1+a) • D.e+grad D) := by
  simp only [tip,Ref.y,Ref.mid,Ref.gen,grad,Ref.A]
  module

omit H in
lemma yrow (D : Ref E) : tip D.F D.y-tip D.F D.x=grad D-a • D.gen := by
  change (1+a) • D.gen+negGrad D.F D.y-(W • D.gen+D.B)=_
  rw [grad,W]
  module
end Shared

end PL01.Family.Coin.Noise.Growth
