import Papers.JettyPaths
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def width (k : ℝ) := reach 1 k
def depth (k z : ℝ) := reach (width k) (1/z)
lemma width_pos (k : ℝ) : 0<width k := reach_pos one_pos _
lemma width_eq (k : ℝ) : 1/(width k)^2=1+k^2 := by rw [width,reach_sq one_pos,one_div_one_div];norm_num
lemma width_lower (hv : 0<v) (he : 1+k^2≤1/v^2) : v≤width k := by
  rw [← width_eq] at he
  exact (sq_le_sq₀ hv.le (width_pos k).le).mp
    ((one_div_le_one_div (sq_pos_of_pos (width_pos _)) (sq_pos_of_pos hv)).mp he)
lemma depth_pos (k : ℝ) (_hz : 0<z) : 0<depth k z := reach_pos (width_pos k) _
lemma depth_eq (k z : ℝ) : 1/(depth k z)^2=1+k^2+1/z^2 := by
  rw [depth,reach_sq (width_pos _),one_div_one_div,width_eq,div_pow,one_pow]

lemma free_of (hy : 0<y) (hz : 0<z) (hk : 0<k) (hc : x+y*k=1) :
    Free x y z k (depth k z) (width k) :=
  ⟨⟨hy,hz,hk.le,hc,depth_pos k hz,depth_eq _ _⟩,width_pos _,hk,width_eq _⟩

lemma Free.landing (F : Free x y z k V W) (he : x^2+y^2=x) :
    Landing x y z k V W := by
  refine ⟨F.toHub,F.side,F.width,?_⟩
  have hx : 0<x := by linarith [sq_nonneg x,sq_pos_of_pos F.pos]
  have hy := F.pos
  have hk : k=y/x := by
    field_simp
    nlinarith [congrArg (fun v => v*x) F.cent]
  have hw : 1/W^2=1/x := by
    rw [F.width,hk];field_simp;linarith
  simpa using congrArg (fun p : ℝ => 1/p) hw.symm

end PL01.Family.TwoQuery.Pattern
