import Papers.StepInsert
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

def aligned (C : Sheet E δ) (A : ℝ) (Z y q x : E) :=
  x-δ • (y+((2*A) • Z+q))∈C.Pᗮ

lemma choose (C : Sheet E δ) (hd : 0<δ) (hz : Z ∈ C.P) (hy : y∈C.P) (A : ℝ) (x : E) :
    ∃ q ∈ C.P, aligned C A Z y q x := by
  let q := δ⁻¹ • C.P.starProjection x-y-(2*A) • Z
  refine ⟨q,C.P.sub_mem (C.P.sub_mem
    (C.P.smul_mem _ (Oracle.Ill.Roof.proj_mem _ _)) hy) (C.P.smul_mem _ hz),?_⟩
  rw [aligned,show y+((2*A) • Z+q)=δ⁻¹ • C.P.starProjection x by unfold q;abel,
    smul_inv_smul₀ hd.ne']
  exact sub_starProjection_mem_orthogonal _

omit [FiniteDimensional ℝ E] in
lemma aligned.larger {C D : Sheet E δ} (h : aligned C A Z y q x)
    (hy : y∈C.P) (hz : Z∈C.P) (hq : q∈C.P) (a : Adds C D e U r) (hx : ⟪x,e⟫=0) :
    x-δ • (y+((2*A) • Z+q))∈D.Pᗮ := by
  rw [a.big]
  apply ortho_extend h
  have he := Oracle.Ill.Roof.polar
    (C.P.add_mem hy (C.P.add_mem (C.P.smul_mem (2*A) hz) hq)) a.axis
  rw [inner_sub_left,real_inner_smul_left,hx,he]
  ring

end PL01.Family.Coin.Fixed.Core.Steps
