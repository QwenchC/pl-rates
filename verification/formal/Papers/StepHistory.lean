import Papers.StepKeep
import Papers.StepGlobal
import Papers.StepHeight
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {C D : Sheet E δ}

structure History (C : Sheet E δ) (M : Alg E) (W : Submodule ℝ E) (k l n : ℕ) : Prop where
  axes : C.P ≤ W
  size : finrank ℝ W ≤ cap k l n
  past : ∀ i ≤ n, query C.fn M i ∈ W
  start : C.fn.f 0=1

structure NextAxis (C : Sheet E δ) (M : Alg E) (V : Submodule ℝ E) (e : E)
    (k l n : ℕ) : Prop where
  axes : C.P ≤ V
  size : finrank ℝ V+1 ≤ cap k l (n+1)
  past : ∀ i ≤ n+1, query C.fn M i ∈ V
  axis : e ∈ Vᗮ
  norm : ‖e‖=1

def Access (M : Alg E) (N k l : ℕ) := Budget (fun _ : Unit => M) k l ∧
  cap k l N ≤ finrank ℝ E

lemma cap_mono (hi : i≤j) (k l : ℕ) : cap k l i ≤ cap k l j := by
  unfold cap
  gcongr

lemma History.reserve (h : History C M W k l n) (a : Access M N k l) (hn : n<N) :
    ∃ V e, NextAxis C M V e k l n := by
  obtain ⟨V,hw,hx,hv⟩ := a.1.more C.fn n W (by
    intro _ i hi
    rw [C.grad]
    exact W.sub_mem (h.past i hi) (h.axes (C.mem _).1))
  have hs : finrank ℝ V+1 ≤ cap k l (n+1) := by
    rw [cap_step];have := h.size;omega
  have hm := (cap_mono hn k l).trans a.2
  obtain ⟨e,he,ho⟩ := Oracle.fresh V (hs.trans hm)
  refine ⟨V,e,h.axes.trans hw,hs,?_,(V.mem_orthogonal' _).mpr ho,he⟩
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · exact hx ()
  exact hw (h.past i (by omega))

lemma NextAxis.perp (a : NextAxis C M V e k l n) : e ∈ C.Pᗮ :=
  orthogonal_le a.axes a.axis

lemma NextAxis.fresh (a : NextAxis C M V e k l n) (hi : i≤ n+1) :
    ⟪query C.fn M i,e⟫=0 := Oracle.Ill.Roof.polar (a.past i hi) a.axis

end PL01.Family.Coin.Fixed.Core.Steps
