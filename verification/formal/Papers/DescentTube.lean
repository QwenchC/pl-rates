import Papers.DescentSink
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

variable {q : ℝ} {F : E → ℝ} {D : Set E} {V : ℝ → E → ℝ}
variable {R W : ℝ → ℝ}

def barrier (W : ℝ → ℝ) (q : ℝ) (V : ℝ → E → ℝ) (t : ℝ) (x : E) (r : ℝ) :=
  W t*(r-q)-V t x

def tube (D : Set E) (F : E → ℝ) (a b : ℝ) (R W : ℝ → ℝ) (q : ℝ)
    (V : ℝ → E → ℝ) (M ε : ℝ) : Set (ℝ × E × ℝ) :=
  {u | ((u.1∈Icc a b ∧ (u.2.1∈D ∧ F u.2.1≤u.2.2)) ∧ ‖u.2.1‖≤R u.1) ∧
    barrier W q V u.1 u.2.1 u.2.2≤M+ε*(b-u.1)}

def cost (C : ℝ) (u : ℝ × E × ℝ) := (3*C+1)*u.1+2*u.2.2

omit [CompleteSpace E] in
lemma tube_closed (hF : IsClosed {u : E × ℝ | u.1∈D ∧ F u.1≤u.2})
    (hr : ContinuousOn R (Icc a b)) (hw : ContinuousOn W (Icc a b))
    (hv : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ univ)) :
    IsClosed (tube D F a b R W q V M ε) := by
  let S := {u : ℝ × E × ℝ | u.1∈Icc a b ∧ (u.2.1∈D ∧ F u.2.1≤u.2.2)}
  have hs : IsClosed S :=
    (isClosed_Icc.preimage continuous_fst).inter (hF.preimage continuous_snd)
  have ht := hs.isClosed_le (f:=fun u => ‖u.2.1‖) (g:=fun u => R u.1)
    (by fun_prop) (hr.comp (f:=Prod.fst) continuousOn_fst (fun _ h => h.1))
  unfold tube
  refine ht.isClosed_le ?_ (by fun_prop)
  exact ((hw.comp (f:=Prod.fst) continuousOn_fst (fun _ h => h.1.1)).mul
    ((continuous_snd.snd.continuousOn).sub continuousOn_const)).sub
    (hv.comp (f:=fun u : ℝ × E × ℝ => (u.1,u.2.1)) (continuousOn_fst.prodMk continuous_snd.fst.continuousOn)
      (fun _ h => ⟨h.1.1,mem_univ _⟩))

omit [CompleteSpace E] in
lemma cost_decrease (hc : 0≤C) (h : s≤t) (e : r+‖z-x‖≤l+C*(t-s)) :
    cost C (s,z,r)+dist (s,z,r) (t,x,l)≤cost C (t,x,l) := by
  simp only [Prod.dist_eq,Real.dist_eq,cost]
  rw [dist_eq_norm_sub z x]
  rw [← le_sub_iff_add_le',max_le_iff,max_le_iff]
  simp only [abs_le]
  have := mul_nonneg hc (sub_nonneg.mpr h)
  have := norm_nonneg (z-x)
  constructor
  · constructor <;> linarith
  exact ⟨by linarith,by constructor <;> linarith⟩
end PL01.Family.PG.Action
