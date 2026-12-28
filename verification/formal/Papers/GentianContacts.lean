import Papers.GentianLinear
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Interp.Table.Example
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k j : ℕ} {h b : ℝ} {d : Fin 3 → Site E} {Y : Fin 3 → ℕ → E}

namespace Dual
open Linear
variable {a b' : ℤ}

def loc (a b : ℤ) (i : Fin 3) : V := ![⟨-60,0,0⟩,⟨-a,-60,0⟩,⟨-a,-b,-60⟩] i

omit [CompleteSpace E] in
lemma location (H : Matches (plan ((a:ℝ)/60) ((b':ℝ)/60)) d) (i : Fin 3) :
    (loc a b' i).mix d=(60:ℝ) • ((d i).y-(d 0).x) := by
  obtain ⟨hx,hy⟩ := follows_iff.mp H
  fin_cases i <;> simp [V.mix,loc,Site.y,hy,hx] <;> module

def gatePart (a b : ℤ) (i j : Fin 3) :=
  ((Linear.energy j).times 120).plus (Linear.quad (Form.cross (Linear.axis j) ((loc a b i).minus (loc a b j))))

omit [CompleteSpace E] in
lemma link_eq (H : Matches (plan ((a:ℝ)/60) ((b':ℝ)/60)) d) (i j : Fin 3) :
    (gatePart a b' i j).eval d=120*(d j).test 0 (d i).y := by
  have hs (u v : V) : (u.minus v).mix d=u.mix d-v.mix d := by
    simp only [V.minus,V.mix,Int.cast_sub,sub_smul];abel
  rw [gatePart,eval_add,eval_times,eval_energy,eval_quad,Form.cross_eq,mix_axis,hs,location H,
    location H,← smul_sub,sub_sub_sub_cancel_right,real_inner_smul_right,Site.test]
  push_cast
  ring

def gates (a b : ℤ) (i : Fin 3) (w : V) : Linear :=
  (((gatePart a b i 0).times w.x).plus ((gatePart a b i 1).times w.y)).plus ((gatePart a b i 2).times w.z)

omit [CompleteSpace E] in
lemma gates_eq (H : Matches (plan ((a:ℝ)/60) ((b':ℝ)/60)) d) (i : Fin 3) (w : V) :
    (gates a b' i w).eval d=120*w.pay d (d i).y := by
  simp only [gates,eval_add,eval_times,link_eq H,V.pay];ring

def contribution (s : ℤ) (k : ℕ) (a b : ℤ) (A : Report) (i : Fin 3) : Linear :=
  ((((Linear.energy i).times A.price).plus (Linear.quad A.block)).times 120).diff
    ((gates a b i A.mass).times (s*(k:ℤ)^4))

omit [CompleteSpace E] in
lemma sufficient (H : Matches (plan ((a:ℝ)/60) ((b':ℝ)/60)) d) {s : ℤ} {A : Report}
    {i : Fin 3} (h : A.supports s k d i) :
    0≤(contribution s k a b' A i).eval d := by
  rw [contribution,eval_diff,eval_times,eval_add,eval_times,eval_energy,eval_quad,
    eval_times,gates_eq H]
  push_cast
  unfold Report.supports at h
  linarith only [h]
end Dual

end PL01.Family.Interp.Table.Example
