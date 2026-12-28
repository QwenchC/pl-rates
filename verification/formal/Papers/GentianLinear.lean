import Papers.GentianGram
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

/-- Linear forms in the three energies and the six entries of the gradient Gram matrix. -/
structure Linear where
  weights : V
  square : Form

namespace Linear
def plus (u v : Linear) : Linear := ⟨u.weights.plus v.weights, u.square.plus v.square⟩
def times (c : ℤ) (u : Linear) : Linear := ⟨u.weights.scale c, u.square.scale c⟩
def diff (u v : Linear) : Linear := u.plus (v.times (-1))
def eval (w : Linear) (d : Fin 3 → Site E) :=
  (w.weights.x:ℝ)*(d 0).rest+(w.weights.y:ℝ)*(d 1).rest+(w.weights.z:ℝ)*(d 2).rest+
  w.square.value d
def valid (w : Linear) := w.weights.nonneg && w.square.valid
def axis (i : Fin 3) : V := ![⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩] i
def energy (i : Fin 3) : Linear := ⟨axis i,Form.zero⟩
def twice (i : Fin 3) : Linear := ⟨(axis i).scale 2,Form.atom (axis i) 1⟩
def quad (m : Form) : Linear := ⟨V.zero,m⟩

omit [CompleteSpace E] in
lemma sound {w : Linear} (h : w.valid=true) (hd : ∀ i,0≤(d i).rest) :
    0≤w.eval d := by
  obtain ⟨hw,hq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb,hc⟩ := V.coeffs hw
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg ha (hd 0)) (mul_nonneg hb (hd 1)))
    (mul_nonneg hc (hd 2))) (Form.sound hq d)

omit [CompleteSpace E] in
lemma eval_add (u v : Linear) (d : Fin 3 → Site E) :
    (u.plus v).eval d=u.eval d+v.eval d := by
  simp only [eval,plus,V.plus,Int.cast_add,Form.add]
  ring

omit [CompleteSpace E] in
lemma eval_times (u : Linear) (c : ℤ) (d : Fin 3 → Site E) :
    (u.times c).eval d=(c:ℝ)*u.eval d := by
  simp only [eval,times,V.scale,Int.cast_mul,Form.scale_eq]
  ring

omit [CompleteSpace E] in
lemma eval_diff (u v : Linear) (d : Fin 3 → Site E) :
    (u.diff v).eval d=u.eval d-v.eval d := by
  rw [diff,eval_add,eval_times];push_cast;ring

omit [CompleteSpace E] in
lemma eval_quad (m : Form) (d : Fin 3 → Site E) :
    (quad m).eval d=m.value d := by simp [eval,quad,V.zero]

omit [CompleteSpace E] in
lemma mix_axis (i : Fin 3) (d : Fin 3 → Site E) :
    (axis i).mix d=(d i).g := by fin_cases i <;> simp [axis,V.mix]

omit [CompleteSpace E] in
lemma eval_energy (i : Fin 3) (d : Fin 3 → Site E) :
    (energy i).eval d=(d i).rest := by
  fin_cases i <;> simp [energy,axis,eval,Form.zero,Form.value]

omit [CompleteSpace E] in
lemma eval_twice (i : Fin 3) (d : Fin 3 → Site E) :
    (twice i).eval d=2*(d i).val := by
  simp only [twice,eval,Form.atom_eq,mix_axis]
  fin_cases i <;> simp [axis,V.scale,Site.rest] <;> ring
end Linear

end PL01.Family.Interp.Table.Example
