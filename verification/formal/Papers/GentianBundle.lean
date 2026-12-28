import Papers.GentianVectors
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

namespace V
def total (w : V) := w.x+w.y+w.z
def pay (w : V) (d : Fin 3 → Site E) (X : E) :=
  (w.x:ℝ)*(d 0).test 0 X+(w.y:ℝ)*(d 1).test 0 X+(w.z:ℝ)*(d 2).test 0 X
def mix (w : V) (d : Fin 3 → Site E) :=
  (w.x:ℝ) • (d 0).g+(w.y:ℝ) • (d 1).g+(w.z:ℝ) • (d 2).g

omit [CompleteSpace E] in
lemma node {w : V} {X : E} {t : ℝ} (hw : w.nonneg=true)
    (h : ∀ i,(d i).test 0 X≤ t) : w.pay d X≤(w.total:ℝ)*t := by
  obtain ⟨ha,hb,hc⟩ := coeffs hw
  rw [pay,total]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (h 0) ha,mul_le_mul_of_nonneg_left (h 1) hb,
    mul_le_mul_of_nonneg_left (h 2) hc]

omit [CompleteSpace E] in
lemma shift (w v : V) (d : Fin 3 → Site E) (x y : E) :
    w.pay d x=(w.minus v).pay d y+v.pay d y+⟪w.mix d,x-y⟫ := by
  simp only [minus,pay,mix,Site.test,zero_div,zero_mul,sub_zero,inner_add_left,
    real_inner_smul_left,inner_sub_right,Int.cast_sub]
  ring
end V

structure Form where
  xx : ℤ
  xy : ℤ
  xz : ℤ
  yy : ℤ
  yz : ℤ
  zz : ℤ
deriving DecidableEq

namespace Form
def zero : Form := ⟨0,0,0,0,0,0⟩
def plus (m n : Form) : Form :=
  ⟨m.xx+n.xx,m.xy+n.xy,m.xz+n.xz,m.yy+n.yy,m.yz+n.yz,m.zz+n.zz⟩
def atom (v : V) (c : ℤ) : Form :=
  ⟨c*v.x*v.x,c*v.x*v.y,c*v.x*v.z,c*v.y*v.y,c*v.y*v.z,c*v.z*v.z⟩
def value (m : Form) (d : Fin 3 → Site E) :=
  (m.xx:ℝ)*‖(d 0).g‖^2+2*m.xy*⟪(d 0).g,(d 1).g⟫+2*m.xz*⟪(d 0).g,(d 2).g⟫+
    (m.yy:ℝ)*‖(d 1).g‖^2+2*m.yz*⟪(d 1).g,(d 2).g⟫+(m.zz:ℝ)*‖(d 2).g‖^2
omit [CompleteSpace E] in
lemma add (m n : Form) (d : Fin 3 → Site E) :
    (m.plus n).value d=m.value d+n.value d := by
  simp only [value,plus,Int.cast_add]
  ring
omit [CompleteSpace E] in
lemma atom_eq (w : V) (c : ℤ) (d : Fin 3 → Site E) :
    (atom w c).value d=(c:ℝ)*‖w.mix d‖^2 := by
  simp only [atom,value,V.mix,Int.cast_mul,norm_add_sq_real,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,real_inner_smul_right,real_inner_smul_left,inner_add_left]
  ring
end Form

end PL01.Family.Interp.Table.Example
