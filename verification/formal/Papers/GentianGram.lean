import Papers.GentianReport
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

namespace Form

def scale (c : ℤ) (A : Form) : Form :=
  ⟨c*A.xx,c*A.xy,c*A.xz,c*A.yy,c*A.yz,c*A.zz⟩

def cross (v w : V) : Form :=
  ((atom (v.plus w) 1).plus (atom v (-1))).plus (atom w (-1))

def lowerY (A : Form) := A.xx*A.yy-A.xy^2
def lowerZ (A : Form) := A.xx*A.zz-A.xz^2
def mixed (A : Form) := A.xx*A.yz-A.xy*A.xz
def valid (A : Form) := decide (0<A.xx ∧ 0<A.lowerY ∧ A.mixed^2≤A.lowerY*A.lowerZ)

omit [CompleteSpace E] in
lemma scale_eq (c : ℤ) (A : Form) (d : Fin 3 → Site E) :
    (scale c A).value d=(c:ℝ)*A.value d := by
  simp only [value,scale,Int.cast_mul];ring

omit [CompleteSpace E] in
lemma plus_vec (u v : V) (d : Fin 3 → Site E) :
    (u.plus v).mix d=u.mix d+v.mix d := by
  simp only [V.mix,V.plus,Int.cast_add,add_smul]
  abel

omit [CompleteSpace E] in
lemma cross_eq (v w : V) (d : Fin 3 → Site E) :
    (cross v w).value d=2*⟪v.mix d,w.mix d⟫ := by
  rw [cross,add,add,atom_eq,atom_eq,atom_eq,plus_vec,norm_add_sq_real]
  push_cast
  ring

omit [CompleteSpace E] in
lemma two_pos {m n q : ℝ} (hm : 0< m) (hn : q^2≤ m*n) (x y : E) :
    0≤ m*‖x‖^2+2*q*⟪x,y⟫+n*‖y‖^2 := by
  have hp := sq_nonneg ‖m • x+q • y‖
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at hp
  apply nonneg_of_mul_nonneg_right _ hm
  linarith only [hp,mul_le_mul_of_nonneg_right hn (sq_nonneg ‖y‖)]

omit [CompleteSpace E] in
theorem sound {A : Form} (h : A.valid=true) (d : Fin 3 → Site E) :
    0≤A.value d := by
  have hv : 0<(A.xx:ℝ) ∧ 0<(A.lowerY:ℝ) ∧ (A.mixed:ℝ)^2≤(A.lowerY:ℝ)*(A.lowerZ:ℝ) := by
    unfold valid at h
    exact_mod_cast of_decide_eq_true h
  obtain ⟨hx,hy,hz⟩ := hv
  have ht := two_pos hy hz (d 1).g (d 2).g
  have hs := sq_nonneg ‖(V.mk A.xx A.xy A.xz).mix d‖
  rw [show ‖(V.mk A.xx A.xy A.xz).mix d‖^2=(atom ⟨A.xx,A.xy,A.xz⟩ 1).value d by
    rw [atom_eq,Int.cast_one,one_mul]] at hs
  apply nonneg_of_mul_nonneg_right _ hx
  simp only [lowerY,lowerZ,mixed,value,atom,Int.cast_one,Int.cast_mul,Int.cast_sub,Int.cast_pow] at ht hs ⊢
  linarith only [ht,hs]
end Form

end PL01.Family.Interp.Table.Example
