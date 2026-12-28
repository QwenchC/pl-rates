import Papers.ZephyrMaximum
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

/-- Integer polynomials in the scalar c, starting with the constant term. -/
abbrev Row := List ℤ
namespace Row
def read (x : ℝ) : Row → ℝ
  | [] => 0
  | a::p => a+x*read x p
def plus : Row → Row → Row
  | [],b => b
  | a,[] => a
  | a::p,b::q => (a+b)::plus p q
def scale (a : ℤ) : Row → Row
  | [] => []
  | b::p => a*b::scale a p
def shift : ℕ → Row → Row
  | 0,p => p
  | n+1,p => 0::shift n p
def times : Row → Row → Row
  | [],_ => []
  | a::p,q => plus (scale a q) (0::times p q)
def same (p q : Row) := (plus p (scale (-1) q)).all (· == 0)
def positive (p : Row) := p.all (fun a => decide (0≤a)) && p.any (fun a => decide (0<a))
variable {p q : Row} {x : ℝ}
@[simp] lemma read_plus (p q : Row) (x : ℝ) :
    read x (plus p q)=read x p+read x q := by
  induction p generalizing q with
  | nil => simp [plus,read]
  | cons a p ih =>
    cases q
    · simp [plus,read]
    simp only [plus,read,Int.cast_add,ih];ring
@[simp] lemma read_scale (a : ℤ) (p : Row) (x : ℝ) :
    read x (scale a p)=a*read x p := by
  induction p with
  | nil => simp [scale,read]
  | cons b p ih => simp only [scale,read,ih,Int.cast_mul];ring
@[simp] lemma read_shift (m : ℕ) (p : Row) (x : ℝ) :
    read x (shift m p)=x^m*read x p := by
  induction m with
  | zero => simp [shift]
  | succ n ih => simp only [shift,read,Int.cast_zero,ih];ring
@[simp] lemma read_times (p q : Row) (x : ℝ) :
    read x (times p q)=read x p*read x q := by
  induction p with
  | nil => simp [times,read]
  | cons a p ih => simp only [times,read_plus,read_scale,read,Int.cast_zero,ih];ring

lemma empty (h : p.all (· == 0)=true) (x : ℝ) : read x p=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [read,ih h.2,h.1]
lemma equal (h : same p q=true) (x : ℝ) : read x p=read x q := by
  have he := empty (p:=plus p (scale (-1) q)) h x
  simp only [read_plus,read_scale,Int.cast_neg,Int.cast_one] at he
  linarith
lemma nn (hx : 0<x) (h : p.all (fun a => decide (0≤a))=true) : 0≤read x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx.le (ih h.2))
lemma pos (hx : 0<x) (h : positive p=true) : 0<read x p := by
  induction p with
  | nil => simp [positive] at h
  | cons a p ih =>
    simp only [positive,List.all_cons,List.any_cons,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h.2 with ha|hp
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast ha) (mul_nonneg hx.le (nn hx h.1.2))
    exact add_pos_of_nonneg_of_pos (by exact_mod_cast h.1.1) (mul_pos hx (ih (by
      unfold positive;exact Bool.and_eq_true_iff.mpr ⟨h.1.2,hp⟩)))
end Row

end PL01.Family.TwoQuery.Slate.Expansion
