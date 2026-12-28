import Papers.OpalPoint
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

structure Pin where
  p : ℕ
  q : ℕ

def Pin.val (r : Pin) := (r.p:ℝ)/r.q
def Pin.top (r : Pin) (D : Patch A) : ℤ :=
  ((r.p*A.unit:ℕ):ℤ)-((D.mid*r.q:ℕ):ℤ)
def Pin.bot (r : Pin) (D : Patch A) := r.q*D.width
def Pin.inner (r : Pin) (D : Patch A) :=
  decide (0<r.q ∧ (r.top D).natAbs<r.bot D)
def Pin.lo (r : Pin) (D : Patch A) (X : Jet) :=
  A.atQ X (r.top D) (r.bot D)-(A.errorQ X (r.bot D):ℤ)
def Pin.hi (r : Pin) (D : Patch A) (X : Jet) :=
  A.atQ X (r.top D) (r.bot D)+(A.errorQ X (r.bot D):ℤ)
def Pin.pos (r : Pin) (D : Patch A) (e : Expr) :=
  r.inner D && (D.obs e).ok && decide (0<r.lo D (D.obs e))
def Pin.neg (r : Pin) (D : Patch A) (e : Expr) :=
  r.inner D && (D.obs e).ok && decide (r.hi D (D.obs e)<0)

namespace Pin
variable {r : Pin}
lemma coord (H : D.Tested F) (hr : 0<r.q) :
    D.coord r.val=(r.top D:ℝ)/r.bot D := by
  have hp := H.positive.2
  have hu := A.up
  unfold Patch.coord Patch.center Patch.span Grid.real Pin.val Pin.top Pin.bot
  push_cast
  field_simp
lemma denom (h : r.inner D=true) : 0<r.bot D :=
  lt_of_le_of_lt (Nat.zero_le _) (of_decide_eq_true h).2
lemma inside (H : D.Tested F) (h : r.inner D=true) : D.interior r.val := by
  have he := of_decide_eq_true h
  rw [Patch.interior,coord (r:=r) H he.1,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (r.bot D)),← abs_nat_abs]
  exact (div_lt_one (by exact_mod_cast denom h)).mpr (by exact_mod_cast he.2)

lemma bounds (H : D.Tested F) (h : r.inner D=true) (he : (D.obs e).ok=true) :
    let b := A.massQ (r.bot D)
    let v := D.val F e (D.coord r.val)
    (r.lo D (D.obs e):ℝ)≤b*v ∧ (b:ℝ)*v≤r.hi D (D.obs e) := by
  have hs : |D.coord r.val|≤1 := le_of_lt (inside H h)
  have hr := H.observe e hs he
  have hv := hr.1
  have hz := hr.2.2 ⟨rfl,rfl⟩
  rw [hz] at hv
  let ht := inst H.size (real_norm hs) ((H.near hs).trans (by norm_num : (1:ℝ)/8≤1))
      (D.coord r.val) (D.cReal F (D.coord r.val))
  have hh := hv.value_error ht.atPoint.dom
    (congrArg Complex.ofReal (coord (r:=r) H (of_decide_eq_true h).1)) (denom h)
  dsimp only
  rw [Pin.lo,Pin.hi,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  change |(A.massQ (r.bot D):ℝ)*D.val F e (D.coord r.val)-
    A.atQ (D.obs e) (r.top D) (r.bot D)|≤A.errorQ (D.obs e) (r.bot D) at hh
  constructor <;> linarith [abs_le.mp hh]
end Pin

end PL01.Family.TwoQuery.Slate
