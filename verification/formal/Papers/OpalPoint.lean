import Papers.CedarAnalytic
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

def Grid.atQ (A : Grid) (J : Jet) (m : ℤ) (n : ℕ) : ℤ :=
  sumEdge (A.atInt J) m n (2*A.d)*n
def Grid.errorQ (A : Grid) (J : Jet) (n : ℕ) :=
  (J.err+A.linSize J)*n^(2*A.d)
def Grid.massQ (A : Grid) (n : ℕ) := A.unit*n^(2*A.d)

lemma Grid.evalQ {V : ℕ → ℤ} (hv : A.Holds 1 J.p V) (m : ℤ) (hn : 0< n) :
    (A.atQ J m n:ℂ)=horner (2*A.d) V (((m:ℝ)/n:ℝ):ℂ)*n^(2*A.d) := by
  rw [atQ,Int.cast_mul,Int.cast_natCast,sumEdge_eq _ _ hn,Complex.ofReal_div,
    Complex.ofReal_intCast,Complex.ofReal_natCast]
  rw [horner_congr (F:=A.atInt J) (G:=V) (fun i hi => hv.get (i:=i) (by rwa [cols,one_mul]))]

lemma Encloses.value_error {U : ℕ → ℂ} (h : Domain A z U)
    (H : Encloses A z U J (x:ℂ)) (hz : z=(((m:ℝ)/n:ℝ):ℂ)) (hn : 0< n) :
    |(A.massQ n:ℝ)*x-A.atQ J m n|≤A.errorQ J n := by
  obtain ⟨V,G,hv,he⟩ := H
  have ha : ‖(A.unit:ℂ)*x-horner (2*A.d) V z‖≤(J.err:ℝ)+A.linSize J := by
    rw [show (A.unit:ℂ)*x-horner (2*A.d) V z=
      (A.unit*x-model A V G z U)+rows A.d A.n G z U by rw [model];ring]
    exact (norm_add_le ..).trans (add_le_add he (hv.vg h))
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_intCast,Grid.evalQ hv.val m hn,← hz,Grid.massQ,
    Nat.cast_mul,Nat.cast_pow]
  rw [show (A.unit:ℂ)*n^(2*A.d)*x-horner (2*A.d) V z*n^(2*A.d)=
    (A.unit*x-horner (2*A.d) V z)*n^(2*A.d) by ring,norm_mul,norm_pow,Complex.norm_natCast,
    Grid.errorQ,Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  exact mul_le_mul_of_nonneg_right ha (by positivity)
lemma Grid.massQ_pos (A : Grid) (hn : 0< n) : (0:ℝ)<A.massQ n := by
  unfold massQ
  have := A.up
  positivity

end PL01.Family.TwoQuery.Slate
