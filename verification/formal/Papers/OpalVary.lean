import Papers.OpalSign
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

lemma unit_pow {x y : ℂ} (hx : ‖x‖≤1) (hy : ‖y‖≤1) (i : ℕ) :
    ‖x^i-y^i‖≤ i*‖x-y‖ := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ,
      show x^n*x-y^n*y=(x^n-y^n)*x+y^n*(x-y) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_pow]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))
lemma vary {x y : ℂ} (hx : ‖x‖≤1) (hy : ‖y‖≤1) (L : ℕ → ℤ) (n : ℕ) :
    ‖horner n L x-horner n L y‖≤(taxi n L:ℝ)*(n*‖x-y‖) := by
  rw [horner,horner,← Finset.sum_sub_distrib,taxi,Nat.cast_sum,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub,norm_mul,Complex.norm_intCast,abs_nat_abs]
  exact mul_le_mul_of_nonneg_left ((unit_pow hx hy i).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) (norm_nonneg _)))
    (abs_nonneg _)

lemma Encloses.vary_error {U : ℕ → ℂ} (h : Domain A z U)
    (H : Encloses A z U J (x:ℂ)) (hy : |(m:ℝ)/n|≤1) (hn : 0< n) :
    |(A.massQ n:ℝ)*x-A.atQ J m n|≤(A.errorQ J n:ℝ)+
      (A.valSize J:ℝ)*(↑(2*A.d:ℕ)*‖z-(((m:ℝ)/n:ℝ):ℂ)‖)*n^(2*A.d) := by
  obtain ⟨L,G,hv,he⟩ := H
  let r := (((m:ℝ)/n:ℝ):ℂ)
  have hr : ‖r‖≤1 := by simpa only [r,Complex.norm_real,Real.norm_eq_abs] using hy
  have ha : ‖(A.unit:ℂ)*x-horner (2*A.d) L z‖≤(J.err:ℝ)+A.linSize J := by
    rw [show (A.unit:ℂ)*x-horner (2*A.d) L z=
      (A.unit*x-model A L G z U)+rows A.d A.n G z U by rw [model];ring]
    exact (norm_add_le ..).trans (add_le_add he (hv.vg h))
  have hb := dist_triangle ((A.unit:ℂ)*x) (horner (2*A.d) L z) (horner (2*A.d) L r)
  simp only [dist_eq_norm_sub] at hb
  have hc := hb.trans (add_le_add ha (vary h.1 hr _ _))
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_intCast,Grid.evalQ hv.val m hn,Grid.massQ,
    Nat.cast_mul,Nat.cast_pow]
  change ‖(A.unit:ℂ)*n^(2*A.d)*x-horner (2*A.d) L r*n^(2*A.d)‖≤_
  rw [show (A.unit:ℂ)*n^(2*A.d)*x-horner (2*A.d) L r*n^(2*A.d)=
    (A.unit*x-horner (2*A.d) L r)*n^(2*A.d) by ring,norm_mul,norm_pow,Complex.norm_natCast,
    Grid.errorQ,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,hv.val_eq,← add_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end PL01.Family.TwoQuery.Slate
