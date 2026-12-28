import Family.Perturb
/-! Transport a one-step estimate from a virtual start to the true next iterate. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {t α B D u₀ : ℝ}


namespace Param
variable (κ : Param)
def V := 4*((k κ κ.d)^2+κ.n^2)
def W (t : ℝ) := (1+κ.d)^2*(8*tiltWeight κ κ.j t)
def budget := κ.Q^2*κ.n*κ.p

lemma Vpos : 0 < κ.V := by have := κ.npos;unfold V;positivity
lemma Wpos (ht : 0 ≤ t) : 0 < κ.W t := by
  have := κ.dpos
  have := tiltWeight_pos κ κ.j ht
  unfold W
  positivity
lemma budget_pos : 0 < κ.budget := by
  have := κ.Qpos
  have := κ.pl_pos
  have := κ.npos
  unfold budget
  positivity

lemma near (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u)
    (x : E) (ht : t ∈ Icc (0:ℝ) 1) :
    let y := step F (1+κ.d) x
    let v := link κ κ.d (F.g x) (F.g y)
    let e := (1+κ.d) • (F.g (y+t • v)-F.g y-t • v)
    ‖e‖^2 ≤ κ.W t*(κ.Q*F.f x-F.f y) := by
  intro y v e
  have h := (zig κ).stability (star_spec κ).1 pl hf hn x ht
  rw [show e=(1+κ.d) • (F.g (y+t • v)-F.g y-t • v) by rfl,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,W,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma pair_size (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u)
    (x : E) :
    let y := step F (1+κ.d) x
    ‖link κ κ.d (F.g x) (F.g y)‖^2 ≤ κ.V*F.f x := by
  intro y
  have hh : F.f y ≤ F.f x := (κ.star_bound pl hf hn x).trans (mul_le_of_le_one_left (hn x) κ.Qlt.le)
  unfold link V
  refine (norm_diff_sq _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (F.descent hn x) (sq_nonneg (k κ κ.d)),
    mul_le_mul_of_nonneg_left ((F.descent hn y).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))) (sq_nonneg κ.n)]

lemma transport (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u)
    (x : E) (ht : t ∈ Icc (0:ℝ) 1) (hu₀ : 0 < u₀) :
    let y := step F (1+κ.d) x
    let z := step F (1+κ.d) y
    let v := link κ κ.d (F.g x) (F.g y)
    F.f z - κ.d*t*⟪F.g z,v⟫ ≤ κ.Q*F.f y+κ.Q*t*⟪F.g y,v⟫+
      ((κ.Q/2+κ.d^2)*t^2*κ.V+u₀)*F.f x+
      (1+1/(2*u₀))*κ.W t*(κ.Q*F.f x-F.f y) := by
  intro y z v
  let u := y+t • v
  let e := (1+κ.d) • (F.g u-F.g y-t • v)
  have he : ‖e‖^2 ≤ κ.W t*(κ.Q*F.f x-F.f y) := κ.near pl hf hn x ht
  have hv : ‖v‖^2 ≤ κ.V*F.f x := κ.pair_size pl hf hn x
  have h1 : F.f (step F (1+κ.d) u) ≤ κ.Q*(F.f y+t*⟪F.g y,v⟫+t^2*‖v‖^2/2) := by
    apply (κ.star_bound pl hf hn u).trans
    apply mul_le_mul_of_nonneg_left _ κ.Qpos.le
    have h := (abs_le.mp (F.quadratic y (t • v))).2
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    unfold u
    linarith only [h]
  have h2 := (abs_le.mp (F.quadratic z ((-(κ.d*t)) • v-e))).1
  have h3 := norm_diff_sq ((-(κ.d*t)) • v) e
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq,mul_pow] at h3
  have hz : z+((-(κ.d*t)) • v-e)=step F (1+κ.d) u := by
    unfold z e u step
    module
  rw [hz,inner_sub_right,real_inner_smul_right] at h2
  have hxy : F.f y ≤ F.f x := (κ.star_bound pl hf hn x).trans (mul_le_of_le_one_left (hn x) κ.Qlt.le)
  have hyz : F.f z ≤ F.f y := (κ.star_bound pl hf hn y).trans (mul_le_of_le_one_left (hn y) κ.Qlt.le)
  have h4 : ⟪F.g z,e⟫ ≤ u₀*F.f x+1/(2*u₀)*‖e‖^2 := by
    have h := sq_nonneg ‖u₀ • F.g z-e‖
    rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos hu₀] at h
    field_simp
    linarith only [h,mul_le_mul_of_nonneg_left (F.descent hn z) (sq_nonneg u₀),
      mul_le_mul_of_nonneg_left (hyz.trans hxy) (sq_nonneg u₀)]
  have hq := κ.Qpos
  linarith only [h1,h2,h3,h4,
    mul_le_mul_of_nonneg_left he (show 0 ≤ 1+1/(2*u₀) by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ (κ.Q/2+κ.d^2)*t^2 by positivity)]

#print axioms transport
end Param
end PL01.Family
