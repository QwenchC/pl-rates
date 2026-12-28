import Papers.GentianSegments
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

omit [CompleteSpace E] in
lemma young {C D S K t R : ℝ} (hc : 0<C) (hs : 0≤S)
    (hk : 0≤K) (h : S*t^2≤4*C*D) (v x : E)
    (hv : K*‖x‖≤ t*R) :
    S*K^2*⟪v,x⟫ ≤ S*K^2*C*R^2+D*‖v‖^2 := by
  have hu := (le_abs_self _).trans (abs_real_inner_le_norm v x)
  calc
    _ ≤ S*K^2*(‖v‖*‖x‖) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = S*K*‖v‖*(K*‖x‖) := by ring
    _ ≤ S*K*‖v‖*(t*R) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ _ := by
      apply le_of_mul_le_mul_left _ (show 0<4*C by positivity)
      linarith only [mul_nonneg hs (sq_nonneg (2*C*K*R-t*‖v‖)),
        mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)]

omit [CompleteSpace E] in
lemma step_payment (H : Grid 1 0 d k (nodeTime k) Y)
    (hk : 0<k) (hj : j<k) (i : Fin 3) {c s m : ℤ} (hc : 0<c) (hs : 0< s)
    (h : s*span j^2≤4*c*m) (v : E) :
    (s:ℝ)*(k:ℝ)^4*⟪v,Y i j-Y i (j+1)⟫ ≤
      (s:ℝ)*(k:ℝ)^4*(2*(c:ℝ))*(d i).rest+(m:ℝ)*‖v‖^2 := by
  have hc' : (0:ℝ)<c := by exact_mod_cast hc
  have hs' : (0:ℝ)< s := by exact_mod_cast hs
  have hh : (s:ℝ)*(span j:ℝ)^2≤4*(c:ℝ)*(m:ℝ) := by exact_mod_cast h
  have hv : (k:ℝ)^2*‖Y i j-Y i (j+1)‖≤(span j:ℝ)*(d i).radius 1 := by
    rw [norm_sub_rev,span_eq hk,mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.segment i j hj) (sq_nonneg _)
  have ha := young hc' hs'.le (sq_nonneg (k:ℝ)) hh v _ hv
  have he := Site.height zero_lt_one (H.nn i)
  rw [show (d i).radius 1^2=2*(d i).rest by linarith only [he]] at ha
  linarith only [ha]

end PL01.Family.Interp.Table.Example
