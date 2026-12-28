import Papers.PetalStart
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C H K R V α β γ δ ε ρ σ τ ξ : ℝ}

def primitive (v x : ℝ) := v*arcsin (x/v)

lemma cap_cont (v : ℝ) : Continuous (cap v) := by unfold cap; fun_prop
lemma prim_cont (v : ℝ) : Continuous (primitive v) := by unfold primitive; fun_prop

lemma prim_reach (hv : 0<v) (hh : 0≤h) :
    primitive v (reach v h)=v*(π/2-arctan (v*h)) := by
  have e : reach v h/v=sin (π/2-arctan (v*h)) := by
    rw [sin_pi_div_two_sub,cos_arctan,reach]
    field_simp
  rw [primitive,e,arcsin_sin]
  · linarith [arctan_lt_pi_div_two (v*h),pi_pos]
  exact sub_le_self _ (arctan_nonneg.mpr (mul_nonneg hv.le hh))

lemma prim_deriv (ht : t∈Ico (0:ℝ) v) :
    HasDerivAt (primitive v) (1/cap v t) t := by
  have hv := ht.1.trans_lt ht.2
  have hn : 0≤ t/v := div_nonneg ht.1 hv.le
  have he : t/v<1 := (div_lt_one hv).mpr ht.2
  have d := ((hasDerivAt_arcsin (show t/v≠-1 by linarith) he.ne).comp t
    ((hasDerivAt_id' t).div_const v)).const_mul v
  convert d using 1 <;> try rfl
  unfold cap
  field_simp

lemma cap_deriv (ht : t∈Ico (0:ℝ) v) :
    HasDerivAt (cap v) (-t/(v^2*cap v t)) t := by
  have hv := ht.1.trans_lt ht.2
  have hc := cap_pos ht
  have hq : 1-(t/v)^2≠0 := (sqrt_pos.mp hc).ne'
  have d := (((((hasDerivAt_id' t).div_const v).pow 2).const_sub (1:ℝ))).sqrt hq
  convert d using 1 <;> try rfl
  change -t/(v^2*cap v t)=(-(↑(2:ℕ)*(t/v)^(2-1:ℕ)*(1/v)))/(2*cap v t)
  norm_num
  field_simp

lemma area_deriv (ht : t∈Ico (0:ℝ) v) :
    HasDerivAt (fun x => (primitive v x+x*cap v x)/2) (cap v t) t := by
  have hv := ht.1.trans_lt ht.2
  have hc := cap_pos ht
  have eq := cap_sq (v:=v) (t:=t) ⟨ht.1,ht.2.le⟩
  convert ((prim_deriv ht).add ((hasDerivAt_id' t).mul (cap_deriv ht))).div_const 2 using 1 <;> try rfl
  field_simp at eq
  field_simp
  nlinarith

end PL01.Family.TwoQuery.Pattern
