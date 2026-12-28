import Papers.NoiseModel
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

namespace Valid
variable (F : Valid c A)
include F
def height (A : Plan) (v : ℚ) : ℝ := if v=0 then 0 else (A.turn v).k

lemma edge (hi : 0≤ i) (hij : i<j) (hj : j<1) :
    height A i + κ*A.T*(1-(j:ℝ))*((j:ℝ)-i) ≤ height A j := by
  have hp : j∈Ioo (0:ℚ) 1 := ⟨hi.trans_lt hij,hj⟩
  have hm : (i:ℝ)<j := by exact_mod_cast hij
  have h1 := mul_le_mul_of_nonneg_right (F.rate j hp) (sub_nonneg.mpr hm.le)
  rw [height,height,ite_eq_right hp.1.ne']
  rcases hi.eq_or_lt with e|e
  · subst i
    simp only [ite_true,Rat.cast_zero] at h1 ⊢
    linarith only [h1,F.tip j hp,sq_nonneg (A.turn j).r]
  rw [ite_eq_right e.ne']
  linarith only [h1,F.step j hp i ⟨e,hij.trans hj⟩,sq_nonneg ((A.turn i).r-(A.turn j).r)]

lemma subdivide (k : ℕ) (hi : 0≤ i) (hij : i<j) (hj : j<1) :
    height A i + κ*A.T*((j:ℝ)-j^2/2-((i:ℝ)-i^2/2)-
      ((j:ℝ)-i)^2/2*(1/2:ℝ)^k) ≤ height A j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero]
    linear_combination F.edge hi hij hj
  | succ k ih =>
    have hm : i<(i+j)/2 := by linarith
    have hn : (i+j)/2<j := by linarith
    have e₁ := ih hi hm (hn.trans hj)
    have e₂ := ih (hi.trans hm.le) hn hj
    push_cast at e₁ e₂
    rw [pow_succ]
    linear_combination e₁+e₂

lemma parabola (hv : v∈Ioo (0:ℚ) 1) :
    κ*A.T*((v:ℝ)-v^2/2) ≤ (A.turn v).k := by
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)
  have h := (tendsto_const_nhds (x:=κ*A.T) (f:=atTop (α:=ℕ))).mul
    ((tendsto_const_nhds (x:=((v:ℝ)-v^2/2))).sub
      ((tendsto_const_nhds (x:=((v:ℝ)^2/2))).mul e))
  rw [mul_zero,sub_zero] at h
  apply le_of_tendsto h
  filter_upwards with k
  simpa [height,hv.1.ne'] using F.subdivide k le_rfl hv.1 hv.2

lemma geo_index (hv : v∈Ioo (0:ℚ) 1) :
    κ*A.T*((v:ℝ)-β*v^2) ≤ A.fee := by
  have hp : 0<(v:ℝ) := by exact_mod_cast hv.1
  have hh := sub_pos.mpr au
  have h₀ := ap
  have hf := F.floor v hv
  simp only [Plan.bend] at hf
  unfold β
  linear_combination hf+(1-a)*F.parabola hv+a*F.tip v hv+a*(v:ℝ)*F.rate v hv

lemma geo_cont (hx : x∈Ioo (0:ℝ) 1) :
    κ*A.T*(x-β*x^2) ≤ A.fee := by
  have hc : IsClosed {y : ℝ | κ*A.T*(y-β*y^2) ≤ A.fee} :=
    isClosed_le (by fun_prop) continuous_const
  refine (Rat.denseRange_cast.induction_on (p:=fun y : ℝ =>
    y∉Ioo (0:ℝ) 1 ∨ κ*A.T*(y-β*y^2) ≤ A.fee) x
      ((isOpen_Ioo (a:=(0:ℝ)) (b:=1)).isClosed_compl.union hc) ?_).resolve_left (not_not.mpr hx)
  intro v
  by_cases hv : (v:ℝ) ∈ Ioo (0:ℝ) 1
  · exact Or.inr (F.geo_index ⟨by exact_mod_cast hv.1, by exact_mod_cast hv.2⟩)
  exact Or.inl hv

theorem geocost : g₀*A.T ≤ A.fee := by
  have e : 2*(1-a)∈Ioo (0:ℝ) 1 := ⟨by linarith only [au], by nlinarith only [ap,aa]⟩
  have h := F.geo_cont e
  rw [β] at h
  rw [g₀]
  linear_combination h+2*κ*A.T*(a-1)*aa
end Valid

end PL01.Family.Coin.Noise
