import Papers.NoiseOptimizer
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}

def v₀ := 2*(1-a)
def bowl (x : ℝ) := S*(x-x^2/2)
lemma vertex : S*(v₀-β*v₀^2)=(1-a)*S := by
  unfold v₀ β
  linear_combination 2*S*(1-a)*aa
lemma v_lt : v₀<1 := by unfold v₀;nlinarith only [aa,ap]

lemma endpoint {f : ℝ → ℝ} (hf : Continuous f) (hx : x<y)
    (h : ∀ w : ℚ, x<(w:ℝ) → (w:ℝ)<y → f w ≤ 0) : f y≤0 := by
  have he (r : ℝ) (hr : r∈Ioo x y) : f r≤0 := by
    have hc : IsClosed {w : ℝ | f w≤0} := isClosed_le hf continuous_const
    refine (Rat.denseRange_cast.induction_on (p:=fun t : ℝ =>
      t∉Ioo x y ∨ f t≤0) r
      ((isOpen_Ioo (a:=x) (b:=y)).isClosed_compl.union hc) ?_).resolve_left (not_not.mpr hr)
    intro w
    by_cases hw : (w:ℝ)∈Ioo x y
    · exact Or.inr (h w hw.1 hw.2)
    exact Or.inl hw
  apply le_of_tendsto (hf.continuousAt (x:=y) |>.continuousWithinAt (s:=Iio y) |>.tendsto)
  filter_upwards [Ioo_mem_nhdsLT hx] with t ht
  exact he t ht

namespace Best
variable (G : Best c A)
include G
lemma monotone_gap (hc : 0≤c) (hi : 0< i) (hij : i<j) (hj : j<1) :
    (A.turn i).k-bowl i≤(A.turn j).k-bowl j := by
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)
  have h := ((e.const_mul (S*((j:ℝ)-i)^2/2)).const_add ((A.turn j).k-bowl j))
  rw [mul_zero,add_zero] at h
  apply ge_of_tendsto h
  filter_upwards with k
  have h₀ := G.subdivide k hi.le hij hj
  rw [Valid.height,Valid.height,ite_eq_right hi.ne',ite_eq_right (hi.trans hij).ne',
    (G.parameters hc).2.1] at h₀
  unfold bowl S
  linear_combination h₀

lemma on_curve (hc : 0≤c) (hi : 0< i) (hiv : (i:ℝ)<v₀) :
    (A.turn i).k=bowl i := by
  have hf : i∈Ioo (0:ℚ) 1 := ⟨hi,by exact_mod_cast hiv.trans v_lt⟩
  have ha := G.parabola hf
  rw [(G.parameters hc).2.1] at ha
  have h : (1-a)*((A.turn i).k-bowl i) + S*(v₀-β*v₀^2) - A.fee ≤ 0 := by
    apply endpoint (f:=fun t => (1-a)*((A.turn i).k-bowl i)+S*(t-β*t^2)-A.fee)
      (by fun_prop) hiv
    intro j hj hu
    have hij : i<j := by exact_mod_cast hj
    have fj : j∈Ioo (0:ℚ) 1 := ⟨hi.trans hij,by exact_mod_cast hu.trans v_lt⟩
    have hg := G.monotone_gap hc hi hij fj.2
    have he := G.rate j fj
    rw [(G.parameters hc).2.1] at he
    have hn := G.floor j fj
    simp only [Plan.bend] at hn
    have hp : 0<(j:ℝ) := by exact_mod_cast fj.1
    have h₁ := ap
    have h₂ := sub_pos.mpr au
    unfold bowl at hg ⊢
    unfold S at hg ⊢
    unfold β
    linear_combination (1-a)*hg+hn+a*G.tip j fj+a*(j:ℝ)*he
  rw [vertex,(G.parameters hc).2.2.1] at h
  refine le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right ?_ (sub_pos.mpr au))) ?_
  · linarith only [h]
  exact ha
end Best

end PL01.Family.Coin.Noise
