import PL01.Energy
/-! A first-order expansion of the gradient at just one point gives a
quadratic model of the values and its complete PL constraints. -/
open Set Filter Real Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {o : E} {H : E →L[ℝ] E} {p ε δ : ℝ}

def Linearizes (F : Smooth E) (o : E) (H : E →L[ℝ] E) (δ ε : ℝ) : Prop :=
  ∀ x, ‖x-o‖ < δ → ‖F.g x-H (x-o)‖ ≤ ε*‖x-o‖

lemma local_linear (h0 : F.g o=0) (hH : HasFDerivAt F.g H o) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ Linearizes F o H δ ε := by
  obtain ⟨d,hd,ht⟩ := Metric.eventually_nhds_iff.mp (hH.isLittleO.def he)
  refine ⟨d,hd,fun x hx => ?_⟩
  simpa only [h0,sub_zero] using ht (show dist x o < d by rwa [dist_eq_norm])

lemma Linearizes.taylor (hl : Linearizes F o H δ ε) (hf : F.f o=0)
    {x : E} (hx : ‖x-o‖ < δ) :
    |2*F.f x-⟪H (x-o),x-o⟫| ≤ ε*‖x-o‖^2 := by
  let v := x-o
  let D (t : ℝ) := F.f (o+t • v) - t^2/2*⟪H v,v⟫
  let D' (t : ℝ) := ⟪F.g (o+t • v)-H (t • v),v⟫
  let C (t : ℝ) := t^2/2*(ε*‖v‖^2)
  let C' (t : ℝ) := t*(ε*‖v‖^2)
  have hD (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt D (D' t) (Icc 0 1) t := by
    have hp : HasDerivAt (fun u : ℝ => o+u • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add o
    apply HasDerivAt.hasDerivWithinAt
    have hg := apply_chain_at (F.grad _) hp
    unfold D' D
    rw [map_smul,inner_sub_left,real_inner_smul_left]
    convert! hg.sub ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const ⟪H v,v⟫) using 1
    ring
  have hC (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt C (C' t) (Icc 0 1) t := by
    apply HasDerivAt.hasDerivWithinAt
    unfold C C'
    convert! (((hasDerivAt_id' t).pow 2).div_const 2).mul_const (ε*‖v‖^2) using 1
    ring
  have hcomp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |D' t| ≤ C' t := by
    have hv : ‖o+t • v-o‖ < δ := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) hx
    have h := hl _ hv
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans (by unfold C';exact le_of_eq (by ring)))
  have hu := compare_Icc (by simp [D,C,hf]) hD hC
    (fun t ht => (abs_le.mp (hcomp t ht)).2) 1 (by norm_num)
  have hb := compare_Icc (by simp [D,C,hf]) (fun t ht => (hD t ht).neg) hC
    (fun t ht => neg_le.mp (abs_le.mp (hcomp t ht)).1) 1 (by norm_num)
  simp only [Pi.neg_apply,D,C,v,one_pow,one_smul,add_sub_cancel] at hu hb
  rw [abs_le]
  constructor <;> linarith only [hu,hb]

lemma value_blowup (hf : F.f o=0) (h0 : F.g o=0) (hH : HasFDerivAt F.g H o) (v : E) :
    Tendsto (fun t : ℝ => 2*F.f (o+t • v)/t^2) (𝓝[≠] 0) (𝓝 ⟪H v,v⟫) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let e := η/(1+‖v‖^2)
  have he : 0 < e := by unfold e; positivity
  have he' : e*‖v‖^2 < η := by
    have ht : e*(1+‖v‖^2) = η := div_mul_cancel₀ _ (by positivity)
    linarith only [ht,he]
  obtain ⟨r,hr,hl⟩ := local_linear h0 hH he
  have hn : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ‖t • v‖ < r := by
    apply (show Continuous (fun t : ℝ => ‖t • v‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hr))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with t ht ht'
  have hne : t ≠ 0 := ht'
  have hu := hl.taylor hf (x:=o+t • v) (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_left,map_smul,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hu
  have hd (a b : ℝ) : a/t^2-b=(a-b*t^2)/t^2 := by rw [sub_div,mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]
  rw [Real.dist_eq,hd,abs_div,abs_of_pos
      (sq_pos_of_ne_zero hne),div_lt_iff₀ (sq_pos_of_ne_zero hne)]
  rw [show ⟪H v,v⟫*t^2=t*(t*⟪H v,v⟫) by ring]
  exact hu.trans_lt (by linarith only [mul_lt_mul_of_pos_right he' (sq_pos_of_ne_zero hne)])

theorem at_min_model (hp : 0 < p) (pl : PL F p) (hn : ∀ x, 0 ≤ F.f x)
    (hf : F.f o=0) (hH : HasFDerivAt F.g H o) : Model H p := by
  have hg := grad_zero F hn hf
  have hv := value_blowup hf hg hH
  have hgr (v : E) :
      Tendsto (fun t : ℝ => ‖F.g (o+t • v)‖^2/t^2) (𝓝[≠] 0) (𝓝 (‖H v‖^2)) := by
    have ht := ((deriv_grad_line hH v).tendsto_slope_zero.norm.pow 2)
    simpa [hg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_eq_mul_inv,mul_comm] using ht
  refine ⟨hp,Smooth.symm hH,?_,?_,?_⟩
  · intro v
    exact ge_of_tendsto (hv v) (Eventually.of_forall fun t =>
      div_nonneg (mul_nonneg (by norm_num) (hn _)) (sq_nonneg _))
  · intro v
    exact le_of_tendsto_of_tendsto' (hgr v) (hv v)
      (fun t => div_le_div_of_nonneg_right (F.descent hn _) (sq_nonneg _))
  · intro v
    apply le_of_tendsto_of_tendsto' ((hv v).const_mul p) (hgr v)
    intro t
    rw [← mul_div_assoc,← mul_assoc,mul_comm p]
    exact div_le_div_of_nonneg_right (pl _) (sq_nonneg _)

#print axioms at_min_model
end PL01
