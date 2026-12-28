import Family.Translate
/-! Equality for an arc starting tangent to the gradient forces the initial scale. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}

namespace Barrier
variable (C : Barrier g κ w τ c b₀) (D : C.EndData d)

def Saturated (d : ℝ) : Prop :=
  ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ Y : Walk g κ w τ ε,
    ‖C.Z τ+d • g‖^2 ≤ ‖Y.Y τ+d • g‖^2+ε*K

include D
lemma forced_bound (hl : 0 < D.l) (hj : D.j=0) (hq : ∀ t ∈ Ioc (0:ℝ) τ, 0 < C.q t)
    (h : C.Saturated d)
    {X : ℝ → ℝ} (hd : ∀ t ∈ Ioc (0:ℝ) τ, HasDerivAt X (C.q t * X t) t)
    (hx : ∀ t ∈ Ioc (0:ℝ) τ, 0 < X t)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) τ) :
    ‖C.Z s‖ ≤ s+X s*((1+c)*τ/X τ) := by
  have hx' := hx τ ⟨C.time,le_rfl⟩
  have hxs := hx s hs
  have hτ := right_mem_Icc.mpr C.time.le
  obtain ⟨b,hb,hb'⟩ := C.margin hq hs
  obtain ⟨K,hK⟩ := h
  let A (v : E) := ‖v‖-(s+X s*((1+c)*τ/X τ))
  refine sub_nonpos.mp (near_point (A:=A) (K:=(K+D.l*(1/(min κ.A κ.a*w))*τ)/(D.l*b)) (L:=0)
    (by unfold A;fun_prop) ?_)
  intro ε he he'
  obtain ⟨Y,hh⟩ := hK ε he he'
  let a := (X τ)⁻¹ • (Y.Y τ-C.Z τ)
  let W (t : ℝ) := X t • a
  have hW (t : ℝ) (ht : t ∈ Ioc (0:ℝ) τ) : HasDerivAt W (C.q t • W t) t := by
    simpa only [W,smul_smul] using (hd t ht).smul_const a
  have heq : W τ = Y.Y τ-C.Z τ := by
    unfold W a
    rw [smul_smul,mul_inv_cancel₀ hx'.ne',one_smul]
  have ha : ‖W s‖ ≤ X s*((1+c)*τ/X τ) := by
    rw [show W s = X s • (X τ)⁻¹ • (Y.Y τ-C.Z τ) from rfl,norm_smul,norm_smul,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos hxs,abs_of_pos (inv_pos.mpr hx')]
    gcongr
    rw [inv_mul_le_iff₀ hx',mul_div_cancel₀ _ hx'.ne']
    exact (norm_sub_le _ _).trans (by linarith only [Y.bound hτ,C.size _ hτ])
  refine ⟨Y.Y s-W s,?_,?_⟩
  · have hz := C.translated_distance D hs hb.le hb' Y he hW
    rw [hj,zero_mul,heq,sub_self,norm_zero] at hz
    rw [show Y.Y s-W s-C.Z s=Y.Y s-C.Z s-W s by abel,← mul_div_assoc,le_div_iff₀ (mul_pos hl hb)]
    linarith only [hz,hh]
  · unfold A
    rw [mul_zero]
    exact sub_nonpos.mpr ((norm_sub_le _ _).trans (add_le_add (Y.bound (Ioc_subset_Icc_self hs)) ha))

end Barrier

namespace Pattern
variable (C : Pattern κ d r) (D : Axes E)

lemma saturated_scale (hw : 0 < w) (hc : 0 < c) (hz : C.z=0)
    (h : (C.barrier D hw hc).Saturated d) : c ≤ 1 := by
  let B := C.barrier D hw hc
  let U := C.terminal D hw hc
  have hl : 0 < U.l := by
    have hb := C.Bpos hw (t:=C.time w) ⟨C.time_pos hw,le_rfl⟩
    have ht := C.tangent
    change 0 < C.L w
    rw [L,hz]
    simp only [zero_mul,mul_zero,add_zero]
    positivity
  have hj : U.j=0 := by change C.J w=0;simp only [J,hz,zero_mul,zero_div]
  have hq (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (C.time w)) : 0 < B.q t :=
    div_pos (C.sin_pos hw ht) (C.X_pos D hw ht)
  have hX (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (C.time w)) :
      HasDerivAt (C.X D w) (B.q t*C.X D w t) t := by
    change HasDerivAt _ (C.Y w t/C.X D w t*C.X D w t) t
    rw [div_mul_cancel₀ _ (C.X_pos D hw ht).ne']
    exact C.Xder D hw ht
  let M₀ := (1+c)*C.time w/C.X D w (C.time w)
  let T₀ := C.T D w 0
  have ht : ‖T₀‖=1 := D.Tnorm _
  have hu : ⟪T₀,D.u⟫=0 := by
    unfold T₀
    rw [T,D.Tu,C.ang_start hw,hz,arctan_zero,sin_zero]
  let F := fun t => t+C.X D w t*M₀-c*⟪C.Z D w t,T₀⟫
  have hm : IsMinOn F (Icc 0 (C.time w)) 0 := by
    intro t ht'
    rcases ht'.1.eq_or_lt with e|e
    · rw [e];exact le_refl (F t)
    have hh := B.forced_bound U hl hj hq h hX (fun _ h => C.X_pos D hw h) (s:=t) ⟨e,ht'.2⟩
    change ‖c • C.Z D w t‖ ≤ t+C.X D w t*M₀ at hh
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc] at hh
    have hi := real_inner_le_norm (C.Z D w t) T₀
    rw [ht,mul_one] at hi
    change F 0 ≤ F t
    unfold F
    rw [C.X_start D hw,C.Z_start D hw,inner_zero_left]
    linarith only [hh,mul_le_mul_of_nonneg_left hi hc.le]
  have hd := C.ZderOn D hw (left_mem_Icc.mpr (C.time_pos hw).le)
  have hi (v : E) : HasDerivWithinAt (fun t => ⟪C.Z D w t,v⟫) ⟪T₀,v⟫ (Icc 0 (C.time w)) 0 := by
    simpa only [inner_zero_right,zero_add] using hd.inner ℝ
      (hasDerivWithinAt_const (0:ℝ) (Icc 0 (C.time w)) v)
  have hp := (((hasDerivAt_id' (0:ℝ)).hasDerivWithinAt (s:=Icc 0 (C.time w))).add
    ((hi D.u).mul_const M₀)).sub ((hi T₀).const_mul c)
  have hr := right_test (le_refl _) (C.time_pos hw) hp hm
  rw [hu,real_inner_self_eq_norm_sq,ht] at hr
  linarith only [hr]

end Pattern
#print axioms Pattern.saturated_scale
end PL01.Family
