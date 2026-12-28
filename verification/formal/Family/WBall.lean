import Family.WAbsolute
/-! Sharp true absolute-displacement model and quadratic growth on the real line. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
/-- Upper bound for one arbitrary displacement. -/
theorem ball_upper (H : Valid p ℓ) (hw : 0≤w) (hp : PL F p)
    (hl : Strong F ℓ) (hn : ∀ x,0≤F.f x)
    (hy : ‖y-(x-h • F.g x)‖≤w*‖F.g x‖) :
    F.f y ≤ ballCost p ℓ h w*F.f x := by
  rcases le_or_gt h 0 with hh|hh
  · have ht : 1≤1-h+w := by linarith only [hh,hw]
    have hv := (sharp (E:=E) H (zero_le_one.trans ht) 1).1 F hp hl hn x y
    rw [uncontrolled H ht,amp,abs_one,sub_self,abs_zero,one_mul,zero_add] at hv
    rw [ballCost,ite_eq_left hh]
    apply hv
    rw [Step,abs_one,one_mul,show y-(x-(1:ℝ) • F.g x)=
      (1-h) • F.g x+(y-(x-h • F.g x)) by module,add_mul]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-h)]
    exact add_le_add le_rfl hy
  rw [ballCost,ite_eq_right hh.not_ge]
  apply (sharp H (div_nonneg hw hh.le) h).1 F hp hl hn x y
  rwa [Step,abs_of_pos hh,mul_div_cancel₀ _ hh.ne']

/-- A common planar example attains the bound at every iteration, including
    arbitrary absolute errors at step zero. -/
theorem ball_hits (H : Valid p ℓ) (h : ℝ) (hw : 0≤w) :
    ∃ (G : Smooth Plane) (v : ℕ → Plane), Admissible G p ℓ ∧ 0<G.f (v 0) ∧
      ∀ i, ‖v (i+1)-(v i-h • G.g (v i))‖≤w*‖G.g (v i)‖ ∧
        G.f (v (i+1))=ballCost p ℓ h w*G.f (v i) := by
  rcases le_or_gt h 0 with hh|hh
  · obtain ⟨G,v,hp,hg,hn,ho,hx,ht⟩ := quad_path H H.hp' le_rfl (h-w)
    refine ⟨G,v,⟨hp,hg,hn,ho⟩,hx,fun i => ⟨?_,?_⟩⟩
    · rw [(ht i).1,step,show v i-(h-w) • G.g (v i)-(v i-h • G.g (v i))=
          w • G.g (v i) by module,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
    rw [(ht i).2.1,ballCost,ite_eq_left hh,mul_one,show 1-(h-w)=1-h+w by ring]
  obtain ⟨G,v,hp,hg,hn,ho,hx,ht⟩ := (sharp (E:=Plane) H (div_nonneg hw hh.le) h).2
  refine ⟨G,v,⟨hp,hg,hn,ho⟩,hx,fun i => ⟨?_,?_⟩⟩
  · have hy := (ht i).1
    rwa [Step,abs_of_pos hh,mul_div_cancel₀ _ hh.ne'] at hy
  rw [ballCost,ite_eq_right hh.not_ge]
  exact (ht i).2

lemma Best.global_growth (B : Best p ℓ e h) (H : Valid p ℓ) (he : 0≤e) (he' : e≤1) (k : ℝ) :
    factorSq p ℓ h e+p^2*(1-e)^2*(h-k)^2 ≤ factorSq p ℓ k e := by
  let q := fun t : ℝ => factorSq p ℓ h e+p^2*t*(1-e)^2*(h-k)^2
  suffices q 1 ≤ factorSq p ℓ k e by simpa only [q,mul_one] using this
  have hc : Continuous q := by unfold q;fun_prop
  apply le_of_tendsto (hc.continuousWithinAt (s:=Iio 1) (x:=1))
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
  have hv := fixed_all H h k he he' ht.1.le (sub_nonneg.mpr ht.2.le)
    (show t+(1-t)=1 by ring)
  have hh := B.2 (t*h+(1-t)*k)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht.2)
  unfold q
  linarith only [hv,hh]

end Relative
end PL01.Family
