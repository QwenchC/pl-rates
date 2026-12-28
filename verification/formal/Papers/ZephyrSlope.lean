import Papers.ZephyrLink
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}
variable {E : Patch (solo A)}
namespace Partner
variable (H : Partner D E) (G : D.Tested F)
include H G

lemma pos (h : A.provePos (observe D E e)=true) (hs : |s|<1) :
    0<evaluate (D.branch F) e (D.time s) := by
  simp only [Grid.provePos,Bool.and_eq_true,decide_eq_true_eq] at h
  have hz : ‖(s:ℂ)‖<1 := by simpa
  have hs' := H.sound G hz h.1
  have hp := hs'.1.pos_re G.size ⟨hz.le,fun i _ => (norm_ext _ _).trans
    ((G.small_correction hz.le).trans (by norm_num))⟩ h.2
  rwa [hs'.2.2 s rfl,Complex.ofReal_re] at hp

lemma neg (h : A.proveNeg (observe D E e)=true) (hs : |s|<1) :
    evaluate (D.branch F) e (D.time s)<0 := by
  simp only [Grid.proveNeg,Bool.and_eq_true,decide_eq_true_eq] at h
  have hz : ‖(s:ℂ)‖<1 := by simpa
  have hs' := H.sound G hz h.1
  have hp := hs'.1.neg_re G.size ⟨hz.le,fun i _ => (norm_ext _ _).trans
    ((G.small_correction hz.le).trans (by norm_num))⟩ h.2
  rwa [hs'.2.2 s rfl,Complex.ofReal_re] at hp

def normVal (D : Patch A) (F : System) (e : Expr) (s : ℝ) :=
  evaluate (D.branch F) e (D.time s)

lemma realDeriv (h : (observe D E e).ok=true) (hs : |s|<1) :
    HasDerivAt (normVal D F e) (deriv (analytic D F E e) (s:ℂ)).re s := by
  have hz : ‖(s:ℂ)‖<1 := by simpa
  apply (H.sound G hz h).2.1.hasDerivAt.real_of_complex.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const hs] with u hu
  have hw : ‖(u:ℂ)‖<1 := by simpa using hu
  change normVal D F e u=(analytic D F E e u).re
  rw [(H.sound G hw h).2.2 u rfl,Complex.ofReal_re];rfl

lemma slope (h : (observe D E e).ok=true) (hs : |s|≤1/2) :
    |(A.unit:ℝ)*deriv (normVal D F e) s-A.atInt (observe D E e) 1|≤3*(A.rest (observe D E e):ℝ) := by
  let X := observe D E e
  let f := analytic D F E e
  let g := fun t : ℂ => A.unit*f t-((A.atInt X 0:ℂ)+A.atInt X 1*t)
  have hz : ‖(s:ℂ)‖≤1/2 := by simpa using hs
  have hi (v : ℂ) (hv : v∈closedBall (s:ℂ) (1/3)) : ‖v‖<1 := by
    rw [mem_closedBall,dist_eq_norm_sub] at hv
    linarith [norm_sub_norm_le v (s:ℂ)]
  have hd (t : ℂ) (ht : ‖t‖<1) :
      HasDerivAt g ((A.unit:ℂ)*deriv f t-A.atInt X 1) t := by
    have he := ((H.sound G ht h).2.1.hasDerivAt.const_mul (A.unit:ℂ)).sub
      (((hasDerivAt_id' t).const_mul (A.atInt X 1:ℂ)).const_add (A.atInt X 0:ℂ))
    simpa only [mul_one] using! he
  have ha : DifferentiableOn ℂ g (closedBall (s:ℂ) (1/3)) :=
    fun v hv => (hd _ (hi v hv)).differentiableAt.differentiableWithinAt
  have hm (v : ℂ) (hv : v∈sphere (s:ℂ) (1/3)) : ‖g v‖≤A.rest X := by
    have hx := hi v (sphere_subset_closedBall hv)
    exact Encloses.line G.size (H.sound G hx h).1 ⟨hx.le,fun i _ =>
      (norm_ext _ _).trans ((G.small_correction hx.le).trans (by norm_num))⟩
  have hk := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/3)
    (ha.diffContOnCl_ball (fun _ hx => hx)) hm
  rw [(hd _ (by linarith : ‖(s:ℂ)‖<1)).deriv] at hk
  have hh := (Complex.abs_re_le_norm _).trans (hk.trans_eq
    (show (A.rest X:ℝ)/(1/3)=3*(A.rest X:ℝ) by ring))
  rw [(H.realDeriv G h (by linarith : |s|<1)).deriv]
  simpa only [Complex.sub_re,Complex.intCast_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] using! hh
end Partner

end PL01.Family.TwoQuery.Slate.Profit
