import Family.Uniform
/-! How the gradient and the derivative with respect to the parameter vary. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E} {A : Motion E V} {F : Smooth V}
open ContinuousLinearMap

def span (R : ℝ) (x y : E) (t s : ℝ) := ‖x-y‖+R*|t-s|

omit [CompleteSpace E] [CompleteSpace V] in
lemma eval_move (X Y : E →L[ℝ] V) (x y : E) :
    ‖X x-Y y‖ ≤ ‖X‖*‖x-y‖+‖X-Y‖*‖y‖ := by
  have he : X x-Y y=X (x-y)+(X-Y) y := by
    rw [map_sub,sub_apply];abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (X.le_opNorm _) ((X-Y).le_opNorm _))

omit [CompleteSpace V] in
lemma inner_move (u v z w : V) :
    |⟪u,z⟫-⟪v,w⟫| ≤ ‖u‖*‖z-w‖+‖u-v‖*‖w‖ := by
  rw [show ⟪u,z⟫-⟪v,w⟫=⟪u,z-w⟫+⟪u-v,w⟫ by rw [inner_sub_right,inner_sub_left];ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

variable {R : ℝ}

namespace Uniform
variable (H : Uniform A F p K)
include H

lemma move (ht : t ∈ unitTime) (hs : s ∈ unitTime) (hy : ‖y‖ ≤ R) (x : E) :
    ‖A.W t x-A.W s y‖ ≤ K*span R x y t s := by
  refine (eval_move _ _ _ _).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_right (H.w.val t ht) (norm_nonneg _))
    (mul_le_mul (H.w.lip t ht s hs) hy (norm_nonneg _) (mul_nonneg H.pos.le
      (abs_nonneg _)))).trans_eq (by unfold span;ring)

lemma dmove (ht : t ∈ unitTime) (hs : s ∈ unitTime) (hy : ‖y‖ ≤ R) (x : E) :
    ‖deriv A.W t x-deriv A.W s y‖ ≤ K*span R x y t s := by
  refine (eval_move _ _ _ _).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_right (H.w.der t ht) (norm_nonneg _))
    (mul_le_mul (H.w.dlip t ht s hs) hy (norm_nonneg _) (mul_nonneg H.pos.le
      (abs_nonneg _)))).trans_eq (by unfold span;ring)

lemma gmove (ht : t ∈ unitTime) (hs : s ∈ unitTime) (hy : ‖y‖ ≤ R) (x : E) :
    ‖F.g (A.W t x)-F.g (A.W s y)‖ ≤ K*span R x y t s :=
  (F.lip _ _).trans (H.move ht hs hy x)

lemma fmove (ht : t ∈ unitTime) (hs : s ∈ unitTime) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |F.f (A.W t x)-F.f (A.W s y)| ≤ 3*K^2*R*span R x y t s := by
  have hp := H.pos
  have hr := zero_lt_one.trans_le hR
  let z := A.W t x-A.W s y
  have h1 : ‖z‖ ≤ 2*K*R := by
    linarith only [norm_sub_le (A.W t x) (A.W s y),H.input ht hx,H.input hs hy]
  have h2 : ‖z‖ ≤ K*span R x y t s := H.move ht hs hy x
  have h3 := F.quadratic (A.W s y) z
  rw [show A.W s y+z=A.W t x by unfold z;abel] at h3
  have h4 := (abs_real_inner_le_norm (F.g (A.W s y)) z).trans
    (mul_le_mul (H.grad_bound hs hR hy) h2 (norm_nonneg _) (by positivity))
  have h5 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith only [h3.1,h3.2,h4.1,h4.2,h5]

lemma jmove (ht : t ∈ unitTime) (hs : s ∈ unitTime) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |⟪F.g (A.W t x),deriv A.W t x⟫-⟪F.g (A.W s y),deriv A.W s y⟫| ≤
    3*K^2*R*span R x y t s := by
  have hp := H.pos
  have hr := zero_lt_one.trans_le hR
  have hz : 0 ≤ span R x y t s := by unfold span; positivity
  refine (inner_move _ _ _ _).trans ?_
  exact (add_le_add (mul_le_mul (H.grad_bound ht hR hx) (H.dmove ht hs hy x)
    (norm_nonneg _) (by positivity)) (mul_le_mul (H.gmove ht hs hy x) (H.deriv_input hs hy)
      (norm_nonneg _) (by positivity))).trans_eq (by ring)

omit H in
lemma mul_move (a b u v : ℝ) : |a*u-b*v| ≤ |a| * |u-v| + |a-b| * |v| := by
  simpa only [smul_eq_mul,Real.norm_eq_abs] using smul_move a b u v

lemma change_move (ht : t ∈ unitTime) (hs : s ∈ unitTime) (hR : 1 ≤ R)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |A.change F t x-A.change F s y| ≤ 12*K^4*R*span R x y t s := by
  have hp := H.pos
  have hr := zero_lt_one.trans_le hR
  have hz : 0 ≤ span R x y t s := by unfold span;positivity
  have hd := H.d.der t ht
  have hdl := H.d.dlip t ht s hs
  have hl := H.d.lip t ht s hs
  rw [Real.norm_eq_abs] at hd hdl hl
  unfold Motion.change
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  have hb := (mul_move _ _ _ _).trans (add_le_add
    (mul_le_mul hd (H.fmove ht hs hR hx hy) (abs_nonneg _) hp.le)
    (mul_le_mul hdl (H.val_bound hs hR hy) (abs_nonneg _) (by positivity)))
  have hd' : |A.D t| ≤ K := (Real.norm_eq_abs _ ▸ H.d.val t ht)
  have hc := (mul_move _ _ _ _).trans (add_le_add
    (mul_le_mul hd' (H.jmove ht hs hR hx hy) (abs_nonneg _) hp.le)
    (mul_le_mul hl (H.prod_bound hs hR hy) (abs_nonneg _) (by positivity)))
  have hk := mul_le_mul_of_nonneg_right H.big (show 0 ≤ K^3*R*span R x y t s by positivity)
  have hu : R*|t-s| ≤ span R x y t s := le_add_of_nonneg_left (norm_nonneg _)
  linarith only [hb,hc,hk,mul_le_mul_of_nonneg_left hu (show 0 ≤ K^4*R by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ K^3*R by positivity)]

lemma field_move (ht : t ∈ unitTime) (hs : s ∈ unitTime) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖A.field F t x-A.field F s x‖ ≤ 5*K^3*R*|t-s| := by
  have hp := H.pos
  have hr := zero_lt_one.trans_le hR
  have h1 := H.gmove ht hs hx x
  simp only [span,sub_self,norm_zero,zero_add] at h1
  have hd := H.d.val t ht
  have hl := H.d.lip t ht s hs
  rw [Real.norm_eq_abs] at hd hl
  have hw : ‖adjoint (A.W t)‖ ≤ K := by rw [LinearIsometryEquiv.norm_map];exact H.w.val _ ht
  have hw' : ‖adjoint (A.W t)-adjoint (A.W s)‖ ≤ K*|t-s| := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact H.w.lip _ ht _ hs
  have hg := H.grad_bound hs hR hx
  have he := (eval_move _ _ _ _).trans (add_le_add
    (mul_le_mul hw h1 (norm_nonneg _) hp.le) (mul_le_mul hw' hg (norm_nonneg _) (by positivity)))
  have hb := (adjoint (A.W s)).le_opNorm (F.g (A.W s x))
  rw [LinearIsometryEquiv.norm_map] at hb
  have h2 := hb.trans (mul_le_mul (H.w.val _ hs) hg (norm_nonneg _) hp.le)
  exact ((smul_move _ _ _ _).trans (add_le_add (mul_le_mul hd he (norm_nonneg _) hp.le)
    (mul_le_mul hl h2 (norm_nonneg _) (by positivity)))).trans_eq (by ring)

end Uniform
end PL01.Family.Remote
