import Family.Motion
/-! Uniform bounds on a compact interval of projection and scaling parameters. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E} {A : Motion E V} {F : Smooth V}
open ContinuousLinearMap

abbrev unitTime := Icc (0:ℝ) 1

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def mass (f : ℝ → Y) (t : ℝ) := ‖f t‖+‖deriv f t‖+‖deriv (deriv f) t‖

lemma mass_nn (f : ℝ → Y) (t : ℝ) : 0 ≤ mass f t := by unfold mass;positivity

lemma mass_cont {f : ℝ → Y} (h : ContDiff ℝ 2 f) : Continuous (mass f) := by
  have hd : ContDiff ℝ 1 (deriv f) := h.deriv'
  exact ((h.continuous.norm.add hd.continuous.norm).add (hd.continuous_deriv le_rfl).norm)

structure Bound (f : ℝ → Y) (K : ℝ) : Prop where
  val : ∀ t ∈ unitTime, ‖f t‖ ≤ K
  der : ∀ t ∈ unitTime, ‖deriv f t‖ ≤ K
  lip : ∀ t ∈ unitTime, ∀ s ∈ unitTime, ‖f t-f s‖ ≤ K*|t-s|
  dlip : ∀ t ∈ unitTime, ∀ s ∈ unitTime, ‖deriv f t-deriv f s‖ ≤ K*|t-s|

lemma lift_bound {f : ℝ → Y} (h : ContDiff ℝ 2 f) (hm : ∀ t ∈ unitTime, mass f t ≤ K) :
    Bound f K := by
  have hd : ContDiff ℝ 1 (deriv f) := h.deriv'
  have hh (t : ℝ) (ht : t ∈ unitTime) : ‖f t‖ ≤ K ∧ ‖deriv f t‖ ≤ K ∧ ‖deriv (deriv f) t‖ ≤ K := by
    have ht' := hm t ht
    unfold mass at ht'
    exact ⟨by linarith [norm_nonneg (deriv f t), norm_nonneg (deriv (deriv f) t)],
      by linarith [norm_nonneg (f t),norm_nonneg (deriv (deriv f) t)],
      by linarith [norm_nonneg (f t),norm_nonneg (deriv f t)]⟩
  refine ⟨fun t ht => (hh _ ht).1,fun t ht => (hh _ ht).2.1,?_,?_⟩
  · intro t ht s hs
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => h.differentiable (by norm_num) x) (fun _ hx => (hh _ hx).2.1) hs ht
  intro t ht s hs
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd.differentiable (by norm_num) x) (fun _ hx => (hh _ hx).2.2) hs ht
end

structure Uniform (A : Motion E V) (F : Smooth V) (p K : ℝ) : Prop where
  big : 1 ≤ K
  pl : PL F p
  nn : ∀ u, 0 ≤ F.f u
  ppos : 0 < p
  ip : p⁻¹ ≤ K
  start : ‖F.g 0‖ ≤ K
  d : Bound A.D K
  w : Bound A.W K
  inv : ∀ t ∈ unitTime, (A.D t)⁻¹ ≤ K

lemma uniform_exists (A : Motion E V) (F : Smooth V) (pl : PL F p)
    (hn : ∀ u, 0 ≤ F.f u) (hp : 0 < p) : ∃ K, Uniform A F p K := by
  let m (t : ℝ) := 1+p⁻¹+‖F.g 0‖+mass A.D t+mass A.W t+(A.D t)⁻¹
  have hh : Continuous m :=
    ((continuous_const.add (mass_cont A.dreg)).add (mass_cont A.wreg)).add
      (A.dreg.continuous.inv₀ (fun t => (A.pos t).ne'))
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuousOn (s:=unitTime))
  have hb (t : ℝ) (ht : t ∈ unitTime) :
      1 ≤ K ∧ p⁻¹ ≤ K ∧ ‖F.g 0‖ ≤ K ∧ mass A.D t ≤ K ∧ mass A.W t ≤ K ∧ (A.D t)⁻¹ ≤ K := by
    have hi := (le_abs_self _).trans (hK t ht)
    unfold m at hi
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hi,mass_nn A.D t,mass_nn A.W t,
      norm_nonneg (F.g 0),inv_pos.mpr hp,inv_pos.mpr (A.pos t)]
  obtain ⟨h1,h2,h3,_⟩ := hb 0 (by constructor <;> norm_num)
  exact ⟨K,h1,pl,hn,hp,h2,h3,lift_bound A.dreg (fun _ ht => (hb _ ht).2.2.2.1),
    lift_bound A.wreg (fun _ ht => (hb _ ht).2.2.2.2.1),fun _ ht => (hb _ ht).2.2.2.2.2⟩

namespace Uniform
variable (H : Uniform A F p K)
include H
lemma pos : 0 < K := zero_lt_one.trans_le H.big
lemma dval (ht : t ∈ unitTime) : A.D t ≤ K := by
  simpa only [Real.norm_eq_abs,abs_of_pos (A.pos t)] using H.d.val _ ht
lemma id_le (ht : t ∈ unitTime) : 1 ≤ K*A.D t := by
  rw [← inv_le_iff_one_le_mul₀ (A.pos t)]
  exact H.inv t ht

lemma rev (ht : t ∈ unitTime) (x : E) :
    ‖F.g (A.W t x)‖ ≤ K*‖A.field F t x‖ := by
  have hp := H.pos
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,A.field_sq]
  have h1 := H.id_le ht
  have h2 : 1 ≤ K^2*A.D t := by nlinarith only [h1,mul_le_mul_of_nonneg_right H.big (show 0 ≤ K*A.D t from zero_le_one.trans h1)]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) h2

variable {R : ℝ}

lemma input (ht : t ∈ unitTime) (hx : ‖x‖ ≤ R) : ‖A.W t x‖ ≤ K*R :=
  ((A.W t).le_opNorm x).trans (mul_le_mul (H.w.val _ ht) hx (norm_nonneg _) H.pos.le)

lemma deriv_input (ht : t ∈ unitTime) (hx : ‖x‖ ≤ R) : ‖deriv A.W t x‖ ≤ K*R :=
  ((deriv A.W t).le_opNorm x).trans (mul_le_mul (H.w.der _ ht) hx (norm_nonneg _) H.pos.le)

lemma grad_bound (ht : t ∈ unitTime) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖F.g (A.W t x)‖ ≤ 2*K*R := by
  have h := F.lip (A.W t x) 0
  rw [sub_zero] at h
  linarith only [h,H.start,norm_le_norm_sub_add (F.g (A.W t x)) (F.g 0),H.input ht hx,
    mul_le_mul_of_nonneg_left hR H.pos.le]

lemma pl_val (x : V) : |F.f x| ≤ K*‖F.g x‖^2 := by
  rw [abs_of_nonneg (H.nn x)]
  have h := H.ppos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right H.ip (sq_nonneg _))
  rw [le_inv_mul_iff₀ h]
  linarith only [H.pl x,mul_nonneg h.le (H.nn x)]

lemma val_bound (ht : t ∈ unitTime) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    |F.f (A.W t x)| ≤ 4*K^3*R^2 := by
  have hp := H.pos
  refine (H.pl_val _).trans ?_
  refine le_trans ?_ (le_of_eq (show K*(2*K*R)^2=_ by ring))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (H.grad_bound ht hR hx) 2) hp.le

lemma prod_bound (ht : t ∈ unitTime) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    |⟪F.g (A.W t x),deriv A.W t x⟫| ≤ 2*K^2*R^2 := by
  have hp := H.pos
  have hr := zero_lt_one.trans_le hR
  exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul (H.grad_bound ht hR hx)
    (H.deriv_input ht hx) (norm_nonneg _) (by positivity))).trans_eq (by ring)

lemma change_bound (ht : t ∈ unitTime) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    |A.change F t x| ≤ 6*K^4*R^2 := by
  have hp := H.pos
  have hr := zero_lt_one.trans_le hR
  have hd := H.d.der t ht
  rw [Real.norm_eq_abs] at hd
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (A.pos t)]
  have hh := mul_le_mul hd (H.val_bound ht hR hx) (abs_nonneg _) hp.le
  have hv := mul_le_mul (H.dval ht) (H.prod_bound ht hR hx) (abs_nonneg _) hp.le
  linarith only [hh,hv,mul_le_mul_of_nonneg_right H.big (show 0 ≤ K^3*R^2 by positivity)]

lemma change_pl (ht : t ∈ unitTime) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    |A.change F t x| ≤ 3*K^4*R*‖A.field F t x‖ := by
  have hp := H.pos
  have hr := zero_lt_one.trans_le hR
  have hd := H.d.der t ht
  rw [Real.norm_eq_abs] at hd
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (A.pos t)]
  have h1 := H.pl_val (A.W t x)
  rw [pow_two] at h1
  have h2 := mul_le_mul (H.rev ht x) (H.grad_bound ht hR hx) (norm_nonneg _) (by positivity)
  have hv := mul_le_mul hd (h1.trans (mul_le_mul_of_nonneg_left h2 hp.le)) (abs_nonneg _) hp.le
  have h3 := (abs_real_inner_le_norm _ _).trans (mul_le_mul (H.rev ht x) (H.deriv_input ht hx)
    (norm_nonneg _) (by positivity))
  have hu := mul_le_mul (H.dval ht) h3 (abs_nonneg _) hp.le
  linarith only [hv,hu,mul_le_mul_of_nonneg_right H.big
    (show 0 ≤ K^3*R*‖A.field F t x‖ by positivity)]
end Uniform
end PL01.Family.Remote
