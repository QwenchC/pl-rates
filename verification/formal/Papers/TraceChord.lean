import Papers.TraceBasics
/-! Secant inequalities at a contact, with no differentiability assumption. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
namespace Trace
variable (H : Trace P δ)

def speed (s t : ℝ) := (H.τ t-H.τ s)⁻¹ • (H.Y t-H.Y s)

lemma speed_norm (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) (h : H.τ s < H.τ t) :
    ‖H.speed s t‖ ≤ 1 := by
  rw [speed,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr h)),
    inv_mul_eq_div,div_le_one (sub_pos.mpr h)]
  exact H.sec hs ht hst

lemma trade (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) (h : H.τ s < H.τ t)
    (hz : ‖z‖ ≤ 1) :
    gain (H.U s) z ≤ gain (H.U s) (H.speed s t)+2*H.K*(H.B t-H.B s) := by
  have hh : (H.τ t-H.τ s)*gain (H.U s) z ≤
      gain (H.U s) (H.Y t-H.Y s)+H.K*(2*(H.τ t-H.τ s))*(H.B t-H.B s) :=
    (H.law _ hs _ ht hst).policy _ hz
  have hp := sub_pos.mpr h
  apply le_of_mul_le_mul_left _ hp
  rw [show gain (H.U s) (H.speed s t)=(H.τ t-H.τ s)⁻¹ * gain (H.U s) (H.Y t-H.Y s) by
    rw [speed,gain,gain,norm_smul,real_inner_smul_right,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),mul_sub],mul_add,mul_inv_cancel_left₀ hp.ne']
  linarith only [hh]

lemma tangent (i : ι) (s t : ℝ) :
    ⟪H.N i s,H.Y t-H.Y s⟫ ≤ H.G i t-H.G i s+P.a*((H.τ t)^2-(H.τ s)^2)/2 := by
  have he := P.tangent i (H.τ s) (H.Y s) (H.Y t)
  unfold N G;unfold Arena.slack at *
  linarith only [he,mul_nonneg P.hl (sq_nonneg ‖H.Y t-H.Y s‖)]

lemma speed_left (hs : s ∈ H.I) (h : H.τ s < H.τ t) (i : ι) (hi : H.G i t=0) :
    P.a*(H.τ t+H.τ s)/2 ≤ ⟪H.N i t,H.speed s t⟫ := by
  rw [speed,real_inner_smul_right,inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr h)]
  have he := H.tangent i t s
  rw [← neg_sub (H.Y t) (H.Y s),inner_neg_right] at he
  linarith only [hi,he,H.pin hs i]

lemma speed_right (ht : t ∈ H.I) (h : H.τ s < H.τ t) (i : ι) (hi : H.G i s=0) :
    ⟪H.N i s,H.speed s t⟫ ≤ P.a*(H.τ t+H.τ s)/2 := by
  rw [speed,real_inner_smul_right,inv_mul_eq_div,div_le_iff₀ (sub_pos.mpr h)]
  linarith only [hi,H.tangent i s t,H.pin ht i]

lemma ct : ContinuousOn H.τ H.I := H.ltau.continuousOn
lemma cb : ContinuousOn H.B H.I := H.lb.continuousOn
lemma cm (i : ι) : ContinuousOn (H.β i) H.I := (H.lm i).continuousOn
lemma cu : ContinuousOn H.U H.I := H.lu.continuousOn
lemma cw : ContinuousOn H.W H.I := H.lw.continuousOn
lemma cy : ContinuousOn H.Y H.I := H.ly.continuousOn
lemma cg (i : ι) : ContinuousOn (H.G i) H.I := by
  have ht := H.ct;have hy := H.cy;unfold G Arena.slack;fun_prop

lemma positive_time (hs : s ∈ H.J) : 0 < H.τ s := by
  have hs' := H.incl hs
  by_contra! hx
  have he := le_antisymm hx (H.range hs').1
  have hh (i : ι) : H.β i s=H.β i 0 := by
    have ha := (H.law _ H.beg _ hs' hs.1.le).active i
    change (δ-P.slack i (H.τ 0) (H.X (H.τ 0))-(H.K+P.a*P.T)*(H.τ s-H.τ 0))*
      (H.β i s-H.β i 0) ≤ 0 at ha
    rw [H.τ0,he,sub_self,mul_zero,sub_zero] at ha
    exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right ha
      (sub_pos.mpr (H.slack0 i)))) (H.rises i H.beg hs' hs.1.le)
  have hb : H.B s=H.B 0 := Finset.sum_congr rfl fun i _ => hh i
  linarith [H.pay H.beg,H.pay hs',H.τ0,hs.1]

end Trace

end PL01.Family.Interp.Billiard
