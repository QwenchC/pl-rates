import Papers.Jet
/-! The multiplier differential is supported on actual contacts. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)
namespace Jet
variable {H : Trace P δ} (J : H.Jet s)
include J

lemma support {i : ι} (hi : 0 < H.wt s i) : H.G i s=0 := by
  let f := fun t => δ-P.slack i (H.τ s) (H.Y s)-(H.K+P.a*P.T)*(H.τ t-H.τ s)
  have hd : DifferentiableAt ℝ f s :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul
      (J.tau.differentiableAt.sub (differentiableAt_const _)))
  have hh := slope_sign (hd.hasDerivAt.mul ((J.mass i).sub_const (H.β i s)))
    (hasDerivAt_const s 0) (by simp) (J.next.mono fun t ht =>
      (H.law _ J.mem _ ht.1 ht.2.le).active i)
  simp only [sub_self,mul_zero,zero_add,f,sub_zero] at hh
  have he := nonpos_of_mul_nonpos_left hh hi
  exact le_antisymm (H.pin J.mem i) (sub_nonneg.mpr (sub_nonpos.mp he))

lemma proj (z : E) :
    ⟪deriv H.U s,z⟫ ≤ ∑ i, ⟪H.N i s,z⟫*H.wt s i := by
  let f := fun (i : ι) t => (⟪H.N i s,z⟫+P.l*(H.τ t-H.τ s)*‖z‖)
  have hf (i : ι) : DifferentiableAt ℝ (f i) s := by
    have := J.tau.differentiableAt
    unfold f;fun_prop
  have hg (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
      HasDerivAt (fun t => f i t*(H.β i t-H.β i s)) (⟪H.N i s,z⟫*H.wt s i) s := by
    convert (hf i).hasDerivAt.mul ((J.mass i).sub_const (H.β i s)) using 1 <;> try rfl
    simp [f]
  have hd := (J.price.sub_const (H.U s)).inner ℝ (hasDerivAt_const s z)
  have he := slope_sign hd (HasDerivAt.fun_sum hg) (by simp)
    (J.next.mono fun t ht => (H.law _ J.mem _ ht.1 ht.2.le).drift z)
  simpa using he

lemma exact_proj (z : E) : ⟪deriv H.U s,z⟫ = ∑ i, ⟪H.N i s,z⟫*H.wt s i := by
  have h := J.proj (-z)
  simp only [inner_neg_right,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] at h
  exact le_antisymm (J.proj z) h

lemma force : deriv H.U s=∑ i,H.wt s i • H.N i s := by
  apply ext_inner_right ℝ
  intro z
  rw [J.exact_proj,sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left,mul_comm]

lemma momentum : HasDerivAt H.U (∑ i,H.wt s i • H.N i s) s := J.force ▸ J.price

lemma chain (h : H.Balanced) : deriv H.W s=P.a*H.τ s*H.σ s := by
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := h s J.h
  have hh : HasDerivAt (fun t => Billiard.profit (H.U t)) (deriv H.W s) s := J.profit
  apply le_antisymm
  · rw [hy.diff J.price hh,J.exact_proj,σ,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rcases (J.nn i).eq_or_lt with h|h
    · rw [← h,mul_zero,mul_zero]
    exact mul_le_mul_of_nonneg_right (hy' _ (J.support h)) h.le
  rw [hx.diff J.price hh,J.exact_proj,σ,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases (J.nn i).eq_or_lt with h|h
  · rw [← h,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hx' _ (J.support h)) h.le

end Jet

end Trace

end PL01.Family.Interp.Billiard
