import Papers.SecantEnds
/-! Sharp one-sided bounds persist across a whole filled atom. -/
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

def Prior (s : ℝ) (z : E) :=
  ∀ i, H.G i s=0 → P.a*H.τ s ≤ ⟪H.N i s,z⟫
def Post (s : ℝ) (z : E) :=
  ∀ i, H.G i s=0 → ⟪H.N i s,z⟫ ≤ P.a*H.τ s

lemma flat_bound (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) (he : H.τ s=H.τ t)
    (z : E) : ⟪H.U t-H.U s,z⟫ ≤ ∑ i, ⟪H.N i s,z⟫*(H.β i t-H.β i s) := by
  have h := (H.law s hs t ht hst).drift z
  change ⟪H.U t-H.U s,z⟫ ≤ ∑ i, (⟪H.N i s,z⟫+P.l*(H.τ t-H.τ s)*‖z‖)*
    (H.β i t-H.β i s) at h
  simpa only [he,sub_self,mul_zero,zero_mul,add_zero] using h

lemma flat_cost (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) (he : H.τ s=H.τ t)
    (z : E) :
    gain (H.U t) z-gain (H.U s) z = ∑ i, ⟪H.N i s,z⟫*(H.β i t-H.β i s) := by
  rw [gain,gain,sub_sub_sub_cancel_right,← inner_sub_left]
  apply le_antisymm (H.flat_bound hs ht hst he z)
  have h := H.flat_bound hs ht hst he (-z)
  simp only [inner_neg_right,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] at h
  exact h

lemma flat_active (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) (he : H.τ s=H.τ t)
    (i : ι) (hi : H.β i s < H.β i t) : H.G i s=0 := by
  have h : (δ-P.slack i (H.τ s) (H.Y s)-(H.K+P.a*P.T)*(H.τ t-H.τ s))*
      (H.β i t-H.β i s) ≤ 0 := (H.law _ hs _ ht hst).active i
  rw [← he,sub_self,mul_zero,sub_zero] at h
  exact le_antisymm (H.pin hs i)
    (sub_nonneg.mpr (sub_nonpos.mp (nonpos_of_mul_nonpos_left h (sub_pos.mpr hi))))

def toll (s t : ℝ) := P.a*H.τ s*(H.B t-H.B s)

lemma flat_prior (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) (he : H.τ s=H.τ t)
    (hz : H.Prior s z) : H.toll s t ≤ gain (H.U t) z-gain (H.U s) z := by
  rw [H.flat_cost hs ht hst he,toll,B,B,amount,amount,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum;intro i _
  rcases (H.rises i hs ht hst).eq_or_lt with h|h
  · change _*(H.β i t-H.β i s) ≤ _
    rw [h,sub_self,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hz _ (H.flat_active hs ht hst he i h)) (sub_pos.mpr h).le

lemma flat_post (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) (he : H.τ s=H.τ t)
    (hz : H.Post t z) : gain (H.U t) z-gain (H.U s) z ≤ H.toll s t := by
  rw [H.flat_cost hs ht hst he,toll,B,B,amount,amount,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum;intro i _
  rcases (H.rises i hs ht hst).eq_or_lt with h|h
  · change _ ≤ _*(H.β i t-H.β i s)
    rw [h,sub_self,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ (sub_pos.mpr h).le
  have hi := H.flat_active hs ht hst he i h
  unfold G Y at hi;rw [he] at hi
  unfold N Y;rw [he];exact hz i hi


end Trace

end PL01.Family.Interp.Billiard
