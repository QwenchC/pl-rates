import Papers.Transverse
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Angular
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {ξ δ c : ℝ}

variable {f : ℝ → ℝ} {S : Set ℝ}

lemma amplitude_varies (H : Valid p ℓ)
    (hf : ContinuousOn f S) (hn : ∀ x∈S, 0≤f x) :
    ContinuousOn (fun x => amplitude p ℓ x (f x)) S := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : ContinuousOn (fun y => travel y (f y) x (f x)) S := by unfold travel;fun_prop
  have g : travel x (f x) x (f x)<ε := by simpa [travel]
  have h' := (h x hx).eventually_lt (tendsto_const_nhds (x:=ε)) g
  filter_upwards [self_mem_nhdsWithin,h'] with y hy ht
  rw [Real.dist_eq]
  exact (amplitude_lip H (hn y hy) (hn x hx)).trans_lt ht

variable (H : Interior p ℓ) (hf : ContinuousOn f S)
  (he : ∀ x∈S, f x∈Ico 0 1) (hx : ∀ x∈S, 1≤x)
include H hf he hx

lemma lag_varies : ContinuousOn (fun x => delay p ℓ (f x) x) S :=
  (continuousOn_id.mul hf).div (amplitude_varies H.valid hf fun x h => (he x h).1)
    (fun x h => (positive_amp H (he x h).1 (he x h).2 (hx x h)).ne')

lemma offset_varies : ContinuousOn (fun x => offset p ℓ (f x) x) S := by
  have ha := lag_varies H hf he hx
  exact ((continuousOn_id.sub ha).div (continuousOn_const.sub ha)
    (fun x h => (delay_shift H (he x h).1 (he x h).2 (hx x h)).gap.ne')).sub continuousOn_const

lemma track : Track (fun x => familyAt H (f x) x) S := by
  have hb := (continuousOn_const (c:=1)).sub (lag_varies H hf he hx)
  have hs (x : ℝ) (h : x∈S) :
      (familyAt H (f x) x).m=(1-delay p ℓ (f x) x)*(param H).m := by
    have ha := delay_shift H (he x h).1 (he x h).2 (hx x h)
    rw [familyAt_eq H ha,ha.scaled_m H]
  refine ⟨?_,(hb.mul continuousOn_const).congr hs,?_⟩
  · apply (hb.mul (continuousOn_const (c:=(param H).a))).congr
    intro x h
    have ha := delay_shift H (he x h).1 (he x h).2 (hx x h)
    simp only [familyAt_eq H ha,ha.scaled_a H];rfl
  by_cases hm : (param H).m=0
  · exact .inl fun x h => by rw [hs x h,hm,mul_zero]
  exact .inr fun x h => by
    rw [hs x h]
    exact mul_ne_zero (delay_shift H (he x h).1 (he x h).2 (hx x h)).gap.ne' hm

end Relative.Angular
end PL01.Family
