import Family.WEnd
/-! Moving the arc parameters continuously by bracketing the root. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
/-- A continuous family of parameters staying on one side of the removable
    singularity, or entirely in the convex chart. -/
structure Track (K : ℝ → Param) (S : Set ℝ) : Prop where
  ca : ContinuousOn (fun h => (K h).a) S
  cm : ContinuousOn (fun h => (K h).m) S
  side : (∀ h ∈ S, (K h).m=0) ∨ (∀ h ∈ S, (K h).m≠0)

namespace Track
variable {K : ℝ → Param} {S T : Set ℝ} {Z V : ℝ → ℝ} (D : Track K S)
include D

lemma mono (hs : T ⊆ S) : Track K T := by
  refine ⟨D.ca.mono hs,D.cm.mono hs,D.side.imp ?_ ?_⟩ <;> exact fun ht h hh => ht h (hs hh)

lemma cb : ContinuousOn (fun h => (K h).b) S :=
  (D.ca.add D.cm).div D.ca fun h _ => (K h).ha.ne'

lemma cn : ContinuousOn (fun h => (K h).n) S :=
  continuousOn_const.sub D.cm

lemma ca_angle (hz : ContinuousOn Z S) (hv : ContinuousOn V S) :
    ContinuousOn (fun h => angle (K h) (Z h) (V h)) S := by
  have hk : ContinuousOn (fun h => (K h).K) S := D.cb.sqrt
  have he (h : ℝ) (_ : h∈S) : (K h).K≠0 := (K h).Kpos.ne'
  exact (continuous_arctan.comp_continuousOn hz).add (hk.mul
    ((continuous_arctan.comp_continuousOn (hv.div hk he)).sub
      (continuous_arctan.comp_continuousOn (hz.div hk he))))

lemma ct (hz : ContinuousOn Z S) (hv : ContinuousOn V S) :
    ContinuousOn (fun h => target (K h) (Z h) (V h)) S :=
  (hv.add (D.cm.mul hz)).div D.cn fun h _ => (K h).npos.ne'

lemma equation (hz : ContinuousOn Z S) (v : ℝ) :
    ContinuousOn (fun h => PL01.Family.F (K h) (Z h) v) S := by
  rcases D.side with hm|hm
  · have hj : Continuous J := by unfold J;fun_prop (disch:=intros;positivity)
    have hx := ((continuousOn_const (c:=J v)).sub (hj.comp_continuousOn hz)).div
      (continuousOn_const.mul D.ca) (fun h _ => (mul_pos zero_lt_two (K h).ha).ne')
    apply (hx.sub (((continuousOn_const (c:=v)).add hz).div_const (1+v^2))).congr
    intro h hh
    simp only [PL01.Family.F,ite_eq_left (hm h hh)]; rfl
  have ha := D.ca_angle hz (continuousOn_const (c:=v))
  have ht := D.ct hz (continuousOn_const (c:=v))
  apply ((ha.sub (continuous_arctan.comp_continuousOn ht)).div D.cm hm).congr
  intro h hh
  simp only [PL01.Family.F,ite_eq_right (hm h hh)]; rfl

lemma root_path (hz : ContinuousOn Z S) (hz0 : ∀ h∈S,0≤Z h) :
    ContinuousOn (fun h => root (K h) (Z h)) S := by
  intro h hh
  apply tendsto_order.mpr
  constructor
  · intro v hv
    rcases le_or_gt v 0 with h0|h0
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact h0.trans_lt (root_pos _ (hz0 k hk))
    have ht := (D.equation hz v h hh).eventually_lt continuousWithinAt_const
      (F_left (K h) (hz0 h hh) h0 hv)
    filter_upwards [self_mem_nhdsWithin,ht] with k hk he
    exact lt_root_of_F _ (hz0 k hk) he
  intro v hv
  have ht := continuousWithinAt_const.eventually_lt (D.equation hz v h hh)
    (F_right (K h) (hz0 h hh) hv)
  filter_upwards [self_mem_nhdsWithin,ht] with k hk he
  exact root_lt_of_F _ (hz0 k hk) ((root_pos _ (hz0 h hh)).trans hv) he

end Track
end Relative
end PL01.Family
