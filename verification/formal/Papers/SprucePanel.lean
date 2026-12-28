import Papers.SpruceWindow
import Papers.SpruceSmooth
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}
variable {a b c : ℝ} {f g : ℝ → ℝ}

def partI (a b : ℝ) := Icc a b ∩ Ioo (0:ℝ) 1

lemma close_eq (hab : a<b) (hx : x∈Icc a b) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : Set.EqOn f g (Ioo a b)) : f x=g x := by
  have hh := mem_closure_iff_frequently.mp ((closure_Ioo hab.ne).symm ▸ hx :
    x∈closure (Ioo a b))
  by_contra h
  have ht := (hf.sub hg).eventually_ne (sub_ne_zero.mpr h)
  obtain ⟨y,hy,hc⟩ := (hh.and_eventually ht).exists
  exact hc (sub_eq_zero.mpr (he hy))

structure Panel (a b : ℝ) (F : ℝ → Chart) (g : ℝ → ℝ) : Prop where
  left : 0≤a
  length : a<b
  right : b≤1
  data : ∀ t∈partI a b,SmoothData F t
  root : ∀ t∈partI a b,(F t).Root
  coord : ∀ t∈partI a b,(F t).a=odds t
  matchQ : ∀ t∈partI a b,objective t=(F t).Q
  matchG : ∀ t∈partI a b,decay t=g t
  read : ∀ t∈partI a b,(F t).decay=g t
  analytic : ∀ t∈partI a b,AnalyticAt ℝ g t
  pos : ∀ t∈partI a b,0<g t
  down : ∀ t∈partI a b,deriv g t<0

namespace Panel
variable (L : Panel a b F g)
include L
lemma interior (hu : t∈Ioo a b) : t∈partI a b :=
  ⟨Ioo_subset_Icc_self hu,L.left.trans_lt hu.1,hu.2.trans_le L.right⟩
lemma open_deriv (hu : t∈Ioo a b) : HasDerivAt (fun p => (F p).Q) (-g t) t := by
  have ht := L.interior hu
  rw [← L.read t ht]
  apply Chart.policy_deriv (L.data t ht).regular _ _ ht.2.2
  · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx using L.root x (L.interior hx)
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx using L.coord x (L.interior hx)
lemma deriv_at (hu : t∈partI a b) : HasDerivAt (fun p => (F p).Q) (-g t) t := by
  have h := (L.data t hu).value
  have he : Set.EqOn (deriv (fun p => (F p).Q)) (-g) (Ioo a b) :=
    fun _ hx => (L.open_deriv hx).deriv
  have hr := close_eq L.length hu.1 h.deriv.continuousAt (L.analytic t hu).neg.continuousAt he
  change deriv (fun u => (F u).Q) t = -g t at hr
  rw [← hr];exact h.differentiableAt.hasDerivAt
lemma inner (hu : t∈Ioo a b) : AnalyticAt ℝ objective t := by
  apply (L.data _ (L.interior hu)).value.congr
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx using (L.matchQ x (L.interior hx)).symm
lemma rate_match (hu : t∈Ioo a b) : decay =ᶠ[𝓝 t] g := by
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx using L.matchG x (L.interior hx)
end Panel

end PL01.Family.TwoQuery.Slate
