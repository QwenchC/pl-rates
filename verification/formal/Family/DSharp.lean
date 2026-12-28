import Family.DPower
/-! The exact power test for smooth convex PL functions. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Radial
open Interp Interp.PairTest intervalIntegral
variable {p t u r c T S a : ℝ} {g w x y z : E}

variable {F : Smooth E} {u : E × ℝ} {α : ℝ}

def epi (F : Smooth E) := {v : E × ℝ | F.f v.1 ≤ v.2}

lemma touch (hl : Strong F 0) (x : E) : Support (epi F) 0 (x,F.f x) (F.g x) := by
  intro v hv
  simpa only [zero_div,zero_smul,zero_mul,add_zero] using
    (hl x v.1).trans (show F.f v.1 ≤ v.2 from hv)

lemma only_slope (h : u ∈ epi F) (hs : Support (epi F) 0 u g) :
    u.2=F.f u.1 ∧ g=F.g u.1 := by
  have hi := hs (u.1,F.f u.1) (le_refl (F.f u.1))
  simp only [sub_self,inner_zero_right,add_zero] at hi
  refine ⟨le_antisymm hi h,?_⟩
  have he := upper_quad F u.1 (u.1+(g-F.g u.1))
  rw [show u.1+(g-F.g u.1)-(u.1-F.g u.1)=g by abel] at he
  have hh := hs (u.1+(g-F.g u.1),F.f (u.1+(g-F.g u.1))) (le_refl (F.f (u.1+(g-F.g u.1))))
  simp only [zero_smul,add_zero,add_sub_cancel_left,inner_sub_right,
    real_inner_self_eq_norm_sq] at hh
  have h0 : ‖g-F.g u.1‖^2 ≤ 0 := by
    rw [norm_sub_sq_real]
    linarith only [hh,he,show F.f u.1 ≤ u.2 from h]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [h0]))

lemma graph (hl : Strong F 0) (hpl : PL F p) (hn : IsGLB (range F.f) 0) :
    Body p (epi F) := by
  refine ⟨isClosed_le (F.cont_f.comp continuous_fst) continuous_snd,?_,
    fun u hu => le_trans (hn.1 (mem_range_self u.1)) hu,?_⟩
  · intro v hv u hu s t hs ht he
    let x := s • v.1+t • u.1
    have h1 := touch hl x v hv
    have h2 := touch hl x u hu
    simp only [zero_smul,add_zero,inner_sub_right] at h1 h2
    have hh : s*⟪F.g x,v.1⟫+t*⟪F.g x,u.1⟫ = ⟪F.g x,x⟫ := by
      rw [←real_inner_smul_right,←real_inner_smul_right,←inner_add_right]
    change F.f x ≤ s*v.2+t*u.2
    linarith only [mul_le_mul_of_nonneg_left h1 hs,mul_le_mul_of_nonneg_left h2 ht,
      congrArg (F.f x*·) he,congrArg (⟪F.g x,x⟫*·) he,hh]
  intro v hv g hg
  obtain ⟨hf,hg⟩ := only_slope hv hg
  rw [hf,hg]
  exact hpl _

lemma as_normal (hn : IsGLB (range F.f) 0) :
    Foot (epi F) x z ↔ Normal F.f x z := by
  have hi (v : E) : (v,0) ∈ epi F ↔ F.f v=0 :=
    ⟨fun h => le_antisymm h (hn.1 (mem_range_self v)),fun h => h.le⟩
  simp only [Foot,Normal,hi]

theorem smooth_power (hp : 0 < p) (hp' : p < 1) (hc : Critical p c)
    (hl : Strong F 0) (hpl : PL F p) (hn : IsGLB (range F.f) 0)
    (h : extent p c/c ≤ α) : Preserves p α (epi F) := by
  apply retain hp (zero_lt_one.trans (index_gt_one hp' hc)) h (graph hl hpl hn)
  intro v hv g hg z hz
  obtain ⟨hf,hg⟩ := only_slope hv hg
  rw [hf,hg]
  exact smooth_bound hp hp' hc hl hpl hn ((as_normal hn).mp hz)

theorem smooth_iff (hp : 0 < p) (hp' : p < 1) (hc : Critical p c) (hα : 1 ≤ α) :
    (∀ F : Smooth Plane, Strong F 0 → PL F p → IsGLB (range F.f) 0 →
      Preserves p α (epi F)) ↔ extent p c/c ≤ α := by
  refine ⟨fun h => ?_,fun h _ hl hpl hn => smooth_power hp hp' hc hl hpl hn h⟩
  obtain ⟨F,z,hl,hpl,hn,hz,hf,ht⟩ := smooth_example hp hp' hc
  have hu : ((0:Plane),1/(2*p)) ∈ epi F := hf.le
  have hg := touch hl 0
  rw [hf] at hg
  exact necessary hp (zero_lt_one.trans (index_gt_one hp' hc)) hα hu ((as_normal hn).mpr hz)
    hg ht (h F hl hpl hn)

theorem unit_power (hl : Strong F 0) (hpl : PL F 1) (hn : IsGLB (range F.f) 0)
    (hα : 1 ≤ α) : Preserves 1 α (epi F) := by
  apply retain zero_lt_one zero_lt_one hα (graph hl hpl hn)
  intro v hv g hg z hz
  obtain ⟨hf,hg⟩ := only_slope hv hg
  rw [hf,hg]
  have h : UnitCase.Valid F := ⟨hpl,fun x => hn.1 (mem_range_self _)⟩
  have hi := ((as_normal hn).mp hz).2 _ (h.eqs v.1).2
  rw [show v.1-F.g v.1-z=v.1-z-F.g v.1 by abel,inner_sub_right,
      real_inner_self_eq_norm_sq,real_inner_comm (F.g v.1) _] at hi
  unfold Bound
  linarith only [hi,mul_nonneg (norm_nonneg (v.1-z))
    (sqrt_nonneg (‖F.g v.1‖^2-2*1*F.f v.1))]
