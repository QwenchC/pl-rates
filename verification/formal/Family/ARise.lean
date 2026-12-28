import Family.AJump
/-! Local one-sided order and constancy on open intervals. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

omit [CompleteSpace E]
open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ} {B : ℝ → ι → ℝ}
variable {T : Set ℝ} {D : ℝ → E} {H : ι → ℝ} {ε : ℝ}


lemma advance {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (hi : ∀ x ∈ Ico a b, ∀ᶠ y in 𝓝[>] x, f x ≤ f y) : f a ≤ f b := by
  let C := {t ∈ Icc a b | f a ≤ f t}
  have hk : IsCompact C := (isCompact_Icc (a:=a) (b:=b)).of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hc)
    (fun _ ht => ht.1)
  obtain ⟨x,hx,he⟩ := hk.exists_isMaxOn ⟨a,⟨le_rfl,hab⟩,le_rfl⟩ continuousOn_id
  rcases hx.1.2.eq_or_lt with rfl|hl
  · exact hx.2
  obtain ⟨y,hy,hy'⟩ := ((hi x ⟨hx.1.1,hl⟩).and
    (show ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x b from Ioo_mem_nhdsGT hl)).exists
  exact ((not_le.mpr hy'.1) (he (show y ∈ C from
    ⟨⟨hx.1.1.trans hy'.1.le,hy'.2.le⟩,hx.2.trans hy⟩))).elim

lemma no_change {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (hu : f a ≤ f b) (hi : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝 x, f y=f x) : f a=f b := by
  rcases hu.eq_or_lt with he|he
  · exact he
  obtain ⟨z,hz,hz'⟩ := exists_between he
  let C := {t ∈ Icc a b | f t=z}
  have hk : IsCompact C := (isCompact_Icc (a:=a) (b:=b)).of_isClosed_subset (isClosed_Icc.isClosed_eq hc continuousOn_const)
    (fun _ ht => ht.1)
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn
    (show C.Nonempty from intermediate_value_Icc hab hc (show z ∈ Icc (f a) (f b) from
      ⟨hz.le,hz'.le⟩)) continuousOn_id
  have ha : a < x := hx.1.1.lt_of_ne (by rintro rfl;exact hz.ne hx.2)
  have hb : x < b := hx.1.2.lt_of_ne (by rintro rfl;exact hz'.ne hx.2.symm)
  obtain ⟨y,hy,hy'⟩ := (((hi x ⟨ha,hb⟩).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x b from Ioo_mem_nhdsGT hb)).exists
  exact ((not_le.mpr hy'.1) (hm (show y ∈ C from
    ⟨⟨ha.le.trans hy'.1.le,hy'.2.le⟩,hy.trans hx.2⟩))).elim



namespace Net
variable (h : Net g H b (Icc 0 b) B D)
include h

lemma higher (ht : t ∈ Ioo 0 b) :
    ∀ᶠ r in 𝓝[>] t, ‖center g (B t)‖ ≤ ‖center g (B r)‖ := by
  let x := center g (B t)
  have ht' : ∀ᶠ r in 𝓝 t, ∀ i, B r i = B t i ∨ ⟪g i,x⟫=t*scale x := by
    apply eventually_all.mpr
    intro i
    by_cases he : ⟪g i,x⟫=t*scale x
    · exact Eventually.of_forall fun _ => .inr he
    exact (h.inactive ht i he).mono fun _ e => .inl e
  filter_upwards [ht'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hrt
  have he : 0 ≤ ⟪center g (B r)-center g (B t),x⟫ := by
    rw [center,center,←Finset.sum_sub_distrib,sum_inner]
    apply Finset.sum_nonneg
    intro i _
    rw [←sub_smul,real_inner_smul_left]
    rcases hr i with hi|hi
    · rw [hi,sub_self,zero_mul]
    rw [hi]
    exact mul_nonneg (sub_nonneg.mpr (h.up (le_of_lt hrt) i))
      (mul_nonneg ht.1.le (scale_pos _).le)
  change 0 ≤ ⟪center g (B r)-x,x⟫ at he
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at he
  change ‖x‖ ≤ _
  nlinarith only [he,real_inner_le_norm (center g (B r)) x,norm_nonneg (center g (B r)),norm_nonneg x]

lemma stationary (hs : 0 < s) (ht : t < b) (hst : s < t)
    (i : ι) (he : ∀ r ∈ Ioo s t, ⟪g i,center g (B r)⟫ ≠ r*scale (center g (B r))) :
    B s i=B t i := by
  apply no_change (f:=fun t => B t i) _ hst.le (h.up hst.le i)
  · intro r hr
    exact h.inactive ⟨hs.trans hr.1,hr.2.trans ht⟩ i (he _ hr)
  intro r hr
  exact ((continuousAt_pi.mp (h.continuous ⟨hs.trans_le hr.1,hr.2.trans_lt ht⟩)) i).continuousWithinAt
end Net

def vector (g : ι → E) (B : ℝ → ι → ℝ) (s : ℝ) := center g (B s)
def clock (U : ℝ → E) (t : ℝ) := t*scale (U t)

theorem Net.law (h : Net g H b (Icc 0 b) B D) (ha : 0 < a) (hc : c < b) :
    Law g (vector g B) (clock (vector g B)) a c := by
  have hu : ContinuousOn (vector g B) (Icc a c) := by
    intro t ht
    exact ((center_cont g).continuousAt.comp (h.continuous
      ⟨ha.trans_le ht.1,ht.2.trans_lt hc⟩)).continuousWithinAt
  refine ⟨hu,by unfold clock scale;fun_prop,?_,?_,?_⟩
  · intro s hs t ht hst
    have hi : ‖vector g B s‖ ≤ ‖vector g B t‖ := by
      apply advance (hu.norm.mono (Icc_subset_Icc hs.1 ht.2)) hst
      intro x hx
      exact h.higher ⟨(ha.trans_le hs.1).trans_le hx.1,hx.2.trans_le ht.2 |>.trans hc⟩
    exact mul_le_mul hst (sqrt_le_sqrt (add_le_add_right
      (pow_le_pow_left₀ (norm_nonneg _) hi 2) _)) (scale_pos _).le
        (ha.le.trans ht.1)
  · intro t ht;exact mul_pos (ha.trans ht.1) (scale_pos _)
  · intro s t hs hst ht I he
    rw [vector,vector,center,center,←Finset.sum_sub_distrib]
    apply sum_mem
    intro i _
    by_cases hi : i ∈ I
    · rw [←sub_smul]
      exact (space g I).smul_mem _ (subset_span (Set.mem_image_of_mem g hi))
    have heq : B s i=B t i := by
      apply h.stationary (ha.trans_le hs) (ht.trans_lt hc) hst
      intro r hr hit
      have hi' : i ∈ tag g (vector g B) (clock (vector g B)) r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
      rw [he r hr] at hi'
      exact hi hi'
    rw [heq,sub_self];exact zero_mem _
