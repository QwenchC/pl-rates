import Family.AFace
/-! Motion along active walls in a monotone clock. -/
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

def tag (g : ι → E) (U : ℝ → E) (Z : ℝ → ℝ) (s : ℝ) :=
  Finset.univ.filter (fun i => ⟪g i,U s⟫=Z s)

lemma hit_iff : Hit g I (U s) (Z s) ↔ I ⊆ tag g U Z s := by
  simp [Hit,tag,Finset.subset_iff]

lemma tagged (g : ι → E) (U : ℝ → E) (Z : ℝ → ℝ) (s : ℝ) :
    Hit g (tag g U Z s) (U s) (Z s) := hit_iff.mpr (Finset.Subset.refl _)

structure Law (g : ι → E) (U : ℝ → E) (Z : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ContinuousOn U (Icc a b)
  clock : ContinuousOn Z (Icc a b)
  up : MonotoneOn Z (Icc a b)
  pos : ∀ t ∈ Ioo a b, 0 < Z t
  tang : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ I,
    (∀ r ∈ Ioo s t, tag g U Z r=I) → U t-U s ∈ space g I

namespace Law
variable (h : Law g U Z a b)
include h

lemma sub (hs : a ≤ s) (ht : t ≤ b) : Law g U Z s t where
  cont := h.cont.mono (Icc_subset_Icc hs ht)
  clock := h.clock.mono (Icc_subset_Icc hs ht)
  up := h.up.mono (Icc_subset_Icc hs ht)
  pos := fun _ hu => h.pos _ (Ioo_subset_Ioo hs ht hu)
  tang x y hx e hy := h.tang x y (hs.trans hx) e (hy.trans ht)

lemma closed (I : Finset ι) :
    IsCompact {t ∈ Icc a b | Hit g I (U t) (Z t)} := by
  have eq : {t ∈ Icc a b | Hit g I (U t) (Z t)} =
      Icc a b ∩ ⋂ i ∈ I, {t | t ∈ Icc a b ∧ ⟪g i,U t⟫ = Z t} := by
    ext s
    simp only [Set.mem_ofPred_eq,Hit,mem_inter_iff,mem_iInter]
    aesop
  rw [eq]
  refine isCompact_Icc.inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun _ => ?_)
  exact isClosed_Icc.isClosed_eq (continuousOn_const.inner h.cont) h.clock

end Law



variable {R : Finset (Finset ι)}
def Present (g : ι → E) (U : ℝ → E) (Z : ℝ → ℝ) (R : Finset (Finset ι)) (a b : ℝ) :=
  ∀ t ∈ Ioo a b, tag g U Z t ∈ R

structure Peak (g : ι → E) (U : ℝ → E) (Z : ℝ → ℝ) (I : Finset ι) (a b : ℝ) : Prop where
  member : ∃ t ∈ Ioo a b, tag g U Z t=I
  high : ∀ t ∈ Ioo a b, ‖normal g (tag g U Z t)‖ ≤ ‖normal g I‖
  exact_tag : ∀ s ∈ Ioo a b, Hit g I (U s) (Z s) → tag g U Z s=I

lemma Law.choose_peak (h : Law g U Z a b) (hp : Present g U Z R a b) (hab : a < b) :
    ∃ I ∈ R, Peak g U Z I a b := by
  let F := R.filter (fun I => ∃ t ∈ Ioo a b, tag g U Z t=I)
  have mem (t : ℝ) (ht : t ∈ Ioo a b) : tag g U Z t ∈ F :=
    Finset.mem_filter.mpr ⟨hp t ht,t,ht,rfl⟩
  obtain ⟨s,hs⟩ := exists_between hab
  obtain ⟨J,hJ,hm⟩ := F.exists_max_image (fun I => ‖normal g I‖) ⟨_,mem s hs⟩
  let L := F.filter (fun I => ‖normal g J‖ ≤ ‖normal g I‖)
  obtain ⟨I,hI,he⟩ := L.exists_max_image Finset.card
    ⟨J,Finset.mem_filter.mpr ⟨hJ,le_rfl⟩⟩
  obtain ⟨hf,hi⟩ := Finset.mem_filter.mp hI
  obtain ⟨hr,hj⟩ := Finset.mem_filter.mp hf
  refine ⟨I,hr,hj,fun t ht => (hm _ (mem t ht)).trans hi,?_⟩
  intro t ht hu
  have v := hit_iff.mp hu
  exact (Finset.eq_of_subset_of_card_le v (he _ (Finset.mem_filter.mpr
    ⟨mem t ht,hi.trans ((tagged g U Z t).extend (h.pos _ ht) v)⟩))).symm

def Piece (g : ι → E) (U : ℝ → E) (Z : ℝ → ℝ) (a b : ℝ) :=
  ∃ I : Finset ι, ∃ w : E, ⟪w,normal g I⟫=0 ∧
    ∀ t ∈ Icc a b, U t=w+Z t • normal g I

def Chain (P : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → Prop
  | 0,x,y => x=y
  | k+1,x,y => x=y ∨ ∃ u v, x ≤ u ∧ u ≤ v ∧ v ≤ y ∧
      Chain P k x u ∧ P u v ∧ Chain P k v y

lemma Chain.refl (P : ℝ → ℝ → Prop) (n : ℕ) (x : ℝ) : Chain P n x x := by
  cases n with
  | zero => rfl
  | succ => exact .inl rfl

lemma Peak.slope (H : Peak g U Z I a b) (h : Law g U Z a b) :
    Hit g I (normal g I) 1 := by
  obtain ⟨t,ht,rfl⟩ := H.member
  exact (tagged g U Z _).normalized (h.pos _ ht)

lemma Law.middle (h : Law g U Z a b) (H : Peak g U Z I a b)
    (hs : a ≤ s) (ht : t ≤ b) (hst : s ≤ t)
    (he : ∀ u ∈ Icc s t, Hit g I (U u) (Z u)) :
    Piece g U Z s t ∧ ‖U t-U s‖=(Z t-Z s)*‖normal g I‖ := by
  have hi := he s (left_mem_Icc.mpr hst)
  have hn := H.slope h
  have hu := normal_mem g I
  have diff (u : ℝ) (hk : u ∈ Icc s t) :
      U u-U s=(Z u-Z s) • normal g I := by
    apply hi.difference (he u hk) hn hu
    rcases hk.1.eq_or_lt with rfl|hlt
    · rw [sub_self];exact zero_mem _
    apply h.tang s u hs hlt (hk.2.trans ht)
    intro r hr
    exact H.exact_tag r ⟨hs.trans_lt hr.1,hr.2.trans_le (hk.2.trans ht)⟩
      (he r ⟨hr.1.le,hr.2.le.trans hk.2⟩)
  constructor
  · refine ⟨I,U s-Z s • normal g I,?_,?_⟩
    · rw [inner_sub_left,real_inner_smul_left,real_inner_comm (normal g I) (U s),hi.inner hn hu]
      ring
    intro u hk
    rw [sub_eq_iff_eq_add.mp (diff u hk),sub_smul];abel
  · have hz := h.up (show s ∈ Icc a b from ⟨hs,hst.trans ht⟩) ⟨hs.trans hst,ht⟩ hst
    rw [diff t (right_mem_Icc.mpr hst),norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz)]
