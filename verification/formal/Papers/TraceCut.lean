import Papers.TraceSandwich
import Papers.LedgerLine
/-! Canonical affine filling between the first and last points at a fixed time. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
namespace Trace
variable (H : Trace P δ)

structure Cut (s : ℝ) where
  a : ℝ
  b : ℝ
  ha : a ∈ H.I
  hb : b ∈ H.I
  left : H.τ a=H.τ s
  right : H.τ b=H.τ s
  least : ∀ r ∈ H.I, H.τ r=H.τ s → a ≤ r
  most : ∀ r ∈ H.I, H.τ r=H.τ s → r ≤ b

lemma exists_cut (hs : s ∈ H.I) : Nonempty (H.Cut s) := by
  let A := {t ∈ H.I | H.τ t=H.τ s}
  have hk : IsCompact A := (show IsCompact H.I from isCompact_Icc).of_isClosed_subset
    (isClosed_Icc.isClosed_eq H.ct continuousOn_const) (fun _ h => h.1)
  have hn : s ∈ A := ⟨hs,rfl⟩
  obtain ⟨a,ha,ha'⟩ := hk.exists_isMinOn ⟨s,hn⟩ continuousOn_id
  obtain ⟨b,hb,hb'⟩ := hk.exists_isMaxOn ⟨s,hn⟩ continuousOn_id
  exact ⟨⟨a,b,ha.1,hb.1,ha.2,hb.2,fun _ h e => ha' (show _ ∈ A from ⟨h,e⟩),
    fun _ h e => hb' (show _ ∈ A from ⟨h,e⟩)⟩⟩

namespace Cut
variable {H : Trace P δ} (C : H.Cut s)
def r := (s-C.a)/(C.b-C.a)
def entry := line C.r (H.e C.a) (H.e C.b)
lemma same : H.τ C.a=H.τ C.b := C.left.trans C.right.symm
lemma ord : C.a ≤ C.b := C.least _ C.hb C.right
lemma rate (hs : s ∈ H.I) : C.r ∈ Icc (0:ℝ) 1 := by
  have ha := C.least _ hs rfl
  have hb := C.most _ hs rfl
  have hp := sub_nonneg.mpr C.ord
  refine ⟨div_nonneg (sub_nonneg.mpr ha) hp,?_⟩
  rcases hp.eq_or_lt with he|he
  · unfold r;rw [← he,div_zero];norm_num
  exact (div_le_one he).mpr (by linarith)

lemma time : C.entry.1=H.τ s := C.left

lemma clock (hs : s ∈ H.I) : stamp C.entry=s := by
  rw [entry,stamp_line _ (show (H.e C.a).1=(H.e C.b).1 from C.same),H.clock _ C.ha,H.clock _ C.hb]
  rcases C.ord.eq_or_lt with he|he
  · have hs' : s=C.b := by linarith [C.least _ hs rfl,C.most _ hs rfl]
    rw [he];linarith
  unfold r
  field_simp;ring

lemma pair (D : H.Cut t) (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) :
    Step P H.X δ H.K C.entry D.entry := by
  have hu := C.rate hs;have hv := D.rate ht
  unfold entry
  rcases (H.increasing hs ht hst).eq_or_lt with he|he
  · have h1 : C.a=D.a := le_antisymm
      (C.least _ D.ha (D.left.trans he.symm)) (D.least _ C.ha (C.left.trans he))
    have h2 : C.b=D.b := le_antisymm
      (D.most _ C.hb (C.right.trans he)) (C.most _ D.hb (D.right.trans he.symm))
    rw [← h1,← h2]
    apply (H.law _ C.ha _ C.hb C.ord).sectional C.same
    unfold r
    rw [← h1,← h2]
    exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr C.ord)
  have h : C.b ≤ D.a := by
    by_contra! h
    have hi := H.increasing D.ha C.hb h.le
    rw [D.left,C.right] at hi;exact he.not_ge hi
  have left (w : ℝ) (hw : w ∈ H.I) (hle : C.b ≤ w) :
      Step P H.X δ H.K C.entry (H.e w) := by
    simpa only [entry,line_same] using
      (H.law _ C.ha _ hw (C.ord.trans hle)).mix (H.law _ C.hb _ hw hle) C.same rfl hu
  simpa only [entry,line_same] using
    (left _ D.ha h).mix (left _ D.hb (h.trans D.ord)) rfl D.same hv
end Cut

open scoped Classical
def straight (s : ℝ) : Entry E ι :=
  if hs : s ∈ H.I then (H.exists_cut hs).some.entry else H.e s
lemma straight_at (hs : s ∈ H.I) : H.straight s=(H.exists_cut hs).some.entry := by
  simp only [straight,dite_eq_left hs]
lemma straight_time (s : ℝ) : (H.straight s).1=H.τ s := by
  unfold straight;split
  · exact Cut.time _
  rfl
def sew : Trace P δ :=
  { H with
    e := H.straight
    left := (H.straight_time 0).trans H.τ0
    right := (H.straight_time _).trans H.τT
    clock := fun _ hs => by rw [H.straight_at hs];exact Cut.clock _ hs
    law := fun _ hs _ ht h => by rw [H.straight_at hs,H.straight_at ht];exact Cut.pair _ _ hs ht h }

end Trace

end PL01.Family.Interp.Billiard
