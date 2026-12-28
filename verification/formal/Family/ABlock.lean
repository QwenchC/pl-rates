import Family.AGap
/-! A finite binary partition and a bound on its chord speeds. -/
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
variable {R : Finset (Finset ι)}

def Cap (g : ι → E) (U : ℝ → E) (Z : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ M : ℝ, (∀ t ∈ Ioo a b, ‖normal g (tag g U Z t)‖ ≤ M) →
     ‖U b-U a‖ ≤ (Z b-Z a)*M

lemma Present.erase (hp : Present g U Z R a b) (hs : a ≤ s) (ht : t ≤ b)
    (he : ∀ t' ∈ Ioo s t, tag g U Z t' ≠ I) :
    Present g U Z (R.erase I) s t :=
  fun w hw => Finset.mem_erase.mpr ⟨he w hw,hp w (Ioo_subset_Ioo hs ht hw)⟩

lemma Peak.block (H : Peak g U Z I a b) (h : Law g U Z a b)
    (hl : ∀ u v, a ≤ u → u < v → v ≤ b → (∀ w ∈ Ioo u v, tag g U Z w ≠ I) →
      Cap g U Z u v) :
    ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ (∀ w ∈ Ioo a s, tag g U Z w ≠ I) ∧
      (∀ w ∈ Ioo t b, tag g U Z w ≠ I) ∧ (∀ w ∈ Icc s t, Hit g I (U w) (Z w)) := by
  let C := {v ∈ Icc a b | Hit g I (U v) (Z v)}
  have hc : IsCompact C := h.closed I
  have hn : C.Nonempty := by
    obtain ⟨v,hv,hi⟩ := H.member
    exact ⟨v,Ioo_subset_Icc_self hv,hi ▸ tagged g U Z v⟩
  obtain ⟨s,hs,hs'⟩ := hc.exists_isMinOn hn continuousOn_id
  obtain ⟨t,ht,ht'⟩ := hc.exists_isMaxOn hn continuousOn_id
  refine ⟨s,t,hs.1.1,hs' ht,ht.1.2,?_,?_,H.gap h ?_ hs.1 ht.1 hs.2 ht.2⟩
  · intro w hw he
    exact (not_le.mpr hw.2) (hs' (show w ∈ C from
      ⟨⟨hw.1.le,hw.2.le.trans hs.1.2⟩,he ▸ tagged g U Z w⟩))
  · intro w hw he
    exact (not_le.mpr hw.1) (ht' (show w ∈ C from
      ⟨⟨ht.1.1.trans hw.1.le,hw.2.le⟩,he ▸ tagged g U Z w⟩))
  · intro u v ha huv hb he
    exact hl u v ha huv hb he _ (fun w hw => H.high w (Ioo_subset_Ioo ha hb hw))

lemma Law.finite (n : ℕ) (h : Law g U Z a b) (hp : Present g U Z R a b)
    (hn : R.card ≤ n) (hab : a ≤ b) :
    Chain (Piece g U Z) n a b ∧ Cap g U Z a b := by
  induction n generalizing a b R with
  | zero =>
    rcases hab.eq_or_lt with rfl|hlt
    · exact ⟨.refl _ _ _, fun M _ => by simp⟩
    obtain ⟨I,hi,_⟩ := h.choose_peak hp hlt
    exact absurd (Finset.card_pos.mpr ⟨_,hi⟩) (not_lt.mpr hn)
  | succ n ih =>
    rcases hab.eq_or_lt with rfl|hlt
    · exact ⟨.refl _ _ _, fun M _ => by simp⟩
    obtain ⟨I,hi,H⟩ := h.choose_peak hp hlt
    have bound (u v : ℝ) (ha : a ≤ u) (huv : u ≤ v) (hb : v ≤ b)
        (he : ∀ w ∈ Ioo u v, tag g U Z w ≠ I) :
        Chain (Piece g U Z) n u v ∧ Cap g U Z u v :=
      ih (h.sub ha hb) (hp.erase ha hb he)
        (by rw [Finset.card_erase_of_mem hi];omega) huv
    obtain ⟨s,t,ha,hst,hb,hs,ht,he⟩ := H.block h
      (fun u v ha huv hb he => (bound u v ha huv.le hb he).2)
    have hsb := hst.trans hb
    have hat := ha.trans hst
    obtain ⟨cp,ep⟩ := h.middle H ha hb hst he
    obtain ⟨cl,el⟩ := bound a s le_rfl ha hsb hs
    obtain ⟨cr,er⟩ := bound t b hat hb le_rfl ht
    refine ⟨.inr ⟨s,t,ha,hst,hb,cl,cp,cr⟩,?_⟩
    intro M hm
    obtain ⟨w,hw,hw'⟩ := H.member
    have hM : ‖normal g I‖ ≤ M := hw' ▸ hm w hw
    have hs' := el M (fun w hw => hm w (Ioo_subset_Ioo le_rfl hsb hw))
    have ht' := er M (fun w hw => hm w (Ioo_subset_Ioo hat le_rfl hw))
    have hm' := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr
      (h.up (show s ∈ Icc a b from ⟨ha,hsb⟩) ⟨hat,hb⟩ hst))
    linarith only [hs',ht',ep,hm',norm_sub_le_norm_sub_add_norm_sub (U b) (U s) (U a),
      norm_sub_le_norm_sub_add_norm_sub (U b) (U t) (U s)]

theorem Law.pieces (h : Law g U Z a b) (hab : a ≤ b) :
    Chain (Piece g U Z) (2^Fintype.card ι) a b := by
  exact (h.finite _ (R:=Finset.univ) (fun _ _ => Finset.mem_univ _)
    (by simp) hab).1
