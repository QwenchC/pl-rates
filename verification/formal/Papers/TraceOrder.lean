import Papers.LipschitzFTC
import Papers.JetMotion
/-! Initial rest regime and the moving interval. -/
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

lemma Lτ : Regular H.τ 0 H.S := ⟨_,H.ltau⟩
lemma LY : Regular H.Y 0 H.S := ⟨_,H.ly⟩
lemma LU : Regular H.U 0 H.S := ⟨_,H.lu⟩
lemma LW : Regular H.W 0 H.S := ⟨_,H.lw⟩
lemma LB : Regular H.B 0 H.S := ⟨_,H.lb⟩
lemma LR : Regular H.R 0 H.S := by
  refine ⟨⟨H.K,H.hn⟩,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro s hs t ht;rw [Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans (lipschitzOnWith_iff_norm_sub_le.mp H.lu hs ht)
lemma wn (s : ℝ) : 0 ≤ H.W s := le_max_right _ _

lemma wpos : 0 < H.W s ↔ 1 < H.R s := by
  unfold W profit R;grind
lemma link (hw : 0 < H.W s) : H.W s=H.R s-1 := max_eq_left (sub_nonneg.mpr ((H.wpos).mp hw).le)
lemma rpos (hw : 0 < H.W s) : 0 < H.R s := zero_lt_one.trans (H.wpos.mp hw)
lemma normV (hw : 0 < H.W s) : ‖H.V s‖=1 := dir_norm (norm_pos_iff.mp (H.rpos hw))
lemma vel (hw : 0 < H.W s) : H.U s=H.R s • H.V s :=
  (smul_inv_smul₀ (H.rpos hw).ne' _).symm
lemma radius (hw : 0 < H.W s) : ⟪H.U s,H.V s⟫=H.R s := by
  conv_lhs => lhs;rw [H.vel hw]
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,H.normV hw];ring

lemma Jet.dR {H : Trace P δ} (J : H.Jet s) (h : H.Balanced) (hw : 0 < H.W s) :
    HasDerivAt H.R (P.a*H.τ s*H.σ s) s := by
  have he := J.profit
  rw [J.chain h] at he
  have hh := he.add_const 1
  apply hh.congr_of_eventuallyEq
  filter_upwards [(H.at_open H.cw J.h).eventually (lt_mem_nhds hw)] with t ht
  exact (sub_add_cancel (H.R t) 1).symm.trans (by rw [H.link ht])

variable [FiniteDimensional ℝ E]
lemma monotone (h : H.Balanced) : MonotoneOn H.W H.I := by
  apply H.LW.increase
  filter_upwards [H.jets] with s hs h'
  rw [(hs h').chain h]
  exact mul_nonneg (mul_pos (P.hl.trans_lt P.ha) (H.positive_time h')).le (hs h').sum_nn

lemma initial (h : H.Balanced) : ∃ a ∈ H.I,
    (∀ s ∈ Ioo 0 a, H.W s=0) ∧ (∀ s ∈ Ioo a H.S, 0 < H.W s) := by
  by_cases hh : 0 < H.W 0
  · refine ⟨0,H.beg,fun s hs => (not_lt_of_ge hs.1.le hs.2).elim,?_⟩
    intro s hs;exact hh.trans_le (H.monotone h H.beg (H.incl hs) hs.1.le)
  have hz : H.W 0=0 := le_antisymm (le_of_not_gt hh) (H.wn _)
  let A := {s ∈ H.I | H.W s=0}
  have hk : IsCompact A := (show IsCompact H.I from isCompact_Icc).of_isClosed_subset
    (isClosed_Icc.isClosed_eq H.cw continuousOn_const) (fun _ hh => hh.1)
  obtain ⟨a,ha,hm⟩ := hk.exists_isMaxOn ⟨0,H.beg,hz⟩ continuousOn_id
  refine ⟨a,ha.1,?_,?_⟩
  · intro s hs
    exact le_antisymm ((H.monotone h ⟨hs.1.le,hs.2.le.trans ha.1.2⟩ ha.1 hs.2.le).trans_eq ha.2)
      (H.wn s)
  intro s hs
  have hs' : s ∈ H.I := ⟨ha.1.1.trans hs.1.le,hs.2.le⟩
  exact (H.wn _).lt_of_ne fun he => hs.1.not_ge (hm (show s ∈ A from ⟨hs',he.symm⟩))

lemma still (h : H.Balanced) (ha : a ∈ H.I) (hz : ∀ s ∈ Ioo 0 a, H.W s=0) :
    H.B 0=H.B a := by
  apply (H.LB.sub le_rfl ha.2).constant ha.1
  filter_upwards [H.jets,ae_level H.W] with s hs he hm
  have hi : s ∈ H.J := ⟨hm.1,hm.2.trans_le ha.2⟩
  have hj := hs hi
  have hu := he (hz s hm) _ hj.profit
  rw [hj.chain h] at hu
  have hn := (mul_eq_zero.mp hu).resolve_left (mul_pos (P.hl.trans_lt P.ha) (H.positive_time hi)).ne'
  rw [← hn];exact hj.total

end Trace

end PL01.Family.Interp.Billiard
