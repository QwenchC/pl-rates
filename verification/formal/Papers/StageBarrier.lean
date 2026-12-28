import Papers.Stage
/-! For a smallest parameter the scalar barrier is nonincreasing.
Equality forces the controlling normal, even when the walls are dependent. -/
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
variable {A B : E × ℝ}
open scoped Classical
variable {Λ : Finset (E × ℝ)}

namespace Stage
variable {H : Trace P δ} (G : H.Stage a b Λ)
include G

lemma control (hA : A ∈ Λ) (hs : s ∈ Ioo a b) (J : H.Jet s)
    (hm : ∀ B ∈ Λ, H.D A ≤ H.D B) (hc : 0 < H.σ s → H.center s ∈ Λ) :
    deriv (H.Z A.1) s ≤ 0 ∧
    (deriv (H.Z A.1) s=0 → 0 < H.σ s ∧ (H.center s).1=A.1 ∧ H.D (H.center s)=H.D A) := by
  rcases J.sum_nn.eq_or_lt with hp|hp
  · have hh := J.falling G.balance (G.move s hs) hp.symm A.1
    exact ⟨hh.le,fun he => (hh.ne he).elim⟩
  have hd := hm _ (hc hp)
  have hg := mul_nonpos_of_nonneg_of_nonpos P.hl (G.good _ hA _ J.mem)
  have hn := sq_nonneg ‖A.1-(H.center s).1‖
  rw [J.compare G.balance (G.move s hs) hp A]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le,?_⟩
  intro he
  have hh := (mul_eq_zero.mp he).resolve_right hp.ne'
  have he' : ‖A.1-(H.center s).1‖^2=0 := by linarith
  exact ⟨hp,(sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he'))).symm,by linarith⟩

variable [FiniteDimensional ℝ E]
lemma anti (hA : A ∈ Λ) (hm : ∀ B ∈ Λ, H.D A ≤ H.D B) :
    AntitoneOn (H.Z A.1) (Icc a b) := by
  apply ((H.LZ A.1).sub G.lo G.hi).decrease
  filter_upwards [G.covers,H.jets] with s hc hj hs
  exact (G.control hA hs (hj (G.toMoving.open_in hs)) hm (hc hs)).1

lemma middle (hA : A ∈ Λ) (hm : ∀ B ∈ Λ, H.D A ≤ H.D B)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (he : H.Z A.1 u=0) (hf : H.Z A.1 v=0) :
    H.Holds A u v := by
  have hi := G.anti hA hm
  filter_upwards [G.covers,H.jets,ae_level (H.Z A.1)] with s hc hj hg hs
  have hs' : s ∈ Ioo a b := Ioo_subset_Ioo hu.1 hv.2 hs
  have hs'' := Ioo_subset_Icc_self hs'
  have h0 : H.Z A.1 s=0 := le_antisymm
    ((hi hu hs'' hs.1.le).trans_eq he) (hf.ge.trans (hi hs'' hv hs.2.le))
  have J := hj (G.toMoving.open_in hs')
  exact (G.control hA hs' J hm (hc hs')).2
    (hg h0 _ (J.dZ G.balance (G.move s hs') A.1).differentiableAt.hasDerivAt)

lemma split (hne : Λ.Nonempty) : ∃ A ∈ Λ, ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
    H.Stage a u (Λ.erase A) ∧ H.Moving u v ∧ H.Holds A u v ∧ H.Stage v b (Λ.erase A) := by
  obtain ⟨A,hA,hm⟩ := Λ.exists_min_image H.D hne
  let C := {s ∈ Icc a b | H.Z A.1 s=0}
  have hk : IsCompact C := isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq
    ((H.LZ A.1).cont.mono G.toMoving.inside) continuousOn_const) (fun _ h => h.1)
  by_cases h : C.Nonempty
  · obtain ⟨u,hu,hu'⟩ := hk.exists_isMinOn h continuousOn_id
    obtain ⟨v,hv,hv'⟩ := hk.exists_isMaxOn h continuousOn_id
    have hle : u ≤ v := hu' hv
    refine ⟨A,hA,u,v,hu.1.1,hle,hv.1.2,G.drop _ le_rfl hu.1.2 hu.1.1 ?_,
      G.toMoving.part hu.1.1 hv.1.2 hle,G.middle hA hm hu.1 hv.1 hu.2 hv.2,
      G.drop _ hv.1.1 le_rfl hv.1.2 ?_⟩
    · exact fun s hs he => hs.2.not_ge (hu' (show s ∈ C from
        ⟨⟨hs.1.le,hs.2.le.trans hu.1.2⟩,he⟩))
    exact fun s hs he => hs.1.not_ge (hv' (show s ∈ C from
      ⟨⟨hv.1.1.trans hs.1.le,hs.2.le⟩,he⟩))
  refine ⟨A,hA,a,a,le_rfl,le_rfl,G.ord,G.drop _ le_rfl G.ord le_rfl ?_,
    G.toMoving.part le_rfl G.ord le_rfl,?_,G.drop _ le_rfl le_rfl G.ord ?_⟩
  · simp
  · unfold Holds;simp
  exact fun s hs he => h ⟨s,Ioo_subset_Icc_self hs,he⟩

end Stage

end Trace

end PL01.Family.Interp.Billiard
