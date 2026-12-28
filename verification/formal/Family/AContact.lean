import Family.ALimit
/-! Any interior jump must occur at a contact. -/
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


namespace Net
variable (h : Net g H b (Icc 0 b) B D)
include h

lemma traced : Traced D b := ⟨h.stop,h.lip⟩

lemma cont : ContinuousOn D (Icc 0 b) := by
  apply LipschitzOnWith.continuousOn (K:=1)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs]
  rcases le_total s t with he|he
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    exact h.lip _ hs _ ht he
  rw [abs_of_nonneg (sub_nonneg.mpr he),norm_sub_rev]
  exact h.lip _ ht _ hs he

lemma open_cont (ht : t ∈ Ioo 0 b) : ContinuousAt D t :=
  h.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)

lemma row_up (i : ι) : Monotone (fun t => B t i) := fun _ _ he => h.up he i

lemma flat (ht : t ∈ Ioo 0 b) (i : ι) (hs : H i < t^2/2+⟪g i,D t⟫) :
    ∀ᶠ r in 𝓝 t,B r i=B t i := by
  have h1 : ∀ᶠ r in 𝓝 t,H i+‖g i‖*(r-t) < t^2/2+⟪g i,D t⟫ := by
    exact (show ContinuousAt (fun r => H i+‖g i‖*(r-t)) t by fun_prop).tendsto.eventually_lt
      tendsto_const_nhds (by simpa using hs)
  have h2 : ∀ᶠ r in 𝓝 t,H i+‖g i‖*(t-r) < r^2/2+⟪g i,D r⟫ := by
    have hd := h.open_cont ht
    exact (show ContinuousAt (fun r => H i+‖g i‖*(t-r)) t by fun_prop).tendsto.eventually_lt
      (show ContinuousAt (fun r => r^2/2+⟪g i,D r⟫) t by fun_prop).tendsto (by simpa using hs)
  filter_upwards [h1,h2,Icc_mem_nhds ht.1 ht.2] with r h1 h2 hr
  rcases lt_trichotomy (B r i) (B t i) with lt|eq|gt
  · have hu : r ≤ t := le_of_not_gt (fun hl => (not_le.mpr lt) (h.up hl.le i))
    exact False.elim (not_le.mpr h2 (h.tight i _ hr _ (Ioo_subset_Icc_self ht) hu lt))
  · exact eq
  have hu : t ≤ r := le_of_not_gt (fun hl => (not_le.mpr gt) (h.up hl.le i))
  exact False.elim (not_le.mpr h1 (h.tight i _ (Ioo_subset_Icc_self ht) _ hr hu gt))

def prior (B : ℝ → ι → ℝ) (t : ℝ) (i : ι) := Function.leftLim (fun s => B s i) t
def after (B : ℝ → ι → ℝ) (t : ℝ) (i : ι) := Function.rightLim (fun s => B s i) t

lemma left (t : ℝ) : Tendsto B (𝓝[<] t) (𝓝 (prior B t)) :=
  tendsto_pi_nhds.mpr fun i => (h.row_up i).tendsto_leftLim t

lemma right (t : ℝ) : Tendsto B (𝓝[>] t) (𝓝 (after B t)) :=
  tendsto_pi_nhds.mpr fun i => (h.row_up i).tendsto_rightLim t

lemma inc (t : ℝ) : prior B t ≤ after B t :=
  fun i => (h.row_up i).leftLim_le_rightLim le_rfl

lemma contact (ht : t ∈ Ioo 0 b) (i : ι) (h' : prior B t i < after B t i) :
    t^2/2+⟪g i,D t⟫=H i := by
  rcases (h.wall _ (Ioo_subset_Icc_self ht) i).eq_or_lt with e|e
  · exact e.symm
  have hf := (h.flat ht i e).mono (fun _ he => he.symm)
  have e1 : prior B t i=B t i := tendsto_nhds_unique (tendsto_pi_nhds.mp (h.left t) i)
    (tendsto_const_nhds.congr' (hf.filter_mono nhdsWithin_le_nhds))
  have e2 : after B t i=B t i := tendsto_nhds_unique (tendsto_pi_nhds.mp (h.right t) i)
    (tendsto_const_nhds.congr' (hf.filter_mono nhdsWithin_le_nhds))
  exact (h'.ne (e1.trans e2.symm)).elim

end Net
