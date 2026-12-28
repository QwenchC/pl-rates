import Family.DBody
/-! Closed epigraph completion retains every supporting-slope inequality. -/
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

variable {K : Set (E × ℝ)} {u : E × ℝ} {d : ℝ}

def upwards (K : Set (E × ℝ)) : Set (E × ℝ) :=
  {u | ∃ s, (u.1,s) ∈ K ∧ s ≤ u.2}

omit [CompleteSpace E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
lemma subset_up : K ⊆ upwards K := fun v hv => ⟨v.2,hv,le_rfl⟩

omit [CompleteSpace E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
lemma up_up : upwards (upwards K)=upwards K := by
  refine Subset.antisymm ?_ subset_up
  rintro u ⟨s,⟨t,h,e⟩,l⟩
  exact ⟨t,h,le_trans e l⟩

omit [CompleteSpace E] in
lemma up_closed (B : Body a K) : IsClosed (upwards K) := by
  apply isSeqClosed_iff_isClosed.mp
  intro x v hx ht
  choose s h hs using (show ∀ n, ∃ t, ((x n).1,t) ∈ K ∧ t ≤ (x n).2 from hx)
  have he : ∀ᶠ n in atTop, s n ∈ Icc (0:ℝ) (v.2+1) := by
    filter_upwards [ht.snd_nhds.eventually (gt_mem_nhds (show v.2<v.2+1 by linarith))]
      with n hn
    exact ⟨B.nn _ (h n), (hs n).trans (le_of_lt hn)⟩
  obtain ⟨y,_,φ,hφ,hy⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  have h' := ht.comp hφ.tendsto_atTop
  exact ⟨y,B.closed.mem_of_tendsto (h'.fst_nhds.prodMk_nhds hy) (Eventually.of_forall
    (fun n => h (φ n))),le_of_tendsto_of_tendsto hy h'.snd_nhds
    (Eventually.of_forall (fun n => hs (φ n)))⟩

omit [CompleteSpace E] in
lemma up_body (B : Body a K) : Body a (upwards K) := by
  refine ⟨up_closed B,?_,?_,?_⟩
  · rintro u ⟨s,h,e⟩ v ⟨t,k,l⟩ b c hb hc hbc
    exact ⟨b*s+c*t, B.cvx h k hb hc hbc,
      add_le_add (mul_le_mul_of_nonneg_left e hb) (mul_le_mul_of_nonneg_left l hc)⟩
  · rintro u ⟨s,h,e⟩
    exact le_trans (B.nn _ h) e
  rintro u ⟨s,h,e⟩ g hg
  have he := hg _ (subset_up h)
  simp only [sub_self,inner_zero_right,add_zero] at he
  have hh : u ∈ K := by rw [le_antisymm e he] at h;exact h
  exact B.slope u hh g (fun v hv => hg v (subset_up hv))

omit [CompleteSpace E] in
lemma up_support (h : Support K 0 u g) : Support (upwards K) 0 u g := by
  rintro v ⟨s,hs,hl⟩
  exact le_trans (h (v.1,s) hs) hl

omit [CompleteSpace E] in
lemma up_foot (B : Body a K) (h : Foot K x z) : Foot (upwards K) x z := by
  refine ⟨subset_up h.1,?_⟩
  rintro v ⟨s,hs,hl⟩
  have he : s=0 := le_antisymm hl (B.nn _ hs)
  rw [he] at hs
  exact h.2 v hs

lemma completed (ha : 0 < a) {S : Set (Site E)} (hs : S.Nonempty)
    (H : Rules a 0 S K) : Body a (closure K) := by
  have hm : (0:ℝ) ≤ 1/2 := by norm_num
  let M := H.model hs hm
  refine ⟨isClosed_closure,closed_half H.midpoint,?_,?_⟩
  · simpa only [energy,zero_div,zero_mul,sub_zero] using H.closed_nn
  intro v hv g hg
  obtain ⟨hh,he⟩ := M.hit (u:=v) (v.1+g) hv (by rw [add_sub_cancel_left];exact hg)
  have hi := H.global_pl hs hm ha (v.1+g)
  change 2*(a/(1+a))*M.value _ ≤ ‖M.grad _‖^2 at hi
  rw [he,hh,add_sub_cancel_left] at hi
  change 2*(a/(1+a))*cost 0 (v.1+g) v ≤ _ at hi
  simp only [cost,energy,zero_div,zero_mul,sub_zero,add_sub_cancel_left] at hi
  field_simp at hi
  linarith only [hi]
