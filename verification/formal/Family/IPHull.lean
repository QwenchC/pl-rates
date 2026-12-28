import Family.IPBasis
/-! No boundedness or compactness hypothesis on the lifted data. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

section Mid
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
variable (mid : ∀ u ∈ C, ∀ v ∈ C, half u v ∈ C)

include mid in
lemma approx_interval {u v : V} (hu : u ∈ C) (hv : v ∈ C) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ x ∈ C, ‖(1-t) • u+t • v-x‖ ≤ (1/2:ℝ)^n * ‖v-u‖ := by
  induction n generalizing t with
  | zero =>
    refine ⟨u,hu,?_⟩
    rw [show (1-t) • u+t • v-u = t • (v-u) by module,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht,pow_zero]
    exact mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
  | succ n ih =>
    by_cases h : 2*t ≤ 1
    · obtain ⟨x,hx,he⟩ := ih (by positivity) h
      refine ⟨_, mid _ hu _ hx, ?_⟩
      rw [show (1-t) • u+t • v-half u x =
        (1/2:ℝ) • ((1-2*t) • u+(2*t) • v-x) by unfold half;module,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),pow_succ']
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    · obtain ⟨x,hx,he⟩ := ih (show 0 ≤ 2*t-1 by linarith) (by linarith)
      refine ⟨_, mid _ hv _ hx, ?_⟩
      rw [show (1-t) • u+t • v-half v x =
        (1/2:ℝ) • ((1-(2*t-1)) • u+(2*t-1) • v-x) by unfold half;module,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),pow_succ']
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he (by norm_num)

include mid in
lemma closed_half : Convex ℝ (closure C) := by
  have mm : ∀ u ∈ closure C, ∀ v ∈ closure C, half u v ∈ closure C := by
    intro u hu v hv
    obtain ⟨x,hx,he⟩ := mem_closure_iff_seq_limit.mp hu
    obtain ⟨y,hy,hf⟩ := mem_closure_iff_seq_limit.mp hv
    exact mem_closure_iff_seq_limit.mpr ⟨fun i => half (x i) (y i),
      fun i => mid _ (hx i) _ (hy i),
      (he.const_smul (1/2:ℝ)).add (hf.const_smul (1/2:ℝ))⟩
  intro u hu v hv s t _ ht he
  rw [show s=1-t by linarith,← closure_closure (s:=C)]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n * ‖v-u‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_const ‖v-u‖
  obtain ⟨n,hn⟩ := (hp.eventually (gt_mem_nhds hε)).exists
  obtain ⟨x,hx,h⟩ := approx_interval mm hu hv n ht (by linarith)
  exact ⟨x,hx,by rw [dist_eq_norm]; exact h.trans_lt hn⟩

end Mid

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}

lemma attain (hk : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K)
    (nn : ∀ u ∈ K, 0 ≤ energy m u) (hm : m ≤ 1/2) (x : E) :
    ∃ u ∈ K, IsMinOn (cost m x) K u := by
  have hb : BddBelow (cost m x '' K) := by
    refine ⟨0,?_⟩
    rintro _ ⟨v,hy,rfl⟩
    exact add_nonneg (nn _ hy) (by positivity)
  let r := sInf (cost m x '' K)
  have hr (v : E × ℝ) (hy : v ∈ K) : r ≤ cost m x v :=
    csInf_le hb (mem_image_of_mem _ hy)
  obtain ⟨b,_,ht,hb'⟩ := exists_seq_tendsto_sInf (hk.image (cost m x)) hb
  choose z hz he using hb'
  change Tendsto b atTop (𝓝 r) at ht
  let y (n : ℕ) := (z n).1
  have hseq : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds
      (show r < r+ε^2/16 by linarith only [sq_pos_of_pos hε])))
    refine ⟨n,?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    by_contra! hg
    have hu := hr (half (z j) (z i)) (hv (hz j) (hz i)
      (by norm_num) (by norm_num) (by norm_num))
    rw [cost_half,he,he] at hu
    change ε ≤ ‖(z i).1-(z j).1‖ at hg
    linarith only [hu,hn i hi,hn j hj,pow_le_pow_left₀ hε.le hg 2,
      mul_le_mul_of_nonneg_right hm (sq_nonneg ‖(z i).1-(z j).1‖)]
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hseq
  let h (v : E) := m/2*‖v‖^2 - ‖x-v‖^2/2
  have hf : Continuous h := by unfold h;fun_prop
  have hin : (u,r+h u) ∈ K := by
    apply hc.mem_of_tendsto (hu.prodMk_nhds (ht.add ((hf.tendsto u).comp hu)))
    filter_upwards with n
    change (y n,b n+h (y n)) ∈ K
    rw [← he]
    rw [show cost m x (z n)+h (y n)=(z n).2 by unfold cost h energy y;ring]
    exact hz n
  refine ⟨_,hin,isMinOn_iff.mpr ?_⟩
  intro v hv'
  have hh : cost m x (u,r+h u)=r := by simp only [cost,h,energy];ring
  rw [hh]
  exact hr _ hv'

omit [CompleteSpace E] in
lemma Rules.closed_nn (H : Rules a m S K) : ∀ u ∈ closure K, 0 ≤ energy m u :=
  closure_minimal (t:={u | 0 ≤ energy m u}) (fun _ h => H.nn _ h)
    (isClosed_le continuous_const (by unfold energy;fun_prop))

def Rules.model (H : Rules a m S K) (hs : S.Nonempty) (hm : m ≤ 1/2) : Lift E where
  S := closure K
  m := m
  cap := hm
  cvx := closed_half H.midpoint
  att := attain (let ⟨_s,h⟩ := hs; Set.Nonempty.closure ⟨_,H.first _ h⟩)
    isClosed_closure (closed_half H.midpoint) H.closed_nn hm
