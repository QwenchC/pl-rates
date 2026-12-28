import Family.ReturnPair
/-! Uniform support on all future arcs, including the accumulation point. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Choice

variable (κ : Param) (D : Axes E) {i j : ℕ} {u : E × ℝ}

local notation "C" => (zig κ)
local notation "r" => (rho κ (starZ κ))
local notation "Sg" => (Pattern.chain (zig κ) D)

def forwardSlope := 1-κ.seqC*starZ κ

lemma forward_lt : forwardSlope κ < κ.seqC-starZ κ := by
  unfold forwardSlope
  linarith only [mul_pos (sub_pos.mpr κ.cgt) (add_pos zero_lt_one (star_spec κ).1)]

lemma minimum_forward (hu : u ∈ (Sg).block (i+1)) :
    δ κ D i u.1 ≤ 0 ∨
      κ.seqB*δ κ D i u.1^2 ≤ (forwardSlope κ)^2*gain κ D i u := by
  obtain ⟨t,ht,hx,hy⟩ := onChart κ D hu
  let F := (C).basis D (i+1)
  let w := r^(i+1)
  let P := ξ κ F w t
  let U := υ κ F w t
  change X κ D (i+1) u.1= -U at hx
  change Y κ D (i+1) u.1= -P at hy
  have hw : 0 < w := pow_pos (C).rpos (i+1)
  have hb : curv κ w*P^2 ≤ 2*(U-starZ κ*P) := fBend κ F hw ht
  have hg : gain κ D i u=2*(k κ κ.d*mag κ i)*(U-starZ κ*P) := by
    have h := gainChange κ D i u
    rw [samePlane κ D hu,hx,hy] at h
    linarith only [h]
  have hd : δ κ D i u.1=P-κ.seqC*U := by rw [δStep,hx,hy];ring
  have h1 : κ.seqB ≤ k κ κ.d*mag κ i*curv κ w := by
    rw [← B_alt κ hw]
    change k κ κ.d*mag κ (i+1)*curv κ w ≤ _
    rw [magSucc,mul_left_comm (k κ _)]
    apply mul_le_mul_of_nonneg_right _ (curv_pos κ hw).le
    exact mul_le_of_le_one_left (scalePos κ i).le (C).rlt.le
  have h2 : κ.seqB*P^2 ≤ gain κ D i u := by
    rw [hg]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg P),
      mul_le_mul_of_nonneg_left hb (scalePos κ i).le]
  have h3 : starZ κ*P ≤ U := by
    linarith only [hb,mul_nonneg (curv_pos κ hw).le (sq_nonneg P)]
  rw [hd]
  exact future_bound κ h2 h3

lemma aheadSigns (hu : u ∈ (Sg).block j) (h : i ≤ j) :
    X κ D i u.1 ≤ 0 ∧ Y κ D i u.1 ≤ 0 := by
  induction h using Nat.decreasingInduction with
  | self =>
    have h0 := arcLengths κ D hu
    exact ⟨h0.1,h0.2.1⟩
  | of_succ a h ih =>
    rw [(exchange κ D a u.1).1,(exchange κ D a u.1).2] at ih
    exact ⟨(le_add_of_nonneg_right (magPos κ (a+1)).le).trans ih.2,
      (le_add_of_nonneg_right (mul_pos κ.dpos (magPos κ a)).le).trans ih.1⟩

lemma aheadBound (hu : u ∈ (Sg).block j) (h : i ≤ j) (hd : 0 < δ κ D i u.1) :
    κ.seqB*δ κ D i u.1^2 ≤ (forwardSlope κ)^2*gain κ D i u := by
  generalize he : j-i=b
  induction b using Nat.strong_induction_on generalizing i with
  | h b ih =>
    rcases (show j=i ∨ j=i+1 ∨ i+2 ≤ j by omega) with h1|h1|h1
    · subst j
      exact False.elim (hd.not_ge (δArc κ D hu))
    · subst j
      exact (minimum_forward κ D hu).resolve_left hd.not_ge
    have hδ := δMono κ D i u.1
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hδ 2) κ.seqBpos.le)
    exact (ih (j-(i+2)) (by omega) h1 (hd.trans_le hδ) rfl).trans
      (mul_le_mul_of_nonneg_left (heightOrder κ D (by omega : i ≤ i+2) h1 hu) (sq_nonneg _))

lemma futureClosed (i : ℕ) (hu : u ∈ (Sg).K) (hw : u.2 < r^i) :
    X κ D i u.1 ≤ 0 ∧ (δ κ D i u.1 ≤ 0 ∨
      κ.seqB*δ κ D i u.1^2 ≤ (forwardSlope κ)^2*gain κ D i u) := by
  let S : Set (E × ℝ) := {v | r^i ≤ v.2 ∨
    (X κ D i v.1 ≤ 0 ∧ (δ κ D i v.1 ≤ 0 ∨
      κ.seqB*δ κ D i v.1^2 ≤ (forwardSlope κ)^2*gain κ D i v))}
  have hc : Continuous (X κ D i) := by unfold X;fun_prop
  have he : Continuous (δ κ D i) := by unfold δ deficit Y;fun_prop
  have hg : Continuous (gain κ D i) :=
    continuous_const.mul ((score_cont _ _).sub continuous_const)
  have hs : IsClosed S :=
    (isClosed_le continuous_const continuous_snd).union
      ((isClosed_le (hc.comp continuous_fst) continuous_const).inter
      ((isClosed_le (he.comp continuous_fst) continuous_const).union
        (isClosed_le (continuous_const.mul ((he.comp continuous_fst).pow 2))
          (continuous_const.mul hg))))
  have hr : (Sg).raw ⊆ S := by
    intro v hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    rcases lt_or_ge j i with h|h
    · exact Or.inl (pastRaw κ D hj h).2
    refine Or.inr ⟨(aheadSigns κ D hj h).1,?_⟩
    exact or_iff_not_imp_left.mpr (fun hn => aheadBound κ D hj h (lt_of_not_ge hn))
  have hu' := closure_minimal hr hs hu
  exact Or.resolve_left hu' hw.not_ge

lemma generators (i : ℕ) (hu : u ∈ (Sg).K) :
    (0 < X κ D i u.1 → κ.m*X κ D i u.1^2 < gain κ D i u) ∧
    (0 < δ κ D i u.1 →
      κ.seqB*δ κ D i u.1^2 < (κ.seqC-starZ κ)^2*gain κ D i u) := by
  rcases le_or_gt (r^i) u.2 with hw|hw
  · refine ⟨(pastXY κ D i hu hw).2,?_⟩
    obtain ⟨j,hj,_⟩ := (Sg).pos_block hu ((pow_pos (C).rpos i).trans_le hw)
    rcases lt_or_ge j i with h|h
    · exact pastStrict κ D hj h
    intro hd
    exact False.elim (hd.not_ge (by
      unfold δ deficit
      exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans κ.cgt.le)
        (aheadSigns κ D hj h).2).trans
        ((mul_nonneg (star_spec κ).1.le (pastAlign κ D i hu hw).1).trans
          (pastAlign κ D i hu hw).2))))
  obtain ⟨hx,hf⟩ := futureClosed κ D i hu hw
  refine ⟨fun h => False.elim (h.not_ge hx),fun hd => ?_⟩
  have hh := hf.resolve_left hd.not_ge
  have h0 := mul_pos κ.seqBpos (pow_pos hd 2)
  have h1 : 0 < gain κ D i u := pos_of_mul_pos_right (h0.trans_le hh) (sq_nonneg _)
  exact hh.trans_lt (mul_lt_mul_of_pos_right
    ((sq_lt_sq₀ (sub_pos.mpr (cz' κ)).le (widthPos κ).le).mpr (forward_lt κ)) h1)

#print axioms generators
end Choice
end PL01.Family
