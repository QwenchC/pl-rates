import Papers.MeanFaces
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
namespace Prepared
variable (F : Prepared M)
include F

lemma iz : idx M.star=0 := F.zero _ F.star
lemma zero_slack (hp : p∈M.points J) (hi : idx p=0) (hq : q∈M.ordinary L) :
    0≤ slack p q := by
  refine closure_minimal (t:={s | 0≤ slack p s}) ?_
    (isClosed_le continuous_const (by unfold slack;fun_prop)) hq
  rintro _ ⟨j,hj,rfl⟩
  have h : 0< idx (M.label j) := by rw [label_idx];exact_mod_cast hj.1
  have he := extend_edge M F.source (M.subset _ hp)
    (q:=M.label j) (J:=L) (subset_closure ⟨_,hj,rfl⟩)
  have hn := F.ν
  have hu := F.cl_nn (M.subset _ hp)
  have ht := nonneg_of_mul_nonneg_right ((show
      0≤M.ν*idx (M.label j)*(idx (M.label j)-idx p)^2 by positivity).trans he)
    (by positivity : 0<(1+idx p)*(1+idx (M.label j)))
  rw [excess,hi,sub_zero] at ht
  have ha : 0≤aux (M.label j) := mul_nonneg h.le (F.rows j hj.1).2.2
  exact nonneg_of_mul_nonneg_right ((show
    0≤(1+idx (M.label j))*idx (M.label j)*aux (M.label j) by positivity).trans
      (sub_nonneg.mp ht)) h

lemma zero_same (hp : p∈M.points J) (hi : idx p=0) (he : slack p M.star=0) :
    radius p=radius M.star := by
  rcases hp with h|h
  · exact F.contact _ h he
  have ht := F.zero_slack (J:=J) (Or.inl F.star) F.iz h
  unfold slack at ht he
  rw [hi] at ht
  rw [F.iz] at he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith only [he,ht,sq_nonneg (radius p-radius M.star)]))

lemma at_zero (hJ : 0≤J) (hp : p∈closedConvexHull ℝ (M.points J)) (hi : idx p≤0)
    (hm : objective 0 p≤objective 0 M.star) :
    M.target 0≤M.gain p := by
  have hS := F.compact_labels hJ
  have hs : ∀ r∈M.points J,0≤ idx r := fun _ hr => F.cl_nn (M.subset J hr)
  have h₀ := expose hS idx_aff hs hp (hi.antisymm (idx_aff.support hs hp))
  have hk : IsCompact (M.points J ∩ {p | idx p=0}) := hS.inter_right (isClosed_eq idx_cont continuous_const)
  have hw : ∀ r∈M.points J ∩ {p | idx p=0},0≤ slack r M.star :=
    fun _ hr => F.zero_slack hr.1 hr.2 F.cluster
  have he : slack p M.star=0 := by
    have ho := objective_gap p M.star
    rw [F.iz] at ho
    exact le_antisymm (by linarith only [ho,hm,sq_nonneg (radius p-radius M.star)])
      ((slack_aff M.star).support hw h₀)
  rw [← F.iz]
  apply common_radius (expose hk (slack_aff M.star) hw h₀ he)
  intro r hr
  exact ⟨(show idx r=0 from hr.1.2).trans F.iz.symm,
    F.zero_same hr.1.1 hr.1.2 hr.2,F.cl_goal (M.subset J hr.1.1)⟩

end Prepared

end PL01.Family.Coin.Noise.Mean
