import Papers.MeanCompact
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}

lemma slack_aff (q : Label) : Aff (fun p => slack p q) := by
  refine ⟨by unfold slack;fun_prop,?_⟩
  intro r s a b hab
  have hl : height (a • r+b • s)=a*height r+b*height s := rfl
  have hp : price (a • r+b • s)=a*price r+b*price s := rfl
  unfold slack
  rw [hl,hp,rad_aff.mix _ _ _ _ hab]
  linear_combination ((1+idx q)*height q+price q+radius q^2)*hab

lemma excess_aff (q : Label) : Aff (fun p => excess p q) := by
  refine ⟨by unfold excess slack;fun_prop,?_⟩
  intro r s a b hab
  unfold excess
  rw [(slack_aff q).mix _ _ _ _ hab,idx_aff.mix _ _ _ _ hab]
  linear_combination (1+idx q)*idx q*aux q*hab

lemma objective_gap (p q : Label) :
    objective (idx q) p-objective (idx q) q=slack p q+(radius p-radius q)^2/2 := by
  unfold objective slack
  ring

lemma common_radius (hp : p∈closedConvexHull ℝ B)
    (h : ∀ r∈B,idx r=idx q ∧ radius r=radius q ∧ M.target (idx r)≤M.gain r) :
    M.target (idx q)≤M.gain p := by
  let g (r : Label) := price r+β*(2*radius q*radius r-radius q^2)+M.α*idx r-M.target (idx q)
  have hg : Aff g := by
    refine ⟨by unfold g;fun_prop,?_⟩
    intro r s a b hab
    have ht : price (a • r+b • s)=a*price r+b*price s := rfl
    unfold g
    rw [ht,idx_aff.mix _ _ _ _ hab,rad_aff.mix _ _ _ _ hab]
    linear_combination (M.target (idx q)+β*radius q^2)*hab
  have he : 0≤g p := by
    apply hg.support _ hp
    intro r hr
    obtain ⟨hi,hu,hh⟩ := h r hr
    rw [hi,Menu.gain,hu] at hh
    unfold g
    rw [hu,hi]
    rw [hi] at hh
    linarith only [hh]
  unfold g at he
  unfold Menu.gain
  linarith only [he,mul_nonneg bp.le (sq_nonneg (radius p-radius q))]

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
namespace Prepared
variable (F : Prepared M)
include F

lemma edge (hp : p∈M.points J) (hq : q∈M.ordinary J) :
    Edge M.ν p q := extend_edge M F.source (M.subset _ hp) hq

lemma nonneg (hp : p∈M.points J) (hq : q∈M.ordinary J) (hu : 0≤ idx q) :
    0≤excess p q := by
  have hi := F.cl_nn (M.subset J hp)
  have hn := F.ν
  exact nonneg_of_mul_nonneg_right ((show 0≤M.ν*idx q*(idx q-idx p)^2 by positivity).trans
    (F.edge hp hq)) (by positivity)

lemma ordinary_pos (hp : p∈M.points J) (hi : 0< idx p) : p∈M.ordinary J := by
  rcases hp with h|h
  · exact False.elim (hi.ne' (F.zero p h))
  exact h

lemma same (hp : p∈M.points J) (hq : q∈M.ordinary J) (hu : 0< idx q)
    (he : excess p q=0) : idx p=idx q ∧ radius p=radius q := by
  have h := F.edge hp hq
  rw [Edge,he,mul_zero] at h
  have hn := mul_pos F.ν hu
  have hi : idx p=idx q := by
    by_contra e
    exact (mul_pos hn (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e)))).not_ge h
  have ht : 0< idx p := hi.trans_gt hu
  have hs := F.nonneg (p:=q) (Or.inr hq) (F.ordinary_pos hp ht) ht.le
  rw [excess,hi,sub_self,mul_zero,zero_mul,sub_zero] at hs he
  have hpq := (mul_eq_zero.mp he).resolve_left hu.ne'
  have hqp := nonneg_of_mul_nonneg_right hs hu
  unfold slack at hpq hqp
  rw [hi] at hqp
  exact ⟨hi,sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [hpq,hqp,sq_nonneg (radius p-radius q)]))⟩

lemma interior (hJ : 0≤J) (hp : p∈closedConvexHull ℝ (M.points J)) (hq : q∈M.ordinary J)
    (hu : 0< idx q) (hj : idx p≤ idx q) (hm : objective (idx q) p≤objective (idx q) q) :
    M.target (idx q)≤M.gain p := by
  have ha := excess_aff q
  have hs : ∀ s∈M.points J,0≤excess s q := fun _ h => F.nonneg h hq hu.le
  have hn : 0≤aux q := by
    refine closure_minimal (t:={x | 0≤aux x}) ?_ (isClosed_le continuous_const aux_cont) hq
    rintro _ ⟨i,hi,rfl⟩
    exact mul_nonneg (by exact_mod_cast hi.1.le) (F.rows i hi.1).2.2
  have he : excess p q=0 := by
    apply le_antisymm _ (ha.support hs hp)
    have h₁ : slack p q≤0 := by
      linarith only [objective_gap p q,hm,sq_nonneg (radius p-radius q)]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hu.le h₁).trans
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hj)) hn))
  apply common_radius (expose (F.compact_labels hJ) ha hs hp he)
  intro r hr
  obtain ⟨a,b⟩ := F.same hr.1 hq hu hr.2
  exact ⟨a,b,F.cl_goal (M.subset _ hr.1)⟩
end Prepared

end PL01.Family.Coin.Noise.Mean
