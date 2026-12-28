import Papers.ContactFace
/-! Contact selection preserves the gradient inequality under convexification. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.CurveHull
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K : ℝ} {S : Set (E × ℝ)} {P g x y z : E}
variable {w r : E × ℝ} {X : ℝ → E}


def gap (a m : ℝ) (P : E) (w : E × ℝ) := ‖P-m • w.1‖^2-2*a*energy m w

lemma difference (e : offset P w=offset P r) (a m : ℝ) :
    gap a m P w-gap a m P r=(a+m)*
      (m*‖w.1-r.1‖^2-2*⟪P-m • r.1,w.1-r.1⟫) := by
  have h := offset_gap P m r w
  rw [e,sub_self] at h
  unfold gap
  rw [show P-m • w.1=P-m • r.1-m • (w.1-r.1) by module,
    norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [congrArg (fun t => 2*a*t) h]

namespace Trail
variable (D : Trail a m T X)
include D

lemma pick (hw : w ∈ body a m T X) (hmin : ∀ r ∈ body a m T X, offset P w ≤ offset P r)
    (g : E) :
    ∃ t ∈ Icc (0:ℝ) T, offset P (gen a m X t)=offset P w ∧ ⟪g,w.1-X t⟫ ≤ 0 := by
  have hl (r) (hr : r ∈ seedSet a m T X) : form 1 (-P) w ≤ form 1 (-P) r :=
    hmin r (subset_closure (subset_convexHull ℝ _ hr))
  obtain ⟨v,⟨s,hs,rfl⟩,he,hg⟩ := select D.compact hw hl 0 (-g)
  refine ⟨s,hs,he,?_⟩
  simp only [form,zero_mul,zero_add,inner_neg_left,neg_le_neg_iff,gen] at hg
  rw [inner_sub_right];linarith

omit D in
lemma at_knot (hmin : ∀ r ∈ body a m T X, offset P w ≤ offset P r)
    (ht : t ∈ Icc (0:ℝ) T) (he : offset P (gen a m X t)=offset P w) :
    Contact a m T X P t :=
  ⟨ht,fun _ hs => he.le.trans (hmin _ (member hs))⟩

lemma nonpos (hw : w ∈ body a m T X) (hmin : ∀ r ∈ body a m T X, offset P w ≤ offset P r)
    (hm : m ≤ 0) : 0 ≤ gap a m P w := by
  obtain ⟨t,ht,he,hg⟩ := D.pick hw hmin (P-m • w.1)
  have hi := D.single_pl (at_knot hmin ht he)
  have hn : 0 ≤ gap a m P (gen a m X t) := sub_nonneg.mpr hi
  apply hn.trans
  apply sub_nonpos.mp
  rw [difference he]
  apply mul_nonpos_of_nonneg_of_nonpos D.pos.le
  simp only [gen]
  rw [← neg_sub w.1 (X t),inner_neg_right]
  linarith only [hg,mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg ‖-(w.1-X t)‖)]

end Trail

end PL01.Family.Interp.CurveHull
