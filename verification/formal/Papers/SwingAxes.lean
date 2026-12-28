import Papers.SpanBounds
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

variable {i j : ℕ} {u : E × ℝ}
def hor (i : ℕ) := -(O.C.basis D i).u
def ver (i : ℕ) := (O.C.basis D i).e
def mag (i : ℕ) := M O.C.z*r^i
def X (i : ℕ) (p : E) := ⟪p-O.C.basePt D i,O.hor D i⟫
def Y (i : ℕ) (p : E) := ⟪p-O.C.basePt D i,O.ver D i⟫
def gain (i : ℕ) (p : E × ℝ) := 2*(score κ' ((O.C.chain D).q i) p-score κ' ((O.C.chain D).q i) ((O.C.chain D).data i))
def δ (i : ℕ) (p : E) := O.deficit (O.X D i p) (O.Y D i p)
def credit (i : ℕ) (p : E) := O.buffer (O.X D i p) (O.Y D i p)

lemma magPos (i : ℕ) : 0 < O.mag i := mul_pos (Mpos _) (pow_pos O.C.rpos i)
lemma magSucc (i : ℕ) : O.mag (i+1)=r*O.mag i := by rw [mag,mag,pow_succ];ring
lemma verSucc (i : ℕ) :
    O.ver D (i+1)=e • O.ver D i+O.σ • O.hor D i := by
  simp only [ver,hor,Pattern.basis,Pattern.nextAxes,Axes.flip,Axes.T,O.angle,σ]
  module
lemma horSucc (i : ℕ) :
    O.hor D (i+1)=O.σ • O.ver D i-e • O.hor D i := by
  simp only [ver,hor,Pattern.basis,Pattern.nextAxes,Axes.flip,Axes.N,O.angle,σ]
  module
lemma horN (i : ℕ) : ‖O.hor D i‖=1 := by rw [hor,norm_neg,(O.C.basis D i).un]
lemma verN (i : ℕ) : ‖O.ver D i‖=1 := (O.C.basis D i).en
lemma hv (i : ℕ) : ⟪O.hor D i,O.ver D i⟫=0 := by
  rw [hor,ver,inner_neg_left,real_inner_comm,(O.C.basis D i).eu,neg_zero]
lemma hvNorm (i : ℕ) (p : E) : (O.X D i p)^2+(O.Y D i p)^2 ≤ ‖p-O.C.basePt D i‖^2 := by
  have h := sq_nonneg ‖p-O.C.basePt D i-((O.X D i p) • O.hor D i+(O.Y D i p) • O.ver D i)‖
  rw [norm_sub_sq_real,axes_sq (O.horN D i) (O.verN D i) (O.hv D i),inner_add_right,
    real_inner_smul_right,real_inner_smul_right] at h
  unfold X Y at *
  linarith only [h]

lemma grad_coord (i : ℕ) : O.C.gradAt D i=O.mag i • O.ver D i := rfl
lemma jump (i : ℕ) : O.C.basePt D (i+1)-O.C.basePt D i=
    -(d*O.mag i) • O.ver D i-(O.mag (i+1)) • O.ver D (i+1) := by
  have h := O.C.step_relation D i
  rw [Pattern.iteratePt,Pattern.iteratePt,grad_coord,grad_coord] at h
  rw [eq_sub_of_add_eq h.symm]
  module

lemma heightPos (i : ℕ) (hu : u ∈ (O.C.chain D).K) : 0 ≤ O.gain D i u :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (isMinOn_iff.mp ((O.C.chain D).contact i) u hu))

lemma heightEq (i : ℕ) (u : E × ℝ) :
    O.gain D i u = u.2^2/κ'.a-(r^i)^2/κ'.a-2*⟪O.C.gradAt D i,u.1-O.C.basePt D i⟫+
      κ'.m*‖u.1-O.C.basePt D i‖^2 := by
  change 2*(score κ' (supportSlope κ' (O.C.basePt D i) (O.C.gradAt D i)) u-
    score κ' (supportSlope κ' (O.C.basePt D i) (O.C.gradAt D i)) (O.C.basePt D i,r^i))=_
  rw [PL01.Family.score,PL01.Family.score,supportSlope,norm_sub_sq_real,inner_sub_right,
    inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm u.1 (O.C.basePt D i),height,height]
  ring

lemma pastAlign (i : ℕ) (hu : u ∈ (O.C.chain D).K) (hw : r^i ≤ u.2) :
    0 ≤ O.Y D i u.1 ∧ O.C.z*O.Y D i u.1 ≤ O.X D i u.1 := by
  let F := O.C.basis D i
  let p := u.1-O.C.basePt D i
  have h := O.C.past_align D i hu hw
  have h1 : Forward (O.C.sector D) (-F.e) := by
    rw [← O.C.basis_sector D i]
    rintro _ ⟨t,ht,rfl⟩
    change 0 ≤ ⟪-F.e,F.T t⟫
    rw [inner_neg_left,Axes.T,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,F.en,F.eu]
    have hc := cos_pos_of_mem_Ioo
      (show t ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos,ht.1,arctan_nonneg.mpr O.C.base],
        ht.2.trans_lt O.C.angle'⟩)
    linarith only [hc]
  have h2 := O.C.start_forward F
  unfold F at h2
  rw [O.C.basis_sector] at h2
  have h3 : 0 ≤ ⟪-F.e,O.C.basePt D i-u.1⟫ := h.2 _ h1
  have h4 : 0 ≤ ⟪F.N (arctan O.C.z),O.C.basePt D i-u.1⟫ := h.2 _ h2
  rw [← neg_sub,inner_neg_right,inner_neg_left,neg_neg,real_inner_comm] at h3
  rw [← neg_sub,inner_neg_right,neg_nonneg,Axes.N,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,cos_arctan,sin_arctan,real_inner_comm _ F.e,real_inner_comm _ F.u] at h4
  refine ⟨h3,?_⟩
  change O.C.z*⟪p,F.e⟫ ≤ ⟪p,-F.u⟫
  rw [inner_neg_right]
  change O.C.z/M O.C.z*⟪p,F.e⟫+1/M O.C.z*⟪p,F.u⟫ ≤ 0 at h4
  have hm := Mpos O.C.z
  field_simp at h4
  linarith only [h4]

lemma pastHeight (i : ℕ) (hu : u ∈ (O.C.chain D).K) (hw : r^i ≤ u.2) :
    κ'.A*((O.X D i u.1)^2+(O.Y D i u.1)^2) ≤ O.gain D i u := by
  apply (mul_le_mul_of_nonneg_left (O.hvNorm D i u.1) κ'.Apos.le).trans
  have hh := O.C.past_strong D i hu hw
  rw [heightEq,Param.A]
  have ha := κ'.ha
  field_simp at hh ⊢
  linarith only [hh]

lemma pastXY (i : ℕ) (hu : u ∈ (O.C.chain D).K) (hw : r^i ≤ u.2) :
    κ'.A*(1+O.C.z^2)*(O.Y D i u.1)^2 ≤ O.gain D i u ∧
    (0 < O.X D i u.1 → κ'.m*(O.X D i u.1)^2 < O.gain D i u) := by
  obtain ⟨hy,hx⟩ := O.pastAlign D i hu hw
  have ht := O.pastHeight D i hu hw
  constructor
  · have h := pow_le_pow_left₀ (mul_nonneg O.C.base hy) hx 2
    rw [mul_pow] at h
    linarith only [ht,mul_le_mul_of_nonneg_left h κ'.Apos.le]
  · intro hp
    have h := mul_nonneg κ'.Apos.le (sq_nonneg (O.Y D i u.1))
    unfold Param.A at ht h
    linarith only [ht,h,mul_pos κ'.ha (pow_pos hp 2)]


end Orbit

end Relative.ScalePath
end PL01.Family
