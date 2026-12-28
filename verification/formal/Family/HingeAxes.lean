import Family.Width
/-! Local coordinates attached to a vertex of the infinite zigzag. -/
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

def hor (i : ℕ) := -((C).basis D i).u
def ver (i : ℕ) := ((C).basis D i).e
def mag (i : ℕ) := M (starZ κ)*r^i
def X (i : ℕ) (p : E) := ⟪p-(C).basePt D i,hor κ D i⟫
def Y (i : ℕ) (p : E) := ⟪p-(C).basePt D i,ver κ D i⟫
def gain (i : ℕ) (p : E × ℝ) := 2*(PL01.Family.score κ ((Sg).q i) p-PL01.Family.score κ ((Sg).q i) ((Sg).data i))
def δ (i : ℕ) (p : E) := deficit κ (X κ D i p) (Y κ D i p)
def tilt (i : ℕ) (p : E) := buffer κ (X κ D i p) (Y κ D i p)

lemma magPos (i : ℕ) : 0 < mag κ i := mul_pos (Mpos _) (pow_pos (C).rpos i)
lemma magSucc (i : ℕ) : mag κ (i+1)=r*mag κ i := by rw [mag,mag,pow_succ];ring
lemma verSucc (i : ℕ) : ver κ D (i+1)=hor κ D i := by
  simp only [ver,hor,Pattern.basis,Pattern.nextAxes,Axes.flip,Axes.T,zig_cos,(C).sin_right (zig_cos κ)]
  module
lemma horSucc (i : ℕ) : hor κ D (i+1)=ver κ D i := by
  simp only [ver,hor,Pattern.basis,Pattern.nextAxes,Axes.flip,Axes.N,zig_cos,(C).sin_right (zig_cos κ)]
  module
lemma horN (i : ℕ) : ‖hor κ D i‖=1 := by rw [hor,norm_neg,((C).basis D i).un]
lemma verN (i : ℕ) : ‖ver κ D i‖=1 := ((C).basis D i).en
lemma hv (i : ℕ) : ⟪hor κ D i,ver κ D i⟫=0 := by
  rw [hor,ver,inner_neg_left,real_inner_comm,((C).basis D i).eu,neg_zero]
lemma hvNorm (i : ℕ) (p : E) : (X κ D i p)^2+(Y κ D i p)^2 ≤ ‖p-(C).basePt D i‖^2 := by
  have h := sq_nonneg ‖p-(C).basePt D i-((X κ D i p) • hor κ D i+(Y κ D i p) • ver κ D i)‖
  rw [norm_sub_sq_real,axes_sq (horN κ D i) (verN κ D i) (hv κ D i),inner_add_right,
    real_inner_smul_right,real_inner_smul_right] at h
  unfold X Y at *
  linarith only [h]

lemma grad (i : ℕ) : (C).gradAt D i=mag κ i • ver κ D i := rfl
lemma jump (i : ℕ) : (C).basePt D (i+1)-(C).basePt D i=
    -(κ.d*mag κ i) • ver κ D i-(mag κ (i+1)) • hor κ D i := by
  have h := (C).step_relation D i
  rw [Pattern.iteratePt,Pattern.iteratePt,grad,grad,verSucc] at h
  change _ - (1+κ.d) • _= _ at h
  rw [eq_sub_of_add_eq h.symm]
  module

lemma heightPos (i : ℕ) (hu : u ∈ (Sg).K) : 0 ≤ gain κ D i u :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (isMinOn_iff.mp ((Sg).contact i) u hu))

lemma heightEq (i : ℕ) (u : E × ℝ) :
    gain κ D i u = u.2^2/κ.a-(r^i)^2/κ.a-2*⟪(C).gradAt D i,u.1-(C).basePt D i⟫+
      κ.m*‖u.1-(C).basePt D i‖^2 := by
  change 2*(PL01.Family.score κ (supportSlope κ ((C).basePt D i) ((C).gradAt D i)) u-
    PL01.Family.score κ (supportSlope κ ((C).basePt D i) ((C).gradAt D i)) ((C).basePt D i,r^i))=_
  rw [PL01.Family.score,PL01.Family.score,supportSlope,norm_sub_sq_real,inner_sub_right,
    inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm u.1 ((C).basePt D i),height,height]
  ring

lemma pastAlign (i : ℕ) (hu : u ∈ (Sg).K) (hw : r^i ≤ u.2) :
    0 ≤ Y κ D i u.1 ∧ starZ κ*Y κ D i u.1 ≤ X κ D i u.1 := by
  let F := (C).basis D i
  let p := u.1-(C).basePt D i
  have h := (C).past_align D i hu hw
  have h1 : Forward ((C).sector D) (-F.e) := by
    rw [← (C).basis_sector D i]
    rintro _ ⟨t,ht,rfl⟩
    change 0 ≤ ⟪-F.e,F.T t⟫
    rw [inner_neg_left,Axes.T,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,F.en,F.eu]
    have hc := cos_pos_of_mem_Ioo
      (show t ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos,ht.1,arctan_nonneg.mpr (C).base],
        ht.2.trans_lt (C).angle'⟩)
    linarith only [hc]
  have h2 := (C).start_forward F
  unfold F at h2
  rw [(C).basis_sector] at h2
  have h3 : 0 ≤ ⟪-F.e,(C).basePt D i-u.1⟫ := h.2 _ h1
  have h4 : 0 ≤ ⟪F.N (arctan (starZ κ)),(C).basePt D i-u.1⟫ := h.2 _ h2
  rw [← neg_sub,inner_neg_right,inner_neg_left,neg_neg,real_inner_comm] at h3
  rw [← neg_sub,inner_neg_right,neg_nonneg,Axes.N,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,cos_arctan,sin_arctan,real_inner_comm _ F.e,real_inner_comm _ F.u] at h4
  refine ⟨h3,?_⟩
  change starZ κ*⟪p,F.e⟫ ≤ ⟪p,-F.u⟫
  rw [inner_neg_right]
  change starZ κ/M (starZ κ)*⟪p,F.e⟫+1/M (starZ κ)*⟪p,F.u⟫ ≤ 0 at h4
  have hm := Mpos (starZ κ)
  field_simp at h4
  linarith only [h4]

lemma pastHeight (i : ℕ) (hu : u ∈ (Sg).K) (hw : r^i ≤ u.2) :
    κ.A*((X κ D i u.1)^2+(Y κ D i u.1)^2) ≤ gain κ D i u := by
  apply (mul_le_mul_of_nonneg_left (hvNorm κ D i u.1) κ.Apos.le).trans
  have hh := (C).past_strong D i hu hw
  rw [heightEq,Param.A]
  have ha := κ.ha
  field_simp at hh ⊢
  linarith only [hh]

lemma pastXY (i : ℕ) (hu : u ∈ (Sg).K) (hw : r^i ≤ u.2) :
    κ.A*(1+(starZ κ)^2)*(Y κ D i u.1)^2 ≤ gain κ D i u ∧
    (0 < X κ D i u.1 → κ.m*(X κ D i u.1)^2 < gain κ D i u) := by
  obtain ⟨hy,hx⟩ := pastAlign κ D i hu hw
  have ht := pastHeight κ D i hu hw
  constructor
  · have h := pow_le_pow_left₀ (mul_nonneg (star_interval κ).1.le hy) hx 2
    rw [mul_pow] at h
    linarith only [ht,mul_le_mul_of_nonneg_left h κ.Apos.le]
  · intro hp
    have h := mul_nonneg κ.Apos.le (sq_nonneg (Y κ D i u.1))
    unfold Param.A at ht h
    linarith only [ht,h,mul_pos κ.ha (pow_pos hp 2)]

#print axioms pastXY
end Choice
end PL01.Family
