import Family.DPlane
/-! Planar generators attain the penalized radial bound at PL equality. -/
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

variable {μ q C : ℝ}
abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma pair (hc : Critical p c) : ∃ g w : Plane, ‖g‖=1 ∧ ‖w‖=1 ∧ ⟪g,w⟫=c := by
  let g : Plane := !₂[1,0]
  let w : Plane := !₂[c,ordinate c]
  have nn : 0 ≤ 1-c^2 := by nlinarith [hc.1,hc.2.1]
  have he : ‖w‖^2=c^2+ordinate c^2 := by
    simp [w,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have hg : ‖g‖^2=1 := by simp [g,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rw [ordinate,sq_sqrt nn] at he
  refine ⟨g,w,by nlinarith [norm_nonneg g],by nlinarith [norm_nonneg w],?_⟩
  simp [g,w,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]

def Tight (μ C : ℝ) (g z : E) :=
  ‖g‖=1 ∧ 0 < ‖z‖ ∧ μ*‖z‖^2=C*⟪g,-z⟫

theorem witness (hp' : p < 1) (hc : Critical p c)
    (hμ : 0 < μ) (ha : 0 < a) (haa : μ=(1-p)*a) (hq : μ*q=p) :
    ∃ (K : Set (Plane × ℝ)) (z g : Plane), Body a K ∧ upwards K=K ∧
    Foot K 0 z ∧ (-(q • g),1/(2*a)) ∈ K ∧ Support K 0 (-(q • g),1/(2*a)) g ∧
    Tight μ (extent p c/c) g z := by
  obtain ⟨g,w,hg,hw,hwg⟩ := pair hc
  obtain ⟨D,hD,hd⟩ := reaches hg hw hwg ⟨hc.1.le,hc.2.1.le⟩ ha
  let R := extent p c/μ
  have hr : 0 < R := div_pos (hc.1.trans (extent_gt hp' ⟨hc.1,hc.2.1⟩)) hμ
  have hr' : μ*R=extent p c := mul_div_cancel₀ _ hμ.ne'
  let z := -(R • w)
  let y := -(q • g)
  have he : μ*(1/(2*a))=(1-p)/2 := by rw [haa];field_simp
  have h1 : 1/(2*a) ≤ ⟪g,y-z⟫ := by
    unfold y z
    rw [inner_sub_right,inner_neg_right,inner_neg_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hg,hwg]
    apply le_of_mul_le_mul_left _ hμ
    linarith only [hq,he,congrArg (c*·) hr',hc.2.2]
  have h2 : ⟪w,y-D 0-z⟫ ≤ 0 := by
    unfold y z
    rw [inner_sub_right,inner_sub_right,inner_neg_right,inner_neg_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hw,hd,
      real_inner_comm g w,hwg]
    have hh : μ*(extent 0 c/a)=(1-p)*extent 0 c := by rw [haa];field_simp
    have hs : extent p c=p*c+(1-p)*extent 0 c := by unfold extent;ring
    apply nonpos_of_mul_nonpos_right _ hμ
    linarith only [hr',congrArg (c*·) hq,hh,hs]
  obtain ⟨K,B,hup,hz,H,hy,Hg⟩ := realize ha hD h1 hw h2
  have hez : ‖z‖=R := by simp [z,norm_smul,hw,abs_of_pos hr]
  refine ⟨K,z,g,B,hup,⟨hz,?_⟩,hy,Hg,hg,hez.symm ▸ hr,?_⟩
  · intro v hv
    rw [zero_sub,show -z=R • w from neg_neg _,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (H _ hv)
  rw [hez,show -z=R • w from neg_neg _,real_inner_smul_right,hwg]
  have hc' := hc.1
  field_simp
  linarith only [hr']

theorem closed_example (ha : 0 < a) (hc : Critical 0 c) :
    ∃ (K : Set (Plane × ℝ)) (z g : Plane), Body a K ∧ upwards K=K ∧
      Foot K 0 z ∧ (0,1/(2*a)) ∈ K ∧ Support K 0 (0,1/(2*a)) g ∧
      Tight a (extent 0 c/c) g z := by
  simpa only [zero_smul,neg_zero] using
    witness zero_lt_one hc ha ha (by ring) (mul_zero a)

theorem smooth_example (hp : 0 < p) (hp' : p < 1) (hc : Critical p c) :
    ∃ (F : Smooth Plane) (z : Plane), Strong F 0 ∧ PL F p ∧ IsGLB (range F.f) 0 ∧
      Normal F.f 0 z ∧ F.f 0=1/(2*p) ∧ Tight p (extent p c/c) (F.g 0) z := by
  let a := p/(1-p)
  have h := sub_pos.mpr hp'
  have ha : 0 < a := div_pos hp h
  have he : p=(1-p)*a := (mul_div_cancel₀ _ h.ne').symm
  obtain ⟨K,z,g,B,_,hz,hy,hg,ht⟩ := witness hp' hc hp ha he (mul_one _)
  have ne : K.Nonempty := ⟨_,hy⟩
  obtain ⟨hl,hpl,hi⟩ := B.data ne ha hz.1
  have eq : a/(1+a)=p := (div_eq_iff (by positivity)).mpr (by linarith only [he])
  rw [eq] at hpl
  obtain ⟨hG,hF⟩ := B.read ne hy hg
  rw [one_smul,neg_add_cancel] at hG hF
  refine ⟨B.env ne,z,hl,hpl,hi,⟨(B.zeros ne z).mpr hz.1,
    fun v hv => hz.2 v ((B.zeros ne v).mp hv)⟩,?_,?_⟩
  · rw [hF,ht.1]
    field_simp
    linarith only [he]
  rw [hG]
  exact ht

omit [CompleteSpace E] in
lemma best (hμ : 0 < μ) (hC : 0 < C) {B : ℝ} (ht : Tight μ C g z)
    (hb : Bound μ B 0 z g (1/(2*μ))) : C ≤ B := by
  have hv : 2*μ*(1/(2*μ))=1 := mul_one_div_cancel (by positivity)
  simp only [Bound,zero_sub,norm_neg,ht.1,hv,one_pow,sub_self,sqrt_zero,mul_zero,add_zero] at hb
  have hpos : 0 < ⟪g,-z⟫ := pos_of_mul_pos_right
    (ht.2.2 ▸ mul_pos hμ (sq_pos_of_pos ht.2.1)) hC.le
  rw [ht.2.2] at hb
  exact le_of_mul_le_mul_right hb hpos
