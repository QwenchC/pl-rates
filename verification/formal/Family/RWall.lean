import Family.RPlay
import Family.RLower
/-! A single path position compared with every sampled objective plane. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle


variable {D : ℝ} {F : Smooth E}

def site (F : Smooth E) (x : E) : Site E := ⟨x,F.f x,F.g x⟩

lemma site_rest (F : Smooth E) (x : E) : (site F x).rest=credit F x := by
  simp [site,Site.rest,credit,negGrad]

lemma site_tip (F : Smooth E) (x : E) : (site F x).y=x+negGrad F x := by
  simp [site,Site.y,negGrad,sub_eq_add_neg]

lemma Model.walk (h : Model D F) (hd : 0 < D) :
    ∃ X, Walks D 0 (site F) X := by
  rw [←walks_iff hd le_rfl (by positivity)]
  norm_num
  refine ⟨F,h.1,h.2.1,h.2.2,?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨rfl,rfl⟩

lemma Model.slide (h : Model D F) (hd : 0 < D) (x : E) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ v : E, D*‖v‖^2 ≤ 2*r^2*credit F x ∧
      ∀ y, (1-(1-r)^2)*credit F x ≤ fee F x y + ⟪negGrad F y,v⟫ := by
  obtain ⟨X,hX⟩ := h.walk hd
  have hs : 1-r ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hr.2,sub_le_self 1 hr.1⟩
  refine ⟨X x (1-r)-X x 1,?_,?_⟩
  · have ht := hX.travel x (1-r) hs 1 (right_mem_Icc.mpr zero_le_one)
    have hb := pow_le_pow_left₀ (norm_nonneg _) ht 2
    rw [mul_pow,sq_abs,show 1-r-1= -r by ring,neg_sq] at hb
    have hc := congrArg (fun s => s*r^2) (Site.height hd (hX.nn x))
    rw [site_rest] at hc
    linarith only [hc,mul_le_mul_of_nonneg_left hb hd.le]
  · intro y
    have hg := hX.test x (1-r) hs y
    rw [Site.test,site_rest,site_rest,site_tip,
      show (site F y).g= -negGrad F y by simp [site,negGrad],inner_neg_left,
        inner_sub_right,zero_div,zero_mul] at hg
    rw [fee,hX.tip,site_tip,inner_sub_right,inner_sub_right]
    linarith only [hg]

lemma Model.fees (h : Model D F) (hd : 0 < D) (x y : E) : 0 ≤ fee F x y := by
  obtain ⟨v,hv,hf⟩ := h.slide hd x (left_mem_Icc.mpr zero_le_one)
  have hz : v=0 := norm_eq_zero.mp (by
    by_contra hh
    have hj := mul_pos hd (sq_pos_of_ne_zero hh)
    linarith only [hv,hj])
  have hm := hf y
  rw [hz,inner_zero_right] at hm
  linarith only [hm]

variable {q : Params} {A B P C₀ C₁ : E}

lemma Round.energy (s : Round q F A B P C₀ C₁) (h : Model D F)
    (hd : q.d ∈ Icc 0 1) :
    F.f 0-7*‖A‖^2 ≤ credit F (q.xT A) := by
  have ht : ‖q.xT A‖ ≤ 2*‖A‖ := by
    rw [Params.xT,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hd.1] : 0 ≤ 1+q.d)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd.2]) (norm_nonneg _)
  have he : F.g 0= -A := by rw [←s.a,negGrad,neg_neg]
  have hu := norm_sub_le_norm_sub_add_norm_sub (F.g (q.xT A)) (F.g 0) 0
  have hv := F.lip (q.xT A) 0
  rw [sub_zero,sub_zero,he,norm_neg] at hu
  rw [sub_zero,he] at hv
  have hi : ‖F.g (q.xT A)‖ ≤ 3*‖A‖ := by linarith only [hu,hv,ht]
  have hg := h.1 0 (q.xT A)
  rw [sub_zero,he,Params.xT,inner_neg_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at hg
  rw [credit,negGrad,real_inner_self_eq_norm_sq,norm_neg]
  rw [←Params.xT] at hg
  linarith only [hg,pow_le_pow_left₀ (norm_nonneg _) hi 2,
    mul_le_mul_of_nonneg_right hd.2 (sq_nonneg ‖A‖),sq_nonneg ‖A‖]

lemma fee_self (F : Smooth E) (x : E) : fee F x x=0 := by simp [fee]

variable {a t : ℝ}

set_option maxHeartbeats 600000 in
lemma Round.combine (s : Round q F A B P C₀ C₁) (w : Prices q a t)
    {r : ℝ} {v : E}
    (hf : ∀ y, (1-(1-r)^2)*credit F (q.xT A) ≤ fee F (q.xT A) y + ⟪negGrad F y,v⟫) :
    q.mass a*(1-(1-r)^2)*credit F (q.xT A) ≤
      q.D a A B (mix C₀ C₁) P (shortFee q F A) (lastFee q F A B P) (extraFee q F A)+
      ⟪q.Z a A B (mix C₀ C₁) P,v⟫ := by
  have hA := mul_le_mul_of_nonneg_left (hf 0) w.mu
  have hB := mul_le_mul_of_nonneg_left (hf (q.xB A)) w.mv
  have hT := mul_le_mul_of_nonneg_left (hf (q.xT A)) w.mt
  have h₀ := mul_le_mul_of_nonneg_left (hf (q.xC A B)) w.ma
  have h₁ := mul_le_mul_of_nonneg_left (hf (q.xC A (B+P))) w.ma
  rw [s.a] at hA
  rw [s.b] at hB
  rw [s.t,fee_self,inner_add_left] at hT
  rw [s.c₀] at h₀
  rw [s.c₁] at h₁
  rw [s.path_cost]
  simp only [Params.mass,Params.Z,mix,inner_add_left,real_inner_smul_left]
  linarith only [hA,hB,hT,h₀,h₁]
